import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(11,true,true),(38,true,false),(59,false,true),(7,false,true),(21,false,true),(31,false,true),(31,true,true),(43,true,false),(55,true,true),(47,true,true),(52,true,false),(41,true,true),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,true,false),(38,true,false),(59,false,true),(7,false,true),(21,false,true),(31,false,true),(31,true,true),(43,true,false),(55,true,true),(47,true,true),(52,true,false),(41,true,true),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 13087334531) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 22541666230281) (leaf 40133852274697)))))) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 79791760605864921497911300)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110512261177481) (leaf 118482109776551452418818180))))) (.fork (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740957921293) (leaf 42333143965709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 25840603750407) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044522893318)))))) (.fork (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 1187857))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 79724190736521) (.fork (leaf 88520417976457) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 100615985488007)) (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 31337759301653))) (.fork (leaf 31337759285257) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 3959660571) (.fork (leaf 2080595979) (leaf 3959676955))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615247))))) (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 106113677861009))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005338427527))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 61027123585039))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131404458746027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773))) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573461) (leaf 134702859460773)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 1499191) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841255) (leaf 135802505322675)))) (.fork (.fork (leaf 135801968418983) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 1630279)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 137221566992414602499211398))))) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 40136939708425))) (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765))) (.fork (leaf 119310502125705) (.fork (leaf 119310502109321) (leaf 119311039013001)))))) (.fork (.fork (.fork (.fork (leaf 128107668906121) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 59929625468997) (leaf 59928551661581))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405666967751) (leaf 131406606508239)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177))) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 1744981)))) (.fork (.fork (leaf 51132995624981) (.fork (leaf 64327135158341) (leaf 46734814781461))) (.fork (leaf 51132995510293) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134704738771093)))) (.fork (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 52232641470487))) (.fork (leaf 47834326425623) (.fork (leaf 65426781003799) (leaf 65427317907527))))) (.fork (.fork (.fork (leaf 52232641372183) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804250415303) (leaf 142057860602720521998090390))) (.fork (leaf 136903762043081) (.fork (leaf 136903762026697) (leaf 136903761928345))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855)))))) (.fork (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051105)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15369789635) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 130307766132963))) (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))))) (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913457))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722499121) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835801273) (leaf 152334099125940578825339064)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833435)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))))) (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889919)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4260105))) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4342045)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159))) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4243787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))))) (.fork (.fork (.fork (.fork (leaf 4292975) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 4211071))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4424089) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4456913) (.fork (leaf 4489681) (leaf 4407767))) (.fork (leaf 4424153) (.fork (leaf 4522457) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4440557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))))) (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979))) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (.fork (leaf 1925139) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155))) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))))) (.fork (.fork (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 11677687854)) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (leaf 113261912113206) (.fork (leaf 12214755382) (leaf 16308944950)))))) (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 113263388508236)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534)))))) (.fork (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 1925235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499))) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 11545476112387))) (.fork (leaf 90719172731011) (.fork (leaf 39035280089091) (leaf 91819355463811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40134925950981) (leaf 40134926016521)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605869320014209030))) (.fork (leaf 84122371432583) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110511187435657) (.fork (leaf 110512261243017) (leaf 94018647187587)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 95118293049477))) (.fork (leaf 25839664226311) (.fork (leaf 113811198697607) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 119307280507029) (leaf 119307280507017))) (.fork (leaf 119307280490633) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 1946378251) (leaf 6107144219))) (.fork (leaf 2080595987) (.fork (leaf 6107160603) (leaf 10537361547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10403078283) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 105014032031895))) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 56628003266567) (leaf 88859811084653856798556166))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 22542605918217) (leaf 31338833158153)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 59927477723179) (leaf 59926403915789))) (.fork (leaf 61026049810471) (.fork (leaf 61026049777679) (leaf 105015105872015)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 134702859460757) (leaf 134702322458773))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307581975) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322663) (leaf 135802505322647))) (.fork (leaf 135801968320663) (.fork (leaf 132386453874649108426571926) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023593) (leaf 94300641405253634983526424))) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 139101174472861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 17248559281)) (.fork (leaf 55531042086981) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 127007486173319) (leaf 137221566992417901034094726))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 119311039013063) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 119311039013061) (.fork (leaf 128107668971721) (leaf 137826103698209809360273604))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 59929625468941) (leaf 121510062301381)))) (.fork (.fork (leaf 130306155323533) (.fork (leaf 122609573945543) (leaf 122609439695047))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 51132995625029) (leaf 102762974726246480931749908)))))) (.fork (.fork (.fork (.fork (leaf 65427317907539) (leaf 65426781003847)) (.fork (leaf 65427317907479) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 138003542139035) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 53332690051153) (.fork (leaf 53332555735073) (leaf 16309330147))) (.fork (leaf 15369789603) (.fork (leaf 15504007331) (leaf 16309313699)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 135805190037703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 139104127590573)) (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 67627683438643)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 139104933028053) (leaf 136905775554793))) (.fork (leaf 136905775456473) (.fork (leaf 141303956283625) (leaf 136905641238745))))) (.fork (.fork (.fork (leaf 141303956185305) (.fork (leaf 152334099125940578825207992) (leaf 8523833403))) (.fork (leaf 139105067245789) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 140204578889951) (leaf 4227333))) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227365) (.fork (leaf 4276519) (leaf 4358441)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4276535) (leaf 4227385))) (.fork (leaf 4276537) (.fork (leaf 4325689) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4342089) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4309347) (.fork (leaf 4292973) (leaf 4358513)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4424069) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4456855) (leaf 4456857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4440523) (leaf 4473299)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473305) (leaf 4456927))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4456959))))) (.fork (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 12080734260))) (.fork (leaf 1794187) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 1794195) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 100067235512366))) (.fork (leaf 12550832180) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 1925307) (.fork (leaf 1925315) (leaf 1925339))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1d580d5a1aad05560156c3958195a04ad04560056e1f2c0f2d039686cb02cb6032c1d2d0696814b064b7824b004b43c5a0e2c062d868b028b4045a1c2c0c2dc0858105a002d0fe607e6c0f98379a0bcc03cdf0ee606e6817343398139b00e60f6683b340d98359b82b300b34399a0ccc04cd8233003343e981e9bc0e98369a0b4d01a60ea6c1a980a9a194d04a600a6e1e4c0e4d0326869302936024c1c4d06260226fc1098009a1f8d07c603c6c3718171a038d0ec606c6e058c198d04c6806307a360e8c068d0d4682a300a37872303234091a088c008d87c303c340e1a1b0c0b0dc06183a1a0d0d02860c86c1218021a1e0c0e0df03060d06828340418381b060602068203400183feb83fd01fd437ea0bf403f5877d037d40be833ebc13e803ea1ef5077a037ac35e815ea02f50e7a067ae04f408f5007a87dd03dd607741b7505ba01bafe1d740d7502ba865d025d601741e75073a819d069d7053a013a871d418e808eb043a003a87ed41f680f6bc3768176a03b50eda06dac0b68336a09b500da0f5ae0eb406b50d5a82ad00ad61cb40cb5025a045af802d07cd41e6a07341b3582cd00cd43a6a0d340535c3268126a01350f1a071ac0c68346a0a340235e1c340c35021a820d000d61fd40fd503ea86f502f5701ea0eea837540ba833ab04ea00ea87b503b57e06d41ad5056a80b5073560cd404d5046a803507d5707aa03aa86d5416a806ab0eaa06aa8155065578255005543caa0e54065586950295404aa1c540c55c08a810aa00550fca07cac0f28372a0b940395f0eca06ca816543328132b00ca0f4a83a540d28352b82a500a54392a0c9404958225002543e281e2bc0e28362a0b15018a0e8ac1a280a2a1915048a008ae1e140e15030a86850285602141c15060a020aff040a000a87f941fc80fcb0df205f280f943bc81bcb81790679413ca01e41ee583b901b9435ca0ae402e5e1ce40ce502728239003961f640f6503b286d902d9701b20eb2835940ac832cb04b200b2879903997c0cc834ca0a6501320e32c18c808ca086500320fd2e0fa407a50dd282e900e961da40da502d20cd2f04d200d287a941d480d4b0d52055280a943948194b812902294014a1f240f2581c906c941648064bf0e920692814943248124b00920f12838940c48344b828900894384a0c2404258209000943f8a0fc407c5e1bc40bc501e287710371605c419c504e2807107b170762036286b141588058b0e620662813102317c01883e8a0f4503a20da2c1688068a1d4506a202a2e1944094500a287910391606441a4505220122f0e220622811141088008b0fc207c281e143708170b80e1076141b0a058419858261006143d081d0bf81a106a14150a02841c85832101214110a00841f05c1e080e0a1b0505820182c3a081a0a050504820082f0f020702818143408140b01020e02830140808100b800107fe41ff207f81bf982fe00fe43bf01bf3e05f819f904fc807e07be60ef806f90d7c82be00be70e7c067c813e411f001f30fbc07bc81de06de782de00de43af20d780579865e025e402f21e780e79c0cf034f20a79013c0e3cc18f008f208780079f87ee03ee40f721bb80bb980ee076e41b7205b819b9c137003721eb9075c035cc3570157202b81cb9e0cb804b9045c802e07ce60f3807390d9c82ce00ce70e9c069c814e432701273009c0f1c838e018e7c3470147202390e1c061cc0870107200390fec07ece07d81bd905ec80f6077660dd805d90cec04ecf00ec0f6c83b640db035b3056c016c8736419b009b38236003643eb20f58075986d602d6406b03ab3fe0d5805590cac8256005661e580e59032c869602967012c0e2c8316408b010b3002c0fcc83e640f303733c173007321d9906cc02ccc3330133201990f4c074ce06981a99054c80a6072660c980499044c004cf87c603c640e321b180b1980c6074641a3205181919c123002321e19070c030cc3430143202181c19e0c180419040c800607fa60fe807e90df482fa00fa70ef406f4817a433d013d300f40f7483ba01ba7e1ae80ae90174873a033a604e808e9007487da03da703b40db482da406d03ad306b402b4865a412d002d3c3cd01cd206690d340534c04d038d20c6902340434e00681fa907d481ea06ea60ba803a90ed406d4f816a066a4135201a81ea983aa01aa435520aa802a9c3950195204a904540054c3e501e5207281b29e0b2803290e94834a014a6192809290094878a038a703140d14828a40450385306140214820a000a7f0fe407e481f243790179301e40ee4837240b9033938272007243d920ec806c986b202b2405921cc80cc9e04c808c9006487d203d2607481b4905a480d20752706a402a486524129002930f240724819206927c149004921c4906240224c109000921f8907c403c4e1b880b8901c48762036260588198904c400c4f0f44074481a243510151301440e448322409101113802207c241e1207081b0982c200c243a101a13f02840c848242402103c1307040304868241410041387020302408120808000987fc03fc40fe037e3c17e007e21df106f802f8c33e013e201f10f780778e06f01af1057880bc073c60cf004f104780078f87dc03dc40ee21b700b7180dc075c41ae205701971c12e002e21e7107380338c34e014e202701c71e0c7004710438801c07ec60fb007b10dd882ec00ec70ed806d8816c43360136300d80f5883ac01ac7f86ac02ac405621cb00cb1812c022c401621f300f31c0e6036620b3101980e98c1a600a62193104980098f0f180718818c43460146301180e18830c408601063800c07f441fa207d01bd182f400f443ba01ba3e05d019d104e8807407b460ed006d10d6882b400b470e6806688134411a001a30fa807a881d406d4782d400d443aa20d50055186540254402a21e500e51c0ca034a20a5101280e28c18a008a208500051f87e403e440f221b900b9180e4076441b2205901991c132003221e9107480348c3520152202901c91e0c9004910448802407c460f1007110d8882c400c470e880688814443220122300880f08838401847c3420142202110e080608c0820102200110ff007f0e07e01be105f080f8077860de005e10cf004f0f00f00f7083b840dc035c3057001708738419c009c38238003843ec20f60076186d802d8406c03ac3f83580158432c2096001618798039840cc21a600a61c04c038c20c6102300430c00c03f420fa103d00dd0f05d001d0876841b400b430cd004d0806843d401d4381a806a84154202a01ca183280128411400143e1f200f21039086c802c8603201d21069081480648704900090878841c400c430d100510808807087830801084104200201fc183f001f0437820bc003c1c3b801b8205c10ce004e0c03803d820ec006c1f86b002b0405821cc00cc181300230401821f400f41c0e8036820b4101a00ea0c1a800a8219400941e01401e4107208190069060a4002410e208310011070420002087e041f000f030dc005c080e007607c1b000b02198104c000c0c3d001d0206810d400540e02801c81064081200220600801f0107800380f0d80058080c043a001a0302800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd57071387a1c2f4e39691cf48f06264330c410728824a2783309e906bc8e624197a0d9b05cd87e6c10b60e4b06a587d2c19960a3b055d87eec1876167d045e82a0c73c20e129cf4c32f43dfa09fd05fe8ca2413d23ce906b282d943d3e0d1f05aa89a2279d30c01049a82e6c3f360d4b0fa582c6c3f761fc507098347c16c617990b4a88f843f6a0c310f428310412a20df89cb4c32f4157a0aef04bc8baa42dfa1efd04fe82ff41bfa0afd04f488ea41a960b1b046d82b6c62921fc5068f85e642d2a0df9054887d443ebe08cd0be648ea617360bbb049a8384c1aca0b630f4f8337c2fa6170d04614baa669520e4b06cd8aaa27553095106204aaa613d23149049a48aa619063f29052c82bf269530cbd0ff5828ec2cfa0a8304c185c127e530cbd055e85cec1b760c23064182a0c15fa0e13052987a8c10c608830bfa87d7a62530cbd05af85eb413d2290911c482bbc67920cc30b618370c2cfa0a3b071d8392c1a960d9b04ad828ac10361f1b049a8c5243eb2345099e4c3004157a34c9049a8359416ca1e9f068f8c5242f321f59061c828e479023191062085bf412a20afd1bf08e24269930801065e8366c2f361f9b072585d2c3e960a4b051d82d6c3f760913068987d8c2cfa1ffd0fc68e52612c21f6105c04c5261a920d6505b287a7c1a3e17990b4a82ee43d8e09c706e387fec180e0e07042387f1c1aae0e270bd3825e465120df90fda82d442eaa092891c4cf22446e13d898fa082e325b131fbb049a87d2c3f353989849a8359416ca1e9f068f82d54651226898b4a87ed27513092907188b582651309b306258b4c2791308010fac85f643d3e0d65049a8366c2f360e4b0ba58292c2e360cab05ad82a941c120b810fb083124198224310fc64a426157a0845057788dc43fb208391a088cdc412a226111104c3524157a0be3071e87ac43f620d31071885a1469e21ffb042385d9c122e0929056682bf41b2a0df907138249c1a4e0c07070382c1c138e0de70f8382b9c14f21e6d07018240c104209a905964d3c61a920abd0f638289c14f217f906fc8380c1b2a0afd04948adc652020b1699b8cea04180123719ad88a5c417720c79042c8388c6a61297186008352413660be3071e87b1c1b8e1ffb070385fec108e0b2706ab87a1c2f4e0be70620830c43d6217b111f087d4416a21e6d04948b5843dc608d50f7c8fa426b630d4904d982f8c1c7a1f9904a882ee43d8e09c706e387fec180e0e0704238355c1c4e1e870bd382f9c3d621fb10698838c43cda092906ca837e4180a1e8504b187ed45a63084b05f94d4c6157a0afd1bf083524157a0afd1a088345c162e0c3106038381c3d621727052382d4415f239609218c200418020cbd05f1838f4198616c306e1859f414760e3b069d8392c1a960ccb0f9582f6c3e3608cb045e8357444a20c790f638271c1b8e1ffb06038381c2ff60887042382c9c168e1e8705f38e54418820c21061882e043d6217b111f087d843ea208490f3687fc477c139518400835241482095105c087ac412c20e310624824a42ee22be09128ccf042fb20d090f4f4d14610020b050568837443e420a21066f82e343eea1f5f063685ec4150e1e870ffd8381c122e0dc718f0829e253230d4b0bf54c646197a3e6113484fa4617e60c4b0fda4da4671c20c409348c59f410020a3b071d8392c1a96095b05158206c69c138918f5887ec415a20b050ff58206c1c960d4b06dd838ec12260d131c508337a5a230e07058b4d4461a920a870b4387fec180e084707138b84612520d9506fc49846150e1e870ffd8381c122e0dc710404b04616ba08bc9a08c3004157a1f99042c8c04618822011857e8ff861a0e0b070b8b4df86150e1ffb048b4ef863e5a1fa095f0c3654175133e186ca8301247c30d490f5885e1416a208d504944e78616ba0c6294f0c392c147531e1840082af4108a0b0506e882c8410b21799057e8347c147224e10f4f4d3866ec20b049270c2594154938e18bfd8a3863ff61ec69870c352c177520e186898fd862ffa0b3297b0cba041579376186e887c841442178c95b0c24a466c3097907238241c184d2d6186a48211c164e39618494823541b093161872585c6a42c3167d1f30c7d8c1226170506dd8392c3fd52a618ffd8211a64c33061065e4898618c60c129e30c7fec122e24609a30c38e415f92461855e85c8c12460afc9830c7e342f1a1ef517d0c28342cf937a18400828ec1a760e4b066582fac12b60cbb06dd8232c3f1a0d1305c082b0419ea1ef50fa085de418c53aa18400832f43f1a178d1d9082e0c17021ef50b3e4e286197a0c6d069887d7c15de0da30fb1859f24e430c6d1b804ec86197a0a4b04658392c1996095b06dd834ec2f1a0913068982e0c3ffa167c9710c98841225362186dd8244a4c430cbd0fc685e3415ea0b830b3e4f086484217b09610c28c419bd34218fec831e248430a6d066f4e08618020d310fec87ac418822fc1854387fec2ff527c1865e82b0c1386167c99e0c7d642fb20aa50f4f4b70612921eb30bce87e742e7929c185c185e32638309490f59829cc2ce617c89b60c25242f7e0b5f0be44ab0618023f41072485e1c3f0e0e07048387a1c1ace1fb106e087d327e830c0104e085f043f6234410fa64ad061a921fb10bd885d44106209289aa0c300454820a490bc387e1c1c0e09070f438359c2f620da10ba64a90618021ea105d08f1062f62174d1a20c7a1c1c0e09669c20c2af41a460a23057e481062ff60a070ffd8381c150e0b870523829241c920d490fd885ec43d52176904944a606175a08630689486062cda17f50fa64ba0614f2368185918388c15f93a819e4083102550309490b9b829dc2f913c81855e85fec1a0e1ffb058387b1c2e2e2081853c82c8c15f92f01850685e326e030c0106a485ec43f620a3104988f4061aa217511a80c310412520a071480c381c148d3101855e82a1c3d0e1ffb07038245c1b8e0a7905dc8390c2e460afc9600c5d2c1b55340184008252414961eab05c082cfc2f91) (ReplayFast.packedGroup 6 0x90a935ac27a47e6a08dd1e5a88ad61c9620b49e5ac7acc3dd61feb0bbd859e412e630b5847185c12416b0bdb0f9e4fcd62e7a2b3505ed823341c961f5a959ac32f417b617db07258352c14760adb0b3e8368c3f99313586a4826cc12a21f99053c8271c706a0c07060a838541c4e0df8961ac29e418f208391a084e0d618021ec706e387fec1c0e17fb042387a1c6ba93bd58fe68af564ff217da99eac3044187d23d593e08f75614762dd59e1c822f26bab0c411f22825443d6129d59c428310263ab1ffb070387b1c140e0b17053c8eb5618820e59057e4cb56180a0ab50f584f35618220c8e966ac7fec10ad34d59f2287ac249ab1eb305ed820ec1c961f4b0bbd87eec60a9375584a487acc11ba0cdd168a4cd56199617aa91aac5d7412e53d558605825ca5aab087f0b368a6524aab168304c54e5563daa16a894aac2554110931558400832f42d860dc30b3e828ec1a760e4b0665824ac11961f3104588390470ab0a6105c04a15611ba0dcc982ac384c2f4609729fcac7de414a12f95844a87de26f2b0ca9045e49e563eba17c89dcac2524117a33958f9483122472b0b85060f4f65612921eb30f5585dec732b29450be44a656644a1f51188a4865612921eb3045e87cf43eba175d154ac5f7417ba2d14914ac392c3e96083b1a4acc494512a08bc9c4ace5942f9128958bae8f0543e79209585ed820ec1c961f4b051d85dec3f7620e4998ac7d743e2a3d15867885aa25a2b17c904b985eac722b0ccb057d4a45651720800988aceb943e8a28149f0acb00412752e15872082e026c2b22150be4498563ec608e3150ac59f413460972910ac5f743e793c1584a487acc3d56177b151285f22502b3b6510328f9141a5a08470ffd8239a4fcb2a611f224ef9610020d61063082e0247cb09490f598292c16960e4b0ba582f6c1b5608fb1892822f43e7a3a250be44eb9617ea092d067382b9c180e0b070b438349c7d4a0ab505da87fe241cb27c11a824fd962e9608fb04b94dd962eba27658545825ca76cb1fb10b438301c1c4e0ce7050b884926acb17c912b2c33c418913965840083124109216f1040482e025ccb0e2706038271a4ccb0cbd04f6827f42cfa22658f4185a0c11392c6585ed8392c14762ff910524a196109230658ba5832aa40cb0e3d0bf48f91413ba08470ffd8305a574b0dc7063c4ce96133a1fe91aa08b2125b4b0bdb041d8392c3e960a3b0bbd87eec6a093ea58fa287ec25d4b0dab189285f224d4b0949049585cac1c961f4b0f558e492594b0c01053c831e418b20c3906204c2963eba16a89052c32f43fb6083b0ba587d2c15d61fbb0f5c826e41a2609130bc18200c2cf939258be4820ec624b1f5d045e484961c7a092d06968f3e417ea09dc9d12c5d74544b1fdd04b94c89618020c1104f085f84188217fb0ffd8231c144e3fc49012cbfe46a093fc58fa887d142ff21ff90b4a85d62578b0c0106a4836b4175a17ad067f835fc10fe20c51f2287d443e8a2e4504f085f84430a0c4105d885fec12621ffb04948289c79f138c58b7883122518b17c90fb883122418b0c0104238311c148e1ffb06038381c11ce1ee7050388a1418820a310f8685ab2528b0add04b94c516170221458484821227c8b284506a44b9161a922045051887c342d5a16e70f7387fec180e0a8706238dc04508b0be90bf4824a2408b0c0106a4886146e020be90bf4883e412520847052387fec1c0e08e70503824b43fea0c4090c2c3004150e16870ffd8301c2ff60ce7062088a163fea0d5104964b21618022041156083102710b1f99053c4a2161c1a178c9842c24342f192085865e87acc3ec608e31382c59f412e6093b0ba5823ea460b09490b7487ba42f913505865e87acc1a26091305d187e8c7c0b167d0bb1825ca6c0b0d15064c8c81412692a05940285fe2640b0d9b0bcd8392c2e960a3b05758bfe419712805865a82012600b0b331002cfbe42f753ff994f08366a5ff30cbd0f618dee24ff30d4b056d4efe617b617db07258352c3eb60adb046687f324bf31f31065882884170131f99e1c828ea43f31e9505d44fbe62e96097a977cc24a42eaa2688937cc7eec3e96083a957cc5d2c3fb532f98bee85f2245f30d950fda4f3e61b2a1ff8967cc231414f134f98fa687fec14cd38f995b88e10251f30b070b8b8e10241f30c011e80835225ef30a4b05c04dde6136632890b5982acc10a6237985e982fca7af30801065e87b642db2167d05c08c5e61a76217986658232a7cf30e070bab8ca226cf30abd0683889e4160e1717057e489e6136617fb05038f2643ff60e0705e98215c2eae0bf3042985aca6f730bc30b3e49ee653220cea9ddcc28ec2cf92bb98725836ea6773091306898c6e42cfa0da30faf8e6e62cda29b98fa887ec263731f63066f82bbc5d730a6d069885ec24d73080104f4824d41b36179b072585d2c14960aeb0f5c8a2e61cc2176105c0482e616a209289f9cc9e6456720b65068f85e6446b12b39860082af4707232d91a1c8b0e4150e1e870ffd8381c2ff6091704b382bf41cb21f03062085e8448420b4c9e1cc392c17b52c39956c8d042687331011e408e562707316fd11ac83004157a3dd9054387fec2ff6091715ecc2bf41c721f9906204f7667db20a390f4f827a41a12093505528c5841b353ed9855e82bf42e2e0b0706838e56255b32c211e104cb6610020cbd0641820e41472167d057787a7c1c760d4b05158206c3e36209893acc296418b22b59857e838e4188123599880829e43d8e1ffb0bfd8e56648423e5894acc7e6c1a261f4b0fdd4f966180217b10fd88268475513a59865e827a4126a0d9b0bcd87e6c1c96174b0fa5828ec12f61fbb0b3e834cc1b06091293ccc30041a920845057787f64107234111880829e43d8e09c70ffd8301c2ff6084707138310412a21eb1071885a145c213c998bfd8281c3ff60e07042b85d5c61333289055948266160a0aa50590837426e3332890b5949c6618f21ec704e38371c3ff60c07070385fec108e1fc705938245c192e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177b0f7d87cec3f76167914718938c12e62ae30fb1859f45f461ed5064a85f242fba3ae38504835a255c70cbd0f828384c1226098304d18308a49c708e3072a8221251c709490f5985d743eba09730be48238c52a93b639fd187cf4624a175d13314f58e1a921f5105a8825fc11be092894b1c23fc15be167f05df8b98e7c8a39b89b31c59b43f61266384a48aa543d652a6386df87efc2ebe3c639f2289c8258c70c0104238291c3ff60e070f638281c53a93fa384f4822f25f470cbd04d18dad41a253ba384af85cfc127e2721051f4f68e117a1f3d05ee8dd542dd2221494d1c7acc1b7626231f51c392c5d4708dd0bbd825ca4d4723050f9e4ea8e1b462ec29551c7acc108a0e350f9e82a2c19c609730f5d8352c3ef530a38400832f417b617db0fed8392c1a96174b0fad828ec3f960adb05ad823342cfa0da306e1823d42f9a1f8d072085e424c470dbb0fdd8392c3e961eab041d88c141179342386e18368c18253823866e8f05250470b5b1811c7dd41b192023846e85e8c117a26f9060949f0e1a9209b30698829b43f620ab506fc8385412f125c385df834c41bdd29c38bda8f91411662cd504234bb0e1b860d129b61c30041a920abd04d98bff416260c93054985a4c15e616f306bb8293c3d5e0bdf0b5f837fc16fa08f3189a8e0d418820a79063c85fec100e0a070bcc87d643ff60c07070385a7c10ae1f470b6385c9c2d4e0c670f738365c148e1f6704598cdf47c8a1f350f5885ec415221f5105a882be4199a177f049485ea43d6616ff0536829fc58060b850bec82d8c115a0c5f0674825943fe239030b618b40c7c060bdb041d8392c3e96171b0bbd87eec12260c1306ea85e8c134a0ad304b94b40e1c6a230515ee8244a720727dd13018392c17b63e038f9e822f417ba37549301c25243d561f5b0be48233419ba343c9601c352417c60de30b9c8319411121f690646826b25ffb0c01055e8a0b4626a0c410bfd8201c140e0d070ffd8301c1c0e0b070f638289c1b4e09e70b4b8269c3dce0a470fb385d5c2e2e0a79063c8b0d468221799042c87d6416860a39064187d0c60fa397d19bec36b4175a0db10bd887d4411be3e449cbec35245cfa25bd04af8e9f4127d2e7d86a485f7c15fe3a7d99448f9143d621f5105a8827e4199a09290fda823a41359307d86a48273c65123e450f5887d4416a209f90666824a43f6a08e904d6824ba4b7b2ebd0fa8836c43d620c6d056f8f9125d7b0d4904d982f8c1c7a0ccd198e8cf741ae61f730bf982e5418963e450f5885ec43f6a0a910bca85b542f5208e904d6879b4747a303d0bf78327c3f3e084504b28342413d21ef11c1e8f2d24c7b0e4b0f954e8f6100209490b88836dc16ba09e91a1ecacd41179243d86848e0f61c96283d8f9587e22607b09490f5982f943fca08151f9c49f76460a3f9d15eecaee43d5533dd85f18358c1a9209b312ce8c774166e219d0bdb4c7761a9209b315d68b6747eba1f0b05f9830541c2a16ef056f8237c3ff20845072a8b3d415220ddd135a4fd76197a1eb31c4e8fe7458ba167d152e8b3d42d5a0a6d06ee87cf417b60e4b0bbd825cc13460e130609821141b860dee952ec5fbc2cfe084506d18384a58bb1eb3051d824ec1c96174b05ed823ec56393f9d865e838d4460a0e130489836ac3dfa174b049d859f25b3b296d1d4e8dab24b3b0d4904d98283c3d1e219d85f98f91459ea1eb1061e882e2753b1eb31c4e8b87413460973107682bec66aa23049c4ec7acc1b761fbb072587d2c3d56177b041d88c14563b3a2d04b94cc7612921eb30bce87e7418ba1edf0f3f834f47c8a2b35054887ac25c3b36ad15d68907413ee1e8f042285ab414da0d1306e18223a483b0cbd12f682ba42dd20e35118287ac41a261eab05488370c1bfa0e4b1c768336c6eaa082c92f6c32f441da3a2d05ed85f6c1c960d4b0fad85aec15b608cd1616821141a260dc306fe8a15471db167f06df829b42d5920ed8f59825cc2ef61f7b07258352c17b61ebb0f9e8b0b41bba084510ba8b9b42cfd296d84d987c2c11c616ef05f94b9b612921eb304b985dec3ef60cfb07258352c3e960bdb040d87aec1bd61f3d045e8b0b42cf2375504b4839a416092bad84a487acc1bca0be50bf287f94102a0c0f06648337c7c8a16ad05368c4a26d5b0949065e87acc2cfa0a3b071d824ec1c960d4b0ba582f6c1456081b0f8d87aec1b5609eb169685f943fca081506648c78415dd2d2d8b3c82004585a084510428e8b42dd20bd5118282c143e020dd09d16c7cf4117a0ddd046e885d42cfd2c2d84d985bbc19c6382d8f8582fca505b0c0106a482af413660a5d072e825741be60c7705c785cbc2e7e0bff061485dcc19e62bf50f638271c1b8e0bc715da87fec180e0e07048387a8c2ff60d870fe382c9c154e08670b7385f9c132e1f970b838389c2f2e0be7040b8395c18820a4104a887e641b621eb106d682ba42f6a1735055a87fa41bf209791586891d4781a1e7d0b7e8a3d41a060b030536822cc10421fbf0bb88f2347b1a0b6304d68327419193d8d8400832f41c260c13061a85b0c2cfa0a3b069d8392c19961f2b046587e2418920e2105c04f23610020cbd06dd85eec1c96174b0525828ec16b60b810b3e825842d8630849586c2af41c7a0e630516859b47f6a0821041c85e1412860d430559822cc1bda0d5306ce83894153a086506444f036157a0be3071e891d43cda1e7d147a8340c13c6169d045985e142fb20c3295fac3004157a0a79063c8d0443f320b430fa183104100e0c070f73826b411fd36f5860082a1c3d0e1ffb070385fec1b8e29d4967ac2af448ea217505a1831e251eb0c01055e879f410b23c81053c831041b8e0bc715da825441c0e0907068187a1c1cae1eb10bda85aca42eb0c01055e8fed448ea0a79063c87e643e860c4104d68201c180e1ee6923ac2f8c138e2bb5060387a5c1ac53fb5855e8d04415fa0a7914708245a576b0c010f638271c1b8e1ffb06038381c2ff60e270f438310412a21f99196a4dad613fa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb3190d4d76e16820b8092edc252472ca356494edc33c42f9131db85ed87f6c10760e4b0ba587d2c14760b5b0fdd8b88245b71eb3045e8dd943e7934db852c828e415f938db865e87acc1a2609130bb182e0c12e6178d06058e22c16b5335b85b08e15246b70cbd0f598344c12263aa30bd18d96c2ec60b8304b98b12c5c15365b865e87acc2cfa26cb051d82a2c45693c5b84bc837e258b71f0d05188f10248b70da30bd18f81250b70cdd13314c16e7f660d12902dc24c42f613f9b851d8392c1255379b8be48382c12d2093495cdc32f4107e36c11f0a859f25b3709b30bfd8281c3ff60e0705138209c2eae097905f98258c3ff13a9b856a82fca55371eb304b98318c2ef60e4b065d4d26e1cc60afc924dc26cc1aae0ad71c994c26e55662d0a904dc21b41a993f1b855e826cc11460aa30b51825f416e62d54918dc5e0c2cf93d1b865e823ac1b761eb90bc18244a52372c4b04b94c46e1b2a0928908dc35241c620cd5117c824a24c372f6b0f9e4e86e2fb6390b041d4c86e12921eb306058382c1a261fbb134987d2c3f36083b1825824d25fd7172d1e6985a1a4fd709490f59825cc782a0a8b0f4582aa45b12091292f5c5dec12921eb3045e87cf471d609731e758f6524dd70cbd065d836ec3cf6369306894f3ae12d2080b16a58fbe4166538eb8f5982a2c191609131002834ca5ed71eb305ee85f747b2a269307258344c19762cd296b5c3004157a0a870b4387fec180e17fb0fe38245c1c4e0c4104bc82bf411a20b5907318a81258d738410ba64d1ae18da1f5105d84e1ae12b60b5b1835c392c2e963d9514454beae158e0b27059c85e1277570cbd04018268c1372314b0725823aa6b570801065e87acc18163aab060c85abc137209731625823aa75570cbd0f598dcac3d7208eb072587aac2d76177b04b982ef412922795052a8338a6e570cbd0bc1824147a5609b91015823aa7a570949065e8200c48563e2b13ca826ac1a96344a9f15c200410aa0bd90bb587dac1c960d4b065d8252c17020a991cf0490ae12922fcb04b48c0ae416a202b872585aec19c52fcb84a48c1cc3d360d4b04d589e52679708010f55826ac1b560e4b06a585d2c3e561e9b05a58c1cc170208c1062449b2e197a27050f594ab2e10923ff30f9e48b2e11820b809e65c5ec42e9a38f91f224932e100209490638829c4171120cb8400832f41b7617bb072585d2c14760aeb0b3e8306413712d4b8f5985e6c2f76093505058344a62970cbd0f59828ec2ef6097318d988bcc2f3608030ba582bac13712c4b872585dea68971ebb067582eec7d15284b84bc87fe2609709690f9e4812e11d60d9b065d836ec13720935068982de418c5238b91b987cf27b170e0d05c04b62e13e20b809ac5c7ed4172a0bf29cc5c2e543f69298b973982bf263170cd905c04862e2e420b809f45c7ae412260905067149a2e5baa1eaa9d45c392c14952a8b8faa8319265170c7f05ae87dd459e608bc9a45c344c74161f8c9c45c5d2c51171fdb045e4c22e48e620d29045c200417b6083b072587d2c2cd6172b06b487cc47a170e21170a4b42e10021eb904a0832e272170d4b0fa582aec3f760c6306894b82e12b60bdb06c68e82e3d9a08bc9505c2f141529320b845082e0244170d4b04554f02e13220cb09605c392c3d55340b867a82e0248170d9304854e02e65a60cbc9405c7dd415d9300b8fc48802e117a3ff3957c832aa5fe716e106244dfce17c21ee106204efce1a121f8895f9c23c42f8933f384948d8cc17e53df3860085f8413c20c4092f9c359453e539f38bc8820b253e7080104a4832f4143209190f6782cbc2f920855060482a9245e731b317fc8a56259e717db19b9833b249e70c01055e8351414f20c79041c87f6475a9377386788c4942dda17db19b9c352c3db5237385ed8a9cc2e392d73850485c726ae708470494495ce3e4e0aa70b628219262e70c010ff08378418812e7384d98255c11ae26d29d39c2f6c54e70e4b04ed4c9ce15321e99054a4f1ce12ca0d15049a4d1ce152a09349239cda041579387393118344a50e717fb06204c1ce2db20cd906aa4fece4f661fcc97d9cd084586937b385b6834724f6727f905dd4eece3d660dbb05dd8392c1a96177b0f7d8242c12e539b394f089f0253670b930b3e4c6ce12921eb305f285f94126936b3844a824d24d6717930b8a8209255671ed9056c83552456717d31b3c4f2ce716609c69659c3514566534b38bec85e642f7138b386038329a5167080104dc87ae413b21ed905c087a64123d3b33948a826e2566717d9063c4ccce2e860afc9199c32f42cfa0c23051d8392c2e7539338fc582fca52670c1106174c4ce14f22e6506fc4f8ce17ce0e0706e34d8ce11ae0b0704a34e8ce3d8e205305e34c8ce3d0e29530703820e4574934339f2282d443d6138338b368ce92506734d31cdc4c0ce17b629d3045e4ff4e18020abd10c087d342e9a0afd0ffa8223418813dd38bcc830125ba70e63042c829e45cca0bf894e9c32f43d660cbb06dd8384c3dfa2cd29369c2fcc65120dd305594cb4e1b8616c30b3e4f34e180e0ce69669c302c18c534d38f438a54c6dea0e07071c8ae9241a70abd04238291c58c61ffb070387b1c162e0a79063c8216468c135538fa88d3524aa70abd1b408a14a52a70abd054387a1c3ff60e07048b8371c43260afc9529c26cc18f21ec70ffd82c9c1aae17851c29c335417e528539ac987f644f2520538ffd8241c1aae0e57184c49e4e18f21ec706e387fec1c0e08470f438a64a6b272c631b7a8a64a732709990b3e4a64e54c6296298c9c2e4c12152193842c829e27d270c070713830126d273f61063149a4e1b7626231549c392c7b2932938ffd82a9a452729630498834c454c60a6d1eb187ec415d217e91d898cc4c2fbe0bff1f224ec4e141e0b8f1f224cc4e12920d49065e87acc4226092904e78257c542616ee9089c2524197a1eb30b9785cfc103e2a1384228ed8c17b617db0fed820ec1c960d4b0ba587d2c3d56166b0f7587fac1476) (ReplayFast.packedGroup 6 0x8cf0b4a85e64419e168d196787fb43fa216ed050287a4c7d9e0cb30b5982f4c3e6a17b519448ff1c1aae17b90ffd85e94114e30969f67c215c18ae1ffb060387f1c1c4e3c5a9967cc33c2fc634cf1667c238c3fa134cf8f59825cc13a637b304854c33e2e0a1fd09067c2e34103a0aec97a7c25243e7a08bd05ee832a419622a9304954f53e10020949065e831d414ea0a7d052f82c0419020b8d04ad82d6c1c96174b059587f6c11620cb10f9e822f41cd20ca91a004c13e165e28569027c32f43d66087d063e85c4c3e2608930539859cc189e398e96c7c7d746ee5358f857e828e42f71398f90478a63e12920bdb0fed820ec1c96174b0fa58292c3d5609db065585cac11620cb11f038c70414120e690b8e4823e10021f3d045e8c4942fba31c1135287aac1b560cb1072585d2c3e56095b0b6d82d2c741e1eed0bc487d044c1f090905c04e83e10021f6d0b788f62c17193c0f865e87acc69ee17130f898224c135e17df0fff823bc18fe3497050387b9479323917070382a7c2eae0b650f788ca24189222b30f95822ac10be0e4b06a58342413b61edb0f8e85a343dd934f784008252476ee0a810b40827241b921eb71c0585eb44f4d3b77963b820643eee1ecf04e782cbc195e0d4f041785eb4692e0a070f728f264722e0e07046785d5c16ca32891d8b8e15a58ef2bd705af820fc10fe0c2f0bdf85d7c111e1e6f1a4b85fec140e1ffb07038215c2eae2c3705d68dada4b6f0c4904248a6de10022145050482e043ee236c09b5bc32f43dca3c991c8b8ca2416a61f1f0b5988acc16ca1e9305cf87bc41a120c490f95822ac1c960d4b0f55859ac14b609db043582c6c18b61edb1d1b8db043eba0b1504f683094140631469d1bc5f7410aa2087044e8829c1a192c3791f28865417b61fdb072585d2c3d560cab12ed8399416ca39170f8f4af5e2f5a0dc30b618a15c4dae08f7050787e3c2dee2ee7073282d94692e391705fb49b5e52ae375706f28373c14be09df1c058d25c3dca0a3b1c8b8392c1a3e0d9b05b28c6ca6eaf0801065e8d55c18ea0a7505c68256c7a760b5a9aabc25243d662e571c054a55e12921eb304378ba5c5caf0a3b049d8f05c1c96174b05ed836ac11f62c57845e85f7417ba39949c2bc8acc159d2857859f85efc5b8231f91c054be5e19ba08bc9bcbc252462aa380b051d824ec1c96174b049582f6c1b560cb110cb839a43e79219784a48de542f912e978f37829bc7015269785e187b0c10460c7f0f5b820bc111e2b9a9a4bcdfcc18012497855587d2c2dd5289786988d1aa612f16950bcc82c927e2f08491dca831a42f9127178fa883012762f0d091bed4ac5e14a60d5907318220a7a2f0b0d0ba64b45e1a620db09a8bc25cc18a6382c9c8bc281c7cf22116988bc341c18812117855e85fec1a0e1ffb05838215c2e2e31bb0b594885e3e960a1a9e0bc28ec12760e4b0ba582f6c1b5626a2980bc32f4150625549ff3cfc6c1afd2fe78b6988d526fcf2721049749f9e17d617eb07258352c2fb62de69ef3c7e8c12152de78f9e85f7463cd25e78f8a87a442ef129e785948312263cf1f3d045e82f747b292ee7840082524197a1e8104c0831c414e2167d0fc48d39e4c7a0a3a9273c392c17b621949473c7fec120e17fb05e38b2925ecf35a70f594dd9e197a177b0fbd823ec1c960d4b0ba5836ec1bb6093b06898244c1746167d1f33c360c5ccf0b830f8e4d99e3f462f949333c32f42cfa0c6305418384a44cf0a870f4387fec1c0e17fb048b8371c49e53067865e8c69c3d653fa790698d34c7c8a370093d3c7acc1476093b072585d2c17b608fb1ad3c7cf4117a0bdd11aa4a69e69a6272098d3caa9c1c261fa30f7e825cc2cfa0e5512aa4aa9e197a1eb30bf182a0c11c6167d04b9827f42eba089504854829e44ca0cbc9f93c28ec12760e4b0ba582f6c606608fb116d48c9e134631929e93c2524197a1eb307228244c1a260a0b04d187fcc2cfa0d8305c18909c2f9217dd044e87ea410d2208b04584909e1002094918a382ca413e225f89fe3c26cc3d8e0dc70ffd8381c1aae17a719448d62a7b8f38c713114b71e197a1eb306898244c181609a30ff9822f42cfa1fdb06c185d2c598d2ac78f59836cc2f4629a306894b31e12f60e329a63c36ec452a1fba9c63c36ec3f760e4b0fa5820ec3e7a0bdd0bee8f652768f3207045e8988c17b61fdb04898392c2e960a3b05ad8dfea628f080104f685aa43e820df49b23c200412920cbd0f5985d743eba0b5d19038998c3e7a0bdb0bed820ec5b4a0e4b06a587d2c74360a4b0f55859ac14b609db0bbd82b2c3f96172b0fdd85af42f92097306898244c11161ffd04018821c17020d0d068e822741ada1fa90b60822c418a12087840082c241ad21f21044e49c1e10020cbd0f598988457f6167d0bb1825cc2f461ff3067685bb419820df49f03c200412921691059482e04164217889903c85ec3e7a0bdb0fed820ec1c96174b0fa5828ec16b61fbb04898dfee510a3aa093fdcc9847b16178c95fdc32f43ffa17fd06764f7ee2cfa2dfb85c18360c1a3925fb840082524197a1eb3187d825cc111617631b2d87ff42ffa09ed04c4833c42de2089d0be482e043e420d68987dc200412920cbd0f598be8c3fe6167d05c18360c113a098905048242413da17c905c087d042d51217b865e87acc17ba17dd1c3589a4c2f1a1f8d06898244c17061ffd06058d96a70f709b305538355c46f20c649fddc2af4136608a7042b87c9411660a5905e985f4c17e60afd168885d5a73771f8d0ffe8344a63770c5305298a62a7d77177b13f54baee197a25eb0725836ec3cf60d13048982ccc1a6617fd06c18d96a7177386b145dc38742f1930bb86558976a417708011bed88f9412120b810b788312466771f2b06558f4ee1c96174b0fed8d2524a771eb30bbd8f2d41caa0972909dc2af416ae17570fab8301c1c0e09070b5382c5c184e0c650fd285f4c2fb20afd04bc8216459f216b106fc4df6e10922acb0f95832ac2fba0bdd18354f76e3d66)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe4b0ba587d2c1476097b0fdd89f041a66088b048954b8614da3d16b170cb71c12e542e193f28299af9c30c01055e8231459f274e1863c828e418723ad4a270c5d9416ca17aeac70c215c51ce0e56a470c2d141b0970e18f59825cc2ef608fb072585d2c1b76093b17fc8f46c1a263bab13655ed8617120ca5049a5ad8611320c24a5b0c2004197a1eb32d40839942faa1f650bb28359416ca64a10439836cca0c20ce13e308370c6f2e27e71ee38bd3c18320e19044082f6c2fb60cf113528979c1c960d4b39508c17c18560abb06318b33c1c257c618400832f44fce2f4f1da3820ec18320e1906de87d2c4bce3a1b0b958f02aa0c37fa133d0581863f7e1f230bb75fe869f421f2304179de829f430d4f3bd0c2f74ec821f3cb3d0c2004197a27e71ee382f743e7a0bdb0bed87f6c1076764107258352c2e961f4b060c8386411020dbd0fde8353c119e0c2b043587cec2e5625e706118244c74360d130b4a85d142f322ccf066e87a8c9302305eb950c264419ba0cb10b54834ac1a96086ab650c2af43efa08fd0f3b94d02c94358a1040c826bcc28158a1ada082a3419c2774105f69a48419860cbd0f5987d744d4a7b4131908988c196216af06de8344c3d2209910ff98aa6ac6431f5d06788c494f68237730fed85abc2e96386b065585e34103a1788b490c32f43d660e3d04b687d7419e2312513529ed044c460bdb0bed87f6c19620bd7067b85f3c2e5e0caf0b5787abc3f7a0d4f05678233c1c960d4b0ba582a441322386b0bbd87b6c19560a2f04b985e242d2a17450bcc85fcc3fe220cf0bba94f04c18217d3051c83674f5821ffb0ff354f06157a09b3326085ee414f217d91f67947043ff6091706ab82bf465120bf3052982f4c116551c1871e8289c3fce0c0506ce87a8c693e0d12bb60c3524108e17470674824a2f5830d49042382a9c12521755053254b063d8e0bc70ffd8241c1aae0e571944822cae98317fb0ffd8321ac9830abd0f638271c3ff60c07048b8225c562e0afcb060c5cbc159e08cf0be9828e42f326340bba0c273c2fbe6d413b20822f2f6837641189256d06197a4a4105de87ef4c281534184278ff9ac6833a330bdc50d06197a0e1305418344ada8309490f59832a415ba3d9504b98392c11f6092b0ba5832c416963be4b0a0c7accec8208bd17a782b74437e3be4bb20c2f6c10760e4b0fa58292c2e563be51b4f52906197a1eb32f408f71c624a0bdb0bed87f6c10760e4b06a585d2c3e960a3b0bbd8f65410d61efb0f9d85cac12e62fa30b3e8308c17ae0cf70be78353c159e08cf04178344c3e461ea30ba285e642d2a4981065882a449b030c0505138389c3ff60c070bfd8271c62e62ca4a4c0c21841b120a790b548271c15223e92af40c32f43d660c7d0f898224c624a0bdb125f8a63ab5030801065e8aefc10320c19050c8386412320bd7067b8273c2f9e172f065785abc3d5e088106de87ef4de0208e1045c82bac2e961fdb1faf5bc061a9e094913f38f71c4bce174536808fd7c3fb6083b0ba587d2c1956172b062482ca419616d0184a487acc10c20ce104178c49417b617db0fed820ec18760e4b06a585d2c3e960ccb061585a6c2ef60bfb043582c6c15761efb0f9d825ec2e56085b1fff836cc17ba58010f6a822a43e622ccf04898262c3ea60c22ac00c7acc126a168b07098318c13220cdd1e8a4fffe18020d490f59825cc7b2a17f3064a824d42f2a317f06898244c558e1ea30ff982d8c145e1fc5046782b942f3216950f918834c14f209290f638271c1b8e1ffb06038381c2ff61fc706ab8389c2f4e3289060282fe43f6a08d104bc82da418821fd915294c5fe19860c23120587acc3d461ff30fe2824cc119e08d3057285e642d2a0d55053c828143d8e09c70ffd8301c3f8e0e2704bc82fe2577f1eb3111f8b2fc7d7e3f5f045e87cf477ca0add05ee886fe7eca0b4a9f5fc32f43d6617130f8987af4177a0873145f8238441bd2cbf85ed8c77c497f0e4b05258ef92517f323f1b1f8308c6e7e3be5106f4dcfe1496094b07258352c12560d9b06dd87aec12260949045e8338c19520aa90f98834141269363f9faf824cc77ca3a8b0f3d4c8fe19c23f5e911fc5cec3e7608bb072585d2c3e960a4b059582aac77ca2bde97efc7acc117a1f3d056e89d9257bf094906588b77c16520b8896efc20041962305f0b488a77e16420b8098efc200412920bdb0fed820ec1c96174b0fa58292c1956172b06588c17c2d220b2905c082c84171120df92cf8fd7e129208bd1dca832a419560cb10ba582caa46bf176512654f57e10020849062482c846bb5395f8f7e8384a52bf305f04248c19416553e5f84f48f03c10460c7f041f820bc5ff20a3b071d8392c1a961f2b0f358817a50bf17dd059e4c17e3f5a08b0902fc5d9412922565134b8ce7c3f52084895cfcce541291339f84a489a5c2fba3ae30434821224b3f0bdb041d8392c3e960a4b0b958da7a5d3f0c0b1e0a4da7e129208b106588f81c1952200a914fc7ea42da235db0bc44d27e1002094910278c13c563e1e8104c0831c414e217891d8fcd39c70152b1f84008f53c735e381f0f678e02c14760d3b07258332c12561f2b04ad82f6c11960cb10f9e822f4741e17890484838747b120b809c0fc200412920cbd1bcb8206418320e1904e7832bc1a020d4f10ca89f9c3dca0bdb0bed87f6c10760e4b06a585d2c3e961eab0b8d87d6c13b616bb0bbd82fec3f960adb065585cac2f9225f30458832c42fba1fa90f68829a4159e2acb046685e242e9e17d505b28351416aa17d904678e45c475e346f05a985c7413160d6d0bb685f8c1b9a3f949a37c3004746617b90f60831042d420a65055385a9c3ff60c07042b82d5c613123af8f59825cc19c63667126a82942735f080104a4832f416921f491892833c43eba26a51bcb82f6c2fb61fdb0458832c410320a19070c8273c195e088106a78392c1a96174b0548822a43dca0c2b0ff58276c14f6177b0f6d87bec19560b5b0bc4831242e8a0d0904ea82d94159e) (ReplayFast.packedGroup 6 0xc41061c87c3416621f090fd056326100231b306cd85e6c1c96174b0525832ac1892214527a4c5bc41701774985b287bc463660c49183285e6ab6930c3b06658216c63660e6531a4c5d143ea27d498f918359416ca1e9f068f85a542f324d80a2a4dc1c462e62ca52c7087b1c74661ffb05e985f4ccee275b0af24c32f4117a0bdb041d830ec63b60e4b0fa58332c16be0a3b0fdd8216c12260d1318d982d8c1cca0d6505b287a7c1a3e1f2323c48368c2cfa0cdf0ba285e643ec60aef0bec82d542f721ec70ffd82c9c1a621784a3c4c7d7c1822174510698f91450657389a5448f71c768e091306899fc244f4e219505ed85f6c1c960d4b052587aac2cd609db0bbd821ac3db61efb37445fa2612921729054a5ba26b52209d50bea8d91c4bf566898f59988241b662dc7190d8988a951309490f5985e743f3a085d16e082f6c2fb6083b07258352c3e9609db051d87b6c3f76488984898344ca1134089065e582265bf60cbca044cafec7bf57f09840082524197a1eb31ee389e9c432a0bdd0bee8244c1a260bdb0bed820ecc062386b07258352c3e9616cb061587aac13b616bb0bbd8f65410d60c5b0f6d85cac2f9209733a0489c1c192a2ac704d187fcc7a4e0ce30be887fb42fda31470bc182a845b1562098f598baec412a26eb3f708a46a98133f1704a45d026197a26150f595902617e221f8a204c32f4157a1ea304d1830142cfa0d5920f858026180e1686a004c5d8c12257ff18f8687ab2bfe3177105d45bfc616b20820a7f8c2a1c3d0e1ffb07038245c12ce2c6aadf8d2f84bfc2174ca5f8c2af413660ca30b5188e5287e30c011a8083522bbe3084732f887fec12a20a870fd8597c618020847052387fec1c0e0a87050385ec414620c40a0f8c320c15f97ef1849482d443f616ef184f99b2829de352f11cdc8f914108e0a470ffd8381c14ce0a07058b9d3c2a5e30a870f4387fec1c0e17fb048b8259ce9e338411fe9553c6137264f18f5c826643d323d78ac78c3524150e16870ffd8301c108e0e2719f0824a2bee308eb0725894ea9ee30d3105d85ddc63e8a0b5106fc59dc6157a09b3048b8355c15fa095305f95cdc611d60aeb072585d2c1476177b0bdd8d4129ae30d4904d985d543eaa33f2a2b8c25641881797185138389c3ff60c07042385a1ce3c16171842885aa282e30c0106209d30414216e71865e8318c2cfa29e1065d599c610020cbd20388306414321ecf059782ae4c4e345b13638509c62eaa0ce8be38c34d4174a1724b638c7acc11d60aeb072585d2c3fb617bb045e87cf45d3e0d12b838c341c51f23916b038c7b6c3dd94071bdd89aec42eca31b306cd85e6c1c96174b05259acc2f7632dc10bb28b192d7631eb30bb28b194117a1f3d1eed92ac2fb631eb3045e87cf418162662bad8c245c1aae38411b8c516c611d60aeb072585d2c2ef61fdb0bdd8bf7c122541b1865e87f6c1076174b0fa582d6c3f7639bab358c32f46cb6167d04898aee414754ab19f5d9c384a5630e4b05458d88285630cbd0f59821f418fa0b130b8987c4c11260a730b3982ddc189e0e4f04d785f7c3d7e0bff0fff87af4177a0bb304399ecc4a0616731849887feced817b318bb292c44da616b318400832ac15d60c490424826e43d7208c119055b4c6a8626e3118e087aac88620e4b0f95823ac11360d9b06dd8812c189209b9049a8a60454156e3184009c8c42e960b4b065582bac189208490f5c87dc46415723184a485e6c3fb617bb045e8244c1a260aa91ad5824d2a8636031148a590c61bba0ce8a218c7aac1c9608eb04dc8cf2c3d717031869492d82a0634bd10477580c612920a4b05a58392c2e960bdb17525df4618022759055e59f463e7a17dd13ca5ef464e420c6d17f55af4666b60800a5e8d76441cca0d6505b28217c153e52d1043092c44ada21f231239831fca6220a4b05a5823141c96174b05ed836ac117a31c1066e82dfcf2220afeab68c25245b1e17c90f558392c17b608c5386882bfaa5a34b11216858b4681a20abca168c2524c8a25b5116c785f243d560e4b05ed9a54418fe0aff046283044e1a30abd160882dfc81a3791127a88b3e469b60c78a7a8c7b1c1b8e1ffb07038211c3d0e3c62ada8c7c8c48e60c7f048b82c5c2e2e1ffb070382c1c1b4e0a470bab8341c65120aff04628d25cb4a169518400825242f921eab06d58392c2e961f2b04ad82d2c2f1a0e0d070e82e042de21788ad28c25247c8a791105bf9d1442f921eab07258256c17b60dbb1a455d1461a920d29177c591463e7a0bdb072587aac5b1e31c0a428c3524136617fb05038341c3ff60e0705838369c10ae0a470bab85c5c12523e451944891cc2eaa08b331c8c7ed417a6099505f9576465b1e4290b6c8c2524c32217c90f55836ac1c96174b049587cac1696719186588f57c60bd619184a499a443e7a2acb041d87ea43e96172b182f59a4612920c6907348a57ab5230bdb0fed92a461c96174b052587aac61754291a588825242f921eab04d5836ac1c960d4b0ba587cac2db60e5b06ed82d2c10025711048482e04718a08010f44835043dd957118400821243e3a53112d88c34841a196b11945d82122962317dd050488e2aa6233949040058c46100208490fc68328468156d1185238381c140e0b171a4b8c22a8a230b630f565e446122e0b173488c7fec1c0e0a8705238f18ac223166d3f08504462eca0cb8bf08c3004118a0c1112308245c162e17170ffd8381c160e0a8705238341c7c8a62118fd88ad04ffc17c118f9187bdab8231f23041b5b04618021f450fd885ec412a2083106205e0462cda0d4d3408c299c12ce1ffb07038211c3d0e2e62bff0c354418815fe186a48e104122e0b170ffd8381c150e0a471e659af8612620928a5f0dd7841a9173e18f728353aa7c31ee50bb758f8618020abd167c831e4dbc3085915ec5378617ba0972baf0c299c12ce1ffb07038211c3d0e09291f228816ae3c33e451a35547861b320b80b0f0c7b642cf941e18ff990d02fdc31eb305ed87f6c1076)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb170ffd8381c150e0a471f228bae2a3f37cd927a89d5e4e5b17ef984008252417b61fdb072585d2c14961eab06558a31417016af9861f829fc10fe0c2f041785d7c191e1fbf04db82efcf2f21e6f04628ec5c6fb60a0934bc8b79c173e08bd0f9e8392c11ca0bdd0f958dd54772a0dbf3ed8831b4eaf20e130422837bc4aa66d110fa88d25c7c8a2fc130ec5b5e617e60c5304595d5e62e2e791105838341c692d7979a93c9b9e4782d697985ed87f6c1c96174b052587aac195629b706245b9e6148a52791632828ec12760e4b0ba587cac1b564c08a53cc3914fb31727993e0834caa4f30a4517fc999c284f30e5114395f1e690f21eab072587cac12b60bdb0624822f43e7a40790fb682e3290f35fb93fdc9fe62a0f32c4b05ed581e6148a41d8a03cc38746fb57fb9999d89592bf731f3d156587f6c2e960cab062491ee619e20949050485f22d7730949048e82074962229dab1dcc2004197a0c75053a82e32db73178d060998c4418c555b9865e87acc93720bbd043997ce4605549b98400832f4a2720c19050c82464195e1eaf0fde9bce410460d4f39f08d25c2ff60a070ffd8381c1b4e1757194487acc13665f390f9e82f6c1c96171b0b5d8338c3e16168b044582fcc2d4a0b95056782d543f695f39bb1c87acade731eb33b1c826cc3e7a0bdb0fed8392c2e9616bb057585ae41a9e34970bfd8281c3ff60e0706d385d5c19c63b170f8582b3c17e608e505aa8312c731551399aab832f43d661f8d0bc682e0cd472763985458338c2d760e4b0f9582f6c98116a398400832f43e7a3c17156582f6c2cfa0ca1072587bd45ef1743985ad85d6c2e961f4b3c1cc7f6c15565ad8b41cc252419ba0b290fe6540e617020cf505c6500e6148e20d3070382c5c48c14fd986a485a542f321fb50bdc82354150a7771049452f6612920e131311836ec3f760e4b0fa587aac107667d0baeccd1ac3ea228970498825e487e23cf906ca9ddc41cc61758b0ecc2d149ee141d98411999c2fdb30dbb0bdd87eec1c96174b0fa587aac1956083b2d6cd30243e796ad9a9889302295b30a9104d85cb66c2220ae5063c9df4414f17cd98bfd9a444140d6cd98fa89656299b30bdb2d488392cc9b30a4b148a5136610021eab06d59b5641c96174b0b7887cac1696291518a257d661292089b064d8392c1a960a4b0f55822acbab15b5984a48366c2f360e4b0ba58292c3d560cab2eacca45471296d598f55836ac1c96174b0f9582d2c522a0c48acacc3004157a3e450bf48211c148e0e4725f087fec1c0e090705438289c140e0c2706d8828c44f860c4105ac87fd415fa42598b8682d32f8b30dbb0bdd8392c2e960a4b0f55832ac88b3291512ed5e16614260dbb3acc85eea90b30d311a195c166150e34d30ffd8245c48e57f99997c82522bf33080104a4832f42d0209110688859f47f361f30adccc32f4167e2dc118fc859f2a7330e4b0ba587f6c5bcd7d99906f9b642bb330c7f0608823ba9b332a6305df5d6661c96174b052591666522a6b30bcccc27a4d3d1599992308ff8462e54999b5e89d4a2e3330dad05d685eb43ebe7e1105af57a663e46247305af8245c162e17ad0ffd8381c3d8e08a706d38291c2eae32893a4c8347c99323e451894532661c8a63e8ba4cd92642f320bb8b24cc36e47c8a5898bc4cc2fb41b3958998b4a826cc3f6a1f5506d282fcc18a60b24bf8cc3004157a67a924f482d7c2f5a4c190fac830e4147217d9057782114ac3209e9383487b1c138e0bc70ffd8301c120e17fb048b8329c102e0e57062082bf42dfa0e592ed48392c1b3631b305b2968641a3d5619860082af41aae31d50bab568661c7a32891bbc8294c116616890bd287f4c1b3a17f10f9253066157a09b3063c87b1c138e0dc70ffd8301c1c0e0aa7048b8355c194e17a71f228c4a41bd20e4529f48ca24bed20bd30be982fcc15fa6771347454fa61a3e63e9867082d9463660d9b0bcd87e6c1c96174b0fa58292c1956172b38c85a7a6c1d25968a4f4c2a3413d23e452f74587a6636658c9125f8366abdd37fa9383487b1c138e0dc70ffd8301c1c0e17fb048b8355c112e1e870bd3963a4108a0aef05aa85f6465123fc70fda82f4c2d2a2572ac74d39a4a6d168e984ca82964164a0ba50fda583a63eca27c11ffc8c6cabed309b329608314c17e61f550fda8289410c97b69865e82af43dfa0c63115488ccaa6d30cbd138c995a417b6083b072587d2c14761fbb19dc595a658220cdf139087d7ab2d30cbd0fb28c6cc74b2179b0fcd85d2c3e96097b0fdd883829cd30c01055e87d6418720a390bec8310415fa0aef0b7e83964101a5da907258366c1b7631b30fb282d941a3e0a53044187a8c1a26434111995c1a614f20c79061c828e468217fa985d687eb419be1f5f27a89f6a418f167a9860082af4108e0a470ffd8381c3d8e0a07058b9d38414f17da98fac8c0f2bb530cbd051d8d2a442c175a9855e829e418f22ca5052c828e4402169a98f9182d7ca6220a4b072582f6c117a0b5d066f87d7cf2222472ab54d99c410de5e4905ae87d7c9e520d1306dd85eec3f760e4b0ba587d2c14960a3b05ad87e6cea5231b305af8399419be086d0ba29f8441aca4fc90f4f5fca612f20a0707038209a9e531ea32a948244c1b7617bb0fdd8392c2e961f4b0525828ec16b61f9b18d983994ea52634905af5d4a64ff60800aa94c2d8ccf920b5f0ba2980a44c420d5b05ad8352c2e960abb0bcd8c6cc1cca72293ba48347c48e609170ffd8289c3ea216951ee95c8a61af21f51063185bf4d8525c2986b287a7ad8530abd3ba48347c2d2a179906028289c1c4e1ffb06038245c138e358eb014c28ec6f420e4b07068256c2f194fc9bba48347c182262d0b3e4d6d243e7a0ddd066f821b42e8a58c9073287c8c1aca1e9f26e482d941a3d4dc9a2a491b2462e60c4d0bfd8201c140e1ffb06038381c3d8e0a270f738209c3d5a16950bcc82fe42f72168504bc51b2618020d490bcc9f52441a60a790668823443d8e09290ffd85fec110e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6070a41ac7acc2db60dbb35ea8344c2eba1ff30b765bf563d660a8b044585c72afab0cbd06898244ce8123e6706715af56197a16db065d836ec1a2671d506315f756197a08bd0f9e8bd9c2eba0bdd0bbd8392c2db60dbb06898aa6ce3ab17fd0ffe87bb2c3ab7cd51608507563eca5354bf6ac27a4adaa23e5312a53b561c960a4b298855b5647ca66d5a9888ed1a8dab0cbd122d87acab5ab247312795ab5613660df9060287ed412f209631c295f356197a1eb305ed820ec1c961f4b051d85dec3f760d13122d8244a91ab0abd04d985a8c1afe0cff060f87d444e420d3105439e5c43ff61ff90593834d497e16b5585e085d6296ab0cc31f2f5cd563e8a4ef0a9aad8824cd123ddb1eea5f5561696093b32aa5b5561a7208c2a6aac22547bcd75558525828eccaab2ff9212a51556158609c30f9e9a55617ba26caa4aac32f43d660bdb041d8392c3e960a3b0bbd894ec3f76097304c18238c72be167cad2ac26cc3de66ef0a52ad0e943ff17255babc891caa4ab53113a94589563cde4255948a999c2f8ab6c113f7857156dde209b2b62ac2cac15564784ba2ac7acc17b6083b072587d2c2ef61fbb28b2825cae0ab0bdb0fed820ec1c96174b0fa58292c1956172b1df291e12cf2b24e70bbd51e5670163179298856e5612921eb3253c8ef9414960b4b072585d2c1b360bdb06d5823ec117a1f3d24ca825cc3fba70310be45265612921eb3056e8de6ac32b0801065e8360418320a19070c8246417ae1eaf0680822043f7a69a531b298a54118a5494b14ac399411ca0ae505678233c4be60b1515f9552563d6609b32d72836cc2fe648a52a8a821143fc6174f38e28218441a634d317d98f9143d8e0dc70ffd8381c1aae17a705f98ca2442360cd51c1a8d0cc3d621fb50fec87be45ac15515a60a8275416ca0d65046782b3c2d2a179906a485cc4874a6d1124b28f9142e9e0b050568837442f52092905a89ddc412f21fc7041387fec1c0e0a8705038d25c3d614c158b989a794da223e45280a9c71449aa086105178d34c6fcd50158bf18338c125e08cd3af2828bc18da3fa704308d25c189208490bfd87fecd7720a8705c68d1ac11da0ad10bae8242c3daa0b04baf2c252411ba3bf906e685e44131a29e6b4f2c20bc2dc20c1138e28312441a634d30bf18f91473720a2f046e8233477f268390bc856b963d6609730f8599d942e627ce50b709ca12f9cb78e5042287f8c2e9e71c53688821847c8a7764bc72db4447c8a7f65047185d3cccca2fb30430956e2fecb71c5043095d942e9e7765b3328becaaecb0e550b8259d96186a09d505b283594119e0acf24b28c2d42e9d63658f5985d14c4ca09730f85945942e9e73e120b282d941aca08cf05679259616aa17d92ca254596108a08e30489505962e9e6d111f22999945f660861379c98e12cccb1ec706e38ff1c3ff60e070f9a8355c2f4e5c24b132c7acc1b6673e12bd29c194108a646506718808ac8cb0a2f2c52824bce38a0c6d04308fe9ae0cb1eb306898ab1c3d461ff30505828bc3f8a73a5046755e96186a0b6506898ab1c119e1ea305179ce962d2a179931d2c9c5c874b0a27071387fec180e17fb048b8271c692e63e0a2d2c3044506659a5b6888f912d34b1eb3066185d14994a0973236282a34cd4a71c5048982184108a5f24b352c238c2e9e73e112398245c162e1ffb07038369c148e175719448f914b8494ca58f59836cc894a50a5101151296145e68a5123956296108a0ce2b452dd5e4125d48a586228d99ae14b353105dc542963d660973067182114558d5f258f728388c16467d24bb92c7acc14960b4b072585d2c17b60dbb047d822f43e7a0c13060593782fa4b0abd040c82f5c19ee09cf0be785cbc195e1eaf0ba782bf4e0b26d11048b82c5c2e2e3e450ffd8381c160e1ec706d385d5c1a0e32892fe2828bc40465c25072582f6c844b08bd142d87cf2b84b0d490f59826cc3d56171b0bbd825cc3e160bf305ca87ed411aa0b55049482b3c1a5225f2afe2c30043ea235530618831046822220905dc5ef1610020cbd063a829d41b1973c5b03082af43e460e230591821fc191e0c3f053f830bc2ebe09b705df836fc15fa08c53abc5c716c70a0e65061a827542faa17650fb282d941aca7ac510ca59b1611ba3822a362c7c8c105d7ac5865e82f6c2fb61fdb041d8392c1a96174b0fa587aac3fd609db051d85dec17f6086b062d87b6c16b61f3b0fdd8244c1c260cc30f7e9dd142f7a63b906115dd1610020cbd32228206414320e1905eb833dc139e17cf0b97832bc3d5e0d4f05678233c2e0a174f05aa85f641a8a5945ad228d25c2ff60a070ffd8381c3d8e0da7052385d5c2f723e45194487ed43d2a0925242856916136675a933d487b1c1b8e3e450ffd8381c154e0d570bd38ca24c7225f68b222c32f46aae167d0b4187a0c12921eb329c2825cc49aa0c0b0ff995e149f0b17c93bc2c33c4628d5785850485f74113947858400825246d3e305f065888a7c2f91538585ee8c05ac70b7ed93e3c90fe49b0a083f357c53616cb0a08190fe7882eacb0b4a8506618244c3f0a08450522986143e465bf8b0c2c82ec10ea0ab70b878257c2e7e0cbf0b5f829bc3dde59991230997e4127d4a8585199d212e50b0bdb0fed8392c2e961eab0655831248f720848ba42d1214139e095f105d5121610020cbd3f0287ce4118a0c112d82829f416020c8104de85ef4432a1fdb0ba587cec18465c05060956c16197a20bb05eb833dc2f9e172f065787abc1b7a1fbd39f0886543fb6174b0f9d8308c122608450ba78c8cc41a63e45175c824bafc0b5bf92702829bc41754e05840082914f2f20e13058083204b8095a0585ed85f6c1c960d4b1a0087b6c840b1f5d067882bb2b80b37db05049a01417b61fdb072585d2c68020cab12b25a0165bce7db1072587cac77296005860082c342d3a52e127f896fc414ce17e90ffd8b16c84f21fb0adfcc2004197a0c19050c8353c148a08b8a1fcc23ac15d616eb072585d2c3e961eab3c1c597e6122e) (ReplayFast.packedGroup 6 0x79710fa7837e4122a0d3505ca9c1b417e616cf05e982192a43b1f710be4588761a921f51144b82a1c6a221ffb0fe48b582a83b09311a35590763f2a08d91b025e0761476093b072585d2c17b60dab047d967b2803b75ad0f595ffb617ba2ea2aff6d1b541a256fed84a487acc17ca17e50ff28205419923128adf6c200414760d3b07258332c3e5608eb046588514189222cb04dc5d7b65ff217653cbc834ecf3db2179148a567b612921eb3162b8f05ae3db1f3d05ee95f52c3db7bc504ad8b02ce8715eed84a494c4414960b4b3b928392c2e960bdb06d5823ec442a2fdf0be454bb6186a17650537821bc11de0d4f05b7879bc2f5a7c6d3f26513b612920cbd0f59831f43e2608930539859cc18fe0b7f0bd692c44b2da736d29888292c16960e4b0ba582f6c1b567e6cb9b6c2004428a08493f7c87cf498120e1d0f55836ac1c96174b04ad82d2ca071596d84a487cac19560e4b0ba587aac3fb67e6d97cb85f22bcdb7c6d063f820bc3cde2ff9051d824ec1a760e4b0ba58332c3e560dab04658a4544b6d7c6d8bd68208c10de08ef06a782dbc6aad646d8bd682b84c0f1786d863f85eb48561686d84248925c3d71706d846c87e544d71606d8400825243d660a8104e48372412ee1eb70feb85eb415c22c650f9e822f417ba70e106058344c2f76174b065582d6cd62175adbe6a88d6c3e7a08bd06dd82f747d4569ad85ed87f6c1c96174b0525828ec16b65254af56c2004129254ad05d69f2b4150209c906e4825dc3fae7cd50f9e822f417ba08dd38705f2b68562667105b7821bc762e1faeaa56c32f42f3e0db705bf828bc12de089f0684821243e560aab072587d2c14960a3b0b758eccc51663992a396c7acc2f361fdb049a8382c1679732d90ca82f6c2fb60e4b06a58276c3db6792d0576833c4ca5b34012296c5f74a599792d8bae87d7468023c1529665c4b610460a6f0f72827a4b39a5fcd2b1685d142e62662cab16d1734127d662d90698d34cb34a422d045e87cf4442a0bdd1baa8ee8a845b0bdb0bed8392c1a9609db0fe582b6c7746682d05e69c0b4127d682db36283374e599702d86a482a442f221eb13fe6c34a4d7c15fcd86a487e14108a0c45072287bbc44ce20d317d9966943d8e1ffb0593824fc1a62485917fe824a43fb208d511f087b8c7f8d45cdb16694734b39b086131dc8256ca7320b5aa8e6c2314fd9a4ccd051f5fb3610c63da305ed85f6c1c960d4b04ed82b6c2f9a0dcd05c899b14e59b34012966c2824163962cd86cd8216c1c960ccb061d8b79a999b757927a89f36459f20c7912799f384efa21eef04cf97d34163d60cd862a825ca819b38411c195fd36c4220c00afa6c7e5478e56f4d8f8a8c2929e9b1f453aa65dd362ea23662aba6cc3841225674d85338259c3ff60e070bfd8211c3d0e754ca9a6c32f43d66167d136594ac414756d4d8510835a29a9b095137f85d536f8aa0d48aaa6c5c5412e5654d848b85f1c18020abd063c9b78414f1714da95a82522a29b0a510658585361a2646d504895f936c4e2764d3e6a8ab1c8449764db3268b6944329664dab6a96954f89a624d3306820dc3dee0b4f2b06589363e72174522265f13618020abd04ba835d416ea16b70f879ea32889b0c01055e96e341a320b190b8c838bc185e29330f9187b943ea2087918998371c156a0e070f438e6e2b71b7e8d04a785a3c79aa0c8f3e0887b943ea2166d1a638344c1226098f20c6837dc3ec6219534c6c32f417b6745507258268c7771418d99198b45afd1b0c01055e9923412ea0d7505ba85adc2f9e7a8d86af822fc1c7e56d5061f87d143ea2166d2a468cf543e460b4d21709a8d2a91b660d0b375923618020d492b0687c4411220c9105eb879dc2eee0bb70fa295b54136e570d3306820daae1b1f390f72954328e1b0abd06d882a1c3d0e1ffb070385b9c122e0dc71239831e452a60b430fa185ab2aa1b0abd2e08830442cda0db1054387a1c52a61ffb070385b9c1b8e0c7905a187d0c2d5a1fb6ab06c7d148c19660d91f2909528c1b0d49065e826ccdd6a6a750b5e85bf483aa34c711f28344c122666d50f518268c16c65a55397a87ce4432a1ee52bfa830541c2a1fdf041485d7cda223d630f9192952afeb4af520fa9d154e78a1ee531fa8d34c41a659f526cc58fd6157a09b3064982a4c2efe16ff070f8a70c4e424f511a108dbd2b3eb34d310698a58c7c8a61b5175c82fba83eb17ff04bf823fca7c260610fdf821b4e0b220d30fa8836c415a22292a57ac2184e71172f5adda9fb5484aa0d6f0677825bc2ede086d0fa89ddd47be617e10bfd8281c3ff60e0705438231c144e0a4704138ff147c8a289704bc5ddd618020abd071e9cd54f2227cd90b4e82bf47082170d2cac886544e420bdb3a2a82a1c3d0e0e4b05d787fec1c0e16bb069882c9c2dce0e1704b3979d282eb0bdb16059c152bceb0ce30f5682d343e161ff5051e8310411aa09390bc25a9d6197a6bb507258292c3d5609db051d85dec2cfa647529da94c4471b5647584a4832f43d6634c71a4a91cd41a2609130bed8e86c17060d8306a587fcc1416578504358316c3db64f84addad095418dd6bb585ed836ecd36a08bca9dac20041b7617bb1e468392c2e960a010fb0828ec16b63aa138e25e6d6e0b259b5acd289c82d36b1eb306898244c18164b34b0dadc164b34a6d1113908a58add6b0801065e83064143209cf0b97832bc1b7a411106a798ad4ce6952b585a49c0c2c56b0bdb0bed87f6c10760e4b06a585d2c3e960c2b0f5587fac2e361f5b0b5d85dec3f9617eb058d82b6c3df60dcb065582d6c3f766194b39ac986c117947359a6385d741a260913259acaa6c3d660db305458e86c3e797d3585f9828f43dba1ead042685cb2aa6b0801051082f428a6b0d4904d9834d41b2a0b95049482fcc187a1f8aa09ac30042ff60b27062087f642f09763585138389c3ff60c07048b8271c5ec16a358fd885a1c180e0ce70496838b43d460d5d1c395b0d6197a0d13048988b6c2fb63a1b06a587ff42ffa))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55a3065c8226413320c050b3e8398c83e155a3865e82af43eb21ed90bc2859f42dc616fd057e5468e18020abd0ffc837e41cc65b3cb751c231c144e75d8bb51df934c8da0dad05d697154ac0654a3064f87e7ca4fa094906bc9cd0c99b2431d0f7882d24864554a386a49290c92460d9f048f85e7cbf8609790502834c4512e0a870ffd8211c2e8e4cd9226c90c743de24323069487d74f8460929059e87fc4c861432384a485f24b6b25f59050485f743f120b3d0f9585d741c9664d9262e5248e12927bc30b8f8227cbf8609790502835e499b244d9218e83424f84617c92dac97d6410aa17dd049a82cf42eba0a94be11c32f419e21f5d0fc482cf43e560bdd07258292c147616bb148a8eccc5166167d06718200cf0b15fc38fe38209c3ff60e0705438281c7be63700bde1d49f418020949055e835e4e68617a905a4830248586097505ba826fc2f02177d071f87d44c3861fb130ec82184bd0609eeb0e1c352413660a870b4387fec180e08470fe38355c19ce092904bc838b41a621edd17d587b8c17e542c3ba6197ab4522a1ef1239e5330e13c243f0ba61de30c6e0228973f948f7caf1870a870ffd87f1c12f20a0535a18a4541496094b05a58392c1a96174b06cd828ac3cd608fb2a9a9d60ad687431d3278982f2e68709490be4823c4162a4143328187a6413323d790f5c89ae411d60ceb062a8392c1a963d950fe5821acc2e141438f598a4542ec20a4b05a58392c2e9617cb0fd58366c11f608512ec15290e12921eb3053f836fc3e3e0b9f061f949f41af21f512cc182184522a17611b808292c12960b4b05438392c1a96174b0ffd85f2c3f560d9b0515879ac11f61fc70428825e4140a55353ac185f2411e20b152ec1c5aa4126a0add30665d60e3d6608553e5e824d43fba554cacc1c2524d1060d290be482154dd060bb112e197a0e8d7a47dcb741c2a1c2d0e1ffb06038245c1aae0e27254191af413714a83855e826cc11321e9904cc830147af20e6304b189ae415fa0bf30b8a8320c3e1626cab441c25241a920abd04d99ee74bc060a870ffd8211c3f8e091706ab824a412f217a90be4823c4162a6503044c830141cc60963057e82fcc2dc60c3d06e98926aca0709b9067582bac2dd60d4b0ba587d2c1636179b05559ed842f895e0386a482ec4512e093115b05580eed7a73fd053f836fc177e1f1f05cf830fc18020abd06bc87d44af3a7b9d0ffc85c0c12c650030f60905c42eb20a3106639802468d5500386a4826cc6e025df10543824a43ff617a9049882c9c1aae547d05f9837bc3dc60b84b9fec35e4e5fa0d3f0b3f8327c3f3e1f512f7e8e6e42d0e431d0f788301c1a120e270fc4837e43e56089907258292c76655efd84f085f847be643f10bfd85ea43ff6547d054385fbc1c620bb0b97ec2af4d9fa4d7d0b4f85c7cc9fa089eb67ec2af41b3e0c5f0bcf993f63ea2579d3dce87fe43d4617032fbe827842fc26cbd2a0e90fc2befb0d49055e92f84bbe2791137ce824a470820afd0543824c42e1a78590ffd82d3416c616e736bec30b42d594d7d860082af4df7a4be1293e945f412ea0d7506a687ccc1699517d84a483524bbe209290bd485f2411e2667d3b1e8a452ccfb54ad062495e74155608990fa59c9f62dd609b8a93ec7aac1b560e4b0ba5823ac16963b33148a993c2a8fb0949046c9c1b4162a17150be4894ec1b560e4b0ba5823ac169629150f5c5bef61802086104f085f84ab7a43f10620824c42ff608070ffd8301c150e16c70b938d1aceb7a61bd05f75d6f6dd7a48e0aadec3524157a0d7d071f95e742eb26cbd046392e7468d561bd846c9c1b43d7217152fb85baf6170a16e3059c5daf61a921fc90694922f28d7b0949047585bac1c961f4b0f5582aac2f920c0904245f2f610aa0c0906b45b2f6157a0a870b4387fec180e17fb06638f7cc1afa1758a45ed58f411320b51399e582f61292431d0f788ecccdab20a4b0be48392c1812283ca39ec7e24f67b263d052556cf62eb20afd0fe090962e67b0c0104a482af499b2431d04dc8eccc10c20b4b0fd885d2c2d0e0dab060385f24168e0cc707138f3e42e06175905e082ea41aba285ebb1ec90f41495563dac1e825242cfe0c9f0fcf93364863a5b592fac87bc42ea26d590be4834242fba3511059e87ec42eba0861262e560f6c07a0b511a8887ec410c254acb01ec5d44863a7bdd05cf837e46a2279710fd894e744b8547dd846c87ae2f7bb6bdd1a8887ec2d7bb08610f5c837e46a220a2730ec87fec2ff63df304f7823641b3d55dd860082524157a0d19058c85c643e3208f706e787f3c3e5e0aaf04d7836bc873a09e93f2685d94175a0d2f071797d743d6a08b50b728339489b20ccf0b6787bc41a121f890f9587d44af3a0df90725834a4f2e2166b0be482b442fba085506b457d76197a09e93f2685d941b5a0bad0697838bc99b244d9218e87d14e2ba0d9524ce821843d7209b92df685a543ea27b9d15028333c3d460999118d9e162e2bb09492bce834a42ea217c92dac97d64141217dd059e835742eba4c5d04308a4543f620a4b0b438392c180e1f2b05a397fc43f114c5d840087acc3d7209b9042487cac1c960a4b0b3585dec12e60955049a835a464e6218ab7cec31b453714f9d85d697fb45a05579dbdce9f872cf3b7c59218e9a672f73b0d4905139e5c4973b1ffb04988d5caa73b08d9043087ae2873b0ae9055a82ed47c8a08473f2687fec175a0a273f0e838bab33b0d31310e5a676c13a769ca4cec7d143ea21fb105438d4443ff6093105538355cbc39769d84009aa74522a3b330f5c82a6463156a9d865e87acc14960b4b04658392c2e960ccb06cd85bec11f60d3b049a8395412e6175d0fd18284c12161f6314d958276197a1eb3044a9947419723b33056c82d2c1196174b0665823ec1a7609730b3e8238c17467858a18ec23ac2dd60e4b0fa58292c3d560aab222c594762d320b7910428284ab23b0d4904238ea22923b0d4904d98211c1aae3a9b04945f8763ea20df8af0ec26ccc43a) (ReplayFast.packedGroup 6 0x1fbb072587d2c2ef6083b04b98322cb4157e4b840082524a7160c710f38827a4f895664bbd259a92c12257a4b865e92e4c3d656a4b86dd8392c1476177b0b3e8334c12e57c4b865e87acc9f160d13048988d6c11160d8328258268c3f46167d14f09aed2a0971eb304b989b2c2ef60ba307259af529f171eb306dd87eec1c961f4b0bbd820ec117a1f3d064588d52a7177e4d065e87acc2dd223051681836ac2f56088b06c185d2c19962693049d82bec542a0d12a8c5c32f412da50332cf985af42dfa0af5234593dcaad170dbb38798d31a8d170e110b6b8375c166e0cb7063b859dc1aee688b04308c76c3f1a095b05ad8392c2e96177b0bdd9742c1225688b85f69a82c3e8a4f0b06dd8392c2ef609e917b35bc2e2eba2326a785c344c12263aa30f5182d8c1b6e1f510bdb831b4f9b26d0b04ad8392c2ef65d0b84f488b6ada170c0106c6830349c160a3104988310413d208bd06ae9042c136a59a530365042e18026f9d3de887f04b1e14e0b86d882a1c3ff616e70f5683774b41709e90f9e5a82e197a1eb305ed87f6c10767cd5072585d2c3e9617b706db85dec15d60b5b0fdd836341a26091306068268c1006698d05b1825cc186e1f0b04a282af41c7a0c6d3c8887d441a620afd06d882a1c3ff60b270b738385c3d5a0a3d046a85e143eb20839065c87f5ab3e7080104a4832f4a1e66553257982d74f9aa30230fba9e04c1a7a09110b8894d34179a0b832ba682b6a95e778f33a7990bcaa5e70de935099984a85e70cbd0f59828ec2ef60bfb3fa95d3ce1c960dbb0689835e4e12578f396d28e86ab1e7757927a89f364b5a970f3960588c12a1e71eb306d985fcc2eba7bb33bb993dce13d27e4cbbb9c200412920e11048885c442dae0dd7059b832dc18ee167706bb9a24c1b6e65730fdd87d2c10763fa2b2b9c7acc1a2609130f518282c3fe61fa33f39985ce1c9609e935da5f9ce197a0a3b0bbd859f4e8120a0d061b85edc128a09e906a4838f4117a38db0bed87f6c10c20d4b0ba582c6c16b61f510698831b4f2220d8d3cb8836c42eea176d0b438301c19ce0a170b96827741b52440906029ad841c6d7bb3a9d985b5c1bae0b37065b9e6caa7671eb313118ab1c1a2609130ff987e8cd3660e4b0f5588c14fc9979b38708831dc856569b384008256c2db66bb5067688c142dea09ab06d585eac1a96174b06658376c3d760b4b049d82bec17022621071095f52856709e904a483524197a0abd0f59838f4117a61d505ed85f6c3fb6083b061d8c76c5b4a0e4b06a585d2c3e960ccb043085a6c14761edb057587eec10b6167d06898244c19061ea3050587fcc16c61f63049a85bb419da17950bb885dd4fd1a167706bb823241b6e0c370bdb83554128a79110fa8831b41a620afd06d89e5c4150e16870ffd8301c108e0b270b838339c142e3e450bc2935342e5a382104ee836a43fae73a32204838daa067080104a487acc18e20a710f3882b24120217492f299534c1b66175d26e994f4c1c9643d2a9e9c5b6c50164834a1e9c32f413b60a3b17d087c729ba70cbd0fd18b694e6e208950689822f41b760bbb1dd9837a41c960d4b0bc987bac13b60a3b059d87f2c16d617eb0f6d859f415da280b23c987e4411f20cf90f3c82e6415b20a430f4687ae2a9a70cbd0f5999d4c1b761fbb072587d2c1476177b05fd820ecfea7167d04b985d8c17ba1f3d05ea8262acea71eb3048998d4c4d9609730fbd8352c1bb64792b1a9c32f43d660a8b0bb1859f41c760d4b06ed85c72caa70cbd0f598256c16b60e4b0ba5828ec2ef617bb0b3e9002412e55e53857a9814c3d66625306898244c75460ba3241a8392c13b6177b37ea825cac4a71eb306dd82eec3f760e4b06a587d2c13b6177b05fd87b6c1076097305769bf54f7262f66b029c5d74172609a30b768344c61c21edabbc9c7acc106a0e0b045e51e4e5cce0cbcbdc9c2f54127a098ab5c9c2f7413154b9384458360c4d9553938b4a85c92c7270c8b04b950e4e10020e0904248248415494d93845192352eb271eb306d982a2c44c1459384008252418e20a710fc45264e3d8e09c70ffd8301cb23a0e2706ca9ddc2dd272eb911338c4042e46092306dc8d4c2f5271fb10bd882d44d7c14a93a01c8f912e52769a92a9454a4e1b76483504898dd9c45b55c93866e85aa2d92717f305f95324e3e560cab072585d2c1476177b0bdd98532d12717a3046e8c16ae1270c6337388aa6c157617632ba657c4e197a1eb33c89822f43e7a38eb36898392c1b761e7b06898244c1a660b330ff98360c2ffa66b0b689c7acc1476177b04b98202c600a2dc6bc89c7acc17b6083b3f708392c3e960a3b0bbd87eecc5c15e13840085c14110a172106ec5584eb6220800b309c200412920911068887cc2d427092b0b959c84e1c961f4b0bbd820ec5ecd7c1384a487acc3fca08150607833243f667f1904375e04ec3aa601311825a04e2eba1f5d3809c25cc12aa17c8b009c7aac1b5617ab072585d2c19960dbb049d82bec9f3947e3860083524fc2224610b3f8245c162e17170ffd8381c160e0a8705238341c2f621fb10518824c4643159e3851c8230ad3c70dbb072585dec5ecd51e3865e87d8c120a0e050b3e85a643ef227b9065c55b8e3d460a12b371c200412920b3d05ed85f6c1c960d4b052587aac10d60b810be4836442d514ce38f5985c242fba09a517f382cf2f1c70d4904949247411aa096314255438e13660d950fda82d543eaa097905f98258c79f1576384a4824d4162a17150be48f0541ad14b638f5983264c83a3c730f3c83154914a0972b6b1c2b8c1ba64534bab1c30041a9209b3046a8335412520bf30f6e8258c2e160ba904299ad52fcc70d4904d9838f470827355300290334d8c6092906ca87ed4d5aa51a30b7c825e41a620985066a9f4d2d8c70abd04d9824c4bf460d3505ca82fcc187a0ce9054487c34169a1ead0bfa82b8c15f95fa38fda9468c11aa0978bbd1c7ad41b6a0b35045a85b9419ca09e53b5152e8e1c820850b9d1c32f4157a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f10b7050fee1bd21fad0f729a9ec10c2799931bd82a34b33231730bfd8201c140e0d070ffd8301c1c0e0b070f6387c5c3dce0a970bab85c5cad5261e93ba48ca241aca0d1f0f4f8845c1c9a0c4d0ba28337c69660aef27bd8392c17b62c11049582f6c19760dbb3db4822c43e7a0e130568837748a214f7b865e82af42ed61feb1a5485af42dfa5e13057e82d8c2fa659e2b1bdc200416be6bbb06e18c55470160a3b069d8392c1996092b0f958366c12b616db05ed821ec11960cb1049a822f43e7a0b651d0787e4ccf76787b14ef569ee2f866bbab53dd89ec16be1f23223d987a2c4f70a8d35dd8330c70160a3b0f728392c1b360935223dc5d14c9b5787b840085bd416820b8d0bf687bb2a0f77c1337f687a7c15d20d65049a5beee13d227a6a7ddc2524196e0b0f0be459eee19c21788a3ddc25243fae16f70be45aeee1292775b0732830d4146a09d50bea962ec1c2209c906e485b5c1bae0b37065b831dc2cee0d770f59900741b6e74bb04309eaecda767e6b06898244c117a0c0b3a9d5eaee197a1eb320d887cf417ba69e3068987ff413461f8d04b98b12c12b574bbb25d85d943fad64bb8ba29c164b36a17b6ac5dc20041292453b0638829c43ce216c90f6490074e6766d3b0489832f44f4e167d06c190f4c1c960bdb29495cceeda760d1305d18268c906a2c4b361a5b4ee1b7672130fdd5d4ee197a66b132a98a7028a7709490f59900eccc761f9d042e8b704b7320bdb041d8392c3e9609db0fdd982241225663b84a487acce07608613f26837943fca08150b9b8383c1b9e0e5f0b6f8277c17be0cc90bb283594a5da1e9f0ba297a64f825703b84a487acc8fb63b46a01dd776c83622dc1045e87cf412921eb310bd91f6e1bca08150b9b8383c1b9e0e5f0b6f8277c17be1fb32b545776e10c255db06f287b7cfc9955dbbced8397c3e7e7e4cbcedda76c9daa0dbab4edc344c12263aa30f518268cb5b656db3f2682e742f1e1f2f3d6d55b6e1c1e0dcf0b6f9eb6ec8da4adaad6dc5cdc14ee7e4ca56dc25243d6644db3f268205413be0bdf043787d7c2e8a7293326ddf04cb85144db84a487acc2f3a1f9d042e8b70417b617db07258352c13b60a3b0f6d94222eeb70949065e87accef360b9d0bce87e7410ba0877053b8363c2f1e1f2f0f6f87cfc3dfe0dff0bd9831cc1a7a0bdb0bed87f6c10760e4b06a585d2c3e960a4b04ed828ec2d761edb055d832ac16b61fbb244487e14108a0c450522838d43fde0b6f0f7296694da22505b0b5e9616c10c2736b0fbf5616e197a1f8d0ffe8338c1825505b865e859f43efe736b043085e3417066db8bbcdc25243d665c9b06f282f942fca0d370b9b8303c1c1e0dcf072f85b7c13be0bdf04f4991b4d35a7a9b045e821bc19be17450f7296694dfda08611a4b85fec3ff60a872c648211415de289705ae87d7af5370e45049a8366c2f360e4b0ba58292c14760b5b24cc5726e197a582b0fc282114188a0a450722838d41baa59eb0b5e9026c166e0a0f2df55026e96361fd70b7b96faade37219505ae82f6c2fb60e4b06a587d6c15b608cd06e652c6eda367d1b2df585b5c196e751abe8dc21c4161e751ab68dc375c11ee5beaba8dda06c11ea0da30400825248fd6721b0708824442e220c770b3b830dc2f6e17cd0f7296694da220d31056d941ac1a96086106ad87e32e437080104a496fac18e20a710ba49164c601630a30655823742e962aa30bdd8d08ad0371ee523f59d4acb7d61ed705c787e3c13ee0a8f0f4796694512e562b237551fae1aee0a4f2df5da6b4bdda1f3d05ee909aaa7d743eb07188c46a87d70c0106a4830c41c62092922f587e646d225baaa2f5dd8d4a3d67770acf5c7accc8d60db33fb595baaa3d71e850b4282ee41b8e3fc707038212c2f4e211aab75dcbac141e7ceaa375c2af413664d93382c5abae1802576b055e5cbaefed642eb04309e9aa85d750eb3e75d7bb4f4d55ceb8600835243f0208410f888224419221e770bbb82edc3f6e1ee52d95543ae10e21ed729b585bdafed7080104a4824442e224c6b3a9555dae1a320b190b8c822bc1c5e1f4f2cce834bae6d70d31283554dae100209493d3597bb418e20a71047b82c3c171e1f8f0527827dc60161ee52cd282374e0b20a8f144b87a3afcd70cbd05ed87f6c1c96174b051d82d6c5e02167cbd35d09ac8b262ee70555828343e96175b0bc6509aed35a37db0f9e8885471754c6b846e85e8c77aa08bcb235c200412926cab36d59daac122217113f55541ae1a927059242c87ac412520951046a96eac3d8e3fc70ffd87b8c82695bab86008becc48e60e23059185c5ce14a0b070fec8c45adb57080104a487acc14e21e7122c98bb9c3e560a0d07258276c2ef643d331c982c72fd570b5d0fba8b04457aa0bccbb55c32f4e5561f3d1e0b87f6c2cfa174b05068a08ae5571eb3133182f7419ba0973283c822f2d957662b2c55836ec3f760e4b0fa5820ec85e558ab8f599acac12e6177b047d82bec1c96174b066587cac17b60b4b0bd59d4ac3e7a4593356c56cae18da470cb595d0cac1c960bdb065d9d64c3e79432b865e828ec17f6167d0bb19ae4aea570e110b6b8375c166e0cb7063b859dc1aee0c370feb836dc2f6e1ee50698963ccb34a346b2b15cbf04692d662b8f599e92cf8560c1306318aa6c15760c8b06a585f6c3e797c2b8f59836ec3f760e4b0fa585dec10760973064587cf2b057080104a4832f43d66518b05a99f92c1c220911068882c442e2216d706eb82cdc196e0c770b3b835dc8196664b065e85fccd1260db72ce58344c12261fa306c1859f4c2e60a3aace5c32f413660dbb0bdd87eec1c96174b0fa587fac14760b5b041d859f41b061f83042185e343e0a17b70430830dc2eba0d3d045e8377415d20c6d05a287b4c6e020937054382d543ff60d57194482fcc3dc6249aa065d6d2c13460d1305dd87eec1a961f4b0f7d820ecef266f0aada5c32f43d66454b06898244c3ffa088b04b985dec1c96095b05ed83634143a5a0aa2a5c7acc1b76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb2afebc5d7416796fd78bc18338a9faf51e10b3e5df5e197a1fa33c2c9478c19c60d550bc183424d0d973d7840085aa497460c48a1ebc27c41b226f4caeebc5d34430269e6a6ebdd7b4fc9975d7948a9635cbf4e0c48a2ebc2ad47c8a336106fc5a75e14627ff0a4ebc32f42f76174b0575825ec13721eb90599834cc18060843106559b5e13d21f88a36bd378416797ad78f95832ac2d560e4b0ba58332c1476177b0bdd9135ab9af0a4b04658392c19961e7b069d9f85a89af0b7b3f0b5e35e16964598ac6bc3984428968d7847585bac1c961f4b051d85deccf2d7f578fa29be72beaf0b55165985f643d8e32930fd259d5e2f32169506928f2cc14f16b57855e87e6411a21fb90602820e469357d5784da92a4abaaf1ef1199d8efca9aaf080104a48388414421f8906b48a76ab2af4a933749824fa92af1eab0b8d897caa2af355735dd5855e3de20c48a0abc27a43eca7ec7282b82b0c13865f990b7082314ea8e1ef11d1e85edca3f20e36a92bc2b6c3df60dcb065582d6cc3296c57868d82c6c1c960d4b0bed8d25288af08c53ff35e15e100216f10f449b5342dc17057872f9e21aa0af1ecb06e582f2c1c96174b0fa5828ec2ef617bb33cbc35ecfc2d47978bd6969eaf72f571704309745c111e09e9244b82eb4118a0811268b8d25c2ff60a070ffd8381c3fce08570bab8ca2417da0e3d04b683674722e16b31e4c87c7c3d260b53115982d943de20b9f2d489fb9c1a126fe70f95822ac2eba7da70b8a8392c1a96285f04d187aac10d60c5b0f6d8c51c6d8148978b44838f4fc9a0cc31e07825b4692e17fb0ffd87f9cf131571784f492c5c175a17ad06df82314c3694b17b68b8223c118a7e4d3e93986d41b7d5d178bd69b45eca2e5516a68bc36fce4aa0bbeaa8bc5eb4d7756517b7dd8e02a8a2f0a8d2d93836b4175a5c16a48bc200411c624e32bb285c841ba17e17865e87acce4f227c105999285c12e617530445859f42ffa0a12a50bc32f43d6609930ff9859f41b060a12ae0bd999c48c25999058b8381c148e08c51f2291f8ab02f1ec706e387fec1c0e17fb042387a1cc28d7fe786009299c15796fe78400832f43d660d093f7387cac19560e4b0ba587aac2cd6171b052d8276c2ef6179b04b98315417ba57632ca3822742e420c4306865a79e157a170d0f8682bf4f9ce34f9048b5fb9e3de23bf2af73cefcc12420cc5067895c9c154966e78f6587cac2dc216f11df95ab9e10020b8105258392c3d961f2b17f95f39e180274e7055e5b39e3d8e1745063c5d39e3fea17f518085939e157a1ec704e382f1ccd4e1ffb06038241c18960917064b8355c112e0e5723b382bf42fea6566a3b3dd59c13657b678f598342410921f2b07258386c2e36177b0662825cc18aa16d30f525d59ecf4e17d336bc5959e13660a53052c822cc11060bd3053182fcaa2cf0a3b049d834ec1c96174b066587cac1b5608cb12ed5999e2e8a0c1132538d34c41a62962a533dd5e4f9b24f513633831e43fea17f515ac5b19e18020abd3abc9f3649ea20a79383382d342e1a1f0d1d6a5c19e12ce4be1070385fa43d0e774cafd3c200412920a4b0f5594874170167a78b8682b8c1472083304615ae9e2e2a1ef105b285e4c1892672704855f69e2e2a17932a535b69e129216fb0f7d837ec1c960d4b06658292c3d5609cb0455829ac2f9225db198a833c41b2216e1048487e22ad4f2379045959a9e157a09b30f6387fec122e0c9706ab82fcc17a652c1052982bf42e1a0ae32cf15d29e3d0e7f4caa53da29c121564a79a698834c66fa4a9323935a29e129216fb0f7d8392c1a961eab045582e6c3f120935067895c9e10aa17c8b393c882c3df547278fd8824c47ac55b278f91827a4c38e61d523e398c9e16ba23d53e93c200412920cbd1a6382d74582223e505ed85f6c82ea0e4b06a587aac13b60a3b0bbd82fec3f96086b056d87b6c3df64c270b7896e1c46660a830b4187a0ce38a24d52bc283904a70a39550be45309e10021eb305c09009c12e60bdd065e82424414e167d0f7e837f4de354027865e85e8c8682167d3785837f4192a08951cf951f1e10020949065e831c414e21e712f6382d7458226347180585f6c107616ed05b28352c3e9609fd063d87eec46661f930bd190d02c38f794720a382a3afd8f1f652f8957b1e3eca09c305618bb9aed8f0cbd2c6387cf45ece0bdd0bbd87dec1c960d4b0f958396c1bb6167b22c985e241aca44c70f8e87a0cac2544c7865e85a0c13a558c78f5982f6c3fb60e4b0ba58296c13b6177b0655825cc2f120bdd058e8829cac254747b5ea9f7541c96083b0bbd87d2c3f766c34b1a3c5b6c3db60e4b06a585dec2fb62f66baa3c7d9418925f131cd987caaf28f7e473f265651e12ca09a4b4a3c25244d1617c8b8a3c5d742f264d54b0a3cf914fe9941478ba291692fc8f34c711f29b21cf50e764790ca89e9c17b617db07258352c18561eab0b358276c2d76177b05fd821ac18b61edb055d87becc88f5d87040082524197a1eb30be487d7419e2738704b982f74b70e2333133382a0c414e1f1538e283884cdc55b87865e837f413fa09ecb9c3c7acc192a6f0b3bc29078446655d878400832f42fba0a09105388ccc3dfa0dfd25ec9ba1c60ce0a5524aa835a42eba09d127a489992dd0f1eb3067185a2c11160d69104382f42f50f27c111ea8fc9c2eba209522aa54a1e1b36085b07258332c18763494b643d05d443294c87853382d9c3ff60b070bfd99532f10f09490f598379417ca17e50ff2820542e6e0c0f0f678373c14be09df06ef82f7c3f660bed21fd82314da0e0bad0bd69c6643ebe0b5f0f7291692da0f1ee522838330c3e466bbb05af5141e13d20e3d280382a34d776380b051d8392c1b360935283d82184102234971e078359416ca17fb050387a7c1a3e1ffb07038229c1b4e1fe7042b8291c2eae0d9d1f228ca241ca64851045982fc43d2a7c710fda5401e16be0c113e0987a7c1aca093506cd85e6c1c96174b0b8d8372c195658c9068490e4c3f12) (ReplayFast.packedGroup 6 0xc0f052f8c6ccc41e0d9aa28fde0745ff1791f8400832f41b020c19050c8246413ae1f770f67822041b7a1fbd04f485d94c6de0cc30b989b15ca50e34c7199d82524432a634705ed85f6c3fb60e4b06a585d2c3d56169b052d87d6c13b60a7b0bbd82fec3f96086b064d82b6c18f61efb0575822e4dbde17c924ab82824cdae1ef121f78274cac265784a1f7c7acc1b6609551a395b7be12920b49069487d7419e2300b1df987fc4159e41ef3677828bc2cda706ea0f7c35243d6609730bf9832549ae2093539eb835542f46092f0686823341b9a090b05368d33c3d260ddd28275b3be12921eb306d982f7481de0935058a822a43f262d8f060e8262c2fc63bf8a077c7acc3daa168b0be29724c1c261f9304e6827b28edf09490f59824d43f8a17c50bc9837c4e025636fb138832e286df79111c209b6babadf1f2b06558392c2e960a3b0bbd85eec4049796f86d682eb43f5a5e6f06db85edcc2df6daf1c2087d14f2215e6f84a487accbb1e4c6f05f285f94181e1ecf052f827a42eca09352937c366c2f360e4b0ba5828ec5ff278d6a637c35e4e0de646eaa37dd58cd5a9646fbc3787a3cd0dd786fb6d782a3cd0df09e90bb2981bae0df0a2f36d7824bac0df532f31d79bebc127e77aeb7d7db6bc147e77afa18e93364f71e2ff93c6b85d2c89b2099b047d827ecfe5d63afbed7824fc8b5d7dafb6d7828fc8b5d6dafa11782d141a627911383397aba8b5f431d266c9ee3c89b22ff93c6b85d2c1536179b047d9e2babd5f1f513cb89b3641b625fc32ef882a1c2d0e09870ffd8301c120e0d870ba385b9c1c2e0d57056b8331c19ce0cd70fd38ca24919d78af849a82524de1e17c9219185f743de2472d3f445fcbe12920cbd0f5987b54ce1e0855062a85f2412e60cf120a19bc2cc3c21eb8a997c281412920cbd0f59934bc127e792ea697c2524197a1eb32117828fcf25f431d3dc78bfe4f1ae44d93d6785d2c3daa0a55072a820ac18d6099b047d827ec2f920973201b833c4de1616a90b3e8c26c10a1422f86a4826cc3e8a1f513c889f364e0ce59592fe189c84bbe20979054385a1c130e1ffb06038241c1b0e17470f5385b9c1c2e0d57056b8331c1c4e0ce70fd38ca24d39e0d3506ca82e542d2a092905f99f98c12620c3d067487c24dac62d6ab4e7c30041a9209b30fda9ab54f1c651a30fe49438c12b216d5062082e2c2f1669d6bd67c252489b27b8f17fc9e35c2e96082b0715831ac13d60c1b054d85e6c11f6498f0b3c824d4ca1e0c953f875233e1366674f069a8335416aa78e305f99f98c3dba0c5304b185c2ace9f0d4904d987ed41b2a0b950b4a824a417e67e63061e87b8c17a61f8ab6a7de35c2e960e2b06d5825ac1536179b2ca7d513c3daa5e4ea4a7c25241c560dab04b582f4475c617c8af27c25243d664cd93dc79e35c2e960dab06358266c137608fb33878342410aa0c550be4825cc662a0b2934479df5aa89f0949049a822543e2a17c913319423a909f29e117fc5c13e2eca679ca827dbe3c7c8a738f049499cc4150d6f8f84d98211c128e1ffb05838215cd71d7b8f869d9e7b4a2cd6b8f846b8ca24ad4d738f9f229cc3aa71f0e4b06a587b6c840a710eaec7ce104122e0b170b8b87fec1c0e0b0705438291c1a0e54b6a4c7c200412921eb30b3c98a3c126a0a55072a85f2412e608f1056e9cf5c2d520aab042887d2c2ec21741393e58a3e12921eb30b8a82c5412e617c9127187f743f52431d0f7893174d11f66d73d9e8a452e11f085539a15423e1412608fa487835a2811f174104285fc3e2f9217dd23965bc3e12921eb30554832548dad670f84a487acc806e0b3d0f45825a41aa9730f84a4835243daa4037052a85f241a520cf104949443c2d51650f84a487acc12e60a9505a49245a921f5535262e5c43e13b6652ca887c24c495b1610f84a487acc2f3a1f9d043b8363c165e0b3f04ff82dbc148a176504f49283e906e0b3d18fc8bfe2c41f0e4b3aaa5083e3e721ee50f91992dc828e4bf6ba07c200477ca305f06588f57c1aca73892263834742e3a1f2104c482e043e820aecb7fbdc15c108a0aeebbfbc2004197a5b27053a8343c160272b710ca52fde2e8a537706d690bdcebee09e9297b98bdc14da17b6bafbc32f43d66087d063e85c4c3e2608930539859cc12ee0c4f0f5e82ef416fe094904f492f441846173b0f9d8392c2e961eab0fed92c44fcd952f7853687dfac5ef788739db50bde108a0e45071a837543faa0c35053682bfc3efe48f70bdb824bccced48f7869b87b3c14be1f5f3e0982bbc3d3e2fb30f6387fec3e4e1ec505ae83424601617710f7899d5c1a3d537784a4955dc17920d37382b82114807260770577555debf6e1f7f04f482bfc9cee173120bb941dc108a40393b3b505dea0ee084506ea830d4aced4e7785d6859faecef60770ba7559de2f6e66778b3f8200416ba2c1105ed85f6c3fb60e4b06a585d2c3d56166b0fad82b6c1b960cab22c99c1dcb52208cd23db95edc2dc17077acab87bbaa0ef17b739db581de44ce2fb31c70952dabf6f0d49201c9c164faae7a92abdbc390413ea0bcca3dbc24249aae300b0bee833c4d28d73b78400832f4ab6e5db7053a9145abb6f08012adb9145c16027ab6aadbc7ddc145e0bad315a8f68ab36f0bdb0bed87f6c1c960d4b0ba5830ac3d561feb0b8d87d6c2d76177b0fe582c6ca4ad7ab7a28b828fc175a2c11395bce9cc10020cbd228b831d43cea0d0f0640914b4b40954b79f2293d32c96f0d4904d982e7414ba095d063b82e3c2e5e16df0b9f82ffc185209e9269b87e14108a0c4507228207c44ce2fb30f6387fec2dce08ff0536834c46d861f0d0556534deb26e75379ee388f94fc9a683731939d91ab26f0dad05d6823fc12fe08c5201c9c164990e3d631419836c4156a0a31251b85c347f6a3411073198e92946f0c01055e82d343fea7ce7062085fec100e1ffb060387b1c3dce0c7905a1832b2b06f64473f265a0de1c8a6c86a41bc27a4f1ae2af9059e580de1a6273a2a01bc2524d026)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4f0f5e82ef4856291410b449c5342eca6d90c8a0c28cd9c820c230b9d87cec11760e4b0ba587d2c14961eab362a7390682ea208ec720c2004197a9a4106c08206418320a19048c82f5c3eee0cf70f67bf0033483824106078383c14be16df6920ac906e0ae086ee920d49e41476e24187258366c2eca31b2c120c20041292984104c0821c418e21ed7047b8283c161e0b8f0fc78293c120217493aa3ae105808216f6dc20d99fc46bdd8418ba59f55330836837043a82adc2e1e1fcf04af85cfc197e90418b5fb2203c0830a3356c0681068a2eff80e020c7b95008345173dcb7fe063cde1ee56bc077e07df0209e964407be061b5a0bad0bd6824fc147e67ff041f75e0610fe7b970f3779e0610ea0b0f06afa1e0613d2fb818519a3605c701db81842b8295c3ff60e070bfd8211ce94df381bf2682314fa4e5ceac9c0c5d144325e381bf269147d860208370677859bc3ede1ef70bb7b9c035b038d8126eb831bb1b031f3961809d4db6b0334c7341b9f49cb0bde581860082af41a320b190beb82bdc179e08af4740bda043e72c301061782314fc9a0cc30fdc87b1c1b8e1ffb07038211c3d0e3e4505199f49c73720e2ec740eda05ed034dd705a76da0786022932eb40c29141c8a0dd50fea830d5750186818b369a0441699ba81f040a6a03b5030c8f724066a061002094911f288654d4be0bdb0bed96a441c960d4b0f55821ac2f921f5d067885aa47a16300af640c59bdc10233d4e640e1205190371c50ff1b120479aa0c117240c21fc14fe9880e240c2a34d7758481867787dbc3dee176f4840662063f7ec880f440c2a3410466bbae440c2004197ae301298fa4203a103c5010f59642074102e08185469455b410397010522830d43cde0a33438082184e38a333b11f28976cb52217ab1c8a88b6b2e030a337380ecc050e024dd70f3761c06a1be0e650f5a826d41b6a0b35045a85b9413ca0ce526bf6cc0610c27537228f999c3c6031f395080a0c0386030a8d368b60c0614661ee54e8082a34efed9d018400832f43d667b97063a829d42cea1e75058083204107ec501f0809ef1412b60b5b072585d2c2ef61fdb0bdd87cf4117a0d13048982a2c7aa9e10186619c4b342031f850422830d414661ee54300a98051c02aa016700fd8041bdd8e018f77bd806da2259a5382c9cdad8c028400d300c2a34841dc601a9f5835230c030861105d9c71418221fe330f6820fb540335573bad7280610020cbd06c08206418320a19048c82f5c3eee0cf77e00c273c2f9e172f0657bb0063d5e5bff06a7b100410c227e71ee39c714b36ec000d200c8acc7931c4018f72a200308030be3071e85ec43d62355304a8879b47c665baac400c9f9c7b8e08c52cdb8f68c125e79b5051770006cf2a22dac000d083c105d7fff86d682eb42f5a092f0517820bccfff0c11308887b9488ad5bff8f9c82914cefe17ad0497820bcd9fe08611ef98201c140e176506038381cb7f21f470523823ac15d616eb1f228392c2e961f4b0f5587f6c155608490ff8825241a920d09050482b3c2f920d2915cf824a4167a09310baa990c2d9ff0a3327cf839942dca0ce5046782b3cfdce1f2b0455832ac1c960d4b0ba587aac2ef64957058d85e6c162a476eb3bfd91b42eca082f31b787f0cc6fe086121fc96fe2c6ff4f9f0b7283394119e5d570567535fe12921eb320bf9a9fc2f3a1f9d043b8363c167e09ff05b782914941d417f869b8303c14be0ddf043782914a4de31b2b33fd75bcf13e1f2b24279324ad4ff0801065e961fc18ea0a750f3a822dc1a1e0b01064082c7c133e7ee7223fc7caca71e08aaac3fde6fc1c8a1fad36df97efc189e08ef0470929e2bf7f080104a487accb72a0c710538824042e9216f722c98c02c11c21f2b2eb78ab2c1c967fed3c4f5b6fe3fae6613049b8238416560d0914325e6fea27e0a45065e87accdd7e17130f898224c12ee0c4f36cf5bafece7e493f071b824dcfdce1f2b065582aac1c96174b0fa5828ec2ef61fdb0b758bfe45ece0dad05d699d342f6e0db71b809e444bf861f51054385a1c70821ffb060382c9c198e0e27301b825e4a345673f8400825243d660c710538859c43ce20bf722c987fdc3e5608ab07258352c13b6177b058d89acc12e60bdd0b6985c72927f7b8f17fc9da8aa27f08010feb85bdc11de17af0fd783424cbbe7ee70f95822ac1956333b07258352c2e960dad05d6830ac3d56166b0b8d85dec10d60c5b0f6d87bec2f361fdb06b7825bce0ce79111b8097f0c7082168706038331c1c4e1f5128d1825e4140a53df2bb185f44d8be0bd0a9efc7acc3daa0855062a900dc8f760973378585e4cef0965df8422831141baa1fd534efc200412921ef13f7387cac11560cab199d8392c1a96174b05d68204c3d56166b0b8d85dec3f96086b0fed9d37c2f9217dd06b49338c2e42494eba6fc20043d661f5d0b5482cf410a20bdd07209ae9c12e550df84009843c9f3e0a6f06a787f5c2dee086f0477827a4c4be333b11f295a2cd06e27a731a38865417b617db07258352c18561eab0b358276c2d76177b05fd821ac18b60abb0f7d9c97c1baa1fd5061a8976cd4be47bb0fae833c42d5266d707208983ad4bf17dd05049a17ae4bf7e4d3193960dac4bf0dad05d6835bcc2de096eb62fc5c8499c54c5f84008274412420d6906428885c1ad5585f91f29d91ad0bf0bdb0fed96a441c96174b0b358372c19567857336b53e7e197a1eb3052291a7c10fa0c7d0b8987c4c1126167304bb8313cfb3d439fa26c9d67afb3f09e90bb29b67e89b2719f3acfc5f745ae609db06ed8392c1a961f2b04a591162e33f31c1067887d742dda16db0f6d8392c1a960a4b04559d75acd3f4cd9160851a7ef2de0d793c8f827a4100209490bb29b47cfe3e09810638829c43ce2300b05ae85d74ed8e4746bc4fc238446be08ab06558352c2e961fcb059594532fe3f0801358f85a044f4e2ff90fa2987541b6e166d21b785edad63f0801065e9375ca63f0c75053a879d416020c8139965b47e1a6e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac11064777c47ae221737072f82f7c10dea91105afadc462f5a89a0eb88fab05b6220bd70be785cbc3d5e0d4f3fffa1983b623eac14988821d4116e0ab70b9f85afc14deef815b3064c4618020d497560be44410820e110f88822443dae1777041b828dc3dca85110608b5a041b5a0db105438f18464658511d608826dbf2238911065b835dc3faec9115488fab05fb41c911c60887adb1223d1117888c2185f641b11186849a77ba223eac10519ab8443dca53e10b7b833bc2cdeee610bd6a1c043cddae11855e826cd74220cfd05798293c19dec6115608829fb8c231f236b4082eb4c7e9ba11860082af50422097506ba82c3c117e166f610887c8d0d020e3f05d6b5a038423ac11061f60847d582cc1105c785dbd4c02d1615608c5eb5ad01cc11fa08a5043182317ad4a507d047d5820a8d53009437b2823a4112e8b879bb4823eac12e8bb380308231f390522a204370232ff90bb29ee3b30230c01756087d452bc1c8118b6e990231023b011697087adb6023e0116008b4b84111de011861f85eb5cf01c0118600bab04c8da176504db829fc3f7e175f0519bb9842e620dad05d682efc1b7eeae10fa887d14f9b292e1218e93364f71e78d70ba5820ac1b560c6b04f58306c1536099b0bcd823ec13f6d1e10f8f85a550bc217e91f229ee74108e1ffb0543a57861b620d310518915c48bad85e1f56089c84150e09870ffd8241c1aae1fa7194487ed42f2a78aee8f0fab04138a498f12e1837bcfe5e0db13cb8824d4150e168704c3824543ff60c0704838211c3f8e0d5705a38331c19ae1fa71f228ca24a8de1fb4f570e4b84863a679d36a762b862ebe17ad23cbb1983a5c317ad744064b86f71e2ff8f170d9e74b29da2e184eb87b3d940182e18600835243e72dd610438825c416e20a29071485b5c19ee0e0f0bc7828cddcc20dad05d685eb4131e168f06479f044118a096d055e826cdd5821f5133ab90635b6c2174d10c085c3452a60afd3fab8245c162e17b5055a87fec1c0e0a2705cb8215c104e16b304bc8354c1a161ff8edb0c2af5d5820a6706b382d9c3ff6090705838245c1aae0e570be38ca2418f29381199982acbbac3a96106f282cdc141e09cf04af87b7c1466c6617560836b4175a17ad056f8237c2ebe1f2304629321cbbada961f560828cd4c02d16158b0c5eb59341d161f56087efd00021eb70bdf82d7c107e08c53dcb821159c01ee61c730ad9858cc2e660c730f268412bec660db30c21d43f9e095f5bd079987f4c2d68172c071987ad02ad80c330c275d9401fa61840082525d582b8610b4083844122216d7065b831dc1aee0e010b8087add78c20a457ed087f5b78c3eac1663087f5c182241575300731863e7217657560828cd0e020861163287cf4117a175d05ee9c38370c3080104a4b1e843e720a4573c0ade85ef420a710f3885d948b261f2b06558392c2e9609db051d85aec2ef61fdb0bdd8bfe4e3d9f7a18519b8e036f43eac1055b8343c2e1e173f482071e87d5828ba1043a82adc1a1e170f0b9f85afdc6020a6ec5d0fab05bb42d681043887b5c161e0a4f0b7b8223dfb430c110519a9803bb43e78174d0ad6843dae0837051983045e701b5a1f560a6685f342087105c78293c3dca5b26fcd0df9341466b580ecd0d9d5c2fed99a18b7ba1203d34309b70447b6a0393430a8d44d0f92853d42fea14a50829bc1a9e16f70feb821bdc101fea1840c8373c3f9ec300cf50c2915ad42081906eb823dc1b9e1fcf26eb75a8610020cbd7560a8a8410ea0c75053a859d43cea0a7d045b82adc1a1e170f052f85cfc2d7e0b010640b420345430801065ebab05d1020c19050c8246413ae0bd70fbb833dc3d9e17cf6a50c5cbdd80194a18f9cb1283c9430b2f059fb5f038943eac10462a7c841a6e173706078383c3d9e0a5f072f85b7c17be6ff73c43b1204140a1ee5061a91e553a4259a5148467c8610028f21054085a0586018f21f560b280586020875055b8343c2e1e173f0b5fb7e03f643e3c1054685eb5c6429d21040c8375c11ee0dcf0fe787cbc135ed680f190c3794166e0a0f04e78257c3dbe17df6b40674870f821ee105f0bc485aa421ebf05ffa0483aa43b921043a832dc161e17cf072f87cfdd901b921c09082e7418ee0b8f0b9785b7c2e7ecc80f890c38443dae0bd70b9b82adc14ee0b776b4060487ff82f621043885b5c19ee0e0f0b8785e3c1c9ecc80fb10c3004188217fb05038341c3ff60e07058382a1c3d8e0a2706d38291c2eae17171f22a3f04197aa221043e825dd2f81a221f56087b9448e63289721087b3c14be0aef624093f6470160d1f051d8392c3e566156f210c200560420a810b40b1204701616c306e1828ec1c960bdb0f9e9fdacd2a9b0218400bab059402e30104c09164c763ec480ffe0c2c4c1aee0a4f0f5782f7c2d7e0dff464063f06165e0b3f04ffb5f0650aec480cbe0c313c143e44ed144b82bfb0f83eac10b37829bc1a9e0cef0b7b87f5c16de0837047787bdc2ede086f484078f06bb32f1c10b37829bc1a9e0b4f063785bdc3fae0b6f0f3782ebc106e1ef70bb7821bc7be617fb050387fec1c0e0a8705238f91599020bad06b78a25c12ddf1c186008304467aa1ee105f08f35452661eb70bdf85d7c136e0b5f0fdf8223c105e0c410bfd8281c3ff60e0705438291c7c8ada8105d68970c177e346b06df7ab06157a09b30fbe823f411460ca3055185a8c3de609f30b3b879dc3f1e084f06578277c197e1eff0fff8af150f020e356b407530611c20ce16c60b23041c9e1ebf063fa980411ddd8c1843882c3c111ea6010b7b72307e1820e5f7dc07c307de820e0f04a485a24e29a3be5052582d2c1c96174b05ed836ac6c29ef41e7a085b7d6481cf41c24087b94841e1fbf402075d0612921eb346a085e743f3a085d0f39821dc1b1e0b2f059f827fc18e62dc105ed85f6c3fb6083b07258352c2e961f4b05258276c14f61edb065585cac1466740ec6a0c25252a8209c904bb94bcb2a830cbd0f59a390410fa0c7d0b898224c2ce6) (ReplayFast.packedGroup 6 0x7579123998b44f0da08611a4b87b8496aa17fb04038281c3ff60c0707038351c144e0da70ff387d1c148e08270bab8f9146512b5f10729921442ea2c810daf8c38f5d5820d9d5f28883e42f321695356a7e7c61466176558b0abf44157a09b370f8a84c419260a93067787c8c5385e1f1f560af1c5e822a0410bf08f7cc13c244e10bfd8201c140e0d07383887fec180e0e07058382534149a0c4d05438231c144e0da70f8b85b1c152e0a47041385d5c2e2e32896ad878bc613d20abd04d9828cc2d12de310546a82c576e209b505da8f91542620847052382c4c19260a93052787abc17be16bf06ff87fec1c0e29c305438289c140e0cc30f918f7cc19de78d70ba590c7489b2082b0715831ac12d609eb060d82a6c2f3608fb717087d4530220db10b4f834c4931e0e1eddb8c32f43d668371043e831f4162617130f898224c14e616730627aa444db3e08eec1b8c2004197aeac15d38831d414ea1e75053e8343c14be0b3f0b5f82c041902df8155c8bab0410c217e11ef9827842ff6080705038341c3ff60c07070382c1c150e08c705138369c3e2e16c7054b8291c104e17570b8b8ca247082867153388267deb62a400d338c342488fe0848c338c7ad42dcae730dd38c2004197aeac1413883064143209190fbb87b3c165e1eaf51709fffcb7fe0d4ec138f66c51f62bc71860082af413660be375608324c15260b7d0479833bc3dca08c50f9183044bf8627212c0bb6e04e0ce0a870b43831e411661ffb060385ad42dce0997071387d446dea0a310bd087f64169a097906f19b5f43ff18fb1d488b9ec43d6a16e52fe1a42c3cf63eac17a0885f847be609e10bfd8201c140e0d070ffd8301c1c0e0b0705438231c144e0da70f8b85b1c152e0a47041385d5c2e2e32891c20bd6c4e0e2efd0fad8c2934189ad5b186a4bab043e8a1f511a35bd2c4126250e30494766c63e721f4504a487accbf8691b10bce87e741b1e4a0ec8d8c2af4136688b120bfa6cc4192616930527a4b84f1ae174b218e9336489b2082b0715831ac12d60a9b0bcd823edc5c2a2b10b438301c194eacb10bb082145c8a243230bb887bc4a726169ed158c9c8468d608610bf08278412628c51069490fc359638c5104dcb1145c8a1f4b1855e826cdd582c8b10fa885a54562e28970fda8b66c15fa0d3905c58362c1185c8b1f5609d763116316e520bfa42c4149e9430c858fab054e628700d058c2005d5820a8106bbaa44542621f452fe1a6cc41b6a0b35045a85b9419ca4d7f7398fab054e6317e11ef9827842ff61ffb05439ba8b3663eac17a0885f847be609e10bfd8201c140e0d070ffd8301c1c0e0b0705438231c144e0da70f8b85b1c152e17570b8b8ca247082a53138389d7634a630abd04d9bab04189a0a4d0fa89d764512e1695158b87ed45b360afd05c58362c3eaa6d54d098c26d42fd20be97a0885f849985de31d118826d4176a3e455b18825dd62c21eb6db18c32f5d5829a310bd6ac5848562087d05898313cda227c6ccd18c5efc18fe0b5f04178223c107e0a7f7fc0a10443e72a430d118e10c562c217bf0f5b82d7c105e088f773085eb4107e0a7f7fc087ce5c8629431c9709de8bc86384115218c2184bcdace50c218c32f41c7aeac1043e82c4c12ee0c4f063f9e1b4f8da0cc30f7282314534e08611a4b8f97c2ff61ffb0ff3825b4f131efd18fa29d7635fa30a7f6bc073f4618020abd043a825d41aea0b75065b82c3c2f9e0e5f0f9f87afc137e09e94b48bee05c0220dad05d6834fc1c7e83d10bb2bf7442cddc3d18fe1b2e4307a3edd17ee8c30443e4608c5383382d33dba3166f4970825243d66f2d10f4e9e35c2e96431d3e2c9336489b20e2b04b582a6c2f3608fb4b6887fec108e16e7676882cf43eba175d201b85f2486460973049a828243de243ef304e9823b9da30d4906ee85f74155a7fcd27dd65b463d660e3d04738305d7ea20d5d059e85f7417ba4fbb04b9834a42fe609dcf968c25b4f71e431d3e2c93364f1ae174b06d582a6c2f3609bb047dae344108e0c470ffd8301c14ce08e70f738826dc2a20ddd059e835757ea1b8d186a48f914ef468b516fa8824a42f52093127dd87d74167a0ddd055685b9c3ff608e75fa8c7d441c59df51f56085d441c5a08e7067382b9c3ff60c07058387f1c1aae0ba707338349c6512209b0430826e411321f4506ca9ab5316a309490f5983574167a0ddd42a8834a42f921fdd04b4831a412e60935044a85c543e8a7811043087ae413720849692887cac7516da50c2a8c352413660e3d0494824c4155a16e70ffd8239c182e09dd058587d441259e1518556832b415620b632b71824b37ca3083d04988222484e1ee5185d6ab94725c2ce51bc6b85d2c10560dab063582a6c1336179b0fed826ec2f7608fb65287694610020cbd066c82b649fadca51bdc790c743d72fc5104dc74946197a1eb3054a90fbc14166fd73c2c7f14708a28c513787b9144126ac451382799c3b18a309490be4828242fba5fd7262e7914619e26f0f185271146811e0800c228c32f43d66b0513db3823643db20db30671859f410060a12d828c2004a4fa54f10475833ac15d616eb07258352c2e961f4b052587bac2e36177b0bf585e6c15564b6339a19c23c1812093505c482bc41b8a0b810b6c82a935723eac1438072e46100278d73d6b9275cd1ae174b0624821243d7209b9047d8230411425cd705c07b64618020abd040c8346416320dd70beb823dc15ee0dcf0fe7822bd33220b4f5c08957733323b691054687b941a922933046282ee43d8e0dc70ffd8381c108e1e871f22b96041b5a0bad0bd8834bc1c5e09313ba6824a36d230c2f0bd6b0c032d230c01055e87e14108a0c450522839141baa1fd5061ab924410320d19058c85c641bae17d7047b82bdc1b9e1fcf045782d3c3e9e49936648adc44185dcc91854683044177209b5733082eb4d5d5e491860083525be22087104b8835c416e216d7067b8383c2e1e1ef706fbafc4418221ee50f9197d5cceae080f588885fdb7e23))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb969f8d483794166e0a0f04e78257c3dbe17df04f4a2b851cd21fad40b4ae9a418dd8169f8d483794166e0a0f04e78257c3dbe17df7d34639a7e3520de5059b8283c139e095f0f6f85f7d64d2e040fd34c28cd1b01ba69f8d483794166e0a0f04e78257c3dbe17df26eb6c9a7e3520dad05d682b7c11bebfa9063785d95e3520de5059b8283c139e095f0f6f85f7d68d37b8f218e933645ff278d70ba5820ac1c560dab0635825ac1536179b047d825243d66f1a906f282cdc141e09cf04af87b7c2fbecb08dfd4c231418221f23060083524157a09b37560bc6a4182a0e150f9b8243c179e0d5f0fef87dcc69a61f5114199321c874a2dd306fc836c42f6a1f990bcc828c468220c410b8685fec169a1ffb05fa82e5c10ae6ce706a985d0c1165d5a98600835241366f1a9050a838543e6e090f05e78357c2ff60b27062087f6491c1f1a9d0d487cbc135eea0904f4bb64343530c0106a4b68a410820e110f888224419221ed705eb85cdc156e0a7705bb85dddd412173169548218515520c11041b827a42ecac3d17728bb983155309b70bd6827a51341d2a98519a8aa413d2ee60d154fab041b5a0bad0bd687edc176e09b704f4b92a4708209170ffd82a1c13620bb506d8792a6197aad29041b85d958e52a129266c90c74f71e2ff93c6b85d2c10560e2b06d5831ac12d60a9b0bcd823edc5c2acb1148a85d841cc2094b04288352dc8a20e5b06ed8aa048a5a1f83068671ca699b2431d3dc78bfe4f1ae174b0415838ac1b560c6b04b582a6c2f3608fb7170ab2c42ec2085172288aa04864617dd06b69283b5a530abd7560823143dca0db1054385a1c3d0e31010ffd8301c1c0e16e7048b8339c1b8e0c79689482bf42e1a0b430b56744a6157a17f50b81824b342530837266c90c74f71e2ff93c6b85d2c10560e2b06d5831ac12d60a9b0bcd823ec873ee2e11540ab2c5c8a217610428768a744520cb70f8785f3c1cbe1f3f045f87afdd412e7810fd6b3f4344530cbd0f59bab05ef92087d063e82c4c2e2608930539859cc12ee0c4f072782ffd4052982906f487eb5ae8208610519b5303305309e9057fa282416fe0bad6814aa4446515d029847785d94cd3e08eed014fab043f0a08450522838d4186a0a1f0477aa445e2221ee57b007df27f7920a45071aba82562c2178f06ffb70242f7dfbc9d684836b4175a17ad0fd6b0f256792bd0904f4a8f23679316d7063b85edde4120db6d1e4c28cdfb91c3c9867b85cbdb411fdc9860083524157a09b37560b722410e2097106b882dc41c520e0f0b878253c191e168f04c7a0a243e723cd5046287c8c3dca096d4170a6b241aca0b65040785fdcc9ce9289063c828e415fa0917068b82c5c3ff60c0707038229c2d4e17571944aeb247f760bf30b998aa2b75930995062985c933593934959a4a0b242ef608fb057d8392c2e960ccb0f9582d2c2f5625dac164e73241bee5f577d448203b39930abd0f59826cdd582e0c94fc485fdd2512d0c904079939c18f20a39057e8245c1a2e0b170ffd8301c1c0e08a70b5385d5daf11d0c98fca8daccf6cde0c9b3ab85fdc3de20c490f95822ac1c960d4b0bb587bac3fd60e1b05fd82c6c2cf2a7495d448203b4e931eb30452a1124158a0935135982c54782a097304718262c19a65e12d9a4c366c9522179ac9a4c20041292c589045297d5c1beef14906cd82e6c2f36085b07258352c2e960ccb0f55859ac2ef6086b06e5832ac1876b589336b82824121217c9357383905c8a1f14984a499d5c2fee1ef14b2485dec15f68b8907258332c2f961f2b0fd585eaccdae0a090be487d74162a73d6cb24c2524197a1eb34fc4a1124126a0b150b8a825cc4cc608e36e2485f24141266d7262f87cac1c96176b05fd894ec1316084306ec771263d5609ab05d58392c1a961f4b0f95828ac10360deb336b859e414124916c224c7acc1366eac10bca8395412e617f31c3d87fec150e1ec7051382e5c10ae7f5749c085ed4156a213b06a995a9b3f131eb3068a824d41caa0a5504b99b69ce28dd789ddc4824d42f2a0e550632825cc17a66c92ddc4c7acc1366eac1048a822546a2e1724c5c4c25242ef61f7b057d8392c1a960ccb0f6587cac3f561e6b0bd5ad624cdae0a09048485f2487ae16e0dac4c252419e217c90bee82954f0adc589840082524101e0d096f44bea242ef61f7b047d82bec1c960d4b0ba58332c3e5666e70f8d8246c2f567ee72f7377a2612920d9b0bcd8392c2e961eab0b358372c19563bf3067885f242fba08553c2b7ea27b342ba898f59bab043ea2418d06fb87e54126a171504b985b4cdfcd928985298296414f23cb30f9260a2612921eb37b8487bdbb913ff096244a52256912f2090b9f85ffd4911b4898b7f824fd491194898bbf828fd4913a9115c44712262dbe0cdf790487d7b7113c0890430a422511120a8f450487a3b1113b0895044825bb61138a095044835bb21130b8f0bb7a82262ecaae50e044eae44171e9f08ff84c7efc1b7ef20905df67c2612921eb35488aae442edef7098bb2a4b8499b2431d3c6b913642e96082b0715831ac12d60a9b0bcd823ed9613e2e1565885d8410a2e451219185f243de217dd21f788d54941dbd0985ce85e3c3efef2090f3f6b42613d2b1616f04a642410ee0d8f0bc782cfc1bfe17bf16e0aa4443fb6d84105b7664261292c90904e4be98392130a336304a44241a1e0a5f773064427f4c20c0f05ef82d7d5222086f71209d553bc130801065ebab041b020c19050c8246413ae1f77067b87b3c165ed4a0e304c21c42dae0e0f0bc7bb983b4130bad0fd6aa823d4130e354b486a826145e092f4504c31b5e41316cd717883994146a9c0904ff837fd62c217bf0bb2b702752220b6ece04f50241bbe0bdf58b082d7c2ecaa911043775026197aeac17404829f4116e0d0f055f85afdbf02176505377a0272012097706bbac5843d6e1765548887f5b2013eac16ff8be7c43d5ea2e13fff85d941a9ddff1858985a25d582176506b282d9411de085f054f823155222) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe3506ea87f54186aba8106a4826cdd582f1a9060a82f3c1abe1fdf7eb487e14108a0a45071a830d42dde0c6f7888836b4175a17ad056f8237c2ebe0d310fa8836c4150e16870f4387fec180e0e07048bb56a41c4e0dc712309ad5bfad3b9690732827a5e352cd690f72831bb9ad3f1a906f282cdc141e09cf04af87b7c2fbeba6905d687eb568d1) (ReplayFast.packedGroup 0 0x78d483794166e0a0f04e78257c3dbe17df7eb4829141c8a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124)) (b12 : f 12 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b86 : f 86 = true) (b96 : f 96 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [25, 65, 78, 85, 87, 88, 97, 106, 113, 128, 145, 173, 193, 249] := by
    by_contra hno
    have : (neg 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 25 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 173 ||| 2 ^ 193 ||| 2 ^ 249).testBit k = false
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h25, h65, h78, h85, h87, h88, h97, h106, h113, h128, h145, h173, h193, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b12 b32 b39 b42 b43 b44 b48 b53 b56 b64 b72 b86 b96 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xeac06ad0d5682ab00ab43ffb0e560656812b41158015b87cb03cb40e5a1b2c0b2d80cb074b41a5a052c192de092c012d0f16838b018b4345b0516011683ff43858185b810b020b4005a1fcc0fcd81f306f34179a03cc1dcdf06e602e6867340ff8139a01cd87b303b340d9a1acc0acdc0598399a0ccd02660466c01983e9a0f4d0dfe05fef03a60da682d343a9807fb06a602a6865343bf81bfb8253005343c9a0e4c064d817f06934149a024c1c4df831301134109a004c1f8d07c6c0f18371a0b8d01c60cfee1d8c0d8d02c6866302636018c1e8d074681a306a3782a300a34391a0c8c048d0446c01183e1a0f0d03860d86e0b0c030d0e86834301436190c090d0086878303837c0c18341a0a0d01060e0683036040c080d000687fd03fd703fa0dfa82fd413f803fb0f7e077e81bf435f815fbc05f839fa0cfd027e047ec01f83efa0f7d03be0dbee0b7c03f50efa837d017d619f409f501be807d07bd7f077a037a86bd415e805ea1cf5833d013d411ea00f41f75c1ee80eea1b7505ba06bac0ae832ea097500ba0f3af073a033a869d414e83afa0d7d809d071d418ea04740875c00e80afa1fb507da03dac3768176a03b50eda06daf816d066d4136a01b41eb5075ac0d68356a0ab5015a0cbee1cb40cb5025a822d002d61f340f35039a86cd025f7805f02cd4066a1e7c1d35834d014d4126a01341e35c1c680c6a1a35051a011ac0868106a00350fea07eafc1cf80cfa07d50dea05ea80f561dd40dd502ea8675069f704ea00ea87b5414f80dab013e0e3e82b5405a839abc19a809aa08d5006a0faac1ea818fa07550daa05aae03541d5506aa815506556047c087d04aa805507957c1ca80caa1a55052a012a871560c540455042a801507e5707ca03ca86e541728072b0eca06ca816543328132bc03283d2a0e95034a0d4ac1528052a1c95064a024ae089400950f8a83c5001f607141b150fde82c503ef7f80c501ef4377a1d140d15028ac3228022a1e15070a05dee06141a15050a8085070560c140415040a800500ef787f906f9417ca03e41de506f2c0bc833ca1ee507720372e1ae40ae50172876f073960ce404e50472803907d97c1ec81b7a07650db20eb283596056405bd0cb28259005970f3207328199434c814cb01320e328319408c810cbc00c8337a09bd0fd207d2c03780f4a1ba505d201d2e1da40da502d287af0669609a401a50f5283a906a97e0aa41ca5065283af01af4357b055e02528229401483e4b80af03c940e4a0b2403258749034940a4a19240925e01241cbd07128189068960cbc0a2501128709012f70412001281f143788178b01e20ee2837140b88117be00bc1f3d079e81cf01b14358b05620162873141988098b803107d140e8a0b440345875106cf41a8a05441945e094401450f228391019161a440a4501228711031170222042282cf400883f0b07c203c280cf43708170bf80e1076143a7a0d3c053d02c2c3308130a01850f420342e1a840a850e4283210121608841f05078286c102c1780c1034140a0a193c01050f02c0c08340a0a0501020e02e0c040405049e8201004f61e3c0e3d031e87fe068f7c1ff00ff20bf901fc0cfc827e601f81ef9077c81be06be7057c027c823e401f01ef303bc051e86de416f0047bc06f03af2197904bc00bcc3cf0387a0e79033c0d3ce0a7802790e3c831e011e608780c3d021e83ee01ee7e1bb803b90edc836e016e4337304dc00dc87ae41d700d7386ae020f405721cb80cb9812e022e401721f380f39e07381b39059c80ce000f61d380d39029c864e024e7009c0f1c838e40c701473011c0e1c830e408701073e00381fd907ec81f606f643fbb05ec06ec83f740fb80bb386760276403b21ed80ed981b606b6415b202d81cd9e0cd804d9046c86f702f7603dc07590dac82d600d670eac06ac8156432b012b300ac0f2c839640cb03bbbfe1a580a59012c83770716418b302ee0cee8216400b03f3383e601e6437320b9803998766036640b3219980999e01981e99074c81a606a641533014c04ee8726403b8193381260226401321edc1f1983c601c6436320b180319f068c028c86464123002321e1983860186414320edc0219c383018320419040c000cc3fd00dba1add056e016ef03f40e6e8337407d03bd306f402f4867a409b803d387ba01ba411ba1ae800dd82ba00ba419d21f5c04e9f823a003a43ed207681b6905b4c06d01eba1d6903ae06b4e0568196904b4805a079a60e6806690d34829a009a7871a06d7410d200680b5d0fd4c1f500f521ba905d401aee1d5c1da906d4816a066a609a801a906ae83aa01aa7c3550155202a90e5406548157604a808a90cae802a02577079400ae81ca43cb81cbb0d94059480ca40cb83a53c1a50325201290d2e0f14c14b81c5206290d140514e02280c290214820a009761c5c0c5d001487f203f27f03e40de482f2408b807921dc9837201724339209c801c9c3d901d9206c90d640564c059039920cc902640464f042e006483d240e9036920b4980d2075241a92005c1949c129002921e4907240324c3490149202490e240624f81120212400921f880f8903c4c3710171203890ec406c4e0588198904c4806207a260e881f9d034486a202a2780a20722419120488088987c203c240e121b080b09c06103a120d0902840c84c121002121e09070407cefc0c100f3a0a090dce05ce80e761d9c00090ff883fc0367703f80df882fc40b38333b04ce0ef8806740be03d3bc33e013e201f1074e0778c0d3835e20af101780d4ee0a9c04f1047880a70727600f01f7107b8832701277c16e006e21d7106b802b8865c6097001710f38839c019c70d380538809c438e018e30238043882274013800e3c3e383f620fb103d805d8c07603b620db102d8078ee09b0071d0f5883ac01ac61ab00ab10158872c032c7f812c022c401621f300f310398c3660363a0b31058e0198e1d300d310298864c024c601301e310318868c00c77828c008c41862043008310e8ec1a3800621fd107e8028ee07d01bd105e880f4077460dd005d10ce8827400747c3238123a1ed10768036886b460ad002d10e688334013470468006887d441ea00ea30da805a880d4402383aa3c3c381aa205510ca800a8c3ca01ca206510d280528e02501c51062881140214600501f9107c8838701e47e061c1b9101c88764036440b230cc804c88687403201d2381a406a4415221c900c9181240224401220a1c1f11e021c0f11038886c402c4603100d1102888644024470e0e060e804443c20083b0308040e800743fd83423e0a1002110e088304010441023000807f687f841fc00fdb86fb01f8417da1be00be180f8077841bc205e003ede1dec0ded02f6867b027b601ec1ce10270823807bb70776037686bb415d805db00700fb08358439d819dbf813b023b401da1f6c096100b0c38c008c2086100300fd0e0fa007a10dd082e800e861da00da102d0866807a8783a801a8435420f6c0aa10150c3940194204a104500050e1f200f21039086c800c86076c1d210690814806487c36d8124201210f100710818861a200a21011087080308702100fe083f0416d806db03e00de082f043ad80783c3b801b8205c10ce004e0c03801ada0ec102b60360e1ac0196d04b682b000b06016c1cc10f36839b03307e04c0066d0d36829b009b438db063605a0811b410d80a83801b0250402821e400e4187eb0190434820a401c41e0fac0c4102208210001061f800f8103c086e002e0701c00ec0836040b00330304c003d6806043d001d03e06801a81054080a00720419030240044086eb401003e0383c002eb4075a1dac070186c0036b4160205ac19ade09ac01ad018087400340605000901008087ab078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e5d11f485d7a76333fc90bde4ac663df615fb053d835ec18f616fb06638339c188e0801060087ef43d1608cb0555879ac15d60b81046087d0443a20cb10b1c829e43cb20c030fc18330c15861fd90f2282d8415aa0a091a0848fa610020c011f348f5a413161e8b05c08230413ea164d064d82a6c17161f8b0f2587d2c16b60bbd04ee8237c15a217d110048cda43df615fb053d835ec18f60c47172487d0266d33ef106b848da63f0e0a789eb4c226c3bb60a3b0b268a1c419ea1ef510b4c2d8c3c253e6984008236c3db6098b05258226c189622698b26827d417012c69853d8339c5c51246984008a6a411820b810f458312c13160a4b044d828ec3db62da905898e12453a12da98f368ddc42ebe165919804a6a618021fbd1dc487bec2bf60a7b06bd831ec19ce0c470f9387d0456520a6d0f3682b7c2ebe0a8d19808b8a43d9a097905c18eca616720c029594c30043f7a3a290baf8cc0449a22e2904bc8358416721ecd05c18300a5c531fbd0b518228c18053a29840085ef4779232c90589828ec3c76098b0fc587a2c15360b811fe4c5934149a15f513e4c2c3411f93bc984008236c3db6098b0525829ac11361ddb051d8312c2c9a171305c087f042dea15f50ee08ab263df20b629964c20042f7a1fbd1c248226c19360a9b04c582e2c3f161e8b0465879ac3c961f4b0f1d82e0443a2171304fa8d92411fa1f830f718300c19de1e831724c58e414f136498bde87ef414061f030b318298c18060ad10b618864414f13849840085ef42c9a0a4d14c48250c170215f5047e4ee266ee2348895c4c5ef416da09b1046f833bc14c61ee3047e4e62616da348094c4c5ef43d160c4b04c58292c11360a3b0f6d829341626171304a185c0c11f9348984008bbc47fe231d104b8893442ebe290904fa82e043d160c4b04c58292c11360a3b0f6d8942650e20b129c84c28ec1625290984008593411360c9b04c582e2c3d16099b0f258216c170231d106388594440120a791404c2b7c179a36909004c5a6443213ff1860082b6414c2163904b8833bc49a2175f18f885934113625f184c58232c3cd62d5098f8c33d411be3ef185b682b7a5de30c010fa0831ec2cf6097b0bbd829ec3cf60d7b0fbd8301c3f0e0b2704038349c2e0e1ee719b84ddc614da166d056f8d20411bd337184008e6c417021e8b06c58312c13160b8b05258226c1476096b0f6d82c4c2e2637b1056c8a1c42ebe085d1268835c4546209709438c5ef42c9a0a4d0f7a8250c11f937b18bde87ef412f20a790f418300c3f0608a3047e8e9842ebd39b18fde8eac45d620a791f58c7a0c5c812eb18fde831e42d8629809d58c35e412f21699056c8ccc41ae20c7105188fcc449a2175f1058c27d42c993f31844d8262c3cd60c8506778acc613620ade9998c59447262175f04fa859344c620c9a9c98c217440623c3104c5879ac546236319268825c24c630b8b0f258864254630a3116188321419dd3c318b258864258631e490b58828e43d1208a90bd485e2240631fbd047a82fd411be1f6d1a4087b343b860d8c91e8c20042f862f1105c0823046aa229d18f2e85d7a63a30ab1056f4874618021efb0afd8a34414f60d7b06a2831ec188e0cef0fa08d3462c7209789268c5db415bd38d184ee87af251a30c010f7d857ec14f60d7b063d8311c3e8209790b1c82b6419de2d518698832126aa317bd0f368208c2c4608fd046d8336c15b6098b05c587e2c2c961f9b0665825ac173609f505e682b7c1a62369106bc825e42d320ad910c8859447b22339186778351419093d918600826c42c720c710fa08a6463df63191853d831ea432308210ef88ba4614b2161e9b48c30043f0e0c47053d835ec18f615fb0fa082ac412e20c7105b68594411be3f1184ee878b25e2317bd0f4585e2c1896098b0fc58292c1136162b0f6d879746b022ca10b11823f2422317bd0fe18288c11f936118f24827442e420c710bf885ac411513c11856c828e468230ba50f4f4904618021e490fc38311c148e0a7b06bd82dec18f60d070afd8781c6c823de18624829243e8217f104e88a786115231e18674831c243c31e7b067d85c825dc31699052c828942c3d3ae18b24832cc16ba175d0ade4f386100217bd0448832445c0217451c508918417021e8b0bc58312c13161f8b0525822ac1356089b051d858ac3db62ca11550879b41a460b130b898a98474c317030b264a9862f7a08fd06a182ee42f7209e5062c49186100217bd0448832445c0238a105c087a2c2f160c4b04c587e2c1496089b051d858ac3db62ca10f368348c162617130b318aa8411fa3aa184a18293255431649065982ecc2f661fc89650c59242f7e175f0fe44e286100217bd0b3a879d43cbe0c3f1a008ed041316089a9590c30047c420a490b038781c1af60b7b0afd8229c1ae21e210ee64f88618020a210690898861ae235c10ee64a8863c920d7104b882f44116208a89a10c300457820c490b038781c1af60b7b0afd8229c12e216610ae64af0618020c6104b08f70612e215cd1ae0c57ec1af61f269ce0c7ef41946172306014870618021efb0603825c418c20c489d60c31ec12f60a7b06bd87bec180e17071260c3124149228c18f24835c412e217a90674822a26e831f6d04068773276831e6d06918313266830c010fde8fe0414f60c7b06838339c3e82364110a0c35e47c830aa31720c7c8c18053641860087924188e0a4706bd82dec2bf61e0706248292418c20b090638881062f5208a89fc0c3004180e1f870624835e414f21f230f308f60653021f4096c0c2dec148d35818f2e8ca041046175e94c0c7ef418f6177b053d87dec3f0e1ee71d40c35e455030aa306014ca063cba175f0f368b206161a0a4c9a40c30043c92097106b882ac43d623f018ae882f446e031f410454825ec56030d7b0b834cc063f7a1efb0afd829ec1af60ce70623835e414f216c30b518300a5c0308010b2485ebc10de096f05c087f247803178b1600c7e2c2c5534018400859243d160c2b05c082cfc3f91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd851ec08833613a2338d14a6835e43f0e08470623829ec3cf60d7b0683833ec150e394d85338a6d2529b1fbd1a26829ec11f60c8705a38219c2c0a29b5054185c1c18062c4d86bd85b9a689b1e490fde8341c19ce08a90601831542d060c051b0887d1c1af60afa99c6c79243df609fb053d879ec1a0e174714c6c22a418aa0c0490c6c30043f7a29810fa08274418e22a8d8f7d857ec14f60d7b06738311c7501248d84ee82ef2711b0c010fde859643cb23f0d8fa08bc361806370d8bbd87dec3dcd3b0d8400830047b4a2af506a282cd4126a0cef1006859643cb20a590b0f8d4546b323e6505608f4545dc21f410475832c413162b19063885f4464f208de9006c30043c920813045e829e43f0e08470623829ec3cf60d7b063d85bec1a0e0cc7067d82a1c2bf60a6714da87d0419623bb4957aca754716a098b0f45893d259eb1efb1a7ac29ec19cd24f58400830043f7a31750b4c859643cb20a590b0f8d4546b320b8105608f4543e8231d1174a8300c3f062f9498bac30043c920813045e829e43f0e08470623829ec3cf60d7b063d85bec1a0e0cc7067d82a1c2bf60a6714da87d0463a23bb58638825c4486a1dd10be8822a411da0b090ed682d82536b0c010f248204c117a09d11b08831c41ae20d2104d885ac411da08a90f96831542cd138b586008792411d6095b0eed828ec1626171305718218c11f23fd5053c87e1c108e0c47053d879ec1af60c7b06838331c2e8e15fb121a8c7442d621f41045482744686b0c550682490d63c920c710f228774413aa08a89feac20042f7a16990b2c8796414b2161f1a8a8d6647cca0ac117708a1541a4929d586778fb5441a921d58bec8a7627dab1e4904e88596414f21f8704238311c14f61e7b06bd8341c3c8e17470afd87de45c4920d58400830042f7a1fbd1b7285a64542a1e59052c8587c6a2a35991f3282b043d823d150fa08c7447e2a2e9506018be54131608eb04ad8776c14762ee1069285c4c50ab0d35058182ef47f2b09dd05b14be562f7a08cb0f358236c11fa1f2310e88214c18e20d2505fc85f4419d608df05c5858ec7c712e958f248339c2dce0a7b06bd87bec17f60c070b83831c43ba208a9058485e242cba0c089f8ac5ef453b21ee30fa182c4c3f1a1e3b118ac7e2c15353d15988a87ef25a2b098b046d4d45618021fbd0f9087d04622b0c7b0bbd829ec3ef61f870f738b90412f12a158400830042f7a1fbd15c28598c1ac621e50f7c8e7943e420a010fa08a11411a2177b0ba587dec13161ee7046d8300c3f0608fc9cf2c20046b320cc11f32487962f7a0a6b16b2859aa6dcb0c01053c87e1c108e0c47053d879ec1af60c7b0b7d8341c2d0e1e4706738225c2e8e15fb053387d043ef231d106388a99412e12d6584c582e2c11b6163b047e82c4c1a8629d89f32c2004170215e11332c7a2c13160d4a9532c79243f7a0ab30409822f43ba217d10454823b416120b610f46856b4180609e90eea87cd42ee6176305024f69610020c010bde85f0c1046162304bc823f43f0e084706238236c15b61edb053d879ec1af6098b0fc58292c18f60d070f2385d1c2bf61f9b05cd8312c6a4a1f410f908d66417021ec114044d496724a165918924e49613a22b3106384c4963c921f7904e88b896180a0c71062a822a43d620ade9912c7be413f20d6304684b0962f7a30c50be18208c2c4608fd066d82e2c1996096b0b7588f14578b097919e2c9d64728923c5856c8e7143e42163906988ce42738b1fbd1ca28fd141af236c519ac833ba6d8b08010fde83514190a0d310f508796414b20c030b0f834e4708a1e9e9862c9be45b0920c59982832127e8b0c010f248339c2dce1ee7053d835ec3ef61efb060385c1c2ef63c449ca2c30043c921f8706238291c14f60d7b05bd831ec1a0e15fb0f038f1163e820c490524828845ff138458b7282e92508b0c010fde82d643d061f4104bc89e1618f63b85853d87e1a570b09f90b89859ac7b0b0b8b0b1d4b61618021fbd12088a814760a16590f2c829643e820c030b0f831ec14f60c0706248292414121ef11b7c82b641a721e9f0b7282e945dc20aeb04c5823aa760b21410fde4ac162d862a809982c34c41b4208a105264b41614120c489a82c792413a217f106388581419d20d85045487de43e0e0b7b06a34a81618021e49067385b9c3dce0a7b06bd87dec3df60c070b8385dec7bc12ff98bf88a7826ff30c010fde8301c140e1607053d879ec1af60c7b06838339c19f615fb0fa08300c2d0636109b7cc7c8c12f126f98f2487ef43e4227591bdc8bee41a8a0cef0b1c832c414f209790638879643ba20bf9173c829ec180e0c490584822a4160e17070f3d835ec158e16e705228330c18052e798f248341c198e3a7984548275410893279840082774177a095b06ad8262c17161e8b067582e043be22ee097dccc744437137b9860087ef43df615fb053d835ec19ce160706248798414f23eb104bc4c6e613160aea90dcc7ef412e20c710b288db6460720a7904bc87a0c100217d105fc8296411be161f1f1c828ec2c76093b04c582e2c10961e8b067585d6c170209dd0ef882ef41a6a2ee0949cc292462730ce7109cc29ec180d3e398bde87ef42e260b13053182b8c11fa1f830f718300c19de0ae705228a0e63cf60ac6981cc30042f7a1fbd056c879842c720b390624833bc180e0a7b06738300c140639d9847e8a7663dc60b130542828ec13161e6a9b6cc200411b60adb0f6d8262c3f160a4b0fcd82e6c18960b81056f82f3416da08df0b7a8fc426eb30a7b066349d663f0e364115acc29ec1a0d33598f2c878e418053d598f24858e41962097906388b8a43ba20ce70b73829ec1af60c070b838312464b30b090454489663d3e16e506ac8587a68b30c010f7d857ec66020a7b06bd831ec19ce160706238b8a418920a4904bc824843cc21f409accc8f4448d20d4505a282cd419de37190b36879b46ee20adf046f85d7c3df615fb0be88cc0414f60d7b0b2c8339c188e3d911714825e26e33) (ReplayFast.packedGroup 6 0x37009e99c5c1c2ef639d30fa0494ce15660c7b04bd8d90c14f60d7b04e98245c152e17730529822ca646708010bde82bac2dd61eeb04c582e2c3f1609ab066d82b2c1ad60c850542834c411421ee30bdc8f74e3c4608fc96e9c2b643d8a24e31d694e74e3c920c49052485c242fe208a89769c7d0449a22b209369c934468413ad384c78e94c3df615fb053d835ec18f60d0704938339c2c0e1f271ce08797418021e490fde8312414921e610fa08ac841a4217f10bb68273411521dc30f84836325ca717b91289876e24ca708db047e4e94e18021fbd16898f24c7b260cfd0ee1893441ae23023063d8eb0414f60a5d0b1382c9c3d9a1e210be8824324727098b051d4f64e49a21e4904b8835c46046167b04bd879ec1af617870b838c04c11713a938fb68aa4e2fa20d709949c5db4452709b104b84f24e3f7a16c317898a24c3d060c029449c7ef45e260c0305418cc4a5e271ee71fa287dec119a177b18114cc4e3f7a0c030b418e44a5a270c0105308d8c24a2716c105c04e44e3c9223e3063d859ec12f60a7b0f3d835ec180e0b470bc385c1c197208b91ff18233412e20d711809c5ac440271dd104544ff8e3c920c49052485c24115217a90fd48341247c70c01181187d04119a22e3053d8341c170e08b91bfc8d84418920a49057d8d4141af61f469171c301c168e0c491a828292249c716b91de187a8c61c737c311b189d8c2c3e0a59151149d8e2dca098f1d4187a7a66c716e50f4f48d8e18021fbd18318ec8c70c624630f7d857ec14f60d7b063d8339c3e4e0c0305ac82e0c3e820d61126887b3268c7098b04ad4918e4e46388c9c31ccc04530234229831c280c54460c010fde8d68c3df60a7b063d8339c47470c03059c859643e8135a3860087ef46ee230a30f1c82ce42b860cef15e6858843e820c7b04bd829ec1af60917054b883f43e6628a38f2e8263a61471fbd060187b9c3ef6177b1a1149c8e63a236309d91c20042f7a1f830f1c834e411fa0cef0f4f8336c17160ccb04b585bac7b052e2386ac825644c470c03059c87d025447330106bc87e1c14f60c7b1a11c9344604524238f0d85c4c1096093a9811c300412e20d7105308c7f26f870c011ee18792277870c010f2485f0c49863dc386a2833bc2c721e391c468cc041af21f870423829ec3cf60c7b068385d1c3e8209d1063885ac41b0a298c9261cc80c19de2c4313a18263c53fa3a83112c835e24e870c010fde8263c53fa1e5d1d418a60c1af21e9f059c8570c2dca161f04ac87d046c870c7b04bd829ec1af60917054b8f10e41fa1f329621c5ef465061e0306818263c100229fd1d41835e43d3e258304c58232c3cd60aeb1ec1c3214174a1ea106984960e11d6162517484a60e18021fbd16018300c3cc236838673884e418913a83849c834e45805328390fe8262c2bb6098f1a818844419b60b8b0665825ac2dd60c85056f828c42eda09710f7d8cc0414f60ce71b624d40e2f7a0b230fc18210c18862c030542824e41ad61e9f0fc587bac2f4932038b1c878e4131e2c03860087ef453fa1e5d06bc8fd1418060b5906c187d0418f6097b053d835ec122e0a9716fec83f4116535fd8fa087b44115139fd84e88301253fb1e5d19e24c7f613a21f4090fec5ef43cd608db047e8210c75fb164305424abf62ebe1e6d1f2e8263a79fb1ea104ce4b3f641fa0c749a7ec24ec2e6a084b0f0d4a3f6115216b1173c483f61566168b146e4bdf63f7a0d450677892f42c721e391c468d2f413a22a8d0f2487ef4102608bd0638835c4136216b106c28c6f414f60d0705538339c11521fcd060183154180a17470fa38231c3cf60d7b0fbd8211c18ce0afb05d3835e411da0a830b4185c8410d21eac98dec79243f7a1f8705a3835e42c0a0c05054183154180608a9165ecac042dcd34bd9ec083002497b303d179e829e412f21e590f918c3725e7b0c010f2482acc102608bd0fc38311c14f60d7b063d8341c198e08970afd8309c14ce1f410658831c412e224350be88774411da08a9173c85f8c13aa1ff915364c0f63c920ab30409822f42cb209d1053c87e1c108e0c47053d879ec1af60d07044b85d1c2bf60c270533831c41ae209b10b58823b411520c55060283414170a08e3063a8a37615161772986ec7ef418062cf51bae4bd7614f61efa9baec79243f7a0c031c4682b9c2dce0cb10f3d835ec18e20ac70b838774417f23a789f2ec5ef4584a3b0d056c8e0742f8608230b11823f411b60cdb04c582e2c1136095b0665825ac2dd6399d06a282cd4126a0cef0ede8f04414720c9d0bd287a7a733b209d0677858e43c72388d0600835e453021f8704238311c3e820a7b0f3d835ec1a0e0cfb0543857ec7299209d84008321414620d3106d08228415be084d067a8237c16da09710f7d857ec14f60d7b06738311c6d8a0d789b0ec79243f0a16b1063a822a43d121fa90bc44b076147617129a0ec25641ab23f0c9c0ec30043c921fbd15668eeb42d321659052c8587c44da1e39059c87b0c3b860d39067787d043d3e0c7b0b3d825ec2dca0a7b0f3d835ec3df60c070fe38219c3f4e17070f5382a5c579a17d10ee8820142f9a08a91cb6828c419d20c850bc4879ac3de2098b04758289272db1e4905598204c117a09710476831b42e7a1ee91536c5dcc2d160c749136c2004711a1f210b1c824e46b320cef0f4f8f9942dca0ac10512897c411d53bad9056859442fa209d1046f8db3419de29d914d64e6b64f0a1f4094d6c5ef4455a08fd057a8298c2e26163b05c58277410b60b2c9156c200411b60cdb04c582e2c11360ccb04b588312415b212d1196831c4579a0cef0f1c836142d6220cc9196c7ef43df615fb053d835ec19ce0c471582835e2425b0c010fde8db3419de2bcd0f7d827ec2bf60a7b0f3d835ec18f61e47067385d1c188e1f410fbc835e41672160505418300a579b0c7106b8828c4190a1e6b04b58262c17160a3b066d82c4c2e262b89056f4db36180216390f1c8f602559b0c0106a2833bc2c721e391c46886342d62))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e6b06ad4d31e15220a3e9263cd18c177938c78fa08da6c13a20c709063c30043f7a0ab30f498264c2e6609170b8b829ec16f60c7b05238951e5fd61f409ca3c29ec1af61f8704bd85b9c1af236478fa082d6418053a478682826d418e132478548827da448f0ce706014f11e14f609169623cda6c18e134478548822443f1d38478b24832cc17ba17dd11fd4fe1e1496092a97c3c58e43e8137878f3d85d1a4f0f1e050f9a85912570f15dd0fd94ce1e19e61fb291c3c21fc3eda370696c3c310c1a153587840085ef410461623047e8236c3db6098b052585b2c189617b10fd883304790f08e105c04b21e17ba162c9a43c77743f9124879dc28331a710f16450ff74a21e2c920cb3061585aec5e0f2e9b0fe44dc1e61b617d112fd4ec1e2bf60c4906bd8581a460f1649065982ef43b7a1ddd19034e41e69f629078f4585e2c1896098b0fc58292c147609bb0f6d8d3aa640f15dd1103c78f42c7a23fa9603c262c1096175b1c1d82ef42bba2afb0ede4ffee12b6175b04c58212c11b616bb049d899ea47f71fc90fd98b7ee12560a4b0edd497ee56f61ec5187d4a7ee3f9231fb960082b6a43f70cc105c04fbee3dc609e31b7dc23f418c61fb29d7dc78f43b792afb8b24832cc185616bb167dc9f6c3f9134fb840087d8415c20b80947dcc9643e8130fb993d8daec6d3616ad0683829ec134d3b7b95ac8da6a56f71ff505568369c174e1e7b0fbd827ec118e273b04da85ed43c093e7b8ff4830641151367b8f0585cd24cf721111a754e9ee2bba2a7b8b0587eca64f70d7104fd879ec2e8e0da70bb38a0ea70f71e7b05034a1ee3d462cba983dc32cc42221713058987f4c2fa608f3040587eca677717470f3d8211a7b7717bd050e8780c11fa39bb85218310c1b3931bb84ad8262c11b6396b109d4daee117a0a191b4d830f41a0e0a7b05b34f2ee188e0978965dc79742c3224bb9a108906a7177095b0bad8262c109608db0b5d824ec69d5273b8f62835c276771ff105244acee2c56333b9c1d87f2246770c0106bc825e412b209390fa04e4ee18021711050887d02427717bd05ad85d6c3f16084b05d5824ec2f721fb90b8982c4c1a86243b8f81823f270771ddd05de4a0ee117a0aad0b568c1ac3fea0c3c9bedc2544170127db849e87eca77b717bd0b65826ac147608710b8982c4c2cc616f9047e8350c177121db84008592411b60adb0f6d8262c3f160a4b0b65858ac18961fb104388254416a22a6a986dc300415220811068887d0418f60a7b04c382d1c2fa21ec50b02878142f2a0cd89cadc30043c920a6d0b36879b419fe0d7f043f89e6c6d3617d10f6289a6c10220d11170d87d043ce20c7b0f58829ec11520b47183549e6e18020d07058385c1c14f61e7b06bd8269c3f4e097b160d87d0415620a8d0fd64ba6e3fba1fb29b4dc826c3c91269b8f248bc6c15620a8d0fd685e9c3f4e0a7b0f3d87bec160e3481104dc2064143208a8978dc30043c922e1b1a40820641432378b04548341c2e0e0a7b06bd8269c12f60aad1f0dc30343e812e1b860087bec13f60a7b0f3d831ec1b4e1f41160dc30342ba20aac920dc300475822b210fa04c06e18020a21049089daa5fd7165906bc4dfae19c227eb8b868293277d715cb1a3582ef267d717bd065987b8c13c635eb847e87ecc15b61f8b04dd4c7ae2c921de905f487f225dd70c2b0b15824ac13161f8b0525828ec15b61dbb1a75c5ef41966171305898598c12c63f6b847e85b8c3f65376b8fd08ed024ed7256b0b024edae1836161b04c587e2c11b60bab1cb5876e24ad71eb504824e5ae2f7a0c231ee94c5ae1af21e79066282ae25cd70b8b042d4d9ae2f620871045082e0254d71fc90b1882e0244d73463046d4f1ae3f2a16689635c24ec68d7084b0bad491ae3b720aa10fdc4a1ae18aa0c749835c31543c09206b84e2835e27f57175b0ede4beae3b9a0a7b059349eae18021e490fde82acc3d26099306c985a7c2cbe21ab06248accc149121ab86008301c140e0907053d879ec3ef60c7b04e387c5c3e820b330404856d42d4928ab965e8e70261571f7b0f738e7027e570c010b24832cc3c2a0915068a82c5415ae1ed706bb85ddc139e1dcf0f2f8257c2bbe0bdf0bef82b245ba6220b1e8585ebc2e8a3b8b1de587b943d3e39c1067385b9c3dce0a7b06bd87dec180e3d329de5cae2c18021fbd05048d52c5f160a7b05a38c32c3e82097b0bbd835ec3ef617070f738300c15061e83146587a7c46960cef056289344758128cb8f628ff8a619739c10b738fd141af60ac50b83833bc73a61e9f11a5c5b6464660ba496a5c23043e81354b8600879243f7a0c0705038581c14f61e7b06bd831ec1a0e0ce7067d857ec3e820c0304e887a0c2d0617210bf8822a43d8a31e097c5c339c7381378b86008fc043c913b8b98e88ce2a571736831ce04ce2e3d8a1e491a458353465160b091ce08339c2dce0a7b06bd87bec180e17070638881041491328b862482d84180e0a7b0b7d4d22e18021fbd10e0825c414f615fb0673835ec180616070f9385a0c189209610b664f42e3c9209c51a2c8b8a419ce16e71fa2829ec1af60c070b838312463a20b091009831c2441724730f908e02c2f5e09c515e24e02e3f7a1745177987a7c11120c4906038241c14f61f7b06738225c3e2e2df392f98300a6be709d914ec497ce156620fd045987ccc14a63ef384e985dca5de717bd0f728d5cc18920a0918798308c3c4608fd066d82e2c2dd620f305d24c3ce6ee620f38b6c833bc158a26d29bb9c2004174a0aeb0b758262c171609ab06c58b94a6ae71fbd06038781c120e0a7b05bd87dec19ce0897045387c5c18061fbd107e822cc130624d10ee6491ce18021fbd0f628fd1418062db317694bece100217bd0eec8576411fa0b8111d9c7b6c14960c4a96d9c31ec2cf6097b1d60829ec3cf60d7b0bb68301c164e0917069382a5c18921fbd1b21883f41166098304e682e741b1930b386bd82a5c41f93f338fde85dec4a661f7b0f738300a566717091999c7fc41012) (ReplayFast.packedGroup 6 0x283f151f48cfe2f261ef29e9fc79641af12d3f851d8817c131628869c9fc29ec2b8d293f84f187d543d09213f931f879227c7f1e490be8877444c7f097f066f822a2547f08ff0b6f859fc177e2c3f9b4d8ea4a687f1f6d06b8490fe2c92220706594a0fe3b7e1fbf0faf8ff7e6d36398897efc30041a0e1707053d835ec3f0e097b12a34f77e6fde1e5d0547826c4189d39df8bde8318c56ce171290efc77a417d2340104c58352c113615e104264cb7e19660a3b102f8b37e13160bdd126fc5aec3f6538df98f5876f251bf098b04ad8ebea41bf160b0ede4fd7e14c63dee97afc32cc1a8a0b350ede8582c2bc61fb3041d82e2c3d75355f840085ef412b60d5b05ad8262c17161f8b04cd8236c3e96085b054d82f3411fa0a630b1182bd4125a164d066087d4240bf0a3b049d8262c10960c2b0bad8ae7e63d60bbc99cfc5ef43f36095b05de82cd463d6162b0f1587e2c10960adb0bcd823f4179a0a630b168240c2e25229f84c58abea793f289f0ede82ef42fba0bdd158f4a27e2f7a095b0bad8262c109608db049d8b87c11f92b1f8b2485ef419662afb04c5828ec5c3e08fd056d87e2c2c5609bb167d4b87e2c460a630f094987e2fba2afa9d0fc2a6c543f0cf50fc64c87e17ba1e6305de8b1ac3c25341f8f2482acc1362176d06b8826d4180a08950fbc4dfbe177e09b104f74efbe10ea369b06998f11c1a0d3def8b1185c4a5bdf0c010f2487ef415663c2f0f8987a4c13260d930f39825cc156e0d0f0b5785f7c3d7e1dff04fe859cc5f8e3ec70fa0835e412f20c7b0b3d825ec14b20ad9053d879ec1af6169f048b87a1c2f0e0ac70ee38349c3f4e16170b8387a9c1a663f4f1b4d82ad418e209710b2885f443ba20bf90be685dfc11521e69065985bfc2eda0a7f1f178591414720ae305d68597c13d216e5050489cbc10463f2f11978256c2eb6098b042582bac2d76093b05898784c106a1e6306328234c3f653f2f859a8c7ac5a1e0b129397c8c3c6a5e098b04ad88cbe3b7a0bbd0b1e8e11a6a5f164906158266c3f920bcd0bee8fc3a7c5f1e49040987f8c15721f65054485ba4131a0c6c9e17c30043f7a389717e38cd9c3e820c7b0b3d825ec2ef60a7b0f3d835ec3ef60bfb060387e1c3f8e09170be387e9c11ce17070f5382a5c3dce0d7904bc8a71c711a0a590f2c82b643d860d390fc18570c3b863c4f19a78fd3e14da166d0b38825c42fa20cdf1b4d4cd3e3c92254f15c78357c629e093e92a7c79243fbe0aff18a7c83f46d360c710be887744100a17cd0454831d43dd20c6c9e27c79242b9e20fd1b4d831c42fa21dd1040285f3411520c750f74831b43c5d2b8f92c785f442ce20c7105b685b7c6d35258f8f2482acc2f9a27b71a87821cc14e60a550b458da6c1a660c71063a8594c3ba20bd5060487ba415d2178906368313a7e1f3c2705de4bc3e2c920cb30f0a83454162a3bc3187148c3e63d628f71687c8e4c1855350f8f2482acc7aee3e0f0b6b8e5dc2c6d3e0f8f2482acc117a375719bb8a03c3fe617730f1485b7c602e1f3d062e8363a501f17bd06598b1dc51ee32f7047e8dbdc602e1fad0bb6828f43b7a095b04c585aec3f660c6306898784c1a8a162304f74dbde3bde167f06a28298c1a2532f786598236c15b6098b0fc58256c137637b6947bc5ef4166a31eb068982c4c2c5616030fc582b6c11f933779aeb8b9dc5cad3d778f2482acc16ee0bf71cbbc5dcc6d363017063885cf440252e7786598b1dc636e0c630fd98e0dc3b763f8718f54b1de19660a3b049d8262c10960c2b0b5d85d6c63d637b7934b87eca4f6f1649065982d742eba08dd04ef879fc3d7a369b1e138594418e131b7972b8dd5c796e0a7705fb835143f5a176d0b898588c3ded3cb78bde8f4dc2bd21de9059a8c7ac18e217130615859442c46090304c58b0dc3f36384705964f4de2f7a3837134b8256c1ab6098b05c58266c3fb6085b05e68f25c1a8a17130b118240c590e2c378b3f876fc2eda1fac9c1bc32cc3f6616bb0f5d8262c1716095b041d876f4792e0a3d06a28df9c63ae167e9aebc2acc3fe609e3057785dca63af1649065987ecc2d761ebb0add8262c1716084b04ad825ac10760c6b0ede82ef4792e0b791c2387da42ed20c849babc5924196616150f0a824541a2a0b1506bb85d24159209b3056f8da6c3f5a176d157e4b95e2c9217bd0659823f411b60cdb056d8262c17161f8b04ad8332c12d616eb041d858ac10d63d97048a83454162a0ac91b62833ba7b2f0b7904008f25c1a8a33eb134b877a4186a31eb064285c041a6126978ede82ef4147a0bdd1bf3859fa792f0ab305778578c3fe617729c4bc30043c920ab3056e85b746a2e1f87053d831ec3e8209d10638858642c9d2d17865082e026a2f0c010fde835e412f2388d0b2c87b0c3b861f410b3d879ec3f4e0c6d047f4885e18021efb0afd829ec1af60c7b06238951a602f1fbd18f38df9c3d8609789bf3c30043f7a26e718f3835e412f216590ee187d0418da167b0f3d87e9a63cf081304238f39c3cf60c17067149b9e3f7a388d0601835e4770a0ce69e73c30043f0e08470623829ec3cf60d7b063d85d1c2bf61f4104e885964748d2b678f0187bca66cf0c010fde8bf1c3e820c7b0b3d825ec14f61e7b06bd87bec180e1f87048b87e9c3d4e0d7904bc8a71c2d32388d052c82b641a721f830ae187b0c3b8636430f9985ccc2c2a16d705bb8573c1abe09df0fef82bbc3c3e099f043a82e4c1a8a09550b72831c412e216510be8829b419be17cd19138ac9c3c6a31eb06c7830ac1492098b0f78823ac16492b27971382f745a4e3d2784c58f89a5a4f0cb30fd5879ac2d760b790fd98849e13c60a849f13c256c3b792e278ade8f09c12b60bcd04c58266a644f0a3d063685b7a784f17bd04ad8356c13160b8b046d8216c11fa0a6306964bf1e3c920ab304e8859641af208471f63879ec2e2a08950ba383012738f0bf904224a71e1af209790f1c8e2327d8f0c010fc38311c14f60d7b063d8341c2bf638c69e63c34b4598f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8890b8487894f6220a9eaf88c23ac19d6098b05c5830ac1ab6383b15505ec46180233330f245ac46100264e10eee8aa8418560a2b0b158262c17161f8b044d8316c12b616eb0f2d85e2c3b7a6c11052f9984414920c490f7882824103a099d04fa958462e1a0b80b308c7ef4180e0907053d87dec19ce08970f8b883f43e6625f30ae98300ad82308010fd282424113a0b8104fa82132f0231fbd063f835b4a3c22aa10615828ac13160b8b068d8316c3e361e5b3ef08301c3c0e0a7b05bd8339c114e15cd0ee683234101a0c02bef0c200414920c490f7882824103a099d0bfa828043e1959e184008267410ca1fa10f86547863bba0bbd06ad82e2c16360a5b0ff682fb413e217f4b370c79243df615fb053d835ec1a0e16071d9d822a2c5c309f105c050b8618ea0a550bb957386f1c21648b670c7bc4e9c14ce1852a831d2e9c31e25054f553868ac20afeb270c592491c278e1aab08aa842d526dc0a470d3a842e6970e1bea08300aa1c308010438935043f620a2d05c0878c42bc60d12abb0c7d6cb6c20a4b048d85cd2b6c3095b05ad85d6c13161f8b042587f6c1756093b36b0c5ee416261f050af155586498e0c2ab2b0dae8466cd456184ee93e84a0c20c7eb4b0c5d6c2b7949618400859249a821fb10bb4858c42b7a0b812730c256cecc3098b0f455598610026c6105c5833ac2fd60b952aa087ee4124a17ab0be08292c3d364460b630c20041b560c9b0fdc87f0488c30c910b26831fab0c308f925d05a1863cba4861863f9c18613ba5061867a9a30417794061840093e8418fe6fa1867099a029f431ec50bb68b2ec738217231fa282ac469156ba195029250297431ec5235085dbc112266a1063f9e68417160c9b06ad858ec2e2646c10b265e6862c920a2b06cd8216c55420bcd0bee93a842e6a1ea93750c33d43c594ea1848d8292c3eb60bbcb350c5db450f546a184009d48413161e8b06158266c3fb62aa105e685f74ee421735050d8586c3c360b8b0fc58212c10b60bab049d87ee42f720b130af187b6417021fc10ae0878b2ee4316490f5485a54b2820b8b06558216c3c5a6d210fdc82eac86431f8b3e90c2d6c17795d21854687d02da4308010fe083162ea4308010b24822ac13560beb060d87e6c18b60a3b0fdc85ee42e6a0b1323108aa842fba16950b5498f0418b146218400828ac2c561e2b05c587e2c1096083b0bc585e6c2bc60bcd0f6c82e043f8215c12aa085f743c5958218ba88efac10e1482184258572ae043170706bd825ec2dce69812fe0d25045f7d6fc1840085b043f3177c184008256c2eb6098b042585cac2b9608e90bd88328443f563c18fe083072878308010bdc85b043b716dc1a7a082ef29b830b8b042582f6c12760b630b895e70616b6175b0fad87e2c10960a4b05d5824ec12361fb90b8982be42e6976c1844d8256c3f1a46c1861682ef2f583246b040056b0613ba0cf505f652b0613160c2ab960ccdfc2f7952c18f0885f843e8142c184ee9f30619ea17ecae60c24443fc21f40a660c22a4fa021772aa60c30041a2208110fa05e306d702396b12115a3061ab6574105f65c30618021fbd0662835e412f21e390b1c8d91a9e831fed06ad95d0617160a5ab3a0c256cea821e9cbda0c341c11515b418b638571c178a1764b9a0c30043e2216110fa050d067cf61e48bea0c2acc3e2e1697117f535061aa20870baa0c262c2cb5554184cc83664172945418b7282a542e69594186ad82ef2d2831619157e525067c821fbcb8a0c817c2e255141863d87d02c28315d90f6c83352fc830c010fde8cd041af2178105518fd1418054641b820834b2f48334d114e3569063f2e081504ab52906142a094eb920c2924a4830c070483829ec3ef608970f8b8b7f2988334fb0fd85d1062be21e24aa20c202443c164419c3d8271a88830d7b0afd5e106136e1691043b5a10614720a5910065c1065cd6163aa820c32cc1476163b04c582e2c2d7617bb0f7987ecaaf030a650ef259e06100217bd0b3a825d42c596b818b24832cc3c2a09150b9a58e06112e1772a1c0c7e4c3d2a1e24aec0c7a5414496d818ef0856e29b0315d31f995d6062f2a0a5906bc87a94a3020846acc0c3314a9016981860082c4418221f40a8c0c79ec138d618184bc85d4c9a017e819fa28b8a2bd03098b0fdd5ba0610021fb90edc82a84cd031ee105c051a0618021e49057885bc4109215b6b940c7ef4180e1e07053d82dec19ce0a470601878e412f15481851c825e2c9031fbd063d85dec6c860a7b0fbd87e1c3dce09792040c570c18057f018bde823f4164608db04c58576aae030c8b0bb959c0612aa0984a380c2a44185d7b0186008e234e602298118fe5cc061af233bb060258c0614ce0d7b06235f4062d2e1f7b04435b406dc0208a8a680c7e1c517e0a46aa80c57ec537e0d7b0f1c8f2eab2031fbd055987a4c418e0c1f0b99858e42e2e2d8104bc5b8066d361dd106385d80618021e490ee8822a41a0e0b070b83829ec3cf60d7b0fc382b1c12f61f410b1c8e71c2cf174018f3d87a1c13d164018fde87bec2bf60a7b06bd8339c112e0b1716f9580063eda2cbaa000ce1fc75253fff853785f4470fe0c7093ffc256c5dfe0bbc95ffc30043f7a37410ee68573418060c0d0b4687d0253ff1f630f2c835e467760a04977fc5ef419661ddb051d8344c2c062d7e917fc5dcc41fa1ed30f994d3fe2baa0d610f224e3fe3c920ab30f8a822543f5e387f16f7858e412f2248704224cdfe2c460823047e4f5fe3cf60da696bfc33cc16c5357f9cb588ecc69f5397f8bde830d463d60c2b0515878ac13160b8b0425828ec12d60c6b147b82de475f9347f86728e4fc3f0d387f8afd8a6fc442e0d7b059c8f2ea5f7f1fbd068385c1c5fbe0a7b06bd87e1c2dce0d7904bc87964765139bf8be88b11a537f1fbd0f7d857ec14f60d7b06738311c7a7e0c02955fc2acc12f21f87053d8331c112e1e451c5fc57542ee528bf853d82dec112e17171e214bcfe14f60d7b0683857ec667d2b3f850a87e3a667f) (ReplayFast.packedGroup 6 0xa9b049d89422fe530d83204057ca619660bbd1d3d876f2ee530a7b0f6355ca62f7a0cb30b8982c4c2dc609430fd98293419e64321054d50ca62dc23c86be94c5ef41966171305898fd7c3cc649290b718250c3f6646b13b60524a62f7a0cb3047e901c411b6160b1e93578a610021649051d834ec13160a4b0f45830ac3b967bc8b514d910419494a29854682ac47b81522985318798c7ed54229840085ef414761e3b04c587e2c3d1608db05d582a6cc71217b933a4823f417b21f4305c085bd476815fc9853d879ec1a0e09fb35e455f268c821712b3e4ca304189147c98fa98342af79308712ee487ec2d79308a925e4c7ac412e173c98400859246afe4c410438977269a8217511535537262f7a0c3f16508c7ec11f945c98559831ec12f60a7b06bd82d1c128e0a970fbc85dcc11c61e04b764c791450720c96bb64c270c180556c98eea85dcacd930cb30fd982d8c2d76098b0eed52b26167a08a8b964c7d8c180552c985598225c132e5700be64cea4c2c0a378704fd533263f7a0ab306d185e8c3f460afd063988e1ad1930a7b31c0523263cc21e44b864c30043c920c7b068385a1c3e827cd1045453d26180e2f3f0b0355d26bee20c2ab3a4c28ec3c76098b0fc587a2c17560a9b3d2454d262f7a09ab051d9f5262f720d4305895b5262f7a31eb1f97830ac1a867bf0a2a4d1ac43f657949840085ef414761e3b04c587e2c3d160c2b05d582a6c59426e810bdc87d0c17b253891da05e926dd024a490bdc5a92618aa08a8a524c20042f7a179906418ddac17017c498f2485ac42baa286b04545d126f3121dbcaa24c356c9b82175aa224c2ef440be0d5b0b8982e2c17b60b62a824c592419660cf30b7985c4c12762d3f04258786c2eb66a310b9a5ee26135a5b899ebf827ead713164d052687e84a7131fc105c058e26df420800a1c4c592419661fb3157d8582c12160da91a7e82c4a8b131fc10b265e6261966163d0f1e8a21c5a7e098b0b898776c5afd7e89860087ef43df609fb053d879ec18f61e47067385d1c3e821f790601820c411b21f6313b55f22618021fbd2184829ec18f61e47067387d04c612081f060f87fbc19de0a770b77856bc2bde1def047787de418060831046c87b943ec6276b0ba3879ec13f61ec5230458c26118a58f0a184c23ec3df60c07064382d1c3f8e09a7043382d9c2fce09170f6294422921339c10ae65c426118a09eea884d0824103e0cef053b85bbc2b5e15ef0ef7823bc3dca4609a50488c1c637617613104528262bd2720985b685f443ce162098b0c8e62284130c010fde913c43cf6167b058385a9c15ce0c970fa090d04e5e25df105c69afc4180608d93ff8c784453695ff1844d82a6c13161f8b14439f482cfe309e50f728287af7e3098b04d585ee2d7e31fbd05598204c3d2609930b7e8268c2e655df185769e7c42dfe177f053f820c41ada1e70bcf8c7ef4117a0c03107e8236418ea0a55062a830f4ade21dbf1c9d828346c2156f18b06820c43ec61ead04d682db43f994af18eee890fae5e30c010fde82acc1b461fa306bf8c06c10620a49061085812c9e30a7b05a3513c62f0e0ac72478563c6170e0cc72478c32e43c8970f18bde87c0c18c61fb938d897dc6131609aab7b8c20042f7a0cb306799cdc412320aaf0fdc87ecc8d6209aab9b8c5ef4196649710bdc826ac13160c2b0fed85aec3f661e7d0b248d21c2eaa15e2b4b8d9ec418fd49718bde8350c3e0a5e710fdc9e1c413555e718b2485ef43e0674712d388d21c14560b8b2198569c610020d55061c82aac2d56098b05c58776c1b160b8104cc8fe52e8e31649343887da47c4e787184c5961c63fb615e2b438c5924c282081b05c5828ac690d40718bde8d7ac19655fb18fc582b6adf630a7b0f3d8225c104e2cfcb3d8c586419224a30bdd8c7db419220a4906b89cec688821606a9d8c25c42b9a28ab1b4d5f6c618023ac104b887bec2bf60a7b06bd8341c2c0e59b186248e74c11121f40b8d8c5ef4196608db0b5d87eccd70278c10b0d87c0c3f160bab0fdc51ac6131616babd58c5ef419660b7d0bbe8224c19260a930b4982ecc2f6616b70fef826fc17fe0c7d0f3e87acc2b660aff3a9894cc455420c2b05158262c171609ab05f58306c3f360a3b219887ee42f720b130b9a9188484615331b69896d8470754331841d836ac2c766d60b698d6184ac62383aba98c592412921e3d3d1882004a7a21dbd0b048256caec279c104c587a2cacc20b80b718c7de43c094e318f4c82a542c49563186ad85d6cf3824dc0bd18c5924b6c26a318fb4876f2946354e105bf949442f865830a118c26ac18361ddb051d87ee42e6a1713057c82d8a88630c49050494f42b06363d1063f8e70419ce0a7b060383124141273d137e8d478455420c2b05158262c17160d1b062d87c6c3cb67de0b9e8c78f4a7a367410ede58f46100216493668878f43b7a095b06ad85d6c3eb6098b05c58212c14960aab0f358596c3fb60bdb049d8246c3d3a0a9d0b8982c4c1ad21e090bd0825a416c615e30b9a9e70419f2083906425f346161215b104f45b34610020c010f249c5442ede4941067385b9c3dce0a7b06bd87dec180e17070bbd8292418921ef105049754413161e8b06158596c5542099d065485c3411520b8105848b52abaa30801044d8316c149a164d0ff685c3413ea1ddd05c08f004554171518400929443bba2aa10615858ac13161f8b04d58226c2f161fb90526859343f825610a528c2ef4b9c25760a928c2bfcf8a268513c085f1463c7a1dbd04ad8262c2cb61e9d05048782418926611052f5a146d62217d52f889624414be0955040f91644180e1e07053d82dec18f60ce705239c3042ede0d232bb082ef43bba2aa10615828ac13160b8b051d820ec2bc60b12a2c8c200414920c490f78828249522098b062d87fb4103a1ddd04fa8aa841456162b05c587e2c3cb6178b2b088267295230c2b055582bac2cb61fdb155082194133a15e30eee85c3440be1fd9069182c4ab12366110524831243de2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f858ede878f43b7a0bbd0b1e8a21aaf0b098b04ad88c1a8f0b34470648829bab70b170904545ae16aa0a0cb2a5c2c5ef42d761ebb04dd8262c17161f8b051d8796c15b6171305898598c11fa59858f219a6161286099ca4c2c20042f7a1e7506ba82a72830b17c3374287974171d6e85bb42879743e1d7685bc8298c1472d65c0538425ea163cba178ead42c5ef411fa0b6304218344aa50b4c8504b8835c42d620cb11bc55b2165f7e369aa642c7bec2bf60a7b06bd831ec19ce0c4738605a2162f7a61f906595c2163cba0d4f0f2785e3c2b6e0d8f0b278215c191e0c4f042783054688e09c505b692c165f7e387f1b4d8d202c60b0cb3046d82b6c13161f8b04ad826ecaa0b1dbd05de858f4570d79058af49c414a20a49058f2e826dae20b1e5d0fcb5441663d6162b0fc582b6c72d65c050f2e8353c3c9e178f0adb8363c2c9e085706478313c109e0c151a239f016138a5804ae02c7974111d6c058f2e8363c2c9e0c8f06278213c688e58059c3f8e622d00b1fd7051f830fc10fe0c2f0fdf820dc3f1e1f5f0edf820bc3dee0a7f04fb955e42f8675f918f5858ac3f160adb1cb5829bc142a09c53ebc82efaebf30bbf11838256c131608db1cb5829bc102a70f904a29f5e2c3f356f906898258c2c061fb3047e87d545b0d56f98bde832cc1826084304f1823f43f661e030aee826543de542f98b2485ef419661e3d0b1e87f243f66288706ca9e3e612c639df06898210c11f970f98b62823e4b6f27d78a07cce6ec2f797f79b63c85922bef317bd06598365473be08fd2a3c8210c11e60d12adbcc236c15b6098b0fc58256c4ffe437984dd97ca2faf3396b05379c084688e387f141f555e696721f730aee8817cf5720bbd04ad8262c11b60a153f3c505e618c6233ebf3cc2efc3d8a6878b73cc59242f7a0cb30fa282c4c2e260af30631823cc11fa1e4304a1951e43f921e3d06ce9b1e612d20d693be087ec2a8f308010b2498864155209f11b355a1e62c320b6d0be89bee41a8a174505378d11cdbb16fb98f2485ef43f7a0ab3045e82c4c2e2608630631823f43f061ee304f78dfbc3ce21efb04fd877ec14f61e7b05bd8341c19ce089706d385d9c144e0c03107e85dcc2baa0c75062a830f4115209ad0b9e85834e1917ab9860082acc2bd21de905f482cd463d63f2f0b89830ac15c60c6304c59372412b61ec50be887e0c3dc61ebd04f78dfbc177e0a3d05b6879c43df60a7b06638249c2f4e0897043685dcc69fe098ca59cc300419660ab3281c857a417d20b3518f58fcbc487e0c2b0b15824ac13161f8b052582efc12b61ddb051d82b6c3b760b6d0f5e85c4c69d61fb30f6e8218c16c61ff304f18280c3d8a17d11bf7879c43df609fb053d879ec112e17470f138369c2ee609ad052a8783416420d04a81cc32cceeb26f5904ad8262c1856172b0b8d8596c2d761fb30ff9858f4cbb2094506a285d1414de3447040a85864dbb30bbf3fac8e62459ea4940b2ecc32cc16261e0b04f18202c2dc6710905df827bc142a0ab30b0c82db46fde17d10f3887bec3bf60a7b05bd8341c112e0a27326c95362c5b30ab30fc38311c14f60d7b044b8309ca9b320fd2170593662c921e49056a82754173e08a9065487f24c1b340e90f049f5a2feb337ef04488fffadeb30bbd2578876f2eeb36459102f55d662f7a0cb30b8982c4c19e60c63047982ef411fa0b5b0f2187e2cbcb15d59865985acc3cc632df0b89555662f7a0cb3046d85aecbe5234eb0fd982d6ca892080b0fc582c0cbcb30abb05e95b96614762c07049d5d9662f7a17030f81820828cb308010b2485ef41966163d040585b8c11fa17030581828743be215f105c0903a43f916459851d824ec1316084b0bad876f42c7a1e3d144358166bad20bbd102f8256c16b60b1304c587e2c11b60a9b28b45ee662c9217bd06599b7a4177a205f04ad8356c16b638bb225485c4c1626098b05c587e2c3d160c2b0b9582aac16d60aeb0b8d8596c11b616bb0595832ac16360a5b0bdd82eac2bd60a9b0ae293da4e132163d0f1e83474123a1fb30fe48e77c3cc608f3047e988641a8609f105328a9843bc970998b2485ef4d8321fc93a8c95c6411fa09430f2183672ae3308010bde832cc73be17030f8182c0c3f660a1d0405827c41b3a0b810fd082ee4af017519840085ef4196676190fd985b8c11fa17030f8182c0c143a09f105c082e8412120bb90ef25d86610020cb31cef8798c11e6621904f882e0454c209090ef25886610020a1d05d4877042fe96c19840085ef4196657e90fd98e77c11e608fd06a18250c3c860d9d20748782417021de505dc9b48417820a1cabf4c5ef41966080b0b718278c81d208fd0f8687c0c1b3a1e090ef2830e417716de98400859242f7a0cb30aee8777413ba5d69121f876f412b60d5b0bad8e2ec13160b8b0425951243d160c2b0b9585c6c2cb616bb0f2587d2c2b96093b043e87f243f66171305898202c2e061f03207482e043e1a0a9d06ce87bb412d208210fd882b4281d308010b04823a41b420d9ca7b4c20042f7a0cb314389f9a411fa16e30fd98798c11e60bed0ff685f042fe97d698f8683672bad366690ede8256c16b6175b04c587e2c109608db054d824ec1626516993f58e122c2d33b192b0882932fcd317bd0b8182c0c17d94e69847e9d9a612861e43054e599a62f7a0cb30b1e878f4bfe22d3f0526859342e260b1304a185c0c19e64928a634c2acc2b8e08971f7987d9288d30c010f2482bc4bf522306a434c59342e061712a834c7ef4a48240698f298254ce1c15fa98bde8256c16b6175b04c587e2c109608db0b5d82a6c1276171305899e6a43cc60c630efb823f43dc657290b3b827dc118a56a8bcd4c5ef419661fb304f185b8c2cee492904628298c2e061df70b26827dcad536aa90adb91aa62fa216193dd856aa62d764388b554c56dc3cba09f7225488c1ac5530cb30b5d8b49c3eaa1fb2b654c262c18561fc8ba54c77b42c9954a9865985acca09144a984ad82d6c2eb6098b0fc58212c11b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50758f2c88e8ac0eb163d0fd9501d6164e1f27053d835ec1a0e15fb04548da6c979147b59b4d9c822f76b179905c056ed62eda6594b5dac7db43fea17d10ee68988476f60b26bedac30043f7a09c510359d6d612f20d39049c8d91a8b6b0ac504225e6d619661fb30b5d826ec13161f8b051d82b6c72d653490b899c3c480e176b58b4c82c92ad6b1fbf0f51835ba8d6b17510bee96ad610e20ba90f6582e2c165552b58fde82ff42ffa08b7385a572d63c920d070b43827a4115154b58fc38291c14f60b7b044b85c5c41fa0d32b85ac783c868950b5ab9a8339ac16b17bd06898210c2e255f35865982ef43b7a1fdd153d55cd6c9e20d04b39ac36a46cf62886bd9ac200410e259d50f2887a84170153358b018344ac66b0c91219acd11c191d7d35aaaa993543c460d23063f85d7c187e087f061785efc3ebe082f0f7b8e5ac11b60cdb056d8262c17161f8b06958306c1a360c5b04ad821ec2c5609bb0fc782854f86a09e523ea5f0d6196677d52c2a93f54886a1735046a8ae1a886b0cb30bea85bcc3f66093d3eca8284c1a165d950ba98d90abfab0ab53764883f29fab1e3d04de5df56d7aa5bd50b4a91f56163e7bd5a63297652b7ab53d50b9a5af56bb2a4c650af882c7aa7ab0cb33cea8242c3f661fdd2eca93194163e63050fc9859b4c43179d58eee826f2b3ab096d0fd85a75610021ea105c0834241b320da50adc5fb5615b20c84af6ac33cc55f56ed58697975529dab1e3d06aa903a41b3a40f90f865eb562c920cb339608236c15b6792504c587e2c12b6162b04dd93356177a1e3d0b1e8bc1ac9ab5f55053785dbc2f5e096f04ab821dc169e44550f3695e1411b55f55b4aa98954688e66550f369755486aa72c1046d8262c12b663552b2a88c1ac6ab089104c750d5611220b8ebeaad8c14e5815d55859f85efc75c2755591359cb02aaab1de905f496154c4aa715534aac253c1122176eb8aac59249caa17af04b78255c10ee29fb222a53956ccaa46552b2ac2244136d6655844887e5a8cab7c55056d87e2c2c560891392ac263c149e31eab12ac2d3c11221f0ebe2ac200488aa344739608340411023ce105c75115614de086f3960561563c460c230691831fc3fae082f0f7b93722ff2b5b95053f8348c3ede1733048b829ec18f67b95ae6083002b72b54c1063d829ec122e1732a9cac26c4e41163958bca8296415497d958feb96652bb2b52c106005b65612a61f590fb185e0aab2b43412b9259656111a15cca2cac34dc101e599598f598c12d32b79650fde52656be2a088f06a78793c2f1e164f0fc78323c2b6e0d8f042b85a3c182a7685254a93194e6814a95a94a85ed4d9095295855985b1414b2179506bc87e1c188e0a472680829ec1af60b7b044b8309c2e2e20fd0459831d43ca6170b0bb957c56142a0c010f2487ef4b42a1f19044c8795c3f6e0bcf0f97832bc135e174f061782b3cb80a16910f3c87e1c188e0a47053d835ec16f60d07044b8309c3c0e171721a0883f418920a49045987fc43e4a08a9057485b1418e95a158fde82acc2c3a44252a3291e14902a68150f498264c3ede169f0b9985b1414b2171716c0835e2d02b54a53bf25205618021e490fc8831441aae08d70b62829642f2a7300bbf2d879412fe1fbf06b78327c2d8a0a5906bc87e1c148e1647053d82dec3ef60c7b0f038329c2c320c0106248292410121f4104b0857341ada08feb0f2c30043c921fbd05599359481ca1715044a8777c19be1f5f0f0f85b1414b229ff06bc9cc043f0e08470b23820c414f61e7b0fbd831ec19ce1747065387d0418060a050b46822b42b9940e5a1a29dd949cca0b1f271285c7aeecb1fbd043a85ed486820d070b83829ec1af61f87048b85b9c1af209790f999fca411654d658fde87ebc1aae0b6f0ed79e5969cca087521a08341c2e0e0887053d835ec3ef609170b739b4929ccb78a5107e92c94be4a1fbd06038245cae4a08b30b838221c12a61e5306bd87dec2dce70e0a632c25ec61664b24aa32c28fc2b7e0c6f0b489de92b0cb76253bac98c14460e095b06ad8262c17160c2b0b5d85eec85f177a58600879243f7a0b750bba85f5c2dee0b5f051f822fc157e0a410afe831bc1a3e7a8504e682c9c114e0ca7053d82dec3ef60d0705c38225c3c0e17170b2390d0441fa0c490524822cc3fe208a5045485c2462d56aa58fdf85a441add72a5841b85a441aad62a5863b85a4413ed7ca58fb785a4414fd6ca58bbd87d02994b168b0f29822caa94b1e49069482ca4844978a5844b82a5c2d2e0a7b06bd87dec180e097b044395c92be4b0a7b06838339c9a4a572586008792418920a49040487fc451f54b258fde831ec2ef60a7b0fbd8245c3dce6d25a034822ca9a4b09070fbd941a2aa4b09c53350980042cfd7925846d82b6c13161f8b04ad858ac71bd61258f5b85c3c2efe1f6f053f93896138a6000bb12cc7ac5bf643c4b312c256c1ab6098b05c587eac2d761fbb0bdd9a2142ef142258f07825dc8d020c070483829ec3ef60ce7283451096830a6804bc12c59242f7a0cb3054a9c31411fa084306898258c3f6673c50fea8235416aa1fc90ee2877742be20a250b7c82ea2e78b17bd04218b61ac78b1de50b9a50f162f7a1de905f485fa4186a1e3518f5830ac1456162b0f158262c17161f8b042585d2c17960a6b0fcd8316c12b615db051d82eec10561e5b043d82b6c18d64a453ea28d3acd98a0abd3c7c890fad98b17bd065987af42bba1fb3344285de4e18a08fd042191f22e18b17bd0b018340c13f140c584478353c3c9e178f0b2787e3c191e15b706c78215c109e0a8f054883054138a1f6d294250d1699920d7ebea2c20042f7a0cb30b3a879d41aea0d010440829f412fa7e450b4e87af4930a0d0920a2c334c570d7e45855e890fc12c6171333c0823443bf26a450f4c8877c16456a4585f885fb2948b08010bde824641632090119125f11614d6166b04c582e2c1ab67f84aa22c258c3de56445860087e1c108e0a7b0f3d831ecb6820cfb049c85c843e81) (ReplayFast.packedGroup 6 0x1dff2d365f9769cba1dcf0b97969b29cbb4a5d0b0a8277cb4d9665d8bbb8303c88d17a5da52e8257c3e7e5a6ca52edf9b4ef3a0b370f7f8eb8412b60b5b0bad8c6ec13161f8b0425827943dca08db05d582a6c1276089f042f82c4cc7da17bf0b2690e741499779db2ce969b2af3b0cb304d582eac13161f8b05ad878ec177a1dbd2f6a85c4a873b08010bde8e12412861fa1047e8320c1771659d84008592419661e15058a87b5c2bbe0ac904d9876ccdada09e50f728587c3d3e63ed0baf9727414761e3b04c587e2c3d1608db054d8dfac76320b80ae4ec20042f7a0b130b8982b8c93da7d6d043182bb48952098b064d82a6c3d360bbd0ede87a2c129608cb0fe58596c11b61fdb0f9d82e2c3f160a4b0f6e82774147a0adf0f2587d2c17b609cb0bd58237cc43a087d0f718350c12860b63067782ee415aa09990b7c82e0410e217310b0c82db4158a2b3104309f6c414125d9520e694876e802167ab10ec2004180217bd047e85b4c2bc60a030b3187c0c177208850f6c9675417020d0905688230416da17d13b2c87bb4133a0d0d25f6829ec18f617a70fa082ac410d94bed8b138269c3c1a09acb1f6d67b4727669951ce08339c2dce0a7b06bd8301c2e0e79eda1a097bd2b3db177b18559319293db08010bde85d2c2d9609ab044d8256c3bb60bbd04ee9f5b42ebe676d37b6821c4b3aa44ed1ded823f42da21f03050082ee4110a15e3061c830ec3f161eaaa276c5ef419b61edb05c58292c10760c4b0af198bd4110a1f0305dc5bdb62c320c911f9585c8cd329676d8bde87e0c10fa0d4305b182ee42df208710b0c832447e557d6d94388dfac77916d6d8bde9ae041836161b0f0d8262c3f16084b046d9c6c41756093b3ea4823f282db0a5b040e5f9b6149e098f2d365b9b663760bbd0ede832cca95279b532d68abeab4db77590b89949b4a8da31baa936c32cc177a1dbd0679890fab8db16490ba487d24875a546d8fea828d413ca7b98bc36c339c112e39c116fe521b613560bab04c587e2c2d760b5b0f1d97cd416254fad8bde82d6c2eb61f8b042582a6c12764868b5d6c5ef4925208fd058988e4c11b543ad86598c6ec177a1dbd0fee96aa4f36a65ad84c58582c721179ad8b2485ef419660b7d0bbe87c4c11260c93054985a4c176617b30b5b8243c161e1eaf0fef826fc17fe1fff063e879f43d6615b33e4692334cd9a772d3856825249e5a0a3504a78797418fe452d1c1d5c2b62c92094f3ca6879743f920c7f34fa955829e5b604d04a75dcb6ef9a4a410b248253cca5a1fc906158262c12b60bbd0b0c9a7d413ba0c7f1ce08324419ce213937e8594b62c324c2ca296c200412b60d5b05ad85d6c13160b8b0fc58212c3d161fdb0b3582eac1536093b0b268dfac16260b810af187f042dea1dc105dc951242e0a1ef8ae16ce70419222938a616c20043bba708d05de8356c16b60b8b0fc58296c15361fed04f882e046fd60aff063f832449f4177cd8f3482004948256cd04f28253c153e1e3d29e8876f41412160904ad82d6c13161f8b0f4582a6c2c320b8120e683124180e0a7b06738e70441620c7ea0e6d76542fc20c7b3d88829ec180e1f88ab66db934129d66cd8bb095334d59a598d04a75ab36129e4a4121fa98e2418fe16191ce08339c14f60c070f1e910c2a99b094f252095e34e11a1619203082bfa919b594d057282794129e0a9f27a685d84b31a5a8ca7a6c20042c92654d22a68797418fe708d34fa82ef4aac20d5b05ad87f2417161f8b052d82a6c3fda37eb317059536f29a454dbdea96a32f29b400d040056536129e5f8d232692904dc9a68613d18878f4ac621dbcb726deac48d194e4d85d582a6cac9b1fb9282685ee28c9b4a4130269b134131608eb04ad8776c14760bbd0b899eac4e5196c4d8b2487a2c18561fc928c687e2c17560a9b0fdc85ee4d2e2504db5c482002c09b1e5d063f9a7d494a15f8d8bb09163494827b8d2bc6c797418fe708d31c45ee36fb1a098b04758256c3bb60a3b05de94a342e257d8d8b24830ac3f926995054f97c442d2a7440a2c6d66349482718cacc6c797418fe660d31c45c6362c327c50a8c6c59242c360b5b0f1d82ef41626171306d49bdc42e69668d851e827a28d1b094f0b0c928c2b51b09e504a79a654153d728d84a794a36d32a0a9f27188fe52f91b176f04a782054d2aa7df525fa93834d32a0a9f0b6297432d11b0c071a7a9bc32e11b16490f4585e2c13161f8b04ad8aceade1b1fbd06038781c120e5241053d82dec3ef60897052387c5c41fa0d7904bc9fca43e655d0d99e2835e412f216993e2897c44fc1a0c7f1d419800414be0b7f0b7282774b9c21624bf06dc18416fe5805057f53836d0c20b7f3e0282bfacc1b1e8b0bc58262c3f16095b0b1582ef43b7a1ddd0f1e8aa82f81b0c01171187ef2d81b1649057585bac13160b8b04ad828ac6675580d840082424113a0b810f6087e32c01b176d125d500363cba0c7f0f1e876f4a7a2095b05ad8582413161f8b0f4582a6c44d14bf58bda8befc868153f59cc482db4f71143f5946f87a2afbeb4941067385b9c14f60d7b0f7d8301c2e0e43410b6293bd2d3eb16490eee87f241856098b044d9d2a4baa15ef5acd883002ddeb4329040053bd618021e49357a831247e8a0b0906309b402d5eb686105bf9fdd415fd52f58f6a85dcac5eb0801043896754a1c21e311bed82d8ae9eb1f870623829ec1af60d070afd8ff7ad1eb08550bb9523d62e0e0d7b04bd85b9cf72a5fc0bfbac339c2dce6f75853d835ec3df617071fef59dd63eda477586008271415222e29067385b9c3dce0a7b06bd87dec3df617070bbd8da6caaeb0d7115109a9d28aeb1ea3063b5e5d618021ec506b8825c413a208b10fa0585d63eda16cd3f3ac2c9c3e4e0a7b06bd8341c2bf62c3eb33ac7bec122e3a93043a82ccad4eb15d10fa0529d63c9239c1067385b9c14f60d7b0f7d85c1ca76274758f58822a2a8eb40750f24591d6182a0d6ea23ac2f9418bd787585f28267ab0eb0c010fde881ac12f2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a6304e98574c2ee60c032ebe9198aa1c70bc504c797bd418021e490559883f4dac65b410472952d43e6a1ed50b6a8262411121773045487d042be61fd10b345b58e3c921fbd05598274c2ba60c330bb98300cdcc61f3504b285b542f1208a9043485d8c2fe56e638f24831d416ca16552dc25998ed8c6098ea331c21541ab20aa50b32831d294c70ab32a5a8794c2ee61ed5063a85c942ec96c63a1a09818a98c70c010fde8341c2e0e0a7b06bd87e1c12f616e73ada835e2a0c70ad917875818e3f7a5da3063d825ec2ef60a7b06bd87dec3f0e0917054b87b9c12f20d390601879744be563a38bde8236c43fa39d8aed1c7974db4766112f7a5368e3f7a0d7904bc88cec1ab20d3917865668e3d46175f255187a2c1316095b05de8277415be08df3fba92502ed4717bd05868790c3f1a16ed04ce56a8e10020ca1068452a8eddea694104c754a8eeb7a17af25a18277411be67230b89828ec3c76093b04c587e2c10961e8b046d82a6c3c367e2335c085d7c15ca0adf06b685b148eea5cc2b391c218cbc460b13051d858ec3c76093b04c582e2c3f16084b0f458236c17b60a9b0f0d9ae0415ca0adf3f1185d7c1ada47750b628a28cb586098ebf11d85a410015e23b96185d7c2d8a76c314388326c1536169b05c587e2c10961f4b067582f6c1396161b0ef59ae0415ca4fc304c785ef411f217d105b182c0c3e066fc30b728587c92821795052c942d2df871dd338e153f0e3ba657c2bbe1c242414c957c38bde823e42fa20b63058187c0cd3861e9f0b728263c2c3e1795052c83414168e1747053d879ec18f6084734c0835e2d38709a504c79c70ee0421de521a0834943be216d1043898d547cb976c3846d8ef241316170d044d82932b58708f927a18280c16c572c38b628263c102a16910f5198002b98760c30f4f87ef45146661104c785a44eeca702127a197bd419fa1e5914c05830e2dca098f0b0f85a443cba6994a7a1c5a44d32a70213bb299204d11a161f2f7a8cd8a96870bbd04ad8356c2eb61f5b22548262c1716084b052585d7c11b60a5b049d8246c2e266b8105728263c2f7a16910f2e87a8cd32a77650b0f85b943d3e661105249d9f43de220fd3e219110c16061703050e5f10e2f7a0a63047e85b14e0421f831f9997bd2888708f92a245e10e2c9216a905ca5a10e19666de906798782c3f656043858985c4cff0765830bde57e0eecd217bcb7c1c59242f7a0cb322c182d742eba1f5d1d708256c1ab6175b04c582e2c1096165b046d8296c12760b130b899960efcd24e68a2c1c2bb42c3a60592d819260e100216490bde832cceeb263051183858f43c7a0b130b898256c1ab6175b384697fc413160b8b04258252c11960c2b0b2d87f6c2d762887059582c6c14b615cb0fe487ecca4064f6906ca9756418c608f3373c8578c2e620d1d0f0e988641a860861317056c0e19661dbd3c928256c2eb6098b042585aec12760b130b899140c3f665d5924815140e2f7a16e3047e8298c92071e5d34025c40e196657592aac87ecc14c616e335d65b80e12b6175b04c58212c12760b132aac85c4ab4071fbd04fe9afc29407539535de85912a40717bd1f7d832ca84073a930fb69a3f2b807177f0b4f85f443eda1ec53370835c288070c010fde82dd42eea6ffca401c5ef43f7a086306318341411fa1f592d7e5bff6affa1e3ea7fed41f4173d77fd8b7182c4aaffb1ec50648985d28ffb0a8d04365eff62c320a1527d05aff611b21720a5fec29ec3df61e70a9fec7bec2bf60a7b06bd8339c3e4e4908a6fed51d494ea15ccaafec7ef415660ba30fd18e21ab3fb0c011b808792293fb0d073f7e829ec13a21efb06b85fbf618020d070b83829ec1af61efb04bd825c415621f40ad7ec7e0c18056afd8454877441ae172fd85b994ad2a5fb786d04528302285fb1f6d3e7eda3f47526369b068385c1c14f60d7b0593825ec2dce5f7cb47ec7bec2bf60a7b06bd831ec19ce1f272fbece70457fd6f7d8fdc85ee417320d9917d959df63c921efb04fd829ec3cf60d070ba38d0d41151637d84d8879c286fb1ec50ee883012bafb1fbd05598339c112e0c0306a985dca8afb09ab05d58262c3f1608db0b5d878ec69d5617d8f2482acc2daa1ed526605b9f6122e1fb505995d9f6152e169706bd87dec12f608873cf65a9f63f7a0ab306738225c18061773050187dcccd916c7d85a385d1c14f61e7b0683827ec8f69787d866882ea2b0fb17bd05b1823f45a2a1ddaa83ec76fc177e710904f7828fc16da09b10b0c9c824fb621efb18c897652b77b2f5d29ca5aef66eb21efaa5dec30043c920af10efb827dc142a1ec523545b6f62c92673506595d6f6100217bd28de824641a3209cf069782ee4e37b486d2bce546f63ba65c6d3b5e82b94142a0a4f04c79b9b2ed7b665d3eae9f9b4100216490bde832cc3cba165d31ae969b42c2a0915058a87b5c3b9e095f0f6f82b2413661db30baf9b5b4895209e50f7282ef43b7a0adf0f4f87b7413ba0a3d046f918f489ba0a011bf585c3411360c9b054d87a6c13160b8b0fc58292c129608cb046d832ac13961e3b0bd5823f41626171305ec8875454c20bb90b7c821c42e621619043082824dfb9463d8bde821f43dea164d044d8326c15361e9b04c582e2c3f160a4b0f4587f2c2cb608db0fed87cec3c961f4b04e5878ec2f560b130b8982b8c10c6621cb7eec20042f7a44dd0f90828046fd6170d044d8326c15361e9b04c582e2c3f160a4b04a58232c11b617cb06558296c2e7609cb0f1d85eac11fa0bf1062982c4c2e260bd910ea8a98410c60bb9067785be415aa08710b9882db4158a2b31043083474103a08f5266e9ee243ce14cdd8600827446f16521d0fa051376100217bd1f34823f46b02089b064d82a6c3d36098b05c587e2c14961e8b05ed878ec2f560b81058985c4c1a860b6304cc82ee2c6bb3ae1225485efafabb6d5d045f9a572dabb0c012aae85d04d2b9555dbcae9e97416be695cbcaec7ef43ffa695da8ae835743dbe5a6ca8aedf9742fbe) (ReplayFast.packedGroup 6 0xb090f2285b0cf9115ccbbac593d2414921ef125259032c460d44cb8600879241ae23ac10f7d87d0414f617f13da05032e12b60d5b05ad85d6c3eb6098b05c587e2c10960a4b05df87a2c185608db0b5d82cac19d60b1b052d82eac1276091b05b68e624bca617130589927f413f60863290197bd4ae4a1e7b27fe99fc4163e0d870ba39692c1a0a0c953e455692e1802628b0fde5292e18026995058f82794460e775904ad8356c16b61f5b30c585c4c1626098b05c587e2c14960bbf27fe8dfbc10c61e8b061582cac19d60b1b052d82eac12363989363e9f22c13f60c950f4a879ec1a0a544906c38248414060cd8bac5d2d4c3d16178b22198262c3f16095b21bc5262e171a1f6d3e99952cac317095b06ad85d6cc266098b05c58212c3f2615dd0f4a8236c2d7617bb049d87bcca5175203058958a2e3d06428b849083362f9171649065985cd4bb660d552a2487f24db7a08f3310c5622ec60a23073bac95d64dc05508ba78587dbc16de1ec5217e96de488a94f0bb1828e5aaee174cb3053f55c2e2ec20c9125859d6f4f5a60a7f318552c2e3ede4785302c98c2e2f867d34a185c57a43bd20be9061a878d41a6a31eb0615828ac2c56092b04c582e2c3f160a4b0455826ac11d6089b04ad828ec19760bbb0b75821ec2f160adb0edd975cc2f860b130b8982b8c10c65203240585d848966166f0f37856bc16da17d120e99765290174ff30b3785dfc1afe167f225998e24f7fa1dbea7f9d73cc15da6ef3060087ef43cde15af05b685f44142a455304fd857ec3cf60d7b0f138369c2ece16070524927cc135a0d210b418783293e71e49045e87b7410d21ebd061e87dcc487d6ef38bde912ccc7120bbf388482db4bca649fd050a93d24ae4a4ffd062482c7c141254f2ae79c2e343eda7d332c79952caa9e75db3047e8790c1a860c64ac79c30043f7a0ab30f498264c13fa16ff060f82b1413620a151cc4999d4fb6215fb053d835ec198e1607058b8312416660ab524649f222bae767b30fb7859bc3cde0b6f05b69d9cc2ec20c912eca9f15418f60b130b89829eca4061efb0ad7939ce3d8a5394bb39cc1ec142a4d6531398bbac88aa60010562856bcb0ca6884b139c5ef4a96617d10f629115414de0d71058985c4c3df615fb1438829ec1af608970b0382c5c41fa0a49045987bc417260b250f819bf02cf67396b058985c4ca40644b30bb098e24fa6679b30bbf992cc3b7d5db3840085ef416061f033d6082c943be20b80bcd9d32cce2120a7f05df8e624142a1efb0afd93d249ffa4e65053d835ec18920a49058f8225c162e0a090f78883f43e6608b30ba982e4c18ca1eb90592532ce3d8a0a153000552ce3d8a7cfcb259deff42cfd44b38bde87ee4da92243ab459c58acbf62396ab859c7ce4178550b384ca95112c16708152059c5864c0197f3394fd8e5aabe67163d20385bcce2f7a0cb304ad85d6c1316084b046d85aecc552093b0fd98590c13c65335047e5f4ce15660d73397e5b4cefda64940a699de5d4d5f975338450834c2aa6745330659594ce13162c1ca299c30ac1256098b0525828ec3b765632a899ddd642e25613386598256c2eb6098b042585aec12765633ad1987ecacc671e970bf985dcaf46757850b5d568ce1a8a09e30589528ce168e1747053d879ec18f60ce704239ee54b0e94c33854890004a86748f51b4d590ce61ba0a78a219c32cc3d16178b04c587e2c12b60a3b04dd82ef43b7a1e130679981d29fa708010bde859d43cea1f8ca3e9c2f744c3d7bd38b1e9cf12b7a709dd0f16858b41ac61f50a9e9c3004111a1f9d2dda94ff49bfa0b27050c829ec945266d306b85e74e100217bd048c83464169e17450adc5874e1ac60d12a0e9ca6448aa57ed38f739fdd43ef6177b3dca5db4e2e8a396b3ade59b4e3da25140a369d1ac412b57ad38ba29654ab5a70ad5051c8d1fcb30172d3840085ef42cea1e7504265f34e18024c8517df9e9043f0e08470623829ec3cf60d7b063d833ec150e0a6733a987d041962163906389b804401a0bf9173c59d4e2cb27ff0a3a9c5c1c5f7e0d7b0b738b8a296a763893ca95cd4e2b8a0ba4a9a9dc8242fa253950f5887de4b3fa306b062a90df43ec60cd8a2a9c2b14c6f979538f369654e1a4675bcb4a9c348cc7124e4cb8a9c58642fca66e104b85054e12f27c0d06bc5794e18f66f7504bd5394e2fa25652bb29c7b742cd15653860087ef46d360a19068385c1c3e0e5475053d835ec16f61efb05a3825ec1a8e167105588d07c3e8208d906068300c90a70c8d0f665c14e13626e00a829c7bec70fe4053853d8339c92815f93840087e64df824588bbc9c33042da157938bde82cfc75c2226b047e56e4e3b8a0924b5c9c262c3f160b5b3fc254e4e18fe0a910bb750e4e1356089b2b265764e18966388b6c9dae04eb7a0c1b2ac9dd984c711659397148dc34e6817993b77a9f88ab3270a6d0b36879b411be47750baf5864e2d462e2904518339c61ba0a7b11b45da4e2c3a095cab49d318cccc6175f0f369078c15b20939069c828e419de0d4532498263c86822afd0bf49f78cd1256493860087ef4112e3947054b5a24e3f7a0ab3107e9af8c2cba63131c46835e43f0e0c47053d835ec19ce0c270601831d43daa1e650bb98294ca9696313860087cd49a261f411c468a6029a271e490fde9684c1aca1709045485954dc260b5906018339c14f61e17048b82d4c1a656e138fde835e43f0e4be32a5a829ec13062246ad09c2acca8260d790fc3829ec2d8e15c705e287d9498d20c330ef99204aa8270c010fde82d6412420c03189c85e2290270c010fde835e43f0e08470523829ec3cf60b7b06738579c3c0e0c030bc1834842f116be39f999b68a97c71e4906b2826242e1251e332225f78e3f7a1fc526d187e1c14f60ce706018280cc746098b04f58306cc3c66b80a8f1c31a4115161e38ee98779283c71fbd0559825e43f0e084706238291c14f61e7b06bd82dec18f616c70ae38339c112e0a8704e387a5c184e1e071b4d9438c41fa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff04bf82854e80e17613ade98164d54974078b0c87b142fa245fb0fdf9d62c1ade50532cfd823faa00f1e49055985c54112a0bcf05af8777c107e0cdf34fd82854dcb21713043187b142fa245fb0f0287d7c168e758b053d87ebc19ce49412519597ee85d66fbaa2fdc58643d8a4202acfdc2db41ae169fb8bb09d6f411221faea8fdc30043f7a68fb05ba87dd43c7e44fb0b62822442c3217d13e7d5ebee1ae209fb0f3d8369c155a0cad043187b74e2817cfbb72c85c4c10c60d3f05b6835c4c9f75b890556513ee18de758b2201828fad1f70c010fde921ec3e320899064c858bcdcf60a150f24858643d8a17d12cbd829e43f0e084706238291c14f61e7b06bd82dec1a0e17470afd8781c737e0c050624833a4d491597b8ba79b964eb16171306178218cf991417b850289dac2f2a7eaab73dc5d84eb7a08910ba7559ee3eda54b2b33ddc0848681467b840085ec410e208a10f98529ee2c921fc93c3d9fde42c621fd92a3d85cd418ca5b9305ca551ee146a587b343d83492f0f7451b0400561ee2b8a5780b43dc5b943b89487bbbf582e34dcb2171305899622c91766fbbba5d82ef412b60d5b05ad85d6c3eb6098b05c587e2c10960a4b0f45830ac2e560aab05b582bac2e36165b046d85aec16560cab0bf582c6c14b617bb05d5857ac2b96091b373c820042c920cb3298d87ecc2c16080b0f0591964c936784304f882aa42e6a0b81043885a84b0b574bb8659857743bba7a332f9487ecc3c16649aa45ddf4cc142a16490bde832cc2e260b13201d82ef412b60d5b0fad8262c17160a4b0f45830ac2e560b6b057587fac2cb608db0fed85aec165617eb058d8296c123652033c1d85acc18c608f305798578c1a8609430f219e8ecc432443b0fe49d0ec2e697a3b840085924887617353a1d87f2419aa09f10af882e042b8a090904325d0ee2c921f6906b48367288771fd52a6d5e0ee1966531b0fd98782c8cb278432a6d85cd2807715dd0eee9e8cc2c9217bd065987eccbe52160b040585b8c3c16095b06ad87d6ca892098b05c58292c3e060b030f45830ac2e560b6b0b8d8596c19d617eb048d87f248db6173505ca9db6c124a60d90ee25db6e10021df1336dd03a4170146db865985c4c16265f290b058202c12b60b5b04c587e2c1856172b0b2d82d2cd53554db8400859242f7a0cb33dcd85774a8d60bbd102f8256c1ab60b5b0b8982c4c13160b8b0fc58318c11e61e8b061585cac15560b6b057585c6c2cb608db0b5d82cac19560ceb058d8296c2f760bab0af5823f41a8609430f219a96cc4320a1d0fe485fd43f821e3d0f6083674d8321e090ee283492d4b708010b249616c3c7a49830fe485d84158215f105c0857143e4277c30b0c89eaca935585b8400859241b3a779b0fe4903a43c120b810ee282b043be27098bbcdc200413e215f1168b9d462f7370801065988c1c12b60d5b05ad85d6cdc06098b05c587e2c10961e8b061585cac2cb608db0b5d8296c1696093b0fd985c4c1626163d04059aa6ca63646593dcc82b04170216a1065083672d53716490eee9a10c3f9217610f34903a417c209e50b0c9700ca937498b32595926e2c9217bd06598256c2eb6544904c58212c10fa1e8b061585cac2e36165b157d8572c12761fc905899fde410160d9d207487c32a63717bd05de8817c88920d5b0b8985c0c16060b8b052d828728a3717b13bc987ec2b23716e505f85a46e10020b81059882b0413820870a08dc583c1a1e4a1b04db5b86e2f7a1713058997ca41ab6544905c585c0c1606416ca50dc3244f7fa0bf6a90dc32cc18b60a3b380d85c4c2bba08f30ff65d06e1966160b040587a72883717bd0b8982c4ca40659850af15c06e2f7a0c5b0eed828ec2e260b63058185c0c103977ebba758793cddd67deb060a85b1497d56bebbd358923297d70d4f0fc79a8acc0b2176139755f7ae63d63f2f06a785b141856162b04958262c3f160a4b044d828ec15b61dbb35b585c4ce6d60c1539755bbaed5d60d3518f587e3c191e46eb8b1587e2cb5d7178b34a95abae3f1e758b06475cbaea0a65433367558bae73120c4ea175d8164460e4e61377a5b3ae189e398904275d3aefad631eb1f97830ac2c56092b05718262c3f160a4b044d828ec15b61dbb0b899480c10c60a1539b590c2c2d8a4eab35b5c5d8450e23446b9b5c5ef4a4520cb2b1b5c301c80a6688cbeb5d55ac2ec275bd302c91e12ead749413860555aec756087f053f931ac14de0a150f62945aae2d7528b0b89545ae8cd61dbf0b0c85f44b9955e6b8559830141a0a0c750fbc8238c717d466b91839e9ae2f7a0cb304ad85d6c1316084b046d85aec12761713291482c4a98d708150b62941aaa8d70bbd102f8256c2e260b1304c58236c2d767102a835c5ef419667021282998c14460e775904ad85c4c1626098b05df85aec507e5d5905318fdaaa7571e7b0bfd58eaeeb166a2b11838256c2eb6098b04258236c2d76093b0b8982c4c10c60ae32901958ac102a16c527555faae1862083106045baae3c7a08e8a755c5864678a62ab295559aae131a086ca355c79242cb21e590f0683024e557086904d654aaea156752ab155c7ef415661fa306bf833fc3fde17d11cc4826c43df66c7d053d87814198e1f352afe542ae3f7a0ab30f498264c2efe0c1f0b7f964042fa209b129ca9b1f43df615fb053d835ec198e0b17059982ad42b6a1e45063c83412ea57702128299f8ac2cfe15ef3d20826c43e460aa332b09f9042c72375cbf15ce624737e1def06589ae84f481562bb11587dbc2c321ec5050a9c8aad45709dd102f9f4a2e457166f0be89f0aac457087f3ac582dbaf8570c010fde9732c460e095b06ad82d6c2eb6098b05c587e2c10961e6f046d85aec19560ceb054d824ec16da39892f29927f42e260b130f7d827ec2bf6086305719480c14f61e7b06bd856bc198e089706c385d1c2c0e0b1704d8883f418920a492f7a95c94175e1daf0b7296b2c11666273064a8341412420d83066c56b2e3f7a5a4b068299df43e6a) (ReplayFast.packedGroup 6 0xb4f04b79eb52e66f0c7f0f369e6b2c66f0a8b04e987ccafa6f455304f7574def4d67d290ede82ef41476163d166f514de3c9209710f7d829ec1a0e4ac92e5a544de1966161b05ad85cd42de609bcb71bc202c1a254e378bf682fb43de20b933920518de3f160b5b1183568de19660d23043783054f1ae41d72deb85b14460e095b06ad82d6c13160b8b0fc587f2c15561e6b0b2d85aec14b60a9b396993b5c3f6615dd0bf682fb43de20b930fc99d604123d5bd78f24825141a8a0b450fa285bbc990a2fbf3d20950cc3f0e0a7b0663824fc136270531e17822a42c7209d5121a85f8cc5b141d78bb09cb4cbdaf089b35c982a6a9daf16490659858f4153a169d0ba98202c19a60a0b050496a8c1b3e083904b482614b5a616eea66bc306c1236098b052587d6cff0978d78bf48877ab1af39c130005a35e3d320a24a46bd55d4180170d784aa85b3aa1af15e105265835e2c9e1fbf37ab9955abeaf0b6d11495bd5eeeb27d28a7abdd4cc100177578f629115aaeaf466b2b5359d5e17a2343ea3abc5c2416c97b578fde970b441fa15cd1ba09db243e65635797ae85e9a86af23071c5d9e9acd90d6d5785fd8301c18120a48aaabcf61416256557adcb9b21a8aaf0c7b1d60829ecdcf969579ce08dd0292af080105c0899943bc161578bde832cc11fa407132d68236a9caf17e50fca9a8a41491665784e89aff28caf206b0fc38311c148e0a7b06bd82dec1a0e15fb0f0389302b8af1fbd0ffe85c3c1a9e16ff322bc2714c1654457a69987922f0af0ce70b23830043f7a0979283a835e2c0af1e8b0bc58312c13161f8b0525828ec13761edb23cbc5c4ce6d60b12adcbce2ec460d6b978bde8256cc266098b06318994a872f6d970be795a9c2f1d6d97a74b8595cdd2d75978fde859c43df615fb053d835ec2f4e0ce706239250412f229bf0f618770c3f596e97ab538215a9d2f1ec50bde9a59c3e1e6c17043e8280ca92d6a978fde82acc3d2609930bbf85bfc183e3bef1cc49d3d469a22216aa4bc363c2c9e0d4f0f278213cde2e16b9204b85d84c0b24334a04bc3054a0a64ce706275bc5e191e75bd3ac585d843f1e1f6d0627830043f7a08bd3fba9794c85fa0c031ce087e74191a4e53372c88c1c7312171305898256c3df615fb063182b8c13160a7b06bd984cc3fb60cc70bd387d9c3e4e0a8f1eef8578c10da1ecd0ff9830343e7a1f4104ea85ce43c896c178bde87ef4c5ce72e704c58236c2d7608fd0fc18363c2c9e0d4f0f278213c189e0c8f3ade9d62c2ec21f8f3fba90bf41ada17d106018e704101a4e53372c9899c73127afb0b8982c4c88921efb0afd9480c15c64c670fb9829ec1af60a8f1eef82e1c198e0897353e87c9c41fa15d50f6687914151a17ad065c8274ca59172e784ad828ecf9cd62e78b5c8363cb9cd7ce7ba7382ef2b9cf78e729335b39ea0a64ce7aa198e622e9cf0cb30b8982c4c19e66c66bc73c5ef412b60b5b0bad8262c3f16084b046d82a6c127608fd05898250c3dc61e4f0b2794d9af6cf50530b3856d9ea0a65433247a8e624547d536786a78213c189e0a8f060a950ccfda6539524a09414c818a176105265659e2ed2787ab4b3c20042f7a56a7048c834642b9e0b2f045785abc2cfa0d7d05179ba9cd0ce16b9312a8586494cf1e2f3933d414c73115267ba2482ef2c4cf6e590aee85c4c16266c67b3649319e196616b30b05951243b7944678b2487f241262787ab433c2d3ceb7a1db90bb0827943dca0ccf0b6785e54ef4d4fa78f2e98fb2ef4f0ab30b0c85f44b34e1e2f1cc487bec13f61dfb053d879ec16f61e47044b85d1c144e1f79107e8781418ea08e3297a5669e160a0cb3372c88c1c1626095b2a248262c2d665870b753c2b94102a1db905a755a9ed90e6f830bb08285415da6e590b8982c4c10c60ae32c45997ecf14e161d24815329e2ee61f3d041e821b43c9a09acbc53c30043f7a0b8d3ac588c1c12b60d5b04c582e2c11960c2b0b958236c2d761f4b05959480c8d0e46c732939589c16ea1f750f1f831bc1a7e0b6d0be885b142c327afab293c30043f7a1f19064c8795c179e1f2f0b1785d3c125e08cf0be885b1413626c7d13b55589e18021e492a1387e44116e1eb7051b878dc2eae0d5705b685b142c320d710f7d9014caa0154278f2487ef415665ac70fb7859bc16de0d6f0fd7879bc2b5e17d105b6858643d8a09b106b8927f43df61dfb053d82dec2d0e0cc7044b8265c144e20fd28e3822a413aa1e45063a82954cf0e177304e98570c938f0b0b3e68963c2a38f16490654831543f920c750f1e8795415aa08e90f0482eba8d8f0801045082cc2b58f0c010fde82acc117a16c5062e9151c3d260d930f39825cc2ce6177f0b7f8307cbca616190be882db4731209b10f7d827ec2bf60a7b0f3d835ec2f4e1f670bfd8271c3c4e0da70b0398e542d3e554733be87cf42cb246ab043687d0412c21788aaa3c59243cd24046a2a3d451c9c8e1ddf066f85b7cbc8e0aeea8a3c27fc12fe08ff0bf79791ea0a6161929ca5391e908e50533810999ece08e167f0af79c14cf9a6213f24a0828cc126609d5067382b9c2dce0a7b0f3d835ec3f8e0d97054b99e1c18e948478b0c98aaae08f50533810999ecb30d404784ea87f24c70e1ddd0b4a857c41182787cb3c3c792415661f35062a82954115217730b9e8322ac70f0c01063d8331c3e8216390f225361e168e1747053d879ec19ce08471d825661e3c9217d11cdf8e6243bde0cb13e6985ac492821f2304548339c711a0c552b9a51a1e18021e49057885bc43bee17f70b3b858643d8a53952e43dcec42f116c87860087924ba0e7a070fc88214418a21f81061482854fe0e17613ade98164e5497f0785769b9642e2608630b0c87b1418e209fb0afd879ec1af617fb0ba38581c3c0a0a490bca83022ba0f0c010f248350416820af10b78834a416521e0f0b8782854ac0e08493b03831dceb164bbcaf03db9642e2665fb05895d81e2d8a636aab03c5d84eb7a605931525e81ea00e51fb0f97822fc13fe))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x485f8ef187b4ccf0d505f865982acc18ea5e6b0f2a85a64bb3e1f7904f7878142db208e30edc8edac2ee609ab0b9a87fcc13161e95126f5767e18021e490559827542baa08a90bb9820f411c617f30b348294c8515519f8f2482acc117a39c12a5994f4cb1ae429f04548315418ea5e6b3db785fe43ef209b10bc285754994d429f8fde82acc3d62609f0f9a829542ee6173d04f485a24151a1ecd0436820343bc60c02b04fc31d4f6de09d50fbc57c7e3b6a08b50b5a87f9417ca0a150f2785a3c3d1e178f06a794dbc109e636f0f7d827ec2bf60a7b0f3d835ec18f61e4706638339c1b0e17470f93983dc3f1e54c10fb68e704189e0801047c85f44f6de1f790582826c4d7de16950af887774c83e74ef37be8236c1316174b069582ea419820cd0b20fc2004196609ab06d582eac13160b8b0fc585aec3e960b2b052d8586c1752173506688770416aa0a1d0fc987ecad7df61ef37be85924196609ab05d58262c3f160c2b05758236c2d761fc92877835543c121e3d0632944dc19a61fb2b0f7c5924d5de74ef04d58262c11960c2b0b9591b1c3f920d550f049baaad5df1649066d82b6c17161f8b0b1587f241aaa1e090f1e95dbae9df17bd0fde943bc3b72169905cc8341411fa1f632d7e543be2f7a1fbd056c877643c8a08fd05f18280c1805576f866587cac8d8e08e8bdb7c30043f7a1e05060287d8cb4dd536f8b369afaac6df6d6f0fc79e54c2ec262eab6b7c7db47526081106889530418f60c4f053d945bc92df098705a394d4aa2df1e4704a3829ec1af61efb04bd953046901766f8408967f2acdf172d0fd6599be1a3e169f2fbe85c7ab4df0cd9060182c8490a5726fb654826aaa4df1dd119c6835c284df0c010fde85d043e320899064c82a64176e1dcf0fe785cbc195e1eaf04d78210418821efd0efe96ebc111e1e5d0617879b4c1ee0d3523758c7aab75f542f2c1792ebee35e0ae5069a827943dca088f056787b3cc36e43b73e3b9dedc14f60c07048b83124994a7a2eb8d7c7924111e0a150f62824bcd95e61b7369799abcfa5e71b6b357c5e54d55e71b72d57c2db455256aaf84fd857ec3cf60d7b0bfd8581c14920aed06045b2be63d60c2b0b15824ac13161f8b0525828ec15b61dbb2e9798cbc2c5e722f0be89f4bc4ed61795043185c4c3cda0c2f06488ea4c8d526bb504fd94eac1811632f8b369e2dc7e5d7d2fb91797adaba5f1e493697c20a415661dd12e1783154671a0ab5060282d1c2e8e0a7b0f3d8341c178e0a07068b87ccc2e16630f38298312412ca0bd4bd17c7924156663370b8493302e45f1e4905a39b1f414f61eb13da0570be18aa437d05a39bec42e8d542f85769e0bc142a088ebc17da0bcb05f161904475a0be8cee502f04475c0be13627ab6a817dac3cc61e528f33a7877a4186a1e3518f5830ac1456162b0f158262c17161f8b0425826ac14d608eb0665825ac2f16176b056d831acb39e1ec5062a947dab39f46cf0fe29f6dcdaae0b79053d87b14ef6e774f0f678233c2db217b927ab832128d9f08010bde82acc10260acf2e3b87b3c829e16d90aec87764119e0b81047e82b142f326e81061785e54ee9e0a7b0f7d82d1c3d8e08171d4982814154a09f306715dd3e3c920d07147e59d3ec1ee0c2f29279a93c86ae0a6d0b36824bc2c5e1ec53b3b9ba3c154a0ca50b19831d43f8e0c270513829ec1af60b7b06838581c3bf667c8a0a7c30ac1456162b04c582e2c3f1609ab0b7585e2c2ed615c533fb5a93e3c9208290f6294bdaa49f0c950f5a856d418aa43570536859b4125e162f374787f14b8ee08550f6794e3c14f61efb06038245c65260c4905248233c14121f250b6c82554166617350ba98306c63720c64a9c7c792415660d070b438331c112e08a9235b85dcc3d6208cf0b9e85b6412aa09e90b9a828241836098b05b582bace6a56e8f8f249b55c14f60d07045487ac412e209fb0f3d91aa42ff60c08a947c5fa412da75bd1a7d87a2c2f160c4b04c587e2c14960a3b04dd87b6c1626171305718218ca406736b0467858bc118a0c450663829ec17f60c0705a3905ec14916b0f8f2a87cd4196a590f3187c5d84861f0c9130db830bc63d61e6d0615858ac13161f8b0bc590e4ab21f08010bde82ec4f5ee1e3518f5830ac1456162b0f15824ac13160b8b0fc58212c149609ab0535823ac12d616eb0bc585dac15b60c6b0edd947dce7ee1fc53ddb857143d9e67f70aec85b643bb20b810467823f413aa179933709ba04185e3293049759fde100217b921e082e94c7120ca124ab5cfde3c920cb305679b55cfb6e0a7b05bc8341c82ee08a90fb985b5413aa1fb30f678233c2db22126a8fbc7924102608290ee890df4671a174706b8879ec3fce7cf704d15ebde3c9260f70617973dc105252f78ee88ce341ae27cf78bb6824bab9ef1e4921ab829b4125e50f736ab829ec1a0e08a90f5882ba4760e0970a87bdeedc81ed60f78f369d62a81ef1e49061790d5c14da092f3b3b83294154a1e530419905dc14f61efb0603825c465260c4906748a304160e17070f3d835ec100e17c70f338599c3d120bd50676822341a7a179ca0bbc792415660d07044b95b24115176778f2487b1cbf9209c6a33bc34d413ca1ee5044782b3c3d9e61b721db971dcf8ef1f353ddb571de3c920ab33bdb829ec180e1ec7062485c2411520b070443879ec3ef61dc70b4b85d94106609d3347a82a92ef6f1e4906838571c8eae08a8bddbc79242daa617d04548794c1a0e7729055250ede3fe24e56bedbc20043d321db93d6087ee417020ac106609a35c3df21dc50b6c85de2e36f162f0b3690d5ac36f176106489e54c185d5eb78be883012dd6f09e30faa85cd41a165e81060d51ade136245b4bd5bc79242fa253950f7d8ce3414f60829173c50ade138a4656be5bc236c15b6098b0fc58256c2c5609bb379b512deba6e0cb2bc5bdcdac2e2558b78b24832cc3c2a0915068a82c542e920ac904d98abf2de6f1649065993354f2495737b1ab87eb2ce6f1e6d069185ebc2ede) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95778e0c2244a0a5b1c1f7608262c17960bf10fe2b3d042f12160706bd857ecb55e1636f760c236c2d765203143882d5c2ec216372e43ac203cd8317bd051d878ec13161f8b046d82a6c11fa0b0d0b1b829342ec217890f629cec4b55d92c1d160ad1041475a2c18f24832cc156608bd0b898218c11e61ec50be8b910413160bcb062d82fc417da1fc5047ab3d042c6e0b6d1cc487bec13f61dfb053d879ec16f61e47044b85d1c1b4e17670513883f42ee609ad061e829a460d60c750aea87de39e8366550f0885f84bb2a0c7b04bd99d7c2c6da7418b24879242f7a1fbd0659822f4177a6beb04ad8356c16b6175b0fad912a47176098b05c587e2c10960a4b0bb087fac11b60a5b05d5824ec123608fd0b8982c4c3f0608630579823cc15c61ee30b9a87fb417da1e550f78823d4872e1f37055b83324186e0b570b1b83354118a7f750be882db413620c030b389b1f43df609fb053d879ec1a0e0cc7067d8369c2ece369b0f229995c135a3d91061e829a412ae74ef240187d5ba48308010b24832cc2ee21f71067887b243c020d4960c0b6e042d6615dd7c20b51056883098b72207510618b67cc1290d791062f7a165b046d89f241339f8418bde8258c7176457d04ca85c4c177a0a3b0b1d941042fd2098b05c587e4c3f56165b046d8276c3e960cab0b358296c11fa17ed3e60bb20411a215f90efc85de410b209d9046185e342f71db818bde832cd3b020a3b049d8262c109608db0b5d87eec2eb6a381847e87ecc2dc6163d5ec0c76f4186a0d0acec0c32cc16269581203887ecc3d760b8b0f2dbb2032b0317bd06598582c2dc608fd066d82e2c3cb61e9cccc0c5ef41966089b054d8262c3f1608db0b5d878ec11fa77fd0fd9706063dea92810659a5a042e260b131faf8598ca436098b0b2d85aece8361fb2cb40c32cc1476163b049d8262c1716084b0b2d85aec3f760a5b0bad87ecc2fda741b6c409ae13250315dd0bc98318c3fda17131ec28296b79030cb30f1a85bcc1779ec81b4c285ef35903089b054d8262c3f161e3b0b2d8236c3fb616bb220d712062f7a0c650eec87d0ca1add881861a82af41a15e8818b1e8342b510356a70bc78223c2b6e6d96d840c57a4a729d08184058790c80e1e08184c587e2c3d166952c040c27157e01ff01b1c4959337e0316b931aa8205455f9ef0186d198aab5e030cb30b598582c42d1f701853cadc063f0e0847053d879ecee9e1747062a90df3f603177b3bab6ec061ae209710ee89d1d3d6030c010f2487e4410a20c51045b85d5c15220c710f7d827ec14f61e7b06638339c2e8e2e292a80822d42d6a0845043c83013aa0347531b4d6540611b61edb04c58292c18964392fc80d9dd48001b90184d2b4803b20359a32f1166406138a4aa2f480c2acc192e6632e480c28eca4360b1325c297ca3a2031ea304e66440613620b6d2b9b96abb82030b7105db82ddc19ee080f0b078343c3dee4c3f05fb638063cc60bdd2be46d8062c9259670fe46580616c6587d336482f6c2dc65556fd00c20042c92099106c885ec3d40316cb0ae5b28061316084b0b5d85d6cd709d2018b24832cc1a2a0b1506bbbf0030403098b19cf7f0062e920ac904d995a4c2f5dec01b5f5ab007a80231eae600c57743bbaf4018fd9823543f91d4018615858ac1256098b0fc58292c14760adb0edd98cbb30030b8b043d7a00618021e4923ba8b8a42cfe0ce70b7387b9c14f60d7b0fbd87bec2e0e177b04b8835c415621eb11afe59ffe1802341d0fde5effe1476098b0b5d9ae1297ff09370ffb8eb8412b60b5b0fad8262c3f160a4b0f45857ac12364b5331e25e7fe17e20a1cacffc792415664eff045487fc417a21f951e35831d4107a52f4a77fc2acc3d6217090b6a827a418ea173d347a5abfe18021e490559822a42e1216d5263485e2418ea0c090ef982fcc1a4209aca27fc5924196649411035825e4990a7db50b4c82b64f81a09ef05cf82c7c12aa0a9522a08306c1436091b04c582e2c14960c2b057585aec19d61f5b2cbf87f242be21ddd0592826f43f266074acbfc32cc3c121e3d0632905141379617f847c87b14e17e0a6f203f82794163e467f29b7876fa8cff5e530be89fdd473120b6d0f7d827ec2bf61dfb24fe829ec3cf60d7b05bd8791c2d8e1de7044b85d1c138e16070513883f4e37e5724a03fd5d5c14da166d24fe876fc507e5e530be89fdd43df609fb0afd877ec14f61e7b06bd82dec3c8e16c70ef38225c2e8e09c70b038289c41fa78bf38df902fc163d71bf860087ef415661795063a979ac2eb21f590fa08300c3d1a4cbf289f87fc42f8a16a50bc48794c3c660c330f3085dcc3e160bc2a65fc79241152417704ea8238cdc6178bfaf7a95c94173e543f058f5c2fe91ea505329b78a0fa817f1e490b5c958fc173e57570536859b493fa1dbf141f85f443df609fb0efd829ec3cf60b7b0f2385b1c112e1747051382f1441fa513f045485b542e120c75052a931a2a27f0ab3062a831d415aa1ed50fbc85dcc11c6306aab1fc2694a6de60f7211f82efc2cfe16ff311f9cd7c85f9623f8f2e8313a847f543f0bbf876fcd87f084f261fc32443cba7bfcaa1fc7ef419660ab305b69837c3d26099304fe829fca2de17d106a79cd7cee161e5d23548e624ccea09fb0afd829ec3cf60d7b06638361c2e8e1607058b9692c18920b33050482ad42b6a0c05068287de410c60b0504d89237c15c60913051d878ec1276098b0fc58212c11960c2b0b9585aec17561e1b37be91b1ca9be17d506aa82d54510e1fb30fc994102a9bf16490b9a85a543d2a1fc9157d823a291bf0c010f2287984b1e160dfbeaf9cd7c3f1e5d950bf08784418f6097b33afc29ec1af61efb04c382d1c128e5352b9afd530419220c7b17ae98dbafabf7f751cc487bec13f615fb0efd829ec3cf60d7b05bd87fec1a0e16870f2385e9c3ece089704cb82a1c1b0e174706d387a5c3e4e0a27107e87924156617d128cf87e3ca0be1f35052a831542ee608a90f5885cf4f9a2485f3f4485f8cb1e1) (ReplayFast.packedGroup 6 0x1e0d0be894fd3daa344a90b268226c13160c2b4f086d546100216490bde87a441b220b9105cb8295c2dae1dd7069b87cdc156e16010580ab9442ec2164d054d87a6c3f160a4b0f1d85eac2e261f030fdc9995412adae518b0ea1245b2221ec50659a81441476163b0f1d8262c17161f8b0f3585aec3f7617bb054d9ae143f1a15e90f1a834343f2e1637050aa11443f66163d0f5e82774186e398905b687bec3bf60a7b05bd85e9c3ece08970513883f5f0a184518aee905e3f0a30ab3045e87fcc2c7a293f0bb9af60416ae0ae304d8821b43e7a09d52670681462f7a171305898fd7c10c60c63058187c0c15c60c370be8858dc19660b6d2f29ad64411360c9b0f4d8262c17160a4b0b2d8236c2d760ceb0bd597ca43f6652030af4878d43fe6163d05ab87e5c3d7ad711050a919fc1a1a1f57054e87bb41649b5918600832cc3f1a164d0686baa4413620ab10f5882d5c3e825a330fd985aec3d7609bb04c582e2c3f160d4b0475825ac2ed6b69105de87b755d2216190fcb6ba4618025aaf29fa82c84cef9b6918af4830d43c6a5aaf0af083214cefa16d90bac877142c4a1f56f548c30043c9216710f7d827ec2bf60a7b0f3d835ec1a0e17a70f138369c2c0e369b0436828f43d7a1edd04d687e5c3c1a0a15059083484cefa16e90bc4612462f7a0cb304ad82d6c2eb67a6b04c587e2c10961637061b85aec17560a9b049d87e342e260b1306868318c3e066b97057187ecc16ae1ff30462b5c463f7a08bd05b69fdd42fa209b10601859c43df60a7b066385e9c3ece086d0f9e827543c8a0ad90f1c876e412adc3118400859242f7aae114cc0be44413ba7a6b150f833d5d8021ebd04c885e44c2ae1e2d04a19555c10b5f911d088ac445d221d9118bf4ba805f401e9118bde832cc11b616bb0fdda8e036223098b051d85c4c11f29600d088ce2eca891c111bf699d3d4bca6756adf08c2714158a15aecf08cc7ac460dee11a5608c7ab5c230cb30b5987dcc2bbaaea178708817cbab2171305898218c12c60ae37a08a7f85f822aaa16508cc7ac2b6e162b0495828543f160a4b056d876eca4064686fe08c5d84c0b231eb0adb858ac11221f8b2d75831dbe8230c010fde87c6419321e570fdb82f3c3e5e162f0f6285f444ed60b47053d8341c6d36a0110bb08223c1122430f0ba7680462fa2276b0ba3879ec13f65aaf049767f86100217bd4470857a4186a31eb0615828ac2c56092b04c582e2c3f160a4b0455823ac1136095b0b7585e2c2ed60adb34a9876ec50e21ebd047e9480cbf261761051e858741a3a1e1d0fc18350c3f1a0c65047a827d42bda1dc505c0976043e42c6e17f70bdb843bbe083f3c3a87ebc15de16df066f8e2342d8a17d12829826c49b0e3a46ff70c30043f7a17750fba878fc3dde0d3f0462a4403edc38ae10bff835bc2c9e44750b629451b8dc30c010f2487e4414a20a370bab878dc118a0b6d3d7d62b87ce421ec57e708353c3ede0c1f0b4f8597d05c30a1534207f38719c284e10f8f8313c3bde1f9f7270879bb19c3179f0af785c7c2cde084f7270c2f94cffe0a39100661386b55e0b6d0f7d9fa2414f609b1049385e9ccd5588e1b8de90e5be1c308010b2485ef43d22099105c885e44172e0a570b6b8775c1a6e1f37055b8580416028e01061bae5841476163b0f1d824ec13160b8b0fc58212c16d60aeb046d833ac16960a9b0bad823f4177a1ebd068e878742bd217e9061a858dc149a1f8d0fcbb12042ec215e10af6828543b8a35f321c082d5c3eae08c5233f6e5861966171305898218c15e608f304b182b8d50c2098b06a5826ac11d6089b04ad9cb9c3d7a15e90bf4830d43f2e0a150f6285f4584c20cdb0b6d82e2c109616eb0fb5834743c3a1637052687e342ec215e10af6919fc3eae0b2521c087ae418ca1dc4e130c79242f7a08bd047e8a1c412860d430bb0857842c6e1f8d0edc96abc16da08f50b4c827eccefa1e7b04148369c2ece0c3d04d66a1863c9217bd05598236c2d7608fd290182c343f060b570b1b823151b4215e9584087e5c3df609fb0afd877ec142a17d104d882db414f61e7b06bd82dec18f60d070b4385b1c112e0997353e85fec1b4e160705139765441fa15d5233f9414c18ea0bc5062a99e1c11526aff24e3636863c9208bd05de95ca41ab60b5b0bb082e2c3f160ceb054d85f4413620b6d3fba87e34d8fa1671047a857b413f61e7b06d385d9c135a0c3d05349200c1a0a76b50fab6ba87ad420b97052b85b5c3baecaa0eb50c32cc40be5d590b8982c4c11e6096379508262c185631eb5550dc6f55101caa18f48834dd4941f2a184008226c18b672e705f68c7ac13ea0a2b0b15824ac17161f8b05258796c1076178b056d876ec1702287106509106b4943a7410af4877a417d20c357390b7484156e3f2f18f58817c18560a2b0b15824ac13160b8b0fc58292c1136095b04158796c1076178b056d876ec50e21ebd220d96034b545e7218fde82acc1b461f3756008fcbc63d6205f0615858ac1256171304c587e2c1496089b056d876ec3d8a2871290185d84c555dd218400859242f7a882174108c7ac132217910fcba3804142a0c375c108262c11b616bb047e87e0c2c6e0b6d5b10858ec3c76093b05c587e2c10960a5b054d85d6c3fda1ebd0fc987d5dc882089d052687b142ec2467edb10c79242f7a0cb30b8982c4c69d6086304799480c12861fed05ab87b142fa25395052d826c43df609fb0afd82e2c14f61e7b06bd8326c1ab60c7b353e8369c2c0e1f8d722087af4bb2a15d5047a82824147a17893955972d370430a3b290d8258c2e25e82186158bbac1316d440c410c20043de2c7c11f978c7ac40be0c2b0515858ac1256098b05c587e2c1496089b0f2d820ec2f160adb0edd8a1c488360ac1168b71f06100216490bde826442f221601058087e5d1c020a15061ba4b041412e6c10b8982c4c3d8ab1c1044d8326c3d36098b05c58292c3f960aeb046d85aec2f9617ab0684823f4a4060bf106a182d5c2c6e17a529ca820943b72))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbd0b0cb26257d1285898f8c8226419321f2f0b178233ce05e092ee4c4c2acc117e0abf0adf878fc3dde0d3f7f7097d5c2fc668c90f7d6fa263f7a0ab34378b3a25de02f888e744c7ef415661e9306c985dfc183e16ff2fab827ec3cf609c731ca85a7d35132307040085ef412b60d5b05adb6c2413160b8b0fc587a2c16d60aeb046d832ac19d60a9b047e97e4c161a1f8d0f6087e4c17021625065082a843b8a0ad306327e22691ea50536444859fc2bdea88984d8a642391135aaf1cdf877bc19627cd324a087c8c19ce0ae715028e23414f61e7b04998dfe4401a1fc70403828e46c39b7098f278593c2f1e0d4f05478223c109e0c1560888313bb61317bd04ad82d6c13161f8b046d82a6c590208fce984c2244189e084f0f278593c2f1e0d4f05478223cf72a0c15063d950ccb7798d0985ee8798c798e0bbcea84c20042c92bdf15bf8b9824136e900904c885e45ec1199098f249414ce0a60c7104548274413aa81090fc398b6414f617e331c36042618027a4124a087c8c15461ee7321987dec2c726ca4fb04c277419ea248d1663878b3cc130a157d048295c176e9008fd04ec02564128a090448a48243bae0cf748046282612ae087748046c8263d221797480464826180216194e04a40241a6e1f37055bbd02416ad9c0986008203c2c1e0d0f053bbd026f9a670212829925043e460aa3067387b9c14f61f7b047d8321c3f0e08670bbd99d4c5f0e6432d804c5b5c16ee90098bdea7fc43b7a792505ad823f43f160b0d1d0f67fc61966243f0b1e85f743f6646d305de6dfc618021e4906a082d0415e216f10f0785c3c2cee0c77060a856dc112216190bc48301c3c0e0a7b05bd8339c148e4941103587964e501bdf1fc78ad7c41476093b04c58212c2eb6e910faf8c22442b6db5f1840085ef419669af1203887ecccd9216bb0f098262c12860d4b044d8256d85e21f8d052682ef43b7a1ec10eeeb5bc383e30bcf05af8777c107e16df066f87ebc15de0c1505b685f4413627b66eb78c20042bc21701121f69bc616da7596e378c368c908d86f18bff9451c1addbaf1860a91a1c2b6d9af1f9788262c12b61ddb5780876f3e5e317bd046d87eec11fa16e3744068bc7e3825394e178c7a44172e0a570b6b8775c1a6e1f37055b82d5c12ae0c370b1b830541362c1112a199c82453227b94fc78c32cda962d0f10f0982d8ccd920bdb060582e2c1ab61dbce878c32cc1476093b04c58212c2d76175b0fd98302c3b799f718400859242f7a0cb3561885d4dcb620c810f48826441b220b910bc882e5c14ae16d70eeb834dc3e6e0ab70b0082c041692bc717a5885ef4196616b30fb9a3804186e91710b8982c4c19e609630f21823f411b60cdb04c582e2c1a96089b04ad9cb9c12d6083b045d87af42fd20c350b6987c74149a8fb10af1645c62f7a0ab3051d878ec1276098b0fc58212c3cd608db054d85d6c11fa1e4305a185d0c149a16850b1b85d8416ae15dd0f5e82ef4147a15e905b682b1415a63481066b87bec15aa0a7b044b883f42ee617e329646f1c62f7a087d52388318c2e26163b049d82e2c109617bb0badaf20508a1a4718bde832cd6f621713058985c0c10161fb30b5d87aec13160b8b06a58226c12b6096b041d822ec3f1a164d0b6987c743b7a15e30bf4830d51f630c850b6c857836f6317bd0659828ec2c761e3b049d8262c17161f8b042582aac3cd616bb0be58296c16960bab054d85d6c3f660c0b149f876f42fd21ef50fc685934163a0cd30af0830e43b72088305cc82fc41039e5b184008592419669e3105b885dc43ee208f1067885e5c176e0b77067b8203c2c1e0d0f0f0085c041a9208c96698857a42fd20c350f1a826dc142ad8b16658aeac4f4d63f5f051d8262c2d761fb306058e343756315f75558878ec462a92b0d558c32cc2e260b130b318202c8a92701ac958c58ec17160a5b0f7a85934103a17610429879dc3d8a467f05fb732c62f7a0cb37a58f52c5c9620b12ea58c5ef5a1020cb2f258c28ec131608db0b5d823f43ea61fb2ec58c32cc2d66ac815198828ec2c761e3b04c582e2c3f1608cb0fd5879ac11b61f4b0655859ac19d60a5b05a582ead6e620bdd3e606dcc611a292810bde832cc11fa1e4305a185d0c3f1a0a4d0af08577487021fed0edc823ccda4215f927ab826142ef1a3318bde85c4c16261e6306318790c11fa08db04c5ae0839a6317bd0659ac4c42e260b133e948202c3c86993106318258c11fa2d153973664c619661fb3203885aec2cc6098b380d6c4c619660a3b049d8262c109616bb0bad82ef43b7a0c0b15c3678c79462e631051d824ec40be098b0425952a4b5523faaf318c5ef42e260b133e948790d554238bb0b318258cc2ae1dbce518c5ef419661de918f58fcbc2c56092b04058790c3f160a4b169f82b6c3b7636fb0b896b0c6100217bd0576b49058622087d050187bd56aa2ec0176a885d8529a2171305898218c18c60b030b3187c0c15c6aaa10af4830d463d60c2b0515858acaa66098b05c587e2dfdc2089b062d85aac2dd6178b34a987e342d420b810fec82b04103a171d0632b284573a2bdd132938777c107e78750fd782bbc2dbe0cdf04e29414cbeadbdd18f2482acd73a2eed1066e85b743e5e08ff04bfa23842fa20b6d0f62857a42d5a5b892d576e74618021e490f20825043f220851052887e04146e1e37447082db43d8a16710af4827ecf5f61e7b0f1387833dda3f4110400a23842bd20c350f1a8c7ac18560a2b0b15954cc13160b8b0fc5bfb8411d6089b062d8256c2d5616eb0bc59a54c3f1abe110b5082e043fb20ac1040e82c942e3a0c655268877bc3e3e1f9f0627a0b843cdd94d1851dbb844dcb1a4d1840085ef41966171305898218c18c60b030f8188c1c2bd20c350f1a8c7ac18560a2b0b15954cc13160b8b0fc5823ac11360c5b0b5585bac1076178b34a987e342bc616a10b0582e043fb21ebd046082b043dba081d059285c7418cac3510bcf857bc2e3e166f41708213b86a3398904fd879ec3c4e) (ReplayFast.packedGroup 6 0xe4190bb0bf065f7d2db090b8982c4c177a0cf36df47f0662f7a0cb327d6876f42c7a7bff0b8985c0c18c6164d0fd991ac41135e419cc0c8255c13ca1f970fab858ddb0331619600c660662d8a50532673858db903308010b24aafa42ee21f710678827242b928018e00cc7b148cfd8019a25bb5fa5f7d20b130bde98c1411fa1e4372208262c12b6c900ebf4fefa42e26166306319486c8d626e1afdf4c28ed9402093aedf4c5ef4d75a99811d506afa62c920cb340b4bb7a42eba1f5d1d7095e4c12b6175b04c58212c2cb6093b2fc182c4bdbd316490bde832cdc2d217616eb4858541a2a0b150f6b85ddc3b9e095f0f6f8577c2fbe17490564826cc131eaee925a9827843d160c4b75b48262c14960a3b0f6d85c4c11fa0b0d3b606bba62f7a17af5eb49bbd43d160c4b04c58292c14761edb0b89823f4161a76c1046f85ef41566098f75b482784ddea08e10bd787a2c1b160c4b04c582e2c149616cb060d8226c12b61ddb051d8332c10561e5b0f6d82ef42e260b130b62823f43dba0adf043182d8c15c609430f7187e0ced461f8d0677919ec1a12d901047a859448a82161f63b4858e43b622abf2fea825e410e61e53042a8211c3cf6e900e3b4c3004cffe298106bc87d04a8820846f5b4ef5a42f5e4b530f70826e43d16098b0ba5829ac3bb60a3b04688ab242e25bd698b0ca0203bad308010bde832cd20d229071c5d82ef43b7a6e590b8982c4cfa520cf30b05924a4128699810fd987e342d761ec104c582e0419421ded0b76b2403c2d316490659ad9a4c0b181698bde821f594d24fad1d7082ef43b7a16490659999a56cd31615068a82c543dae17770ee78257c3dbe15df0bef85d24159209b32951729a6196617616e348585413bebc6955509f4a4f4d63c9f106f8cb7b78d316632899771a62c920cb378348598c2e260a3b049d8262c10961e8b0bad92d4c75c28869372c83454162a1ed70bbb8773c3dbebba8c434c257ceeb1f069f0348257c3e7e9069b7abaaa83c0d38ba9051d824ec1316084b0f4585d6c96a63ae105de876f5cf521ed70bbb8773c3dbea7a8f3d4d1f4d5541a7a98b24832cc1a2a0b155dd4c577c2fbe17490564826cd320217aec5d4c5ef42e260b131faf8218c18c6170374d4bd6a555420d5d060785cbd935215e50f728279497fdf5a98bbb8773c3dbe15df0bef8237d935209e504c78587c2c321ec569147a6a63dae0b375550726a6100216490659b6aa555420d15058a8577c2fbe1749056485ebc11be16c5255187a2c13160bcb044d8256c3f1a1dbd6c80878757202521b0f4f82b04b235daa98b24832cc16ba175d0fae8eb8412b60d5b04c582e2c2cb608db052d9fe0b0553164906598774d5e520d5d05ae85d743eba0b37060785cbc13be1f3f0f7f877fc3d7a095b06ad85d6c13160b8b04258596c11b60a5b049d9810c128a0d450ba282fbc12de0c152a19923d43efea88904488293b5e5316490659a60a42c2a1e15048a83454162a0ad70f6b835dc2eee1dcf04af87b7c2bbe17df0ba482b24136608f9719474ca62bd217e9404078ca6131e17bd050abb0a42bd217e9059a87b15010217af5114be8a50252d12958948237de4521ef50bb099d242c9a3d690b8987a6c13161f03052587a2c2f566e80d894d08a47ebdd1298bdea98a411fa42296f1482c4b02531edb4a808292cbb25de298bde82c341a862a1f044d87a6c13160a4b0f4585eacc71217b8d314c2d8dd452da290b897e8a63bb6e0810bed768a6147655933ca47a8a62f7a08fd2c3e994cc11b5f229c9148587da453467f056f648a6173208530b12688a611d60ceb04c582e2c3d160dab064dbfc03d853d4290f62858657e0217af0ba29b64ba8531f450b9a8306c2c36098b0fc587a2c11b60a9b3cc9660a62f7a9f7104a283514168a17450fa282cd4106a163558a4821f5f79216d704eb82ddc3eee0bcf05af8777c107e1faf05778305549920d8f066f85b7c2c32a2f0fde4e772412ae0877063782dbc3ede0d5706b7831dc2e9ea4c90647859bc142a16190f37a91248cfe8ac90ed767727ce920a157864858741122161962e4a872416e20b97526491a1b8b930c010fde82dd43eea1dd7067b87bbd49921e3f069fb262416da5f570be88238cc9f5a1c9cba4b3b243d220d370f9b82adc16ae70215444858db9d93a4c953c487ef4156686f14a64be2243d260d930bbf85bfc731209fb0f3d8271cc72a169f4564c7bd41002630511838214c12b60d5b05ad8262c17161f8b0f45833ac15367e230fc685a847cca16c1056082c9329931fbd637882acb49930af505318f27dbe92834905de76326460e09dd04ad8356c13160b8b7ba47c32618021fbd0f8c8226419321e570fdb87cbc119e08917b8077d2612b60d5b1aaf8262c171617dd7ba4c266c10b60bcd0b1665d262f2e9c08f3a4c223c2f1e15b77ea482bd43f2e1e4f0b278353c151e09b7042b83054a86648f50627aa2242ec25ed70b2660d2617ba2f5efea4c30543c921e4f0b278353c151e08570427950cc91ead30928298e6fd4a9385490b589a9230a930c010f24832c42d6208a944a485964735a8108c4a4d361dc292437cd8a4f54243ee6c649772478526170a0d85053c8311cc5b20d7b05458309cf891ee49db24a39243f5ed248c724c22441b1ed248db24f492413ae1f7760f879926180285890fde719262f7a0bdd190f82ef412b60b5b04c587e2c11b60a9b047e8250c543dd2498bde85875c712f44905ee82ef412b60b5b04c587e2c11b60a9b047e82c34543df449c824a9125ebe2d30904488215b48930c6f06ab831dc2e9e166f0647856bc3cde5d950be88586413620b6d25fe831eb2093b3894bc4831bc16de1f6f06ab835bc18ee174f0b378323c3cde0a150b0c919fd35121daecbc4e9e2575e2bd88d3c4c30043c921e4104a087e4410a20a51045b87adc146e1e37060aa9bc367130b710bcbaf62410ede389840085924132217914684b0bc37b13b709050ab5624176e0cf704078583c1a1e667b4e04756261802)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dbef2bcf65e5dcf2c579e53c87e3df2f3165d062e9a013b2f317bd653c87e3c3dee161904eea5345d80217c33e69827bdbcf231eb1cbf830ac10868200ef3cc8c1dd2726f32f73cd8dad94f21f8f0f7b85864678a0c493bf585f0d9071a679f93c859b41ac6ca790f7b9d89529a2536f749cbe4e394f3de190be1beee3e4f3bc797e3cb09e413de1dbf608882efb84f31e6d7ddca51e3f8f317c34e3c6f1e7c8f2cc794e3ce51e43b7e6d3305df731e728f2f879743c87d5413c693b8ca3cc79b5bc31e4798be1b61e414dafbb97c3cc76fc16da0bbeec3cf9ee50f72e879865987e3c3b7e0bbf0f7b85864fda6b1b92f298e62482a67db5058f82e7c2dca44ff18f5830ac1256098b052582eec3b76ce590fd979ee63eaa09e349dca1ee63cdafbb9b9608236c19b60adb04c582e2c3f161f9b062d825ac2c56f718c9dcc76fc177e1ef73f69ac6e4bca641533eda82c7c173e163d054a85b9419a6f6b90685a62e463d5e5b985c6be2e414da166d535c8b8a4cb2616e706bd85c1d1371c9b98f0487f23137309c51b4dba00363731f870623829ec1af60c7b0683857ed6cb1feb98600b6ae43f79deb98fde83234151a0c035b5c8beac19cdf6b98b1e9badb6d730c010fde83034101a3f0cd35cc5b141522b4b91c3f8befc547ddab9bf699794ce9eab2b904bc83034101a2622d95cc30043f7a7ed32f299d3d41af29cb90f6683234151a3646ce5cc7c9ca8ea0d7b050c857ecceadf4b98afd9235b6973387f17df8fd3daa02c4b8d25cc320c2fe9c4b986b887ac47c7df8b98f51a89651172a438cc5ce60041455e8b984cd8216c179ae738c45cc32ccd7d6b639749c9b96413ba0bbd04ad85d6c1316084b0f4587f2c1856165b046d85aec3f7615cb0fd9b38e58e71e7398bde8580d5c71c7398b2485ef53fe2f93906b18298c2d8a08fd0fc19ef4defb240f905aa87f2414120d092d519ecd43e420a9123a9bd4e43cba0a8f1eef93214785df539ca9c90d04d11a0c48ca9cc2a3c3d1e0c4f3200b54046525f9398bde982d41a26f63924947a4e62f7a0cb30b5982f743cc632df05de982d412b60d5b04c582e2c133608db042d82f3411faae398481858b39c736f3304f19874bec7309036c646d8e6100216490bb887dc419e278410659826dc3cbaec3934ca9dd9413ba1e7705dea10e412b64e370ff68262c3bea1f930b2d85aecfe021fb30b1e903e3d8732111051187f0c11b6098b04ad82ef43b7a0bdd2f99690e75072d6590afb610e618b60a5b04c582e2c2d760d5b35c26a0e78072a038e41cc30041af209790b2c879643cc264810fa0680e6b72eaaa0e01ce39642d228fd8ffecc301c3c0e0a7b05bd831ec19ce0a47386063f6615da97d8fbecc2354e789b7d98b24955843f9197d98b24832cd29a289592dbc88444932ab4d90b6288c1c12b60d5b04c582e2c3d1608cb061585cac16d6165b0fed85aec3f760b2b067582c6c14b60bdb0bddb2b65b3b21e3d0b1e87f243f6616950af8a59643f266218ececc59242f7af6d90f4a87e4c73be7f0106218290d83b21fc90af89886383b308013a1d903a481f20b810f04877c43b8a0a1d0fe083493edb308010b2485ef419661fb32d428580d2cb28659068987f243be2080b0f0599b6b95b316490bde832cc3bba15dd0fe48abec3f666f332d4282354e78a47530b0190d041a266c056d2c98dac5a09b4d98400859242f7a0cb372acb356412b60d5b05ad85d6c3eb6098b05c587e2c10960a4b0f458232c18560aab05b582bac2cb61fbb0fa582cac19d617eb058d8296c17b617bb0af58572c12369d590fe49119d6c02787b3fbc858c416d20b81348dbf5647b7615dd0fd996a14e78a160306818780cdc6e4a7afeacc20043d821dc10438675663bba96592fbc96a139ab31dbd05de97ca43bba15dd114f8bbfbcab316bb0edd8262c1496174b0b658256c12561dbd05de877756c018959bd1988c1c12b60d5b1ffd8262c17164995061582dac11b61fbb0595859ac19d6a658e72cc5775ecb18e59eb2c8213becb31f9328596d9666d3648d6eb2cc5b14986596598eee857c50cb1a659ac3299894f04986598bde8240c3c060a1ced2cc32cc2bc61e0b0405823a481d20b30f92cc2c9c194e0a7b0fbd831ecf0ada2598b24857a43bd20be90548b61643f920c2b04c58256c1476945904e2b916550b19459aa92b916613ba1ebd121f8798cc16a339edc2cc214c1649d85984db82714cd420bf6d42cfe404109dc85991839c6f4d7d638bb5440741662c920cb30b0a87854122a0d15058a87b5c1aee09cf0ee78797c2bbe0bdf0bef85d24159209b34acc827155732166d0f369664c11be175f060a930cb57330c1569cc85f0c3d46de190baf74e673b3215e904c798d5501021e5d19e2825e4171a5062cecce3664171ade19326ab3c631b33175f054882b7ccd42098ecaccc5fa412da0c1574ccae6642d22098edcccc5d7cc9aade18ccccc248dbc31e999eb4c85d7c3d46098f0f2e9a654eeca161f0b62ae404c6d61e9f062485b9414121735060d8262c15d60ba50fd282b64c301d699840082e35bc3217c304919cb042c463587046d8336c3db60a31060a8262c17160a4b0b658306c11360c5b04ad82cec2dd60c4b0b9a876f57c326ef5056f859442d8ab9010f4f85b94131e161f0629afc6417021f210f50878c41b4209a10532833bc109a1753047ab1da43c720be3155f825e43ca654b4df8cc200413ea09c10426878741039cf19ac5b85864131df719840085924c60a15e90ef482fa4186ac119488ca74643f920b710bb8833c42f2e0bb705bb8203c2c1e0d0f04db83054138a08912160857dce4ce0bf6ce8cc20042c921e9104c8836441722179105cb8295c2dae0d370f9b82adcb482665504e2858dd12320c3704ee9ba831233c1113a7a82d5cfdaa0978c88cc59243bae0cf70fe4704662c920957043b87f237c336ef50438778662c9282a90572824d41a6a1fd5051ab20643d221dc905e482e5c14ae16d70eeb834dc3e6e0ab70659912dc186e) (ReplayFast.packedGroup 6 0x16193bacb3494460e095b06ad8262c1716099b0fa58216d5a4a0cf505e696f4b5a4b4a670517734962c92094911838256c16b6098b0fc58232c3cd60b4b05d582a6c2bc2e1250b89859343c5efc25309987d3d82220cf50517784962f861e2f0698b3894145e0cf56c648304c2d0a7cd30fa773897822274f52f299fdd43e9e7db5386b832134c4b1e4904a2835143e9e5053247a950cd5112a5496512c204c117a097106388e6fc13a208ed3180a0423844b7f7524a092c13f84bf37906596f097dc0a082eee12c29b42cda1e6d0f17828bc105ef425854899dd4182a8b78ca12c5ae42e8ae8250f36820bdb04a0c910f8776097f18a0a150f877a0963e1e99c50572828d42bca1ee504f285b3c199e4fa704178348cf2a671bd59bc827842c920cb33e229dd641626171372e28256c1ab6098b05c587f2c1336165b0b5d87d2c10b60a5b0b9d87ecc18a6160b040582f353b8a6d9704ee833d43c5a0a1d055496f4b3b8b1649252287be412921ddd055483424143a178d06ce797162c921dbd05de949b53fe274e704d487be3338b8b85050a8348c105eb4c50bb09e74c8c6e0baac8e2c293c191e168f252087a3c131e09b705c787e5c2e8af6c505d893c2cbe3df6c58b24825b4be3e0c230f118e5ac2c2608db066d82b6c13160b8b0fc58256c17761f2b0f8d8796c2c56c2c50eeeb26e53989c2c584de858f480e21e950fc987bcb398b16490eee857743f924071066993b53698bbe057c628323c987e1e6ed262e72e4bca67f752fbe7e3162e8af0c56c62f23143cba094ef462c5d6c90427f78e462c253cf7fa0afef862fd61411f2c94561a2b65154e8abf450fcb9eff42c6dbf45f7a282e3cf7fa093ef7a2edd15ee8a31eb3459ab003ee8bc10104db6dd17ce8a430b22fd857dbce8b567b042769d163cba4905388282e3ce4aa94d10b15824ac3d8a1f8b052582b6c3b76396b23cb8313de70a084ee1a2f65157a8a4905208d6f516100295450b4098c1472d61ec535f5830dc3edab3850b1b655171b0a093f261f82e3b8a8bdef958fc8e5abf28b1e5d278590d5bb28b098f0f2e9eff415bda945be5b8e5ab928b08010bde8360412320d190b8c8315c3b6e09cf048087c041afa87857b22827943e1e0ccf0f2ea4e13ec8b1f0f0f2ea4e14199ecb850b24832cdd402230745c29335c12b60d5b05ad8262c17161f8b061582bac2e36165b0b5d87eec3e960ceb05a582eac2b721de17bc285f543d2a1695157d87ecc3f92e045068585e94182616cf0f86adbe4cc220d9d0504825a41092787b0f78b632413da0924f022c5d4c19a636430b6799844ecfa20fd0f998245c14f60d0721a09768bef0b1649065985cd42c4a0a250fc9857c5e80187858bf4834d463d60c2b04c58352c13566d80e5c2c5f0d170b71bd0edc7ce162edab385bfba8e705b3099385b4ca967b473820ce70b73829ec1af60c070b8395653db0b1e9f04c793e9c2c3d8d85a785b2163eb0b0a6d0b36a0c158b0995858ee685734101adeb8e2c2ee6159ff2623f2a596e616d87ed985e34282b1413627f754e5c85f44d8fa4e530b38945bc93fa1efb04fd877ec14f61e7b05bd87fec2d0e17a70fb38225c132e0d8706d387a5c144e20fd478271a163c920ab30f6285f44feea5e534e5c9594ca2de398924fe87de43df609fb0efd829ec3cf60b7b0ffd85a1c178e17a70fb38225c132e0d870ba38369c144e20fd584287cd418aa0a550bca822a42ee6519f0f5885cf413d20c89242f9fa23610b0c010f2482acc18ea5e6b265f9edbc1052513f0bac82f543e821f0b0445b9be31e0b0ab36d8287cd42baa0ad5265f85dcca33e083d0f298238c2fe5db058f2482acc18ea0c55052a85e541152177328cf85cf42fc609d3064570c165a2a396ac182ce70419ce16e70f73829ec1af61f7b0f7d85c1c2ef6bbf8da82c352c135608eb6afc9bdf34a0b0c350f1a85af463d60c2b0515858ac13160b8b0fc58352c135608eb068d8316c2dd6178b056d9bdf52bf299f8df02c293c3cba7bfd0fbf7b8162d720c150f51b6fe5acb29604db02f8de41a8a0ceecb02c5b15500a0a6d4202b5014d11aaa057202af5e53009ea0599e2b20e3540b17bd06598224c15260bb30bd9832dc121e0b7f04a7af5e414921ef104ee87fb418b60a5b04c582e2c18560d5b15cf750163cba094f7202c7e5c149e098f43fc610161a8a176d0ef7ad3e4189d980586248a7f59071a8058b24a80142f920ad771bc835148ea68ff90677680172ff21f7f057f8b2ec3f2ed7f906a291d4d1ff20a8ee7fcc59b42cfd8ff9a6429e9044f0abbf8ebfccb2ed0ff197f98f2491d4ca0a6f4f95d8061fe6171e1f0f72dc6efe66d367756edfcc79242c52cbf90f2e8593b97f3164f0576827142c32e3f90bb6823fbc7f30c010fde8d08456421f41063d829ec3f0e0b2736ab8fe0412f215cd0ee199ffbabf31db94afcc20042f7a1eb90550877643bc208fd0560ae16333f367f70edc90f04184a0825557c8287363f308db056d87b6c13161f8b052585b2c2c560c4b39e477be6eb7a60571a7d7bbe62c92cc01065973be6f76a08fcc77cc57346e82deb8db7cc7a74153a16090f8679be6156247fcd37cc5b2c3b96098b05258236c2d760d3b23cb7abe6173279fed57ce92e42f79caf98558822246515f2f9bed887ac41562378b22659eec345f31efb06038d2043b6a0c48de7cc7b14b55ddcf98fde85964106216790682878e4e591f4f985dab540369f308150b0ca1de48ea6a8f917149864c119a1ee7063c87dec6602fb00d47cd3214f4821f870423829ec3cf60c7b0b7d8331c19f644570ba682535def216591b087bde618021f410b1c832c416c2243506389b8045cf20b090bc29d8030ef333c51a2c9e9047ab27e80cdbcdeb55bc31eb798ba482b241366bd68c5bcc2715fd71f3798579acde6bab26d9704b18ae13c6f3095f682c68de63cda9998e1bceb5e51af247850fc76f5e6868277650b838b1349281ad7984e2a99e5eaf18d798f36b29e3eaf3e5790b36879b4b6ce)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4d57a6aeb2943f19b4d5e82a830fba9ab1e490559b81542d728f554eaa87c54112a0b7718f5830ac2c56092b04c587e2c14960a3b056d876ec3d8a396b56008fcbce2d616df066f82b8c15de09b1250163d563c920ab3066e85b74101e31eb0615858ac1256098b0fc58292c14760adb0edd87b1472d6ac010b899c5ac11fe097f043185fbc16da17d10b5696e24a7299d55e4aa87adc1a1e170f06a78c7ac1856162b04c587e2c13560a3b0bc582b6c72d6ac010b89912ccc712b854e4aac30043c92985518f5830ac2c56092b04c587e2c149609ab051d85e2c15b61dbb1cb5ab0047e5e171338b582b8c10c644b30bb098e24fa6682550fc88214418a208370bab878dc118a32930f7d827ec14f61e7b066385d1c4f0d8255e508ae1543f1e084f062782a3df18a17d10462826c42d6a1fe505f29b1f41a0a168f0f4785a656a09b855a18587975f2f1985585b885e5c2c1e09b7050aa4154171ad0558648be31320abdba50f7b78157af2a0b710bcb82ddc101e160f0687a7e5610ee09b7040a82245cb72ad7951bc87bdbaf2b1e4918f5858ac3f160adb56ca8275c3eee1ddf041f828a43f5e0d8f040a827141122bd950be19cb043ebe1e5d0b6f82bb567c9bd95d6008337c2dbe50535e7c6b6570b2a17370507827fc2ffe164f06b782245dc0aeea50fdf61657dd4aa29523c2830043c921dd3050aafa553d2a0af10b788783c18ee09f70bc487a8c138a1e5d34466fa563d6e87a50fb767a5618021e49534a87e4410a208b70fc0830a4106ef21506ab69a57e52a082d560085f0d952a1e5d554aaf85416ddaa95cb02ad313952b087f61bc829bbe52b7d33494a879758af19295a185bb815d929a295842b856dc1a9e1e4f064787e3c182ae404f64af0de48615ac95860087ef414ea0b750bba85f5c19ee16f705af822fc157e15bf768a857a43c6a0d3518f585e3c1856162b04958262c3f160a4b04d5823ac14760adb0eddb8c5418de0891040abba94147e7a850f51b4404ef4a0b2704538329c14f60b7b0fbd8225c3c0e17170b23883f4149208b3103587bc4172676b4f18ace5ad58020b130b899c5ac15c644b30bb0bfb83da2bb51553b2b6e942f1e0c91051f6d457e82a16b9060abba94147e1ea304e2b8f94f50a161904e682c9c3e4e08a7053d835ec16f60d070afd8781c18920a49146085db41a7dbe15b22b833fbbc2b1fbd055987a4c1326d7a4e70ac245c162e0a7b06bd831ec1a0ef4b8f30ac30043c9209410fc8821443e5208b70f5b87e0418520837042bbc8563cbab21584e28586415da0c7131b587bec13f615fb19808292414f61e7b06bd85fec162e52fcfa0af2165528aeea506ab87dbc18de0b6f063b835bd3349b8158f248275c3eee0b5f0eef820fc1452e7e50fd78363db74af9450faf6805672d6357f046d82b6cf24a21db04c587e2c4ffe174b0b658256c2c5609bb2f9aad803cfcb16b9060abba943ebe1ea305488363c3cba0aed65f26af961ada9584e5f2c5b7c138a161959f2c5db5c7f1d3e584fb828fdf6c9e3e58bc7a6d9347cb0c010fde87c6411320c99054c8795c3f6e0bcf0f97832bc135e084160f2aa7942d72eea506178223c102a16193e7ba67963d461e5d215b6a7962e9e088f0b0c909bc2f860d23061787975528a4baee0f2c5d85ddca174f3ca98223c19220c2ef772c5ae5dd4a4700e772c30043f7a094506a282d142e8a1f45497287c6411320c990f2b87edc179e1f2f046785d3d6e02d2e562d291c03a5cb0c15053c64b9716cad7650bc7bf39385cb1f6d3f3a87b33f9cb1e490559b43950eca1715044a87ddc3bbe083f0fd782bbd8b4a1f5f060a830043d4638ff25199e90419621f87053d831ec3e8216591cfe6c39613eefb64e872c30043c921f910428822dc3d6e0d570babb1694106eeb0105da87a8caa0216710bb6878dbaecb0d8f53b28215d0ec9a7658637b1694698d8765cdb2bcd93f6cb087f053fa4993b6cb0b8d6f0c66d961a9e15b70f278593dbd498b65e2d2b8d93e6cb1f6f05b7831dc1adea5a4f1b2c30048f0aed6504a087adc106e0d570b0cbac03dacb0a1574b2a1595cacab2650fb7829fc3d46dfa4f2b2c22fc18de9965051f615963c920b29063b827dd32cb1ea34e327a5963eee0b5f041f830043c921fbd05598204c142ab2650b8a822543bbe0a730faf87ebc15de1e5d0f51858648bf67a411c7f928cdffb20a490fc38211c19620a7b0f3d9ec0418f60c17067e87d0419c6301ad932f899410fe92658fdfb8e93c4cbfc654e32b8e943d460b6efe32c27fcad6adbf906b76719618021fbd050ab7e9530ca0b750bba828fcf50a1eef04e6858643e4e0d7b0afd8ca4c1a7d986586008792580ca0af10b788783c18ee09f70b0c87974c6d61788e032f8e9410fe1e5d2059833fbbf4b1fbd055987ff41326170f0fb7829fc3cba5900ebd2c2855d74a8d850fb7bba950f4b0a7f0f2e87a8cb8addba585c68348dbc31eba58bb0a4e94f5a675bd053f85f0c3cba7f94c9d2fba94f949e3a5840085ef5bd4aa5a50b3a879d41aea0d010440825f410de174572d2830fde34a0c9105c779697154a0cb2d2d2e16958b4b0b8d4dbc61697334a1745053798cd5e34999a5e0d2bc6951b0a0a6ee4d2f1514720e5e06f8d2ed31415ca0bb50ff282855434b0be548e2706962ec2bea5319a829bb7d4ba9453ade77a962d72cca557527ba96171aca78d752c774c182ae6a505c6be2e5dc0a169105c779a96100217bd0659b0de42cea1e7506ba834041102097d061fa2a97594a4fd3044d82a6c13161f8b0b5d82d6c3c761dbd05de85c4c1626160b19c36b2962f865a36e652c25141a8a0935060ab2295dc0a84a55852b1297f14a09eec252c5bbdf14b48f52a19b6296a0a698a5d444b28954a921e48e452d0d54688e0b8d5852deb550551d0a5840085ef41b021e19048c83464163216570edb85eddde4b15cf0be782cbc115ef7258b57824043e02167d4a1282d3cc4aafb24c392d36046c85fb25860aaf094171aa6250f8782ec4138a) (ReplayFast.packedGroup 6 0xfa8d71f282dc4101e0d0f060abe2e3f51b087779b26ea36106e1ef7587266a36171a928cf546c2cd43f2e178f0f878263c149e088f576a64a37ce1af48d7646a5c3410de0b4f043b8255c2f5ec5a4f646c786414ae1dcf0fe7b2433e91b17450447b5236100217bd597aa823414ea16750f3a835d43efa15d705eb823dc15ee1e5f0b9f87afc1a02088104beb9693411b08010bdeacbd5b74a0919068c82c6418ae16570edb85edc139e17cf6b86c2cbdee49970d8b5cb1c33ce1b0d2f059faefd38e1bb2f504e2a8c3415ae1ed70bbb8257c3dbe17df5b02b4164160a0c155d06950cc5ef9a30d8400acbd5b21a0a810b4087a44172e1dd7069b82addb6caeea5060a85f0c1a8a0b57247a950cd741af90dd97a932153149d90dd97ab4295921a0a75788672437dd4a09b767727c43617ae08f7057b85cfc3d7ecca550ea70437fbea0b8d0f36b5835741a1e19052b82edc3b9e1fcf0b9787abd9dc9d60d8b0a85b5c16ee15cf06af8277c3fbecee4dd06e6fd41122ac0d4506826fc17fee40cc506f083414ea1dd7067b85f3c12be1f3f53b270837c81a0d5d069b8203c165e1edf0b9fa1d93581b1e910bcb8595c3dae0bd7059b85add9dc9e40dfbfaaa03416e20b970bdb85ddc15ee0c0f0587a1d93501bc7f504a78263c1002aff5054085a05b6ca72c104118588c11b6098b04ad876f5c7125f32d7faecbd5a14a09b76f527dfd63e260ab7068785abc2fbe1dff4db271fd61a5e0b3f0affaefd6baaadb64edfadf555b6c99bf5d97a831bc10de0b4f0fb7821dc12ae096f06ab85dbc18ee0d6f0bd7a9693fbeb539350fa831bc10de0b4f0ba787ebc10ee095704b7829bc2b5e0d57063b835bc2f5e0c912a60831ec12f60a7b06bd87bec2e0e369b43b2859b43cde53950b37687d618020a911a6387f8412223247238087f5c2f7e1f5f041b85d7c3f7e1ef7041787d0418f6097b053d835ec3df617071b4dac3942cda37ef05df9c8243b7db2f58fde82acc17fa17fd06d182e8c2f461fa306b982dcc3e6e08b70b078783c115e15df065f87bfc3ffe395b427a82cd59dc984f5d76aa63d571ebdb650691bba9331eb087f0f27879741922c8590be1af855e829d0f5e1baabdd416e2080f7fbaa35d532e9ff758b5c82784136e1ef7050aad3135eeba3750b5c8278469f61e8b06258262c14960c1b0f6da6dd42eee0b0f1cb5b216336ebcb7505ffb631418fdcb759cb5acdd43dbec9a4d9baf21642ebe6b810572ad31346eba5754cba70dd618021fbd05ba85dd419ee16f704af822fc137eed14c6bac59254aea0b7104e48203c121e9f94d2badbbd418960a4b0f6db65d372eb636b2340765d6cc1ac474ccbaec5d542ea0b0f04df831fddc0a176ed8bac2dc419ee1ef77702821db42eb0c010fdeab9d416ea17750b7b8257c117eed14d73ac79258cea0b2904fb831dc182a15b70f2e9d81c8d01c675fd3a87b7d5e69fa75f9b283055dc0a1fbf6aea7a9d62c928475049b82cdc3fee0c0f069785cbc13be0b3f0f9f87bfc2bfe1dff0fa485b2475c2095b04c5830ac11b676d304b78293d88eae4b51650711d6e582db64c23ac592530ea1dc9065bb644330eb17bd0659a92d416fa177d0f898224c19260a930b4985ecc2d6e090f058787abc3fbe09bf05ff87ffc18fa1e7d0ad99e6b42f86a1b50b5c8348c18fe094f050a87975f18a393b04bd967b4cc1a0d7b054f82a5c13ca20fd43928297d1b6addb50f1e87824a7a1ddb58b2497c44d81a1fc92718b56d31b6b51e10af885a548d69d5b58615828ac13160b8b0b65826ac12b6082b0f8d8796c10761fb105de9678413ba2eff34ea8578c110a17a4d0dac5dbc129e94b53306abad43c7a1dbd746294f435d6b0801455a82e058d6a098b06158aa843bba5ce1755a71ad62d96089b062d8256c10e2bf190ede7aad63ca21ddd04f896ad3156b170d4e5a8aa843bba0bbd04ad85d6c1316084b0b2d8572cf66a099cce5ac200418560a2b04c582e2c2d961e5b1e7e87ec3296b0c7f725ac5a45dc09a4b5840085ef5616a0d810f0c824641a320b190b2b876dc2f6e09cf77926c2d7f66a16150f6b835dc2eee1dcf0f2f8257c3dbe15df0befb3cd55e6be3790bd773cd6f2a676d30baf8236c13160c1b35c082b943dca09e576c27ecd61002ed3504c082dc42f2e0bb705bb833dc101e160f0687826dd7a6a83350f2ea4153066bdba5208d87bdb7a6b0877040a8774daba9ed35e51aac8d5aa6a0c15050aa1f54191dd535860087925d26a16410f2085ca50faa085706abbd75507a9e935df1aa8f95592ab815409abd75561ca1e5d751a8793c2b6ee3a4c09ac2acc3ce6e434df1ac7ef41566f435671a82f3d7029ce35d1f2ab255d46a87d50ee9a18d43c1e0c777aeab60d30c6be3a57aea94ad413ba58215bec7a8d70faaf5d5641a728d62c9209495e1aac8d614ea0bd7057b87f3c1abe173f065fbf0d63d7ee3a4de1aeb0d43ba6f5d56eeaaaf53586b1fbd0559b10d5e86b1ffd0401879cc12e6e4358b87b78541a9dc435d1f28774debaaddd5781a760d7c7caa8357dea827db506be5b96cea720d6141e95d50b277c0d61566ac95501a835cc16e670b4d01aee0557faab0e520c2b21637fabd7d505078593c142a95d53b6982b6c3f16162b22ca75f577baa15b704fb82855f7aa87d5b1829db4bf7ab0c7722ba98a948d0216c534466af5618021e490b20879042e5208577eea828541aae085741eadca95cc29fdd5d00a9d6f37bab434571d2777578a8a5e2904ee925854baae9d5537c7d756171a7953653c75757cb72c378caeac7efcd54afc64d2eac5b2c2b96098b04258abecd2c1d9d58537830559529e9d58f3182f74c16a49613f8085b2c3d96098b05c5ba2e343ab81d5576ab8e9303ab0a6d0b36879b4127e163f7a12830fb5dab08010bde857a43bd20be90bf4878d41a6ad4d50b3a879d41aea0bd7047b82bdc1abe173f065f87afc1a02088104be82e3c6802098b044dab355d9aa086f7702bd354187decd58b5cb335359ab17611e7073356142a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc90615858ac13161f8b04d585e2c15b6eded0fbe87afc1a02088105c7a87555daa0a151700879b569a9ededd4f6b1e35f3daaed50f36a8a548f0a85ed5f1687dbc3d466124c2f6c29fd9529f9edd97a85abc169e625504e29b39b53db08010bde85ae523da0919068c876e323dbaed50f36b2bb4567e1f8f7f76f1bb43d8a5e531cc487bec2bf60a7b06bd8341c2c0e57252f7a82c7d4a0a0b9ee376c5d84bb2a17b90fdc831ed72da0a7b4e76827bb95dbf0ed0546bb3b5f6da17610648b8bb6a98217b90fdc831ed72da0a7b0547a73b63df64e72f676c30043f7a0ab3597a87a4c13260d4f0648828548aae1f410ae8afdb43d8af2f93dd89fdd42cbe08095282999bbe1db1fbd0559b3db43d26099306a783244142a16cd5fb6c229d39720b7b0fda85c5c1665cf6dd97abedb4a9820c7b0bbd829ec3ef60b270f738e7041599fb6dd97abc3143b6aa4c4cdb6c30043f7a0a7505ba85dd43bae0cf70be78257c3e7e09bf76b682cd42f1eac956766859b56ad9ed6dfbd6bb4559d9a166d0bc7ad5b63cba4402eab6c7b14e411956d864882855f699a56dd97a822fc12fe45fb0b276e5b6100217bd0f6c827659df1a96d860087ef43c321f19044c8326414ae1e5705db87edc3b9e1fcf0f978210508da174f4536aa9b547ca0a6d0b36824bc2c5e088f2e02986dc2c321ec57236af3e42f2a0c5535576a9b6185e0d232137629b63b6a0bb50b5aa8f942cda092f0b17b9924fa5e437d363e828c484de0be51cb58284c3d9e0cdb0b6c82e2c12d66700f236c7924fa5e08292937611b62d72cfad05c6830543c92470104e2829e43f0e0c47053d835ec1a0e15fb1b4da8f9414da166d04b8824bc2c5e1eb133ab822a39f5b0c2f0f36bba93ef5b0c010fde825141a8a17450fa2820d42c6a95ad0f0c87c6411320c99052b8795c176e1fb70ee787f3c3e5e174f0467adc05db5a0c2f0f36a4a34102af0c8f6d6c2e3415220a7905da82055871a166d7324656b618021e4950d682d0416e2092905cb85edc2eee0af70b87831ddc35a0a91060aba9343cba15b6f0d6fc4b413eda1ad8b24832cd65eaaaad068a82c5415ae1ed706bb8273c3cbe095f0f6f85f7c2e920ac904d985ebd3e5a175f0f3683054a866808149466aab765eaa2ad0b2b85f3c165e16af05a7b70957b19a2add97ab32b414ea15d705eb85cfc3d7e086f40eaa4e33995b0c010f24acbd5215a09410f4887e4410a217970f5b8355c2eae0c15685682a459dca0a6d0b3887bec58d25500e856fc4b4106d90adcb968775c1a6e0ab704ab82d5d3e5a0c15779667cb765eafe8cf796ecbd43fae1e6d4b86923d4a86608916c5265cb7821ab2f50ee9bccb4182a0a15323a821dc3ede0c6f75c6879b5e34a0a6ef996c7ef41566ed2d0ffe879cc1a1e1f6f5e96bc4b414fdbd2d8f51b3b942cda6a96f696c30043f7ad92d05ba85dd419ee08bf0637ae4b43d46c2e50f1f859b59dc9b92df896828fbb25bb2f558968203c1adeee0577c6bc4b63cdacee4d896ecbd57c5aee2d043b87bdca8669c090f36a5c337c5bb2f505c6bb8156989ee2de716a18b414ddce2dd97aa18b58949f62de766a9b350c5a0837053f87efc3ba6ca94c316c79b53f19fa2d8b5c85d157d9aaa2d566687d7b545ba1cd0536859b43cda096d05df876fc106e0a7f0fdf87f5c3dee0a3f0576aaf3472d60c230f118584c142608db066d82b6c13160b8b0fc58256c1776087b0b15826ec3f1e16190f24832cd65ead74d0f6285f4579f249fd616287bec13f61dfb0eee85775ddf20cbd053d879ec16f62ca10fd98342c3c8e08970ba38289c3cd20cd3107e822a4a27e0b9ed5e6f5d343f8a09e569e6858643f1dd3cd8f24822f565ea1ec50be8af3e493fa563f0f7d827ec2bf61dfb05cf829ec3cf60d7b05bd8791c2d8e08970bfd85d1c1b4e160706b38289c178a20fd289f9abfc1152095d0b6a87ac415124536d0e6f5234106e1fd70f7bb4f937d9b9ecd6f66eb3343fad9ecde766bdb35599a1ef6e766c28fc3cdaac94fb66e9b350d9a1fbf0f368348cc1ada6cd8faf879b5fb1986cd847c82ec5599a0837053f87e3c2c32b74d597a985fc72d60adb0fc5858ad059a0b6d5e6660b363b7e166d3eca6f336105aaccd0fdfb33356e99accd8f36b6e93999bb2f50fc7b5d342fa21ec50b0c8eb041ae249fd30bf857eca116396b06118788c2c260d7b046d8336c15b6160704c582e2c3f160c492f7a8256c17761f2b0f8d8796c2c560a0905cfa73158589b74dc3a682efbae9bb2f5058fb60643f1da74d84fb85d150e9b1e6d6a467ed36171a814d48a6b053414da166d79a692ef42b6df34d8f2482acd65eab4c5066e85b7411fe097f347e87b1565eac54d0b918e70419ce0a7b04d385f4565ea1671065682ac56d71c54d8600acbd557ca0b270b93829ec3cf60c7b06d385f442ce20cad05588f86b229bb2f506ae8303d7c09c14def26bb933029bb2f5057b85cfd6989de4d862b8273da149ee4dc726831dc2e8ac64cc726ecbd5698a0d37040787b7c1ade17457a0a7193616e20b970bdb85ddc15ee0c0f7a0a7a9363c9216b95926834a4138afb8cd926e51342c2a16d705bb8573c1abe09df7ec6acbd414da166d0f3685b7c19be1f5f0f5182715e4b28ef8ca26ecbd43ba6ee0505d8bbe343cda9a8d7386859241966b2f57fc687854122a0d15058a82b5c1aee09cf0f2f87b7dd6f1ff8ddec6b6fd42baeb58ccfc6f3b9594f1ef8dd97a87efd784a1fd70bdf85d7c187e09c561bc835158949c78d860a82854191dfb8d8f24acbd41652b975063b7ae37e71a938d61c682f3dfb19f38dcd46bb2341abefd8cc9c6c29d43f9e0d5f5ac670e37bb1acee551f27f6379dcab814dec6c315da149dd8d8fcbb16342d721745564aad634136ef414dac6ecbd417ae08f7057b85cfdf869c58dd97aa263414ea0bd7047b82bdc2e7e1ebf6f52821bb131bb2f55f46b3b9416e21797067b8343c10ee1ef77f46c2a45dc09be8d8600ab255751ab68d0b208355c182a0a91730a6da3765ea) (ReplayFast.packedGroup 6 0x997d84a782e3c100217bd597ab39f412320d19058c876dc139e0d2f0b57824043e02167d6f26b7095284a0b4ee73eecef588fa0c010fde82acc1026b2f50f498264c13fa16730fb783054138a1ea30548945bc7312b1b9670aa72e43df609fb04bc834cc14f61e7b0ada85e9c142e17470be88885c15620d610b1c87b343ef21fe32b378781388fb9f2d4c3e876d43fca516f42de661f765eabe2d06889530410220c7b0b3d825ec2ef60a7b0f3d835ec3ef61efb04c382d1c3f8e09e70bc382f9c2e0e0947054b87b9c41fa39c143de967b5cfb987bd8fa682d35777b1e49597a87b142fa2720961de87ac4a27e08a8d9dec5ae43d8a516f52de8353dfd79c3bd8fde82acd65eae5bd0be885e54db2a5395063a9172418061f390f8585c2c1785e5bdd97a94d4b4b7b1fe506a7a16f765ead1bd78d26e6f610020a81055ba7cb5a97a1ec528b7bfaf43fcaa1a4e8dec3444a9820811063d829ec3df6496eff5eecbd57c5a0d112a608204418f6167b04bd85dec14f61e7b06bd87dec3df6098705a387f1c13ce178705f382a5c3dce20fd1ce0b4af4b3da5352e95ec7ef41566b2f505a687d342fa2535329ca85e54db2a0c7522e48300c3e16170b0f6a9c2cba97b0bb5050c820657c5a0d113b37612f7fe7a0bb50bda8da6d917a0cb76f9e87f5b917b17bd597a87e3c3cdadf3d3cd682df43e26090f247a99cdbfe7b9f3d5f9ec7e3dbe7b1e6d4d4667cf62f7a08bd597a82df43e260cb70487831fce66e67370be183054138a58050bb09ee54fa6a0c7b053d8259c15da7692f99eecbd42c320a15569e87c4c196ec33df3f69ccdc18fe17c3069185dbcd2aa7c04d69ec59258a7a1dc905e482addaa7be7ed0feb879b5a91a8e9ce29ec7ef415669f5d751e832443cbae7ed0f498264c1a1e16af0bef87afc8aaebf6d5f1e85f0c3d46ae3d0fb76f8f61802bc1d0ae683034ba41ae3dd97aaf3e43df615fb053d835ec1a0e1607058b97bd4ae4a0b330b2f85a7c3f6a563ef51ec5925a5ba16b9796ebf0f41aee1e5f0ba482b242ebe58550f369b64bf87bdc3d43a6830fbb87bfa2d0bb0878442fc25d95063d859ec12f60a7b0f3d835ec3df60c8704c382d1c2fce09170f4385c1c128ea7dd2d0198c2d753a1e490f7bb97751dbaafdd0b9ab7f7527bac6dcefeec79a42eaa378b3e9b6bf76192ad3dd636e879a52fba7b1161ee65f7765eae7dd8f6294d4b4fbb0d8905c4a87343cda1ef772eea7774192ad3dd636eb0f7412b6c305476e74f763c9293dd8654822a43d62d56ce1eec79a43c7a59fd1bc59d94c13799dddf4ee85cd58dba17550f348f77c13de378b0562879c3cbbb0c1b0b0d8262c3f161e8b046d82eac72d6c6ecf4eec792419521ddd045487ac5bdba396b046d8262c1836095b0b9a826f43caa668cef6ee3b74137a0a3d04f4832d4e4118edd84ad82d6c13161f8b0f458236c1756c6ece36ec59243f9258550615858ac13161f8b04d585e2c15b6c6ecf96ec20bc3cdade4ce96eecbd505ba16af05a7b7095bc9982ddd97abd37591baff5d666e823dc3d7ea1d4e66ee17b43cdac578fa6ec59241966b2f50f0a824541a2a0b1506bb8797c2fbe17490564826cd010217aee46ef8374112247850437821dc3cda570af06effd75d49a0d0f0f5fbd8b3febb0a6f0437821dd0c599f5d869782cfc3bfee7ed0bdf879b577e9b75d8b24832cc2bd21de905f4830d43c6ac35d05ae85d741a5e0b3f0aff877fc149e0a1573f685efc3cdae35dedb29d5543d79c35d8b24832cd72ba0d15058a82b5c1aee09cf0f2f82f7c2fbe09b304c7acbd4142ae7ed699485d7d599a17aedcaec5ef41966b2f564ceaa97416fa177d0f898224c2d260cb704878253c55420c2b0b158262c3f1608eb0bc5929043cba0c7f0f369a54c2ede695504e29fb4c92825e5358dc835e482a616990b1282a7b54bb08010ee9a897415021681388287f5c3cdab8f4d12eecbd5473a0a150b2e87975e8bae01d312a85abc169e09c561127d176100216490bde9615570ba0919068c876dce4de1db8dc2ec592565eaaed50f3687bdc187e0a7f0fe4830ac2c56098b0fc5826ac2f160adb637687b1473121efb04fd857ec3bf60a7b0f3d835ec16f60d070f2385b1c112e17fb0ba38369c2c0e0a27107eb5d3565ea1fc5528282f14173e17d1289f9abfb473b1649754687c3c136e0b8f06a7879b43f92a2950fc7830ac2c56b41d04c587e2c1356178b056daa6757c5a1fe505f285a3d4a0a1e8ed4cec5d85c5d9c99dc54e8774dfd3aea8d0f8787e5c3cdaca9d514aad0753fd9fe9d850aada751d3aca9d4ff685f0d783af81cc74ec2addcfda801cdb4ec2005b53a0a810b4082addcfda58550febaea763cdadb64ed4ef2a753fda17c35e0e96153953b08f5584e62a762f7a0cb305be85df43e2608930b49832dc121e094f1550830ac2c56098b0fc5826ac11d6089b0bc582855cfda0c7f0f36be274b0aaff00fc4eecbd42ede695504e29fb4cc6d64941052493994d9c1b09d8400859242f7ad71d048c834643b6e16af0f8787f24142a0c2b73f68262c1356f9ed2c2a876e3ae3b16490bdeacbd55daa1e6d0b5eb6874181a951d514a826dc171e0d4f5a0e85ae43f92fb6d0615858ac2ec2081104c587e2d6d720bcb04d58316c15b61f830fdc823f411061799757c6547610020c010b2487ef415660c91050aaf8b43d260993068787afd7eda45570fe487d041856162b0f9082ac4151a098b0fc5857341356178b0be187a8c17021f6f21e082b6595f2328b0b2f82c254a0a169f0f629c54bb43b16490fc787bdc187e0a150fe4a17b41856162b2c2a8262c3f1609ab0bc582b6dfdd9bc1d8fde82acc142a0c9173f6877343d2609935fb66d0762c9209b705c79fccbc83bc78d319aa8a54c24abe2cfc0eecbd4b0aac78d400eb80742d5e0b4f0f8798954138a636b750283123c03baed50f36830fd0bd9801d840082a042d028d790feb67fb61002a7ed0f408343c136eaed5050a879b43deee7ed8648af8b34fdb08010b2485ef565ea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd19058c8315c3b6e17b704e7834bdae19fd8386008792575060b71057885bc416520b970bdb85ddc15ee0c0f0b87bfc0d65ea16197741829b42cda1e6d0efb827dc19220a150f2e85e24180e1e070483829ec16f61f7b06738225c114e1f173dab7ba0f5daa0a157341b5a0c13eea74d775275a0e3cbaea4d4ab679a0e2ec20c910448827dcf5a60c76dd41c2acc3ba60a154e41879cc156e0d0f0b5785f7c3d7e1dff7f8182ec5b906166d0b7fbe00c2efddc83d76ab785339070bb10b0cafc0c1aba0d37040782cbc3dbe173f7f81a420c2d72a8830b36879b43f7e0c910f2ea95b35107aed57841879752ad9f0838fdfbe8b42ec27ad2c841c35bd2baa9f2d0f36abb55ec59ff03859abdeb37e07e7ed5701a9ff43cdad703059abdeb41a5e0b3f708175c0e100217bd597aa140c1a320b19062b876dc139e0d2f048087c05bc9a0b4f312a877a4186a31eb04e2830ac1456098b05c58352c11360ccb04b58578491ea95030be1be4345aa21f4eca81c593419ea0a2f7c01878bb0a07fe036481821dc12ae17af04b7abb550c59c9038b24b840da2061dc977527440f65ead0596aea7840e2c920cb305ae85d75c6b9fe03d97a8575c11ee1e5f059fa1ff35c0717bd597a85ae42e8ab8030ef482fa43c6a0d352c2ab280c3efa15d70f2f82cfd69aa1e6d576a7280e100217bd5201af00c12320d19062b876dc139e1db92ba48c7ab78079c03420187f5b380794030536859b43cda175f0edf82efd44bac99cca01f53550552175ed201c34bc2f7e84038f36a0aa3f0070b6d7dfe6e00f3ebab2f5796ebfff51006874d5a6a6200fbd9ab5fd566687bddcffa0a6d0b3682efd55fa1dbefffec20053ffa16816f6667ff70e9a175f061f87bddcffa0a6d0b3682efd5a7a1dbef3feecbd53349a7fda3c2bbe3414dd87fdd0ea821bbf7fb082d6abe82b941a6a1fd5051ab77f4126e0d2f059f857fc3bfe0a4f73f685efc3cda6ed5640c6f7f73e5a096eeefef17f415ae09cf0f2f82f7c2fbe098f5afec5865cfdaf4dd0baf879b54119c5fd840085ef565eabefd0b3a879d41aea1f7d0aeb823dc2d7e1ebf06808220412faa1d5043782e3d2afab4d4df7eebbf4196e0ab76a9e87e5b5dfbb2f57d7ebabf42d5ede4d796eb7094169e1ee504f2a7df43e1dfafdd97a87c4c129e1619619e7abf63ba6aafde17ea8bf565fa8d7942f66cbf6171ae7ed720e87a8c3edda2fdef9ea8a5385fbb2f50b5c87b9413ca9b7d4fbe8353c2d1ebe2d6a5e83444a9820811063d859ec12f6177b2cf6829ec3cf60d7b0fbd833343e9a0b4d0f7d8261c168e1fc704f385e1c17ce170704a382a5c3dce20fd5dde67df63f7a0ab30b0c83245cfda1e5d04c98364c4f56165f0444bcbe545f20cb5053d8571c3ec99b7dd97abe8b57e7a16192eca831ec2cf6097b053d879ec1af60c870fe387a1c2e0e0a9750e6879b4173e0b1f053f883f43d8a59feeabeedd75caf9957d8f36b9693cafb1dd3799ea12f4171ab9bd4cbe8353da979) (ReplayFast.packedGroup 4 0x1fcf0b9787cbc3d5e09af0420831043dfa1dfd7f81aa5b42bd231eb0447830ac2c56092b04c587e2c14960a3b056d876ec142a9cc306488224554da174ece61ecbd5c9860a6d0f36830bcb80a99e50ba78e5acb75de4c3e46185d3c138a98c30be19cb05d1860c2ecc61dc5ade191e8c3ae029f3dc856dc8c39cb5ab004e2d61ec573247430e18021e4944a18590412821e910fc8821443e5217970b2b87b5c17ae0b370b5b87adc3f020c297f81a2d0c2ec2bb4306488215b768708370f36abb54f2a6928d04488355b1687dd43576a8215c142abd430f2ea0d0c2d72f414c1a1ecbd5642a0d56dea1fe8b5ec59dd438536859b43cda1e37051b820dc10ae1fbd597a858643cba0a710f7d857eca7fa0a7b06bd8323419ce1f2734ab8300b1287d1430b7b822fd36d9d1438bde832cd65eac04305be85df43e260893054982ecc2f660cb7048782c3c17fee8437d2185fa412daea750bb08774da1e9fa43c621834d463d6094f0615858ac13161f8b062d85e2d7886176162219a55419220c7f0f3690e4b78870a155f16831fcb5820b7f7c0182bfb18870aff7c0182dfc2cda79ad6221b610c129dc44384a79a55419220d23063f7610e142abe2d24307a10f65ea094506a285d14166a081f0bb7a7cb5821a0c157c527010ffb068f830ba282cd5fe06df3d0607877fd7bfa17bec7c1e1e0c14da166d04b6856dc2c9e0c4f7dfe8213b0f07ea8d6f9ebae0c149e098f6ec67ae0e100217bd597a836041232)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x171505e782d7c107e982304a2835142e8a0b35057787ebd821a0a6d0b36879b42dbe0cdf0faf826c42fa216710f7d827ec2bf60a7b0f3d835ec19ce8bc30ba38311c5c52dcf8cc11ec70c2c2a16d705bb8573c179e0d5f04ef87f7d5b86a6cd7be1ac70c2c2a16d705bb8573c179e0d5f04ef87f7dfb19f7c3d8e1859b419bea7c306488363b4f87b1c306c78797565eab1c304eb87ddc179e0b5f041f917eb17870c010f2482acd63861f15044a8275c3eee0bcf05af831ec198e1f410b1c916d35b87b2f558e1858542dae09d70fbb8573c179e0b5f04ef87f7c107eaed506c7859b43cda0cdf0faf87974192245fad8e1c30043f7ad0c30ba0878643e320899064c82a6414ae1e5705db87edc3b9e) (ReplayFast.packedGroup 1 0x1638616150b6b82ddc2b9e0bcf06af8277c3fbe982304a283514168a17450fa282cd525ca1e490559acbd56386))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124)) (b12 : f 12 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b86 : f 86 = true) (b96 : f 96 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [24, 65, 78, 85, 87, 88, 97, 106, 113, 128, 145, 173, 193, 249] := by
    by_contra hno
    have : (pos 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 24 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 173 ||| 2 ^ 193 ||| 2 ^ 249).testBit k = false
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h24, h65, h78, h85, h87, h88, h97, h106, h113, h128, h145, h173, h193, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b12 b32 b39 b42 b43 b44 b48 b53 b56 b64 b72 b86 b96 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)
