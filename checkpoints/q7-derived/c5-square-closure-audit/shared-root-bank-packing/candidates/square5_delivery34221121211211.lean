import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(55,true,true),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(55,true,false),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (∀ z ∈ ([(31,true,true),(55,true,true),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(55,true,true),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,true),(31,true,true),(55,true,true),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(31,true,true),(55,true,true),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R1.H1 := by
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
  (∀ z ∈ ([(35,false,true),(31,false,true),(31,true,true),(55,true,true),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,false,false),(31,false,true),(31,true,true),(55,true,true),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R3

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 21441080778755)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 83022322917507) (leaf 91818415939715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541129293831)) (.fork (leaf 22541666164743) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143965709))) (.fork (leaf 24740957888517) (.fork (leaf 42334217674757) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 88520417992845) (leaf 88520417976457)) (.fork (leaf 97316510998665) (.fork (leaf 114909770817677) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 14698143899) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 122606218076311) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 127005875314855)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005875298439))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 1384489))))) (.fork (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471)))) (.fork (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585063))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403384938639) (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783057)) (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 135802505322663) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 118211393167559)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127008023044231))) (.fork (leaf 1646665) (.fork (leaf 99135754491495030974873608) (leaf 110514274869385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 128106595131529)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (.fork (leaf 51132458639373) (leaf 59929625468941))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62128917192781)))))) (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 102158438020456222074355730) (leaf 1744981))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 134705007206611) (leaf 134704470319301))))) (.fork (.fork (.fork (leaf 134704470319253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804116164807) (leaf 118211661586583))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (leaf 103972048106303450790821912) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690018385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7718346851) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 128108474425509) (.fork (leaf 130307497681093) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243881))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))))) (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856913489) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 113039213253971786519593046))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554745))))) (.fork (.fork (.fork (leaf 141303956300009) (leaf 136905775456441)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4276553) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4211027) (leaf 4243797)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4456873)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))))) (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4555191)) (.fork (leaf 4424125) (.fork (leaf 4407743) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4538837) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4538839))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1531915)))))) (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 745491))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11544059948)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 11543470124))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 112161863598126) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13691740236)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 745539) (leaf 1794115)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 1990747))))) (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 38924746820) (.fork (leaf 39058980934) (leaf 39327498320)))) (.fork (.fork (leaf 39864483934) (.fork (leaf 39998783592) (leaf 40401535092))) (.fork (leaf 40535769206) (.fork (leaf 5702213) (leaf 47518786119)))))) (.fork (.fork (.fork (.fork (leaf 5882565) (leaf 48995361355)) (.fork (leaf 6062811) (.fork (leaf 6144741) (leaf 6226671)))) (.fork (.fork (leaf 6308601) (.fork (leaf 51814277715) (leaf 52485448277))) (.fork (leaf 6406917) (.fork (leaf 6488847) (leaf 6570777))))) (.fork (.fork (.fork (leaf 54633194075) (leaf 6677085)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 9060786307) (leaf 9866141827))) (.fork (leaf 1089541) (.fork (leaf 20341569134595) (leaf 11545744547843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 77524764762243)) (.fork (leaf 108311090339971) (.fork (leaf 90719709601923) (leaf 108312969388163)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 40133852209157) (leaf 40134926082057))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 92919001325703)))))) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 118482109776551452418818180)) (.fork (leaf 41233498071043) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42334217805837) (leaf 81000834017453136398098442))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370723245044590043146)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 82209907429036952849072140))) (.fork (leaf 88520417992841) (.fork (leaf 114908697043081) (leaf 45631544647683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 83418980840614172431630340)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 117108257235077)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 118207768879239))) (.fork (leaf 100615985488007) (.fork (leaf 48929945329673) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 88520954929289) (leaf 1946378259)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 14698373275) (leaf 15944730714125))) (.fork (leaf 121506572230805) (.fork (leaf 34636696870927) (leaf 122606352326811)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 21442960056323)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 128104984289417)))) (.fork (.fork (leaf 33538124849165) (.fork (leaf 59927477723149) (leaf 130304812884139))) (.fork (leaf 91277957943849737030778894) (.fork (leaf 129968307114532419996565670) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 106114751733905) (.fork (leaf 64324987297813) (leaf 99517816152213)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 30239992635415) (leaf 93696104730989123407757334))) (.fork (leaf 135801968418967) (.fork (leaf 94300641405253634983526424) (leaf 106115288719513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 106115691372719) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 48933166964805))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 59929625468997)) (.fork (leaf 59928551661581) (.fork (leaf 130305886871749) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861134) (leaf 51132995510293))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 53332287234073)) (.fork (leaf 119311441764505) (.fork (leaf 53332555767885) (leaf 140202699514015)))) (.fork (.fork (leaf 53332690051105) (leaf 53332690018337)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 6778806339) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 15504023779)) (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 130307497681061))) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 65427989127267)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365639)) (.fork (leaf 65427854876743) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 62129454243913) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 139104127590605)) (.fork (leaf 62129856946281) (.fork (leaf 62129856913457) (leaf 62129722695761)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 68727329300565) (leaf 68727329300533))) (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582258228) (leaf 112434528969722038816768052))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975162423) (leaf 113039213253971786519461942)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 141303956283625) (leaf 8389615707)))) (.fork (.fork (leaf 8523833435) (.fork (leaf 8255135803) (leaf 16980599027))) (.fork (leaf 16846315739) (.fork (leaf 4210951) (leaf 4276489))))) (.fork (.fork (.fork (leaf 4292877) (leaf 4260113)) (.fork (leaf 4309265) (.fork (leaf 4292893) (leaf 4358441)))) (.fork (.fork (leaf 4243755) (.fork (leaf 4292909) (leaf 4292911))) (.fork (leaf 4276537) (.fork (leaf 4292927) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4243787) (.fork (leaf 4309323) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4227413)) (.fork (leaf 4276565) (.fork (leaf 4325725) (leaf 4325727)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4243813) (leaf 4276585))) (.fork (leaf 4292973) (.fork (leaf 4309357) (leaf 4309359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276599) (leaf 4227453)) (.fork (leaf 4292989) (.fork (leaf 4424073) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4522393) (leaf 4424093))) (.fork (leaf 4456863) (.fork (leaf 4522399) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4440491) (leaf 4506027)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4555183)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4522433) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4440523) (leaf 4538831)))))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4506089)))) (.fork (.fork (leaf 4522491) (.fork (leaf 483339) (leaf 548875))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 1794067) (.fork (leaf 109961363914776) (leaf 11543085091)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 109962437656616))) (.fork (leaf 109962706092076) (.fork (leaf 11677425710) (leaf 109962840309806))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 109963242962996) (.fork (leaf 109963377180726) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 942139))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 942147))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 942171) (.fork (leaf 37850546188) (leaf 39193231434))) (.fork (leaf 40133034092) (.fork (leaf 5046837) (leaf 5128809)))))) (.fork (.fork (.fork (.fork (leaf 5210739) (leaf 5292669)) (.fork (leaf 5374599) (.fork (leaf 5456529) (leaf 5538459)))) (.fork (.fork (leaf 5620389) (.fork (leaf 5702319) (leaf 46847615557))) (.fork (leaf 5784249) (.fork (leaf 5800635) (leaf 5866179))))) (.fork (.fork (.fork (leaf 48189956681) (leaf 48861127243)) (.fork (leaf 6046425) (.fork (leaf 6128355) (leaf 6210285)))) (.fork (.fork (leaf 51680043603) (.fork (leaf 6390531) (leaf 53156618839))) (.fork (leaf 192) (.fork (leaf 64) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 16 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.holeEC 20 (by decide))⟩⟩, ⟨(sz.holeEC 21 (by decide)), ⟨(sz.scStep1C 9 (by decide)), (sz.scIncC 10 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩, ⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scPropC 14 2 (by decide)), (sz.scPropC 15 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 2 (by decide)), ⟨(sz.scIncC 16 3 (by decide)), (sz.scIncC 17 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 19 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 11 (by decide))⟩⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 7 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 0 (by decide)), ⟨(sz.scPropC 9 0 (by decide)), (sz.scIncC 9 1 (by decide))⟩⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scPropC 10 1 (by decide)), (sz.scPropC 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 12 1 (by decide))⟩, ⟨(sz.scPropC 13 1 (by decide)), ⟨(sz.scPropC 14 1 (by decide)), (sz.scPropC 15 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 16 2 (by decide)), ⟨(sz.scPropC 17 2 (by decide)), (sz.scIncC 18 3 (by decide))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1318031a1e8d07460346c3518151a028c1c8dc1918091a088c008d87c303c340e18361bc1618061a1d0d06860286c1218021a1e0c0e0dc0c18141a020c1c0d8303010341018001be1ff40ff503fa86fd02fd603f41df506fa02fae09f401f50f7a077ac0de835ea0af402f5e1cf40cf5027a823d003d61f740f7503ba0dbae0b7403750eba06bac0ae812ea01741e75f839d019d434ea0a740275871d031d408e810eb801d07ed41f680f6b0dda05da80ed076d7836d016d4136a01b41eb583ad01ad43568156b80ad072d41968096b045a005a87cd03cd7c0e68366a0b35019a0e9ac1a680a6a09340135c3c681c6a06341a35828d008d43868186bc0868106a00350fea07eac0fa837aa0bd403d5c3ba81baa05d409d5807507b541da80dabf86b502b5405aa1cd40cd581350235401a83eab83d501d5436a816ab01aa0eaa8355015578255005543caa0e54065586950295404a838ab83150115410a800ab0fca07ca81e506e57c1728072a1d9506ca02cac1328032a1e940e95c0d28352a0a9402958725032540928112bc01283e2a0f15038a0d8ac1628062a1d140d15c0a28122a01141e158385018541428042bf0e0a060a810541028002b0ff207f281f906f9705f201f287790379605e409e500f20f72f0772037286b9415c805cb0e72067281390239700720fb283d901d961b640b6501b20eb2f83590159412ca01641e6583990199434c814cb80990719418c808cb0432003287e903e9781e906e941748074b0ed206d281690269700d20f5283a901a961aa40aa501520e52ff065202528229401483e4b0792039286c902c9701920e92834901496092401250f120712f03120d12828940448384b061202128209000970fe207e281f106f160bc403c50ee206e2f817102714038a1ec40ec581b106b141588058b8731033140988118b00620fa283d101d1786d102d14068a1d440d4581510251402883c8b8391019143488148b01220e22831101117e084400450fc283e101e161b840b8501c20ec2e0d84058504c200c2c3d081d0a06841a85e0a8402850e42832101216088400850f820782e07041b0505820182c3a081a0a05040905f00820f02838140c08140b01020e028301010170402000287fe03fe607f81bf905fc01fcf0efc06fc817e413f003f30f7c077c81be06be7057c017c873e033e604f808f9007c0fbcfe0f7807790dbc82de00de61d780d7902bc04bce01781e79073c033cc34f014f202781c79e0c780479043c801e07ee60fb807b90ddc05dce03b81db906dc02dcc137003721eb80eb9f035c0d5c82ae405703973065c025c822e002e70f9c079c81ce06ce60b3803390e9c069cf029c049c804e43c701c73031c0d1c828e008e70e1c061c810e020e600381fd907ec03ecfc37b017b203d90eec06ecc0bb013b201d81ed9c1db00db21ad80ad980b60736419b009b3c11b001b21f5907ac03acc36b016b203581d59c1ab00ab2095801598796039640cb034b3e0a5802590e2c831601166085800590fcc07cce07981b9905cc01ccc3b301b3205980999e01981e99074c034cc3530153202981c99c193009320898009987c603c640e303633fe0b1803190e8c834601466091801190f0c070ce06180a19010c0e0cc1830083208180019e1fe80fe903f486fa02fa603e81de906f402f4e09e801e90f740774c0dd035d20ae802e9f0e740674813a411d001d30fb407b481da06da705b401b4875a035a60568096900b40f34f07340334869a414d004d30e340634811a021a700340fd483ea01ea61ba80ba901d40ed4fc1b500b5209a900d40f54c1d500d521aa80aa9c055039520ca804a9822a002a43e501e53c0e5036520b2901940e94c1a500a5209280129c3c501c5206281a29828a008a438501853e04280829001487f203f2607c81bc905e401e4e1dc80dc902e404e4c03903d920ec806c9e1ac80ac9016487320332604c808c900640fa4e0f4807490da405a4c06903a920d480549fc129002921e4907240324c3490149202481c49c189008920848004987e203e240f103713c171007121d8906c402c4c131003121e880e89c0d1035120a88028987220322409101113e00881f09078481c206c260b0803090e840684e0508090900840f04c1c100c120a080209e1c080c0902048202000261ff00ff103f80df8e0bf003f10ef806f8c0be013e201f01ef1f83bc01bc435e20af002f1873c033c409e011e3803c07dc41ee00ee30db805b880dc075c7835c015c412e201701e71839c019c434e014e3809c071c418e008e30438003887ec03ec7c0f6037620bb101d80ed8c1b600b6209b001b1c3d601d6206b01ab182ac00ac439601963c0960116200b01f3183cc01cc43660166380cc074c41a600a6304980098878c038c7f818c068c4146202301c31830c010c41060006387f403f440fa037a305e801e887740374781740274403a21ed00ed181b406b4415a005a387340334409a011a300680fa883d401d47c36a016a203510ea806a8c0aa012a201501e51c1ca00ca21a500a5180940714418a008a3c10a000a21f9107c803c8c3720172203901d91c1b200b220990019187a403a440d203523f0548014887244192009230448004887c403c4703880d8882c400c461d100d1102880488f00880f08838440c20142301080e088304010470408000887f803f8607e01be105f001f0f8778037840bc209e001e187b803b840dc035c382b800b8439c019c302700470803807d8783d801d8436c016c301b00eb083580158704b000b087980398606601a6105300130fe1c600c6102308218001861fa00fa103d00dd0e0ba003a10ed006d0c0b40134201a01ea1e0ea006a10d5082a800a861ca00ca102500450e00a01f2107900390c3640164203201d21f069002908248402403c43071003108288008870e10061081080208600201fc107e003e0f0de005e080f043b801b8302e004e0807007b070760036086b002b0602c01cc106600260fc118001821f4107a003a0c3680168203401d41c1a800a82094001418790039040c803483c148004821c4106200220c108000821f800f81c0f0037020b8003818760036040b001303e01801e81074081a006a060a8002810e400640e0480088100400f80c1e000e021b000b01e03001d0106800280c120002021e000e01c0c00140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fb185b68dec610b60c9293d8c838415393bb1870d8aec6163633b1849988ec619663db185f98b6c619d635b1907083a724b630f6d17a84e6c6146a29b197708c6c613c621b1951882aea7d630e551758c83846d632ab106a149ac61de21fc49d58c24cc19e52ab19ce082fca656324c1054e48ac610263cb18fc58b2c6129634b1842d892c63fb238b186498a2c61d060b789858c3b6c416317db1f98c276c5e631fdb1a984dcc615b60c269398c3d6c76630edb1598c5f6c666308db1198c276c7a631fdb1698c7e9c6a630b671298c2a9c72630d9d1498c304c62633f411098cb9047c6308631718c5e8c6c631fe31318c377474630e2304c94a8c611b61fa69918c2b6c10cd223185848f0c610262c3185b68d0c61eda24d09218c7ff419253831877283ce250630b091818c3a7440630dc904844ff4616122fd184098df4617e627d1842d8ef4643c20c4895e8cbd44153933d184ce88f4610263dd184528b7465c2235d1849989746131639d185158a7461c3631d185ec887461bb23ed185a18bb461a8636d1841e89b46117a3ad184018ab461a7232d184ae88b4612aa3cd184f58b3461da638509a68c28b472a124d186248e346192628d186058c3461d660e5a9068c8b0410013f5187a282c125ea30b091ba8c204c4ea30bf31da8c216c56a33e1106244cd461002235187508f5461b420d8096a8c2b6c1f0d3551846d8351a4aa33e8117704e5461612295184098c5461c66215187998f94612662e5184598d94616d626518ff98e94614b62a5194888c9461d3a2251854e8f14642220c489628c5ea468a308690564491461da609549c28c22cc50a30a5b06494c14615a60c929028c31247f230f3104844be4615b608ba9bc8c20044f230a2d1dc8c242457230e0919c8c32c447230a7106c04f64616d62d9184998d64615d6259199508b24273230b6b14c8c33ac6323093310c8c32cc7d230aeb1748c216c6d230b1b12b049a461c123a91869482a7255230c011948c3d8445230a6104604f24617620d089648c2674692308eb1248c33ac712308b31448c32cc61230b8b1048c2c6c46213f1184ce8bc4618e63711853989c4611663b1187598ac4617163311878d88c461bb23d1185ec8b4461686351186a189446117a3911841e8257252230a2d1888c35b41d39211184b68f8463fda0c929708c20046c23099d1308c38cc74230aeb1508c216c642325611108c346c782308b31608c2e2c68230bd91208c376470230be91408c5fa460230d811008c7e6412b93fe185b58bf8619d637e1849989f8619663be185758af8610b633e1858d88f86654225609ef0c5e445bc309051af0c36e44bc30bb91cf0c2f94193129e186248c7861a62090890f0c23b419253ee185da834325dc30f091b70c7ea44dc30c6905644eb862f722ae1876a836e265c3099d1170c204c79c30a831670c3a0c69c3095d1270c324c71c309eb1470c22cc14b530e187368327241c30b091fb0c26a45ec30da906244dd8617e627618ff98ed8618162b6184998cd861166236187598f5861c362d6184f58d5861cb6256184ce8e5861026296185a18c5861a8621618bfe8f98610062e6184ae8d98619060c929330c3ca410393a6185a18a98617b23261868d8898611660b8a9e30c24cc58c3098b05ec4d1861e4229009230c3d9470c30de91430c255460c30a2b1030c24ac7f43093317d0c22cc6f430aeb13d0c2e2c774332a1076c4ae8651420d1a99d0c2c2447430a4b1ed0c28ac5b430f391ad0c25544b4308391cd0c345453430c4b18d0c312443430cb304054fa867b020a2a9750c24cc6d430b331350c7e2c75430e4b1550c20e4167132a184ce88a863f7a2dc09e50c2ccc1d552ca186248d28610a20d809250c930415d538a18bf2830a2514308b305cd4c286199a0f4c9050c22cc11d53f21876c8bc861c420bd89b90c20541771272184998ec8612960cf89590c236c170d3321860088c861e763d21845d8b48619763521846d8948615b639218fed8a4861eb631218703884861cce3e2184608b8861bc6362186d8898861baa0e449d10c5f6c54431fdb1910c2a9c7a01222186008f0865c020f089610c304c68432e411210c7f8c704317e31410c388c60431fa304c94808610023fc184ce8bf062f3237c185cc89f0612ba3bc186c08af0617d633c1875982aca478309db1ee0c2d9c5c812dc1863e825726b833c4106c5497061ee20ac89ce0c24cc1c3529c184008c706175221c184aa8fb0614562ec184958db06126626c184598eb061c662ac185c58cb061bb222c184d08f30617420d809660c300c6983224112804930612660b6a9c60c2ccc1a9528c186958c306168620c1865982c6a7e830f5b17a0c3b6c6e8308db13a0c276c76831fa715a0c2d9c66832e410bf148d065c821fe29ea0c24cc5a830b331aa0c2dac4a83096b1ca0c2074153929419720838d262830b1b10a0c25547c830cb306954b90618263641851989906186609929d20c2b245483320104534c9065882096a9120cb60419713c4185998392a58830b3307754d10613b608a69220c3c247083083b1420c30ec608308db1020c2b6c7f030abb17c0c2bec6f030ac913c0c20541d713b818bed8ae063fb60aa699c0c28041921238184ae8f60612660aea96c0c392c6b030b33048d496061e123981855d8a60617f631818564886061b2a0ef89f40c236c15752e8186ce8da0615fa268187be8377275030e1b06a14aa06133a32818bde88a0610fa095c9e40c2c24590308131a40c2eb4490317ad064e4e206133a288184ae8c206117a208184ec8fc061bb22f018592828626e030b091380c204c76030f131580c224c1891330186ce88c061c7a08989e80c36745a0308fd1a80c35f41bb9250184468e40618060b429480c323462030e7d053a4840619fa3e0185be837725c0309911b00c2e444c0308c11d00c2b2454030edb1900c276c1375220185848f00618de2c0185b783122680308011200c2c2470030e331400c2fcc60030d811000c5f7c1891) (ReplayFast.packedGroup 6 0x3fd996108bf6618c60ddc9becc2fcc4fb33d410bf94ef661e460ddc95ecc24c467b30bb111ecc2e14193d3dd99754837725bb309991f2c4d76612420d8092ecc2dac73b308eb14ecc33ac63b3093310ecc22cc7db30cb3176cc306c6db30b8b136cc2c6c75b30dd9156cc350c65b3097904c148b661b0a3cd985c28b3661b820eb09a6cc24cc1c6524d985948327271b30edb04604a366100230d985e08286241b30e6b040e4fd6617622f5984518dd661a8a275985038ed6611b62b5987ad8aa4266b30d8b11acc2e2c7ab30b3316acc22cc6ab317cb12acc24ac5851395985d88a5661146315986788856614c622289f2cc9ca41b012e599d8c82b226cb30e2b132cc34ac74b30b33152cc32cc64b3081b112cc2c6c78b30a0305a14b1663f9209549a2cc3a141bc9245986908360270b30d7106044a1661c0e305997c88342240b33f2104004fe6648523d0097ccc25846f331fa1046049e6641420ef29dccc35845733086104604ce66144a239986d28f6663f1e2d998598826126b330ac912ccce42413253999954c8300253330c1318ccc3d6c43330edb1f4cc236c5d3309db1b4cc7e9c4d330b671d4cccc241dc52a9985b08ca6618c208c0914cc349479330801164cc2c246933099d124cc35a471330f69144cc393c61330ecf104cc31247e330d15178cc39c415893719946489c66654228c09d8cc298c56330e95198cc3bc41849231985938f4664de22d19846d8d46614662708928cc9024170d391987848a4661576311984bd88466160e3e1984138b86615923619877889866184a3a198be68a8662f6a32198fda82d6244330f091e0cc3354583309951a0cc3a544833310905644e0661802281987848c0661b3a201986098ffa67ed22fe98fd38dfa610ce27e9846d8efa615b62be9855d8cfa63ff623e985838f7a6164e2de984b38d7a613ce25e987038e7a6159229e997208c7a6106621e987788fba613262ee986128dba63f8a26e984918eba612b22ae9872c8cba61e0a22e986ee8f3a611822ce98ff28d3a6163224e98fd88351271d30abb05644a3a6173230e984b88371241d30e7104e24fda61b3a2f6985f18dda62fc6276984918eda616462b6997208cda64de2236986b38f5a61bba2d69856d8d5a62f6a256984ac8e5a6134e0dbc94b4c321462d308ef10b4c8ea47cd308db1734c33ec6cd30da71334c7e9c74d338691534cf40464d30f271134c329c78d30adb1634c2f6c68d30f071234c301c5b51386986008a1a6188630699398881a617c63fa98bf18bea6118237a9849189ea616463ba986ea8aea61d2233a9858187ee247531ffb1ed4c2c1c5b530f050be24d6a6180225a984708e6a61cc208c094d4cb1441e1131a99548886a62fb63ea995108eaa25d530c131b54c399c4d530f671df84eaa665520d9c9554c24441ea132a987ad88aa62fb63ca997248b2a67e8234a9846d892a63fb638a986198a2a6174630a98fd3882a6154e30f09f94caa445e5317db1b94ca8844e61272985f48eca63fd20de49594c389466530f6504aa48ca61b3a3d2987ad8b4a61db635298bed894a611b6392984ed8a4a63fb631298fd3884a616ce3e2985538b8a65c8236299a14898a62fc63a2997248a8a63fc6322985d1883c24453344906844f0a654e21fa69614c379412a9342990808367248530c131c14c2c9c505308a71814c236c405309db1fe4c7e9c5f930b671be4cb9044f9323c904c94ef2614c60de295e4c2e6467930999054a48f262f460de29ee4ceb242fe92dc98bd28323a6b930f3b12e4c32ec739308db14e4c7f6c6393096710e4c399c46813ec985758bb26126636c98bd58bd224d93178d04264eb267942091a9564c204c65930e1b1164c246c799309331664c2ccc6993085b1264c256c71930a5306494a326161230c984098832610ca3f498632825525e931f8d06964dd261002274984fa8ed26138217f495a4c367466930b2711a4c3a9c7a930ddd16a4c5ed41b7935498bcc895261b320a949ca4c228c1bc5294984f885f3262930b4d10a4c7f8c7c93323105e34b9261826364987ad899261db63a49846d8a92613b632498fd38892616ce3c4984c98b1265c822b089a24c3cec48930cbb1c24c236c50931fdb1824c259c40930e671fc4cb9041bc52f8984008de2617b22789876c8ee261c422b898bd083602671320d111c4c2f647b1333d116c4c20641bc93589906882f624b130f11045c4e6261b3a2989855d8c6261376218985dd8fa2611b62e8984ed8da263fb626898fd38ea26114e2a8987b38c8226513099d1144c25747913097d1644c2bac691309330bf5492262f6a388984318a22616ea308985e688226149a0ee29f84c20cc13252f09848a833e26e130b2304a649c2612463b098fd387f8a561309230ff14cc262f4609929184c2c9c7a1326f11684c236c6a130a331284c7e9c2fc5390987b38a4263fb60bba9884c304c42130abb1f04c2eec5c1308db1b04c7f6c4c131fa71d04c3d9c541328f107714c8261bba220997208fdc2781309b506ee4b02669a2340990688f642481308db04134e026133a280984098c0263fd62009870d8ffc612862ff18bee8f7c26fe3086306ee49fc62f6a0ddc9df8c264c57e32e4119f8c2e8c2fc523f1846d8259a7be31f9305014b7c6180235f18609897c61eb639f184138a7c612ce31f18460887c613263ef18fda8bbc615e236f18bd185f324de30c131d78c2c9c55e308a71978c236c45e309db1e78c7e9c59e30b671a78cb90449e309931c78c5e8c2fc528f184918264a61e31fe31078c2c8c1bb93f71843185f8a5ee30aed06a94ddc610d6277185b58d5c276e3091b15b8c2c6c66e30b3311b8c32cc7ae30c6b16b8c33ac6ae30ced064e495c61b4609629cb8c2c1c52e30f0718b8c236c42e30adb1f38c3a1c5ce30d6714a04d9c61c3626719dd88e9c612663fd09538c236c160d32718741889c6112a08f89e38c3c2458e317911a38c364448e30b3f1c38c3d7c1591287184098c1c61c3620719dd88fec61266)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ad585998cb56116622d586598f3561c662cd585b98d35617e624d586458e3563f1628d585a58c356105620d585758fd561d362f55842d8dd5612e6275587058ed561e162b5585658cd561656235586358f55619362d5587798d5561716255584558e5563f56295585cd8c55619d6215585ec8f9561bb22e559e408d95612d2265584f48e95615322a559ed28c95666ca225585708f1564f8a2c559cf28d1567e2a245587a18e15613ae2855857b8c156105e2055876f8fe561c7e2f95855f8de5610ba279587098ee56191e2b959c4a8ce5611122395878a8f6561a2a2d9587948d656125225959bc88e65619da29958ff78c65610b22195862f8fa56153a2e9586048da5619ea269587028ea5618422a9585008ca561d4a22958fe68f25613622c9586428d2561bd2249585318c5a2712b0b09144ac3124612b2bc9104ac372467493f1584008bc561612371584ce89c5610263b1586498ac567fa23315847688c5612da3d1587948b45612523515854e894566c2a391586048a4561b82311584d8884561b023e15840c880425c2b39e51b0ac20044c2b099d1d0ac204c542b0c93190acb844442b3fd11e0ac23b4582b17931a0ac25b4482b1f931c0ac3c54502b0d15180ac2c14402b2ab91ff2ccf945fcb0b9d1bf2c28f44fcb08591df2c3c8457cb0a7517224cf96133a23e584ae8f79651b22de5855e8d796197a25e5853a8a81273cb080114f2c2c2463cb0c9d10f2c3ca47dcb0c491772caf246dcb0d811372c370475cb0ec104144ab96100232e587a888b9616a23ce587608d76259cb0c011a72c3c2449cb0a691c72c7e8451cb09611872c230441cb0f5b1fb2c3b6c5ecb08db1bb2c276c4ecb0f3b1db2c26ec56cb25c106844cd961002236585848f596133a2d6584098d5961902256584f08e59617ce2965850b8c59618ae2165856b8f9961c022e6586808d9961912266586c48e99619262a659aa48c99612ba22658bf48f196107a2c65840c8d196187a2465878b8e19655922865874b8c19612da206585f28fe9613622fa599d28de963fce27a584d28fd62774b096715d2c219c7f1133a5860488e96198a0d709ed2c20045b4b0b091ad2c26744b4b08131cd2c344c534b0a1318d2c334c434b09d31f52c32545d4b08951b52c2c544d4b0c9d1d52c2a74554b1fcd1952c2b84454b27c51e52ce094594b09e11a52c3784494b17e11c52c2f9c514b0a171852c5e5c414b0c571f92c3d5c5e4b0ed71b92c38044e4b0d011d92c3224564b1fe71992c365c464b0c971e92c21645a4b0a2d1a92c2e744a4b0ced1c92c3814524b0a631892c3a94424b0cf51f12cb3045c4b0f171b12c28644c4b0c851d12c8ea4544b08db1912c33ec444b0da71e12c7e9c584b0c611a12ce664484b3a211c344e096133a2825841c8c096738a202584ae8ff16157a2fc58fcc8df16718a3dc493e2c2004778b0b0915e2c2f44678b17d111e2c302417ad3dc585848b716189235c59aa2897161b9238589ce2c2004538b0b0918e2c2674438b0b9d1f62c28f45d8b0c3d1b62c21644d8b09631d62c2c04558b0f211962c3484458b0c491e62ca404598b0d6d1a62c3724498b0c0906964e316100228c585848c316105a20c587168fd1614ea2f4584118dd161782274586c08ed16156a2b4585e88cd163fa22345857a8f51659822d4585c2828626a8b080112a2c2c24728b0d8114a2c3124628b1fe910a2c35b47c8b0a2315024b91665f23645956489916152a3a4584b68a9167df233389922c2004448b0b091e22c2674588b09691a22cf644488b095d1c22c3274508b0aeb1822c3bac408b09eb1fc2c2fac5f0b0f6d1bc2c24cc4f0b0b331dc2c22cc570b0eb319c2c262c470b0bcb1ec2c28ac5b0b0d0b1ac2c7fcc4b0b0ab31cc2c3764530b095518c2c3124430b27291f42c36045d0b09211b42c34841151268584008ea16133a2a85870d8ca161a36228584998f21611662c8585758d2161716248584ae8e21612d20bd89442c2c24610b099d1042c2ff47e0b0b431782c386c6e0b091b1382c346c760b0b1b1582c24cc660b0b331182c22cc7a0b0cb31682c32ac6a0b17cb1282c3aac720b0b8b1482c34ac620b0f751082c2f647c0b09551702c28f46c0b08191302c2fd4740b0bc906f24a81612c60d2c9902c29ec440b0cfb1e02c32643f712c0584008d016133a240584098e01612ba280586fe8c01618322005851e8ffe610322ff9861e8dfe6168627f986c08efe616362bf985cc8cfe61e4223f986598f7e652022df986958d7e612aa25f986298e7e613ca29f99dd88c7e6156221f993648fbe64ae20d2c977cc204c6df3092b137cc346c75f30955157cc214c168532f984ce88be610263cf985758b3e610b634f98649893e6519238f99b8c8a3e6125630f9841e883e611663f7985c582f625ef3099d1bbcc8e046271277984998216a76f3099d15bcc204c66f33d9111bccf2047af3387916bcc25746af30bfd12bcc2d0c72f3371914bcc386c62f3091b10bcc346c7cf30933173cc2ccc6cf308b3133cc32ac74f3085b153cc3aac64f30b8b113cc3dd478f30c93163cc2f6468f30b6d123cc28f413e9387984098a1e615d6307984f5881e612663fb984598bee6145637b9870d89ee614b63bb994648aee648620b4299dcc3d0c477309d71edcc3b7c5b730e3f1adcc2afc635125b985ec8e6e6167229b985c58c6e6107221b984598fae614f22eb9868d8350a6d730a1b135cc362c7573091b1d6c4aae6100232b984b988ae6159622d89e5cc37a459730f6506c24d2e6146a24b9846a8e2e6535228b9855d8c2e61d7620b984dd8fce611b62f39856d8dce613b627398fd38ece61e0e2b3984038f4e266730b09119cc976452713d3985318b4e63f8a353986f1894e611460f049c9cc3af41bb92939879482a726273098b109cc28ac7c731feb171cc386c6c730bd9131cc255474730b43151cc34e41405323986ce888e61e763c39865d8b0e611b634398fed890e6164e383984b38a0e61cce30399720880e62fc6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e9d112ec3d4478bb21ed162ec2d0c68bb0d43122ec2ff470bb1ffd142ec3bd460bb32b5102ec2b4c19393f9d85fe8be763ffa2e609bcecf7241685279d84008ee7616122b9d87198ce7617e6239d99a88f6764d9a2d9d87a88d67616a2259d95548e6761a222ca094cec3124633b0c5310cec3ca412a93e9d870d8ba761a36369d849989a7611663a9d87198aa761716329d85ec88a7655ca0dd89e4ec304c593b09671a4ec279c7e11249d977c89c72713b0b09144ec2c6c613b3b71104ec32cc7e3b0d2b178ec33ac6e3b2a1d04aa49c7616123b1d84958ac7614d6331d847588c7612aa3d1d864e8b4763f920cec9a8ec204c4a3b20e11c8ecc874523b0813188ec324c423b0b091f0ec204c5c3b0ed31b0ec2b4c4c3b09551d0ecddc4543b1fc9064e4c8761426221d8fc98f0766d5a2ef8960ec386c683b0d1b120ec24cc703b08b3140ec38cc603b0b8b100ec22ac49593fed85848bfb6133a37ed840989fb616863bed86a18afb6107a33ed9ba688fb617b23ded85698b7b61da635ed85c5897b6193a39ed84598a7b619da31ed84958b16243db099d1f76c262c5ddb0e1b1b76c37644ddb08bd06a14ebb6133a2aed90708cbb67d6222ed85f98f3b6117a3ccc9676c204c69db0a131276c244c71db346d1476c2d0c61db0e1b1076c246c7edb0d1b17b6c24cc6edb0b3313b6c22cc76db0e3315b6c2fcc66db0c8b11b6c2d2c7adb082b16b6c36ac6adb0aeb12b6c3a6c72db085b14b6c25cc62db0e0b10b6c3c2c7cdb0bab1736c2e2c6cdb08ab1336c7eac74db0b9b1536c838464db0bd91136c376478db2c051636c7e545c29346d84ce891b61026386d86fe8a1b610a6306d8fc9881b612ba3fad85758beb61dd637ad84f589eb617d63bad84998aeb6166633ad845988eb61d663dad85058b6b6131635ad8515896b6185639ad8ff98a6b6156631ad85ec886b61bb23ead90708bab673ca09549b56ce8b4193926ad84098eab66cb22aad94568cab6140622ad94648f2b619062cad8ff58d2b64ef20c929256cbe24715b272d06ec4a2b6133a30ad84ae882b64d0a3f2d85758bcb61686372d84998ab324e5b08011d96c2674565b0c191996c28f4465b346106c04f4b62f4a31a89696c2c246a5b08131296c7e4c725b0c531496c2d0c625b0b1b1096cd9c47c5b0cb31716c34ac6c5b0ceb1316ca4e412a93a2d933082c22545b08db06e34c8b616660c6a9116c2c24785b08131616c324c685b2f511216c2b4c705b09d31416c7f24605b314106a1480b610b63fcd85848bf36102637cd874e89f36153a3bcd92e68af36192633cd9fe888f361e523dcd8bc98b7365df235cd945082d8a4b9b08131ce6c2b4c539b08d318e6c350c439b2ba106b14fb363f7a32b49766c2dac6d9b34cd1ec849b3610e63acd9ec08fc42559b1feb05014cb36131a22cd8bc882742799b09331666c262c1bb134cd8499893361c6633509c66c3004519b1fc106844c3361ee20d089066c25ec7e9b0bfb17a6c3d6417f1374d84ce89d36107a3b4d86fe8ad3617b2334d997c88d361266098a9ea6c20045a9b099d1aa6c204c4a9b1f931ca6cd934529b096918a6c5f3c429b0bd91f26c324c5c9b277904c54d9361002264d85848e9361e122a4d84ce8c9361026224d9e7a8f1361bb22c4d84c58d1361b16244d85c58e1362f16284d84998c1361666204d84598fe3619662f8d87198de3617e6278d8fc58ee3613962b8d860d8ce3610b6238d87258f63615962d8d85958d6361036258d84758e63613e6298d86498c6361e86218d84618fa3619862e8d85618da3613ae268d857b8ea36105e2a8d876f8ca361c7e228d855f8f2362f3a2c8d842e8d23653ea248d96fa8e2361402288d94748c23618be208d85318fc3618fe2f0d8fff8dc3673ea270d87648ec361ada2b0d87b68cc361b92230d94188f4361e7e2d0d855a8d436170a250d86048e4361a3a290d864f8c4361642210d85c68f83611462e0d875a8d836176a260d85df8e83610fe2a0d84df8c8361b7e220d8bff8f03614fe2c0d873f8d03617fe240d84bf8e0361bfe280d86bf8c03613fe200d85bf8ffd61efe2ff5847f8dfd619fe27f5857f8efd61dfe2bf58bdf8cfd63f7e23f5850e8f7d674823d0096fac20046beb0d8112fac87d473eb22f51b804a7d6191e31f596e48dbd243eb0f6d1f7ac83d45deb0be905014dbd6161226f5917a8ebd618922af587648cbd657b22d74917ac3c5413053cf584ce8b3d6153234f5845e893d612f238f593ba8a3d617b230f593ea8262a41eb0b091fbac3db45eeb17c91bbac96e41405277584ce8edd613d22b75841e8cdd6656a23759aba8f5d615c20c8e96bac3ab459c935758400895d6161239759e5a8a5d67b6a31758624885d61eda3e7586e48b9d65f6a36758501899d617d23a75963a8a9d61a42327595e4889d618123c759d58820aa58eb08011a3ac360448eb0e331c3ac34cc50eb0933183ac2ccc40eb0cf31fdac3dcc67492fb58ff58ded6103627b584998eed616662bb585b98ced6105623b585798e2527b6b080116dac2fcc6b6b17f312dac7fcc736b093314dac2ccc636b08b310dac33cc7d6b0f73175ac30ac6d6b0f33135acaf24756b0d81155ac3704674932b584ce88ad669c208129e5ac2c24596b08891a5ac3454496b0f291c5ac24a4516b2e35185ace4d4416b0a2d1f9accf545e6b3b791b9ac3d0c4e6b09d71d9ac2bdc566b082f199ac3b7c466b0e3f1e9ac2afc5a6b1fef1a9ac317c4a6b0ea5189a4e4d61c12293593cc82a72626b1fcd109ac28b47c6b0a63121a4b8d610023635842c898d619163a3585458a8d6126632358599888d619e63c3586998b0d61812343586e083602486b08011c1ac3084506b0a01181accf54406b25011feac23bc5fab0a051beacaf545ba927d584998ef561836098295eacf7541e1533d5867688f5618d63dd585998dae25bab0cf51aeac94044bab2969050c4e756100229d585848c756133a21d584098fb561c362ed5848d8db561a3626d5858d8eb561266) (ReplayFast.packedGroup 6 0x2b13872b8cc4e14ee2313868f8f44e173e2d1384518d44e14c6251385f18e44e3f4e2913846d8c44e1576211384138f84e15922e13877882f326c271fb104604984e1e123a13855d8a84e18f63213855482b224427386311614f04e1e122c1386ce8d04e126e241384d78e04e162e281386578c04e125e201386978ff8e75522fe393788df8e14c627e384518ef8e1bba2be3910c8cf8e17c623e38fd38f78e10ce2de3846d8d78e15b625e3855d8e78e18f629e385838c78e723221e387038fb8e15922ee39c0c8db8e1de226e39d8c8eb8e5be22ae3857c8cb8e3f6222e3858c8f38e15522ce384ea8351269c708011271c360471c70a191471c348415b130e384008838e14023f638be08bd8e1ae23763866c83b124ec70f7506fa4ed8e10262b6386498cd8e10462363858a8f58e160a0b8496b1c2d0c6ac70d4312b1cd47472c73a6314b1c3db41939316384098858e1d3a3e63854e8b98e11da30509b31c7f244cc724511fe84e98e10262a6385698207264c70b091131c204c78c72bc304844b18e17ae3463845289f1248c70ae118c14e18e170e286386238c18e11b6206385ed8fe8e12ce2fa385338eb726f4727311ccc49e8e10023ba385848ae8e102633a38fca88e8e18a63da386498b68e19da35a38ff68968e524639a387148a68e51460c0898d1c380c1aa521a3854682d427d472a431d214ba8e15b236a39fa8826124d4733a51d51c360455471fe9056c4ca8e1ce222a3868a8f28e18122ca384aa8d28e150a24a384588e28e40420ac49451cbc8c61470e851051c22c47e4735d9056c4bc8e1002372384d889c8e1bca3b2385008ac8e1b823323860188c8e4b123d2385288b48e1cf209429a91c2a141589252385848e48e1e3a20309491c2004624708131091c25547c4708a91711c314c6c470a711311c39c474470c931511c3604644709a31111c9ca478470dd31611c2b64684732e1042c4908e3f262f509c11c2c1c50470f071811c236c40470adb1fe1c7e9c5f870d6719a04df0e113a27c384aa8ef0e18a60cec95e1c3724678709c911e1cd70c11393dc399618b70e174a23289ae1c25544b8709d3040e4e70e15c2090e94e1c367463870c1310e1c3b747d8709dd1761c3b0c6d8709c31361c370c75870ef71561cfd0c598532c39dcc8300245870e8d1da14f30e176a0b749661c2f8c69871fa71261c236c71870f5b1ccc4a30e1dc20bae9861c2544659920c3857082a3a7e871fd519a14bd0e1c123743941889d0e1a520c489da1c2ed456870eb505ba4cd0e2f4a234387528f50e1dc62d438fd38d50e11b62543869d8e50e104e294386008c50e176a214387668f90e179a2e43850e8d90e11420df09321c220c1a193a4397cc8300254870edb1921c8f045085224395c18367278870c131621c5f8c68871fe31221c5e8c70870d2304c94a10e1b3a304387ad8810e2fb63f83846d8be0e3fb637838fd389e0e154e3b8394fe87f8a570717e319c1c7f8c470708631dec4f60e15d62d8384f58d60e1266258384598e60e16d629838ff989ec263070ee105fb4860e100638309f41c26b417ed2e8385c98250a6d0708131341c284c75071ffd1541ca1c4168532839a2082d9a45070c011e41c3c2459070d411a41c2d04490708311c41c30c451070a311841c38c441070d491f81c2d245e070f491b81c3bdc4e070f811d81c85f456070e9d1981c39b446070f2d1e81c900c5a070f251a81c22944a070cb71c81c24dc520726031881cd0a442070b271f01c236c5c070dc71b01c228c1699260396018e80e11462a039a018c80e1c8a220397208f00e47e20a069601c3754680708a318a44900e2fae3803957e8a00e14d2300386848800e1e763ffd845d8bff6197637fd846d89ff615b63bfd8fed8aff6164e33fd873d88ff61c0e3dfd90fe8b7f662fa35fd865b897f61b3a39fd9ae48a7f61a4631fd87918f76243fb34291f7ec24dc5dfb33011b7ec2c944dfb0cb71d7ec228c12892afd85348cbf61a1222fd879d8f3f611762cfd865d8d3f611b624fd856d8e3f63fb628fd85938c3f61c0e20fd95be8fdf668522f7d849b8ddf6164a277d865b8edf617ca3e5c95bec367466fb317d11bec32dc7afb0be516bec39146afb0c4512bec346472fb0ddd14bec348c5d51317d87128d77242fb099d1f3ec2dac5cfb0ceb1b3ece6444cfb09331d3ec32cc54fb0b37193ec2bac44fb085b1e3ec2c6c58fb0b431a3ec350c48fb207d1c3ec37f450fb095d183ec2a0c6f79207d84098fef619262fbd87418def61e6e27bd85028eef6677a2bbd857085f5a677b0f2511dec22947b7b0cb716dec24dc6b7b0be512dec3bf46a7939bd842d888b2537b0b0918dec204c437b0cf31f5ec21ac5d7b0e1b1b5eca0c44d7b0e091d5ec350c557b2501195ec33b4457b0d291e5ec2b4c597b34d11a5ecdf646eb924bd84ce8e2f6405a28bd84998c2f61c3620bd86cd8fcf616862f3d86a18dcf616c6273d86b18ecf63fba2b3d879e8f572667b0813119ec216c7a7b22b1169ec22541925353d86ce894f61a4a393d87928a4f6114a313d875b884f6196e3e3d849b8b8f61c32363d8622898f6140e3a3d87038a8f6120e323d846d888f615b63c3d84ed8b0f61ef6343d8593890f612ce383d85bd8a0f6130e303d8433880f61df63fdd97208bf762fb237dd852c89f7618b23bdd86ee8af76147233dd879188f761d723ddd84f18b77619a225dc9aeecc8e41d6d25dd85e2838d273bb0d4d14eec3ad412ed31dd86e388776178e3edd846d8bb7615b636dd84b389b7610ce3add97208ab762fc632dd8ff188b7616462b5c9e6ec3a3459bb0bb51a6ec2dd449bb251904e64e376161228dd84098c3762f9220dd877a88d727ebb081317aec284c5a59375d858489d766f2220509daec33ac57a12b5d86ce8cd76463237f091aec7e4c19d93d5d84ce8b5761026355d84ae89576656a395d85758a57615a632b098aec353442bb092305f64f97611460e44972ec204c6cbb2ecd132ec9e7474bb26cd152ec24cc64bb)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5b100dc232c7fd73b6317f5c8d2c6fd73f1313f5cf3cc77d7386315f5cc77467d735eb11f5cde8c7bd70d5716f5c2e34768535eb8600897ae1e1239eb84188a7ae1c6239dc98f5c322c43d70aeb1f75cca845dd733d11b75cabac4dd7389d1d75c385471d52aeb84098cbae1a8622eb94758f3ae1d062ceb87698d3ae190624eb842c8a70271d739d51c4e4a3ae133a30eb8409883ae1a863f6b85a18bdae1da6376b935689dae4e3a3b6b841e8adae1166336b85c58816246d708011eb5c2c245ad708131ab5c274c4ad70ad31cb5cfeac52d7093318b5c33cc42d70b0b1f35c262c5cd70a2b1b35c386c4cd709551d35c350c54d709c91935c239444d70ae51e35cca8458d70c7d1a35c302448d70eeb1c35cd38c50d70b331835c280440d70f7306b84feae10022fab85848deae16e627ab85758eeae65422bab86a18ceae1a3623ab858d8f6ae11662dab86598d6ae1de625ab85c58e6ae1a5629ab86ec8c6ae12aa21ab84e48faae18122eab8690835c26d570e691355c385c75570c371555c3d3c65571fcf1bd148aae10023cab84ce8b2ae125a34ab8552892ae565638ab84b48a2ae1ad230ab9d95882ae14fa3f2b876c8bcae4b9a372b85c589cae41420a9c9d95c3b841d1d2b2b85848ccae1026232b90958f4ae153a2d2b874e8d4ae497a252b84e98e4ae3f92292b95408c4ae7d4209549095c204c7c570b6b1715c23ac6c570ceb1315c24cc745708b31515c32cc64570aeb1115c2e6c78570b1b1615caa0468570d631215c3d4c1a85382b87318a0ae4696302b91e5880ae13ae3fcb857b8bf2e105e37cb871f8de8a4f9708a51de5c3c94125d2bcb855d8cf2e160e2e5891e5c30047b970d9d16e5cab2c6b970e6912e5c33a473970ee914e5c245c63970a3710e5c293c7d970a631765cddcc6d97084f1365c3c9475970ee11f254ab2e1dc232cb9a6588b2e51963ccb870b8b32e71960b169a65c3d3c49970caf1c65c22947c9528cb93988c32e4e9620cb9f258fd2e114a2f4b87928dd2e126e3c0a93a5c30dc73313b4b94a98ad2e7232334b857c8984a46970f091ea5c36745a970c131aa5c3b0c4a9709c31ca5c2f0c52970dd718a5c3bdc42972c93052f4f92e18022e4b87848d92e123a264b99b98e92e79e62a4b8fc68c92e7e26224b92c58f12e10622c4b87188d12e126e244b865b8e12e1d6e284b98ee8c12e6f66204b84518fe2e14c62f8b90688de2e1e9a278b85a68ee2e17c62b8b9c858ce2e1d6a238b84338f62e1b262d8b856d8d62e1a4e0bec92c5cf02c731737b314c5c834463173d9110c5ce42c7d170d931745c23b46d170c9d1345c5fb4751727311545c8c64651738631145cd22c7917248b1645c298c4e15348b84cb8de8a49170c131c45c228c51170be31845c7e9c411708db1f85c259c5e1709931b85cec2c4e170b971ccc4ec2e132a2b0b9ea98cc2e1b06230b86ce8f42e1bba2d0b84da8d42e1b1a3cc29285c38141df1390b84098a42e1926310b842d8842e14b63e0b84998b82e1166360b870d8982e13d63a0b99508a82e43da320b85a18882e6e9a32b49e05c3c245817092f1a05c34bc48170b171c05c228c50170a631805c886440170be31ff9ce6c45fe71fa71bf9c319c4fe708db1df9c276c57e70abb19f9c2c1c47e709671ef9c279c5be70d871af9c2b244be72e411cf9cec6453e736f318f9c7f9443e70e351f79c38145de70a1d1c8c4dbce1b3a26f386098ebce13262af3870e8cbce106622f384de8f04a79e70c011679c367469e70ce91279c3ba471e709171479c28dc61e7084f1079c293c7ee70a631bb94bdce581229109bb9c88644ee708a31db9c5f1456e73c2905f14cdce1802237386ce8f5ce190a2d7385988d5ce11ca257395398e5ce19d2297387748c5ce122e2173851b8f9ce149e2e7385318d9ce443226739c1185f1274e70ef105644a9ce3f1a32739439889ce1a5e3c73849b8b1ce162e34738657891ce14c6387391698e66250e73f931839c364c40e708ed1fd9cdacc5f6720d11bd9c38cc4f670d331dd9c3ccc57670ab319d9c24cc47670b331ed9c22cc5b670eb31ad9c28ac4b670b6b1cd9c386c5367096b18d9c7fcc43670a5b1f59c2fac5d6732a116b14dace180226b387848eace7b222ab3864e8cace2fda22b398598f2ce46662cb386188d2ce1c6224b3875b8e2ce14c628b395998373261670c011059c36747e670b351799c22d46e670b9f1399c298c76670ecd1599c209c66673023061348cce18023d3387848b4ce6f4635338ff0894ce1022393385c08a4ce172e3133918c884ce63ba3e339c318b8ce14c636339a19898ce11b63a33841d8a8ce3f4e32338bf1888ce186a3c33851a8b0ce1b1a09d09a19c367448670c131c19c247450671ffb1819c2c1c406709671fe9c279c5fa70f051be9c264c4fa72e411de9c265457a717e319e9c20cc47a723a91ee9c7f145ba708671ae9c26f44ba70adb1ce9c377453a7093b18e9c349c43a70b231f69c26d45da708711b69c3d344da708cd1d69c2b3455a70bed1969c2e3416e922d387848f34e1eb62cd3866d8d34e1db624d386ed8e34e11b628d3856d8c34e13b620d385ed8fd4e3f4e2f5387838dd4e1376275386038ed4e2fc62b5385648cd4e1e0a2353866a89ac27aa70be316a9c7e9c6aa708db12a9c259c72a72e411e4e4a54e1e12315386ce8854e14c63e539c0c8b94e72323653846d8994e3f4e3a5385f18a94e2fc6325385918894e5c823c539cc48b14e1bba345386b38914e159238538bda8a14e15b6305387788814e184e17cc9fc9c204c5f270c931bc9c216c4f270a5b1dc9c24cc572708b319c9c262c47270ccb1ec9c28ac5b27089b1ac9c3ccc4b270f4b1cc9c2554532720d118c9c2c1443272ea31f49c2e145d27081904114da4e1662269384728ea4e170a2a9386048ca4e118a09549149c3bf4135d3c939b098351259270be31a49c7e9c492708db1c49c2aec51270b071849c2b2441270e9513584fc4e18022f1387848dc4e1b3a2713859a8ec4e116a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ce786798d39e131624e786658e39e145628e7870d8c39e113620e79e938fd9e72f62f679b498dd9e11062767863e8ed9e5d06082295b3c5e4466cf0903060648d9e176a3d6786c68849a5acf0ba507474d59e174a09ae92b3c200472cf099d14b3c25a462cf0d6910b3c3da47ccf0c5d1733c36946ccf0ea51333c7e3c74cf0c4f1533c239464cf33991133c332c78cf0acb1633c24cc68cf0b331233c272c70cf0e9b1433c362c60cf0e2b1033c3dac7f4f0ad917d3c25546f4f0b1513d3cff44774f0ea315d3c3a74674f080906e248e9e1d4a099e9ed3c80ec5b4f0b451ad3c34944b4f2aa71cd3c3d0c534f09d718d3c2bdc434f082f1f53c3b7c5d4f0e3f1b53c2afc4d4f0b2d1bd14ea9e136a2b5c9553c3cb4654f24a71e5348a9e1dc20cae9e53c3b84594f09af1a53c3cbc793524a79b938e29e1cd228a7870b8c29e186e20a784a78fc9e1e9e2f2784e78caaa6e4f2f731393cdecc764f20d11593cf644624d332797708cb32464f093310f64f49e1e122d27855d8d49e158e252785648e49e143a2927872882c32624f25bb16e34849e1e123e2787ad8b89e19b63627876d8989e11b63a27856d8a89e13b6322785c38889e1d8e3c2784dd8b09e1c8e342785ba8909e15923827875a8a09e143a302787288809e11ea090c9fe3c3a3456852fc787b68df1e6e0e0c9c93e3cd81c18253bc7855d8af1e158e33c7856488f1e1ca23dc7850e824325b8f0f091ae3c36744b8f0c131ce3c3184538f234718e3c7eb4438f086d1f63c31b45d8f0cd71b63c3ddc4d8f0bcf1d63c30fc558f0ebf1963c2524458f39991e63c3d6c598f0cdb1a63c5f6c498f08db1c63c2b6c518f1fdb1863c371c418f0b3b1fa3c309c5e8f0aa71ba3c37c44e8f09cd1da3c5ed4568f0e7519a3cdc241bb9234786008f51e16122d4786ce8d51e102625479e838e51e1eda2947864e8c51e2fda21479b838f91e65422e47863e8d91e15d6264787758e91e1bd62a4784998c91e1666224786598f11e13662c4786798d11e1616244784c58e11e1996284785158c11e4276204787b98fe1e1b962f8784658de1e3f2a278785e48ee1e13922b8784728ce1e15ca238784f28f61e18122d8786828d61e7216258786388e61e69c6298784698c61e61c62187865a8fa1e450e2e8796438da1e166a2687845a8ea1e139a2a8786c68ca1e5e0e08269143c30bc790f2f7b1a854b21e1b3a348786098921e7e0e388787618a21e1386308786eb8821e1dee2cc29f83ce18c6a152f07959082dd26e0f08131383cbeec760f0b431583c350c660f1ffd1183c2b4c72153d0786008b41e1b3a350786098941e700e3907869a8a41e166a3107849f8841e17be3e0785c68b81e16ea360785c38981e188e3a07846d8a81e17b6320784b38881e14ce3c0797208b01e2fc634078ff18901e2f4628f09c03c3004500f0f091803c3674400f29fb1ffdca70c5ff736fb1bfdc8c644ff70d411dfdc20c457f70e3119fdc25dc47f731dd1efdce18c5bf70b8d1afdc3ad44bf70b751cfdc9e6c1e9929fb86008c7ee1c8221fb86eb8fbee1aae2efb9c318b7aa6df70c01137dc367475f729c3157dcde8c65f708e9117dc2ba479f70acf167dc2e3469f70eb5127dca9ec71f70933147dc33cc61f70ccb107dc28ac7ef73cc317bdc2e1c6ef70c4713bdc236c76f70bdb15bdc259c66f70a6711bdcb9047af73c4316bdc7f8c6af7084f12bdc5f0c6d25397b84ce8a5ee1026317b99e8885ee43da3e7b9ac48b9ee1686367b841e899ee515a3a7b85098d1b254f70aeb193dcca8444f733d11e3dc363c58f717911a3dcbeec48f70b431c3dc27f450f73ae1183dc2ed440f70afb1fddcb54416e92fbb84008deee1a3627bb84598eeee17162bbb86ec8ceee6b1223bb8bcc8f6ee17322dbb93428d6ee18320d8092ddc3c2473770c1314ddc29946377096510ddc215c7d7717b7175dc2d3c6d770b5f135dc277c75773999155dc3d6c657717db115dc236c79771fdb165dc281c69770b87125dc7e9c71770aa7145dca8ec61773f3b105dcb7ac1ebd3f3b84ce8bcee1026373b87b689cee193a3b3b909d8acee1266333b857588cee41b23d3b99508b4ee1426353b858a894ee67a2393b94e08a4ee510a313b8bcc82572427708131f1dc28ac5c7709551b1dc274c4c77390b1d1dc7ff477352a3b86ce8c8ee11ca223b85728f0ee1c3e2c3b85378d0ee1146243b85228e0ee17c6283b868c8dfc2607708a30522480ee1e123fdb86098bf6e1e5a37db98cd89f6e73363bdb96cd8af6e114a33db97b988f6e6f663ddb90688b76e4ab635db9f4d8976e1cca39db84b28a76e10ae31db8bdb8876e169e3edb85af8bb6e133e36db853189b6e65b639989d6dc2c6c55b739d510a04cb6e1eb622db866d8f36e11b62cdb856d8d36e3f4e24db87838e36e17c628db8fe28c36e2f8620db84518fd6e18e22f5b870f8dd6e1662275b84728ed6e18122b5b86798cd6e15e6235b84998f56e16662d5b85a58d56e15963d6292adc3c2472b70d9d14adc304c62b7086d10adc31b47cb70cd7172dc3ddc6cb70bcf132dc30fc74b70ebf152dc217c64b70a63112dce66478b70f5b162dc336c68b717db122dc236c70b70adb142dc7f6c60b71fa7102dc309c7f370aa717cdc2f8c6f370ecd13cdc2c8c4fe13b9b870d8ae6e1686339b84a188e6e65423d9b99208e98a5b370ee11acdc26bc4b370f2f1f4d4e66e129e299b84e78fa6a63370edf10cdc2afc7d370813174dce0ac6d370d13134dc284c753722ab154dcdaac65372c9b114dc22947e353c9b85d78dc6a5937309b1a4dc2dac493709331c4dc38cc513734091f8d4c26e5222209b998d8fc6e46962f1b87708dc6e131e271b86578ec6e126e2b1b858b8de8a66370b09118dcdecc7a3720d1168dc8dac6a370c9d128dc39b472370dc9148dc7f2462370f6d108dcc7ac7c370933170dc332c6c370a2b130dc386c7437089b150dc847464370955110dc350c783732a1160dc31f4683709eb120dc37ac703708b3140dc32cc6037) (ReplayFast.packedGroup 6 0x366f9237899be11663a6f87998a9be1de6326f85c5889be12123c6f87048b1be1bb2346f86988916248df0b091c37c24ac50df08eb1837c346c40df0e9d1fd7c350c5f5f0b431bd7c7f244f5f09551dd7c38547a992baf85848cebe41a223af87998f6be11662daf8ff98d8ba6b5f080112d7c7f34735f37a314d7c2894635f2dc910d7c36947d5f0ea51757c5e946d5f0c9f1357c317c755f272f1557c98bc655f37011157c2fcc795f17f31657c7fcc695f09331257c2ccc715f08b31457c262c615f0dcb1057c3ccc7e5f28e91797cd6246e5f1fe906c049cbe1a2a3b2f87388acbe41d2332f84e588cbe1b963d2f84998b4be1666352f8679894be1316392f85158a4be1a66312f84aa884be41a23e2f9ac48b8be1d0a0c089b17c31244c5f0ec91a1b4e8be17e62a2f84998c8be1316222f85ec8f0be7b6a0dd89617cc0bc1b5d342f91948d6a2485f0b091c17c3ca4505f09291c9a4c0be174a202f87968ff3e465232c297e7cd0dc6f9f0bbd13e7cb73c779f0f4315e7c275c679f0af711e7c20bc7b9f0e3f17674b73e6d9e35cf87348973e1c2e39cf861b8a73e1e9e31cf8fe78bb3a439f08a5076c4fb3e74c60d429767cccdc7a0136cf879689b3e1e123acf86ce8ab3e429e32cf851288b3e114a3ccf86928b33e452634cf98a78933e529e38cf877e8a33e1afa30cf847e8833e1a5e3f4f87978bd3e175e374f84c789d3e195e3b4f86ee8ad3e164e334f879388d3e114e3d4f86538b53e11b6354f856d8953e13b6394f85ed88cda529f0efd049b4c53e1dfa0b1690a7c36747c9f0efd1727c35f46c9f08fd1327cb13c749f0baf1527c263c649f0caf1127c24dc789f0b17159b4b13e5ee6344f9bd98913e41a2384f9ec88a13e67a2304f9b1b8813e57ee3f8f93c78be3e1aae378f84bb8bcda4f1f0f091dc7c3674571f0c1319c7c2e34471f2a8f1ec7cea3c5b1f1fad1ac7c29b44b1f0bcf1cc7c30fc531f0ebf18c7c3dbc431f0ddd1f47c3ad45d1f17911b47c2c9c4d1f355104064ea3e721e2cf69547c3004651f0f091147c3674791f0d411647c2d04691f08311247c30c4711f0e311447c3bdc611f0ddd1047c3ad47e1f0b271787c3c9c6e1f08db1387c2b6c761f0dc71587c309c661f35eb1187c3d347a1f0e6d1687c3d8c6a1f0c9d1287c5fb41b99390f86008a43e1e12310f86ce8843e1c823e0f84a08b83e3fc2360f84088983e18223a0f86eb8a83e1702320f844b8883e1bba3c0f84828b03e164e340f846d8903e1076380f853d8a03e19f6300f84e88803e7bc23ff7933b8bfde2faa37f7868189fde19323bf78451890a257ef0f0919fbc367447ef0c131efbc29945bef0d651afbc2d3c4bef0b5f1cfbc277c53ef0a6f18fbc3d7c43ef0ddd1f7bc24145def17911b7bc2c9c4def08db1d7bc33ec55ef0eb9197bc2ee445ef09e91e7bc27f474c12cf7979b8d3de171a24f786008e3de1e1228f786ce8c3de18c220f785b08fdde1aea2f7784ba8ddde58ee27779cdb8edde11d22b7785748cdde1b1e237784828f5de2f222d77933b8d5de19f62577857d8e5de11b62977856d8c5de15762177861d8f9de5dc22e7785648d9de1ca209d0933bc3ae474ef3ae1153bc2d9464ef0d55113bc27f478ef3adb05a14b1de1802347786ce891de1e6a387784b78a1de2f22307792db881de11b63fb786a38bede101a37b7860689ede1cda3bb784fe8aede193a33b785a188ede1c363db797dd8b6de126635b791b5883624b6f3bc707844e6de180229b787848c6de1b3a21b786098fade11822eb7866d8dade1db626b78bed8eade15b62ab784ed8cade3fb622b786138f2de13762cb785538d2de159224b79f9b8e2de138628b786e18c2de1d9a20b7865482f327e6f0ddd06ce4bcde1b3a373785ef89cde117e3b3785678acde1bba33379dc08e662466f1fa71e9bc3c1c5a6f09bb1a9bc2d9c4a6f0c071c9bc2b24526f2e41189bc3a54426f0ef11e9c4f8de57960f08971bc3ad4117d363787b6898de5f8e3a37864e8a8de46d63237840e888de76f23c379193839aa586f0e5105644d0de7b4e243785128e0de17aa28378bea8c0de1542203787318ff5e174a2fd786d28df5e1d4a27d787968ef5e5dae2bd79ab38cf5e1e5e23d784c78f75e195e2dd7849b8d75e162e2de692ebc367473af17b514ebc39d463af0ddd10ebc2c8c7daf30a107714bb5e100236d784ce89b5e10263ad79aab8ab5e1cba32d7846188b5e19863cd785618b35e193e34d7862f8935e166238d784728a35e170a30d786658835e15963f5784998bd5e16663757871989d5e16e63b5784e58ad5e15e6335786c588d5e1c563d5794748b55e4d4609549aabc959c4aaf3d911cabcbdcc52af37b318abc300442af0c611f2bc2d845caf2f971b2bcba5c4caf08571d2bc5edc54af0b4f192bc2d7c44af0e1f1e2bc8e9c58af08c11a2bc239448af0f5b1c2bcfcec50af08db182bc3d7c40af0bb51fcbc36347d2d2f9786008de5e19ae279787bb8ee5e179e2b97861f8ce5e10be2397844f8f65e11822d9784728d65e1eb625979f9d8e65e11b6299785da8c65e1b1a2197859f8fa5e170e2b42974bc2ed46d2f0d8d134bcf25c752f0b9f154bc3adc652f0a4f114bc2e5c5bcd3c9786008b25e1e1234979c8b8925e4a2e389786188a25e1c623097865b8825e11ca3f179f9d8bc5e12ee3717875a89c5e79ba3b1785ba8ac5e2fda331787c388c5e193a3d17856d8b45e1cda351785e38d7aa4a2f2c171e0b4e45e1802291787848c45e3fc2211784088f85e132e2e1784e88d85e11ca2617851d8e85e7e762a1784ed8c85e1aae221784238ad0a782f35e716f34b05e1802341786ce8905e1a6a3817845a8a05e16ea301785c38805e1f0e3fe7846d8bf9e15b637e7869d89f9e104e3be7849d8af9e178e33e794a188f9e10e23de7847183d325bcf23671ccc4d79e180225e786ce8e79e102629e784748c79e15d221e784278fb9e11ca2ee79f9d8db9e159e26e7875a8eb9e16ea2ae7953d8cb9e170e22e784998f39e11b6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7341853194d0619e26341858390d0611b67d41879d975063f4e6d419e4893506146a3948baa0c3674aa830edd3b205950642fe4541af209e50682825941a8a09a506a5024941856f9c5069c820a8ea8a0c353cc2834e4106fb505063f4a7e41a7208383abc8308df3720c223c9c8308a533005d9061e125641860999906e882464186d69e90610da5a4186369a90619ae4a4185e79c90611be5241b30098906124a4241842f9f10614c65c4186789b1061b9a4c41bd408309ae8830d9d2a20c304cc88367812220c2774f0830ec32c20c270cd0830dc32420c2f0ce0830e932820c375cc0830adf2020c32fcff0335df2fc0d9804df030b2527c0c2494ef030a9f2bc0cdf7c14bd6781860091e061b3a7b81a4c096e0619d26b81877492e06122e738186a794e06169e638186e790e06cc027d81859297606124a6d81842793606149e758185319560619e265818412916061e0e7981856d966061d76698194d48e56293030f0938c0c304ca303548130c0c7e9483030e653f40c2594bd0308573740c337c9d0366013b40c2494ad03099f3340ce37c8d030f073d40c2b6cb5030cdb15485aa06176e4a8185bb9ca0645066600a940d5204c503095f2140c20fcf90366012e40c2294d9030b252640c2494e903335f06875520615c26500b240c378c89030cd506125e2061026588184c59a2061716488184999c206116650818475982061a364081874e9fc06153a5f01921182d0ade031f9718d453c062fb6770195108a90aae03099d3380ca3248e030a2b3d80c24acb6030d2b3580c24cc960308b33980c32cca6030aeb3180ccbe486030b8b3e80c2c6cba0336ed04ae5b406164a4d0184929d406143e550196af83a7aca03217f2280df804f2030a0f2c80c2294d20328c92480c28ace203092b2880c24ccc20308b32080c38cc65dd7e01b30097806114a6e01859293806102e760184079580611465a00b300cf6448c030e9d3d00c87fc15395a019aff9a80611d64a0186759c8067b2252019ff0988061166420186599f006164a5c0184929b0062fee4c0185c59d00616365401840799006181e440185f29e0061a86580185319a006110648019b9f9c0065b7e50018fd39800610ce40018bd88fffe11b62fff856d8dffe164e27ff87038effe7a022bff86a28cffe13d223ff868c8f7fe13b22dff854c8ad226bff0e9d12ffc2a7473ff0e6d14ffc5fb463ff26ff10ffc204c7dff3f5d177fce42c6dff259f17a849bfe18023aff85928abfe124a32ff840788bfe181e3cff85318b3fe6e7e34ff8fd3893fe10ce38ff846d8a3fe15b630ff87ad883fe104e3f7f85938bdfe178e377f9ebf89dfe119a3b7f8bd88adfe3f62337f9f1b88dfe194208c09ebfc30045aff0d9d1abfc26d44aff0db51cbfc377452ff08c118bfc21d45291217f87878f9fe79022e7f84528f6426cff0b09133fc2a2474ff0e89153fc3b2464ff3b9f113fc289478ff08a5163fc2c9468ff0925123fc8a0c70ff0f2d143fcc37c60ff2b3f103fc303c7f7f080f17dfc37dc6f7f0e0f13dfc2a3c777f0d0f15dfc223c677f081711dfc298c7b7f08a316dfc30046b7f0f0912dfcdcfc737f1fa714dfc219c637f08db10dfc2b6c7d7f0f5b175fc2aec6d7f0827135fc2c9c757f3e37155fc381c657f0ac9115fcf404797f0a99165fc3a54697f0ef1125fc2764717f09e9145fc2874617f17cd105fced2c7e7f1fb5179fc27547925373f86f189cfe17c63b3f85198fe62567f0f09199fc304c467f3a3f1e9fc7eb45a7f086d1a9fc31b44a7f085f1c9fc227c527f0a63189fc33c4427f0dcd1f1fc228c5c7f0bb11b1fc209c4c7f2a2d05a64e8fe1b3a2a3f86098c8fe53be223f876e8f0fe13ba2c3f87618d0fe1386243f86e18e0fe1786283f87498c0fe1bae203f854f8ff7e14be2fdf9aef8df7e19e227df85d88ef7e1a122bdf879d8cf7e664223df846d8f77e3f6a2ddf841382f326bbf0a3512efca6a473bf21b106f14a77e1e1231df86098877e52be3edf92af8bb7e14ca36df873289b7e12ca3adf84cf8ab7e1c3e32df845188b7e17623cdf87228b37e140e34df846d8937e160e38df85318a37e19e21fc4986fc262c41bf0b8b1fafc24cc5ebf08b31bafc216c4ebf08eb1dafc346c56bf316306a14cd7e1cae235f85cf8f57e1a3e2d5f86788d57e6972395892afcbe7c72bf205f18d44a57e1802315f87848857e1b3a3e5f84748b97e1dd2365f848b8997e169e3a5f85278a97e109e325f84518897e17623c5f84a28b17e140e345f87038917e11b6385f856d8a17e1576305f845d8b87a40bf0b9f1fcfc9e7c1a3d2f9f85cb8de7e132e279f85348e562773f081315cfcf644673f0e9d11cfc2a747b3f08ed16cfce6f46b3f390b12cfc24cc733f0ad31d404a67e133a319f84098867e14ba3e9f872e8ba7e1e86369f866189a7e15863a9f87898aa7e1126329f84eb88a7e11ee3c9f857b8b27e105e349f876f8927e1c7e389f855f8a27e2f3a309f842e8827e1c263f1f86898bc7e585e371f97678d47a4e3f0eed04664ec7e1c2a2b1f8fca8cc7e73aa231f86a18f47e7a9a0b42968fc3b245f9d351f9ad78947e543e391f85128a47e114a311f85928847e191e3e1f9d0f8327a5c3f29a91b0fc2b244c3f0b7106844e87e195a3ea2950fcb07c643f0c8f110fcb724783f0cad19dc4b07e1612341f85f88907e5ede381f84448a07e1542301f84008807e16123fef92178bfbe61de37ef849989fbe1c663bef860d8afbe65de33ef845988fbe3f963def84958b7be11d635ef868d897be12aa39ef854e8a7be1a8631ef8694887be13063eef87048bbbe13e636ef865989bbe2f163aef85ec8abbe5bb20dd89977c200445df0ef31e77c2e2c59df09091a77c382449df0bd91c77c376451df0dc1122c4c3be161220ef86798fdbe16d6269097b7caebc6edf2e6f13b7cdc0476df0bf315b7ce8bc66df093311b7c33cc7adf098b16b7c2f2c6adf0a2b12b7c386c72df313914b7c242462df0bd910b7c25547cdf25011a2c4b9be1002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fad3328c31b48ca30cd73d28c3ddcb4a30bcf3528c30fc94a30ebf3928c223ca4a3089f3128c217c84a30f6f3e28c228cb8a30be53628c2ec498a30b4d3a28c371ca8a30bc73228c7f1c88a308db3c28c2b6cb0a31fdb3428c3d6c90a30b073828c2c9ca0a308673028c341c80a30d453fc8c3464bf23091937c8c37749f2308c13bc8c318caf2308f133c8c3564c901479187849ee461a125b9185b89ae4674022a90a5c8ca57c1bed7391860094e46689263919aef90e46719a7d91b8c89764611b66d918fd3936461bc67591866a95646186a659197209164672e2799185b396646184a699184ed92646194238d8b8c8c3004a3230f5b19bf586461e12419184379fa46183e5e9185f29ba4617624e91b1489da4611b65691879d99a46140e469187229ea46110a5a9184039aa4613b64a9184dd9ca461592529194d48c332c5230f092148c2aecf9231ffb2e48c2b24d92329a92648c2214e9230f712a48ca1641c8964918600912461b3a7891845a962461a3e689185d883d3291230c133848cb904a1232f7104c9582461bc6409185f19fc465c825f1199418f402de230cfb2788c2becee2308db2b88c2b6c77496711867d91c4615f67b11846d96c4615b66b11855d92c4618763326b988c2a4410515311878498c461192431186eb8be7afa230b092e88c204cda233d912688d0b84ea230bf12a88dd844ca230c9d2288c35b4f2231fc92c88c23b4d2230f6d2488d2984e223390b2888c350cc2230ed32088c320cfc2309552f08cbde4dc230e2b2708cc8b47fd97611858495846133a66118409918461a3a7a11a6f09684614266a1185699284611a6721184e9948461a866211870d9084612367c11868d9704616366c1184999304616667411845995046196664118719910461b5678118575960465c22681187859204617567011864d94046171660118455900463f567fe185cd97f861a566fe18bc693f8617b277e186ec95f8612aa67e1847291f8613927be1a1f096f86185a6be1a9f092f86147a73e1861e82132a7c328d931f0c308c109943e184ce9f78682c25de1bb309b786583a0d2ca6f0c2674ebc3390b2af0cb3b4cbc321ed22f0c24ccf3c30e332cf0c2fccd3c3082b24f0c39ace3c3085b28f0ddb84c3c30d4320f0c22f4fdc30dd92f70c2e2cddc308b32770c24ac8d4176e1848d95b861a3666e1858d91b8616667ae1845996b8619666ae1870592b86171672e1869594b8617b262e1be708376285c31f8d36705f38610265ce1b2b08324ad9c308132670d7684e9c308b32a70c3cccc9c308f32270c3bccf1c3088b2c70c3a2cd1c30b8b2470c3b2ce1c30f2b2870c22acc1c31fab2070c27acfec30a9b2fb0c2e6cdec30bd927b0c3764eec37c612bb0c2d0ccec30e1b23b0c246cf6c30b1b2db0c24ccd6c30b3325b0c32cce6c30bf329b0c20acc6c3085b21b0cb844fac30e0b2eb0c34acdac34a6126b0c3274eac345612ab0c284ccac309e5175651586133a79618409965861926696184699258613a6716184aa9458611ca6161af309058612c67e61861e8288abcc376613730cb0749cc32fcf06965d986133a566184ae9998651b24661855e9e9862f325a61853a9a98646d60d2ca530c2c24e4c30d1d2930c7f24c4c308ed2130c3db44dd57c6184009718616126c6184ce9318610267461841e9518612ba6461865e9118643da7861845e961861b3268618fcc921862f3270618499941861a86606186c09018617e67fa18fc597e8619566fa1970893e86123677a1876095e86178267a186e091e8616667ba1870596e861d566ba1840d92e86c74273a18fc994e863f923824b1d0c20a4874309e53ed0c9d8c14055da184959b6861ad64da1868d9d68614b655a186a199686168645a1a6109e686d34259a1849991a82d343099d24d0c204ce343098b28d0c87b4c3430bd920d0c20f4fd4356a12f50c284cdd430ed32750c2b4ced433245135655a86102666a19a368324a8d435aa13d50ce98c19395aa185849aa866cc60812a550c2004e5430b092950c2674c5430e692150c25a4f9430d692e50c3da4d9430e172650c30dce943094f2a50c3d3cc9430ecf2250c273cf1431fcf2c50c3c04d1431f9d2450c2764e143098b2850c362cc1430b8b2050c24ccfe430b332f90c22ccde4317b32790c2fccee43090b2b90c216cce430acb2390c31acf6430c9b2d90c31ccd64308eb2590c346ce6430d432990c2d0cc6435c212190db884fa4309f72e90c2294da430a2d2690d5484ea430889168f554861612652184099148618927921a71096486a4426921a210924863fe27121864e944863f2661218649904861da67e2187419788614a208a8b710c5e947e514e2184099d886a4425621864e998863f26462186769e88619265a2184119a8864a024a2187699c8861f0a3358a910c2c24c4432f512110c3ca45df17c21863a834b2b843092d3610c2b8413ed4c2184099d0861006542185729908648a20c92a210c2c24f0430f512c10c868cd04338dd126c520861002702184ce94086ef82602184b4900861ad27fc1872797f061d9e6fc184ec93f0661be7880bbe0cd9fcaf836bc133e0c28948f8317a53de0c85fcb78373c133005af06d5024bc1879697702e783081329e0c244cc7830b1321e0c283cfb8308a52b8057706ca826dc1bce0937061b5a75c186e79570619be65c1841f91706197e5480bce0d8704b3831fa534e0c353c9383095f38e0c237ca3830adf3780587061e1241c186ce9fb0618265ec1b3009bb06164a4ec184929db06fe8256c1843699b0618da46c185e79eb06187e5ac1875f9ab06113e4ac1842f9cb0614c652c1867898b061b9a42c184139f306184e5cc187139b30611b64cc1856d9d3063fb654c1879d993063f4e44c187939e306110e58c19e489a306146a48c1846a9c3061bc650c1912198306184a40c187918e4e2fe830c012fa0d3d04de830f413b2053d061e127741860995d06ea826741a94091d061cca7b4184b296d061c3e6b4184cf92d0671be) (ReplayFast.packedGroup 6 0x484986779c126b0e250499100981262fee4049844b9fe2614de5f89859b9be2614524f8986c69de2618c257899ccc99e261eb64789866d9ee261db65b898bed9ae2611b64b89856d9ce2613b653898fed98e26170e438986e39f6263f4e5d89859d9b626184e4d8985b39d626154e55899720996267a02458993989e6261d4a598984379a6261be24989868a9c6261ce251899244986268fe2418986049fa261bba5e8984989ba26136a4e8992eb82dd2ed130f152b44d8a24cd13390b2344ca214f5130e832d44c350cd5130e1b2544c9a14e51309332944c366466796289840990a2614267c89977c9722676f26c898459932261b32748985c583762a913098b3244c2e2c891309333c44c22ccb1135221124e5a2265dc2488984dd9c22613b65089876d8e662c11332b52044c3b4c5ef17f0984fe8354abe13098b3784c24cc66794f09860f9dc262fd2570985f488082ce130c012384c3674f6130f412d84c23a4d6130ce92584c2ba4e6130ee92984c245cc6130a372184c2d3cfa130c2f2e84c3104da130f5d2684c2b74ea1371f12a84c2894ca130bd52284c5f54f2130ad52c84cf644d2137e092484c363ce21333d12884d7bc4c2130df72084c2694109d7e098584978261e126e09871c93826b0e27609862495826145266098570918261bee7a09875296826149e6a098738928261a2a7209a3f89482618126209849890826b0127c0985649702615766c09846d9302619f6740984dc9502613fa640985a1910261c3678099a6c8beeab01342b13404c3644901362b13804c33eca01309fb3004c2b6c801308db3ff8c2f6cbfe30b3b37f8c309c9fe309673bf8c21ecafe30df133f8d9ac4185147f186799efc615e65bf187799afc613e64bf184999cfc6166653f1845998fc6196643f187199f7c615d65df187859b7c62f964df184959d7c61a3655f1977c997c62f1645f184aa9e7c61a8659f185ec9a7c64e5249f199c48e202e3e378b128f8c213cc3e30b2520f8cf644fde30ae1277857bc61bd26ef1bb1882f629de30b093b78c304cade30c433378c37dc8de333d13d78c363cb5e309053578d61c495e30c493978c28a4a5e347713178c235485e309d53e78cbb84b9e30abb3678c3aec99e30dbb3a78c236ca9e30adb3278c2f6c89e30cfb3c78c369cb1e317fb3478c3b1c91e317a73878c251ca1e326773078c26e481e317913fb8c3b44bee308d137b8c2c0c9ee308f53bb8c3be4aee30a9333b8c210c7dc1477187849edc618265b71afd89adc615924b71855d9cdc61d76537185dd98dc611b64371856d9f5c63fb65d71867d9b5c61d0e4d7186d39d5c63f4e5571859d995c61e0e457186139e5c61ece5971933b9a5c65c8249718bc89c5c6159e517185da985c6cce2417186aa9f9c6182a5e7184c99b9c62f464e71860e9d9c62f8a567186f885f32cce30c432338c26e4f4e30e352d38c27f4d4e30b032538c3854e4e30b432938c364cc4e309232138ca214f8e30e1b2e38ce42cd8e30de32638c9a14e8e309332a38c7fb4c8e30ca32238c320cf0e30d5b06e9561c617e668718605921c6126670718759941c61c366071872d901c61a867fb1b4d082d0abf630f0937d8c304c9f630a493bd8c2054af630d9133d8d0ac48f6324413dd8c33ecb7630afb35d8c27ec976308db39d8c2b6ca7630bdb31d8c34ec87630b073ed8c2a1cbb63082736d8c259c9b6309873ad8c21ecab632e4132d8df2c48b630e353cd8c37c4b36366b134d8c30a493635eb138d8c248ca3630e4d30d8c264c836317a33f58c7f4c1b995eb1b7889bac62f464eb18bca9dac61b1a56b184a882742cd630c132358c39b4f56309ed2d58c3274d56309932558c5fb4e56317a32958c2ed42f9962b1857d90ac6120a5530be58c304cb9630a633658c5f1499630f553a58c2654a96309933258c248c89636f112a985e2c6182658b185709a2c61bee48b199e89c2c61b1e50b18451982c617ca40b185229fcc6140e5f3187039bcc6120e4f31846d9dcc615b6573184ed99cc6148e473184b39ecc610ce5b31877d9acc615ce4b3197209ccc61bc653318bd198cc613264331af689f4c611ea5d3185da9b4c61b1a4d3184829d4c64b6e553186c883ae2ca630b092298c2224f2630ec92c98df444d2630a252498c3294e26308a52898c2c94c26309252098c7e34fc634a312f18df084dc6317ab2718d98c43f55763184c5958c6171666318499918c611667a318575968c610b66a31868d8958294635e513918d50c4a4634b913118ddf4484630c0f3e18c267cb8630a5f3618c2e5c98630c1f3a18c228cc32154318600990c61e12443184189e0c61862583185189a0c6196e48318beb9c0c6166e503185f2980c61146403187229ff461c0e5fd1856d9bf4611764fd1853483422efa30f092be8c304ccfa34b9123e8dcf44f7a30a652de8c3994d7a3096525e8cab7c1c1d73d1860094f461e1263d186ce90f46b3a27dd1869a977461cae6dd1868f937461a1e75d1845195746176265d1b248917461b8e79d1922f82f1ab3a34cd134e8c2a3c93a3081738e8c5fdca3a3080f30e8c228c83a30be53f68c298cdda15ed1868192242dda366d12768c28d4eda30de32b68c95443f4d66d1878491b46c1227ad18fd396b4618ce6ad1846d92b4613b672d1855d94b4612ce62d186c390b4615927cd19720973461d2a6cd18482838d299a30d9d3a68c304ca9a357513268c3b0c89a309c33c68c2f0cb1a30dd73468c2a7c91a30cef3868cd77ca1a30be53068c2ec481a30e453fa8d8d44bea30e0737a8c236c9ea30adb3ba8c22ec8aa15751b9a899d4696a23d2ca3a8c3c24f6a30c132da8c3a54d6a309951acc52d4611460996b9a8d4c44a6a30a6321a858d461e764790a1a8cd77cfaa334492ea8d1544daa308db26a8c7e9ceaa30de32aa8c3754caa30cf139c851546180279518784965461eb66951855d92546160e71518564945461d2a615185b890546184a7e519c6688dfabca30c013728c3c249ca30d9d3b28c304caca3))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd93accc3b04ab331f9906c059666133a4599a54c9e6661a3a5999bb8c9a66672164999864a9c666510a5199bf4c986661a86419986419dca2fd33099d2f4cc386cdd330d1b274cc9a14ed3309332b4cc22cccd330c83234cc356cf5330b8b2d4cc374cd5330cbd06ec52a6610027299858494a66193a62998ff690a661a527c9987949726672166c999dbc932668fe274998ffe952665df2649990f6912661812789985a196266116668998499922661236709985c5942661956609985999026617b27f1987ba97c6617666f1986e093c661122379cbb8cd9c641025571993e38ff1ace330a13238cc7e4cf6330c532d8ccec7cd633314105a152c661e127319860994c66120a6319a39490c6619ea7d19b70c974661cca6d1986b29346610ae75198bdb95466ed12651984f79146612a27919b88c964662ff66919856d9246619b63998b88cc37e4a233250b308cc220c82330a993f0cc350cbc33326106ec5b8668b524e1986c691fa2ec330d9d2b0cc2b84cc330c61230cc2d84f43339992d0cd56a4d4330f5b250cc336ce4330edb290cc5f6cc4330d91210cc2054f83308db2e0cc2b6cd83309db260cc7f6ce8330b872a0cc369cc8331fa7220cc239cf0330b3b2c0cc309cd0330b67240cc2a9ce0332e41280ccf404c03337a3200cc3694ffd30ea52ff4c37c4dfd3494927f4c9224efd309232bf4c27b4cfd331a306ee51fa6ed127be9be3496fa6176a6be9a67492fa6cbd273e9840f94fa612a263e9863090fa616c27de99ccc977a6ab526de987ad937a61b2275e9846d957a6107609d0b2f4c31848bd30b613cf4ce664b3d355a934f4c3d6c93d30edb38f4c5f6ca3d30d9130f4c236c83d309db3f74c7f6cbdd3083b3774c29ec9dd30cfb3b74c2e1cadd31fa73374c23ec8dd30b673d74c2a9cb5d309d13574cb90495d33d013974c2544a5d34da93174c2dd485d30a393e74c3694b9d309b53674c32644ced4ce986009d3a61e1254e9848e993a6106244e986189e3a61c6258e9877b9a3a61c9248e9879b9c3a612a250e98570983a62fae40e9b3349fda611b65f6985c39bda61b8e4f6984939dda63f4e5769bdb499da61aea476998ae83d32f6d30b752db4c26d4d6d37d6925b4d11a4e6d32b5d29b4cb904c6d30bcd21b4cdcc41acd7d6986ce975a63faa6d69a4b4935a61bba75698793955a615b665698613915a6139a796985e6965a62fda69698471991a292d30c1338b4c34f4a2d3248930b4c218c82d33b793f34c309cbcd30ee33734c2d4c9cd30adb3b34c248cacd30d6704c9599a6148e466985639e9a6104e5a69847a9a9a61a1a4a6985e69c9a6110652698531989a61a864269a20483adaf8d30a352e34c5f54d8d30c692634c2ed488d174698761951a613860de2b234cc3841699446986009e1a61e12586986309a1a616c24869aad49c1a6106250698618981a61c624069877b9fea6f7525fa9846d9bea6104e4fa985939dea6179a57a99e8099ea670c647a99d5382dd2f7530c132dd4c2474d7530b8725d4c371ce753092729d4c7e9cc7534da921d4c35d4fb530f4d2ed4c3534db530e5305f6536a616ea75a99d5385f8aab530c0132d4c98041e1145a986009e6a61e1259a98ff09a6a6102249a986089c6a6142251a986eb986a61b1a41a9bb449faa6152e5ea9b6549baa611aa4ea984ea9daa62faa56a985da99aa6d55246a9846d9eaa619f65aa9997b899dad5530d9d2554c2fece5530b272954c37e4c5533d012154c2e0cf95338632e54cf02416e96ca984e8932a6107674a9861d952a611b664a9856d912a6158e78a9857d962a64cee68a984f4922a617b270a985c5942a6116660a9868d902a6176a7f2993218350abe530c953794c7fb49e5328853b94c2574ae5332453394cf18415d5472986009eca61e125b29a0949aca610624b2987189cca616925329877b98ca612ee432985c69f4a6c2525d29875a9b4a6e2524d29bc949d4a61b4a55298752994a6196e4529a16483adaf2530d9d2c94ce18cd25323192494cc7744bf57129847e944a61afa2a8eb094c28b45779412986ce9f8a618265e29ba149b8a61d864e2986e19d8a61d26562986eb998a61aba4629846e9e8a6117e5a29875a9a8a653864a2986309c8a616c2522984ba988a6733242299cdb9f0a61eb65c2987769b0a611b64c2986e382532e8530c012a14c3c24c85379c92214c7f84f05308112c14c2844d05308c92414c355ce0530b8d2814c3ad4c05373c92014daf24ff9309d12fe4c30ecdf930a3b27e4c2b6cef9309db2be4c2d1ccf93084723e4cad9cf7930b752de4c5ed4721d6bc9851a92f262faa63c8b9e4c23f4a7930d7d1c8758f261b3a43c9918c9f72670c65dc985ba9b7262f6a4dc986ee9d726164655c995b3997263fc645c9991882d1af3930f092ce4c304cd39352c924e4c2994e3930d6528e4c3d7cc393179120e4c2e34fd930eb52f64dab24dd9339992764c3d6ced9308db2b64c33eccd930b872364c2ee4f5930b752d64c240ce5916ac9847e92b261afa2bf6b964c5ed457ed52c9857098b263f1a54c8a164c3454f99354892e64c2f64d9930dd92664c2064e9931fe91010553261e1264c986309132616c278c99ccc963261eb668c9866d923261db670c98bed9432611b660c9856d9032613b67f498fed97d26170e6f4986d393d263f4e7749847395d2616766749861391d2613767b4985b396d26154e6b49856492d2678e27349840a94d265c8263499e8090d2675527d4986d2975261d4a6d4986f8935269c92754986c992522aa930eb532a4c2e348a930eed3ca4c2034b29309d134a4c383416e9494986ce9c5261886514994cc985261646414986ee9f926640a5e4992449b926171a0b02a724c304cec93390b2b24c2d4ccc931fed2324c264cf4933b712d24c248cd49309ed2524dfc2416857249857096122a49308133124dd8c484932e113e24c2f64b89309333624c5fa498930e1b3a24c87b4a8930d433224c2d0c889325013c24c200cc111584986ce9a12612de) (ReplayFast.packedGroup 6 0x2de72242c2924ec317885858496216114a688599509221618fa70858fde9421615d6608587759021613d67f0585f597c1612666f05859993c1611667705875995c161ce66705867991c1613167b05852596c1617966b05851592c1610d67305870d94c163f666305868590c1615167d0584cd9741616b66d058ff99341614b6750585599541612aa650586249141641a227a2bc82c8344ffb15905851083142d20b0b092482c7fb46c5d71058584944161026610584768a672820b080510c15f8167eba39bcaf02d1be4dc0b0a252702c3154ec0b08a52b02c3c94cc0b0d252302d67e4f40b0e9d2d02c2a74d40b0e6d2502c5fb4e40b70052902c8a4cc40b0f2d2102c3bf4f80b0f2f2e02c263cd80b0baf2602c32bce80b092f2a02c34bcc80b3d012202c228cf00b0a632c02c2c9cd00b2a311b9f5201616da25b0b802c3b84a00b0f2f3002c263c800b0baf3ffcc32bcbff3093737fcc2c5c9ff309af3bfcc24bcaff30d2f33fcc30048ff30a633dfcc22b4b7f3230935fccfd0497f308a339fccc774a7f30be331fcc7e9c87f308db3efcc209c6efd5df9866d9b7e61db64df9856d9d7e613b655f98bfd997e611f65038a2fcc2c24f3f308891317567e619d669f98659927e6163671f986a1947e6177a61f9ad9c907e68e727ef9aa3c97be61dc26ef9879793be6175e76f9865795be6135e66f984568de8a8df369393d7cde9e4b5f372f9357cc39a495f308cf213c5cbe6e1f252f985de98be61a8642f986029f3e6c9f25cf9870b9b3e6186e4cf987a79d3e63f9e54f9bc1c9b9e2c9f34279227cc24d4f1f30a572c7cc31dcd1f30a3f247cde0e4115d70f9a07c943e6129e60f986af909e281f30ee137bc5fde61ce25f7984b8956e2def36e7927bcd5de4eef308af213c55de683726779849a91de614ae7b79863b96de63fbe6b79851f92de61b1a7379863094de67332637987ad90de619b67d79876d975e62fb66d79846d935e615b6757984ed955e63fb6657985c3915e63f4e7979859d965e6184e697985b3925e6154e71799720945e6176a61798456905e64e627e7985ba979e61d4a63b8b73cc20049cf3099d3b3cc25a4acf30d69333cc3a3c8cf30c05056c5e9e613165a7985c59a9e62f164a7984999c9e6116652798659989e617e64b38a13cd06e4f8f35b392e3cdece4d8f322a7263cd9ce4e8f364792a3cc3b84126d64798770911e6175e7879858b961e61b1a687985da921e6115a70799767941e618c260799ccc901e679367fb987ad97ee619b66fb98bed93ee63faa77b9875295ee611b667b9856d91ee63fb67bb985c396ee63f4e6bb9859d92ee6184e73b9855394ee616ea63b9878490ee61b3a7db996f3976e6136a6db98524936e61bba75b986f889222ab73080132dcc2c248b730b6b3cdcc23acb373093334dcc22cc93730e3338dcc2fcca3730ef330dcca7841b0141b9a55c9fae67b065eb986029bae695724eb99ec89dae615d656b984f599ae6126646b984599eae619e65ab98ff9980e2d5732a8106b152ae611b272b9860294ae665427fd8b15cc367485730c133e5cca70cb9733999365cc3d6c99730edb3a5cc5f6ca9733aa9325cc236c897309db3c5cc7f6cb1731fd5345cc2b5491730dc7385cc7e9ca17308e7305cc2d9c81730aa73f9cc264cbe730923379cc354c9e7308cd3b9cc3b8cae73093d1bf859ce61dc209aea39cc3b84162d7b39877083cbab6730ee104c75ace6176a5718a59cc23ace67309f3271c54ce6126630eeb19cc2ab47551433999669f4e62f225d3998619b4e61ca24d39851c9d4e6ab5255399b90994e6102a4539a1589e4e612060c98ac9cc3814ad616939870d924e61a367139858d944e6126661398459904e619667e3985f9978e61de66e398675938e6c0720a9cbb1cc33b41139563985f9998e63fe6463984999e8e611665a3986799a8e61e664a39906882422e47320d11bae548e6ea420b08b11cc3b841b5d423985849f0e616da5c3987b69b0e6656a4c398ff683122e87309332a1cc22ccc8730e33221cc834465dd78399740960e6770235a8b41cc28e490730edb381cc276c11f55039861c83be2c0732f430584500e611b27fd9858497f6610266fd9a41093f663f9a77d9b6ec95f66109267d98fd291f663f2e7bd985db96f661c9e6bd986a792f6611be73d9856f94f66122663d9858990f66e7827dd9ab8097766144a6d00b6ecd2a849bb36ed93aecc36b4abb308d732ecc2ddc8bb30dcf3cecc337cb3b30cbf34eccf20493b3217f38eccf644a3b317a530ecc2c9483b309253f6cc3c7cbdb32d5f0fcf5bb66ca624ed9a96c9db66cdb256d985708223acdb30b09236cc2294f5b333d12d6ccf644d5b35871256cc3124e5b35d59252c54b66ce1262d9b5ac90b66144a7cd9845297366164a5f58b66cc3c2499b31fa73a6cc219ca9b308db326cc2b6c89b30abb3c6cc5eecb1b30ac9346cc2e44deb148d9841d9c366147650d9846d9836613b640d984b39fd6618ce3f88afacc2b849eb16f598bd88e2829eb317d73bacc2a3caeb30d0f33acc383c8eb308173dacc203cb6b34f011ccc5ad6616124b599ec89cd66a4925359ac3898d661892435985149f566acb27248aeacc2674dab3081326acd9564eab33b792aacc284cbe516559840091566133a795985ce9656643da69598499925661c6671598655945661eea6159a5cc905661a3a7e59bb8c9796672166e59864a93966fd32765986418350aacb34b19332cd69648cb32e5d3d2cd9664d4b15a59a52c9a96615c20d0ea52cc2004e4b30b09292cc2674c4b30a2d212cdfe64f8b30c9d2e2cc7fb4d8b30d29262cc3ca4e8b3390b2a2cd5224c8b347f1222ccbbe4f0b30bd92c2cc3764d0b30c09242cc22cce0b30dc1282cc3cccc0b30d73202cc27ac62297f9984ce97e661a3a6f99bb8c93e66721677999db895e66192a679986a191e6616867b99aa4496e664d5a6b99841e82f6297330c9d39cccbd44a733522131ccc7ff4873308b33ecccde74bb330b8b36ccc2f649b33)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84eac8ac3c24d22b0c43248ac298ce22b4615288ad2994c22b6215208ac3c1cfc2b0dd52f0ac2b6cdc2b0de3270ac3aecec2b09232b0ac2b24cc2b0f03290a5185618867a15866a968561bc66a158491928561e067215a3a8948561dda0a0cb10ace5c494c94215871a9f05672e25c15867185f12d82b0f09260ac304ce82b17912a0adcf94c82b08db220ac20ecf02b0cfb2c0ac2744d02b5939240ac3ae4e02b0e51280ac5e3cc02b0b65200ac3554ffcb0c152ff2c2054dfcb5a6527f2c2b24efcb0a4f2bf2c3aeccfcb0bbb23f2c2b6cf7cb1fdb2df2c3c1cd7cb0f6725f2cc0842f8973e5869d94f96157663e5858390f96104e7de584b3977965c826de5878493796176a75e5b0f295796149265e5872891796763279e592c096796ce2269e58527927962f1e71e5875c9479616ca5a64b0f2c3c2483cb0ac93f72c2054bdcb0eb93772c2bec9dcb09fb3b72c2b6cadcb0bdb3372c261c8dcb0ee73d72c38d4b5cb5aa53572c307495cb17a33972c2654ace152e585ea98b962faa42e585aa9f39615aa5ce586d29b3961d4a4ce585719d396109e54e5852799396176a44e5bdb29e3961b1e58e58bc89a3961d7248e5867d9c39613f650e5b3889839611b640e585ed9fd961ca25f65869d9bd96104e4f6584b39dd961dce576586f899d96b54a4765860e85f32f6cb0f652db2d6994d6cb178f25b2c2544e6cb250b29b2d0d9417f5636587768253286cb08db3eb2c20ecbacb09d136b2c2a849acb0e113ab2c37a4aacb0f6532b2c2f648acb098b3cb2cba841b15596587849a5962f22496598619c5961076516592209859611b64165852489602fccb0e51196657996122a6e65874c891829ccb32a13b32c2294accb41b93332c2fac8ccb33c110685e9967d9e0a9cad32c3a64d4cb091514e05299614c617c4b932c2c24a4cb54653132c24a484cb0c493e32c7fccb8cb56393632c22cc98cb17f13a32c3ccc65dd5465a03299196e8724465b4329e19614d6586584759d8e2d0cb08132432c24ace0cb08eb2832c2554c0cb0c53044e5019610267fa5851597e9610d66fa585b58df0a9f4b302f04575de96162a0c92abd2c37a4130967a5840191e961dca0cb8bdd2c2c24b74b081335d2c3ca4974b0c9539d2c3274a74b0b6d064958e96b20a0800a1d2c2fc4fb4b5e252ed2c7f34db4b0a2d26d2c3b84cb4975a585da91692ab4b0ce5064959696e94a4ca4a2d2d5c64f34b3fc72cd2c7f54d34b0b5524d2c2b54e34b0b8728d2c3e1cc34b0c4720d2c236cfd4b0adb2f52c2f6cdd4b0b272752c259ced4b09e72b52c339ccd4b0a672352d6a94f54b0c1d395256a9618266aa584c992a9612465ed0b952c3674a54b17a33152c20cc854b0ee33e52c360c41e15ca585a19b296b88a0d42a652df314ce4974a5a94295296114a64a5b0c291296f20a78a5849996296116668a5855992296145670a585b5942961c3660a58ff9902961ad67f25852d97c961d666f2585a193c961a86772585f595c96b88a351cb392c2c248e4b0f2f3d92c2ebcb64b09af3592c2c5c964b0caf3992c24dca64b098f3192d4494864b37613e92c3124ba4b2ecf3692cdc6c9a4b0a253a92c3694aa4b0ea53292c24bc8a4b0d2f3c92c3d94b24b0d153492c2554924b0a2b3892cc6441a555125851798496120a412597679f896a90a0f08af12c204cdc4b4fc12712ddf14ec4b4c452b12cda0ccc4b0e9d2312c2a74f44b0f6d2d12d2914d44b0b432512c350ce44b25012912c2ff4c44b0ad32112c3cb4f84b32e12e12c324cd84b22312612c296ce84b0a292a12c22ccc84b0f332212c3b84f04b79052c12d0514d04b0b172412c32bce04b09372812c263cc04b0e2f2012c28bcff8b67392fe2c2ebcdf8b0d8d27e2c2814ec3177c5a8e295f16732267c5874e91f16153a7bc5877096f168d8a6bc5ab6292f161e5e73c585d794f16135e63c5858b90f16126e7dc584c79771615426dc59ccc937161e5a75c58bed957163fb665c58553917167a0279c5939896716144a69c59fae92716fc0a71c584998a6f2a38b76c530e2c3b84838b46c53f62c2c5cbd8b0a2f3762c24dc9d8b098f33625db161dc256c5a362832bacd8b09052d6251b16f20a7ac59a689d312b58b0ae13562db914958b69453962c7e34a58b7f453162c3b84858b74c507975f31616125cc584449b3161d924cc596e7917e2e98b52852a62c2294c98b61852262c24ccf18b08b32c62c28acd18b0b6b2462c386ce18b0a5b2862c3a74c18b0d432062df21452397f45855097d1680726f45879693d161dc2774585d795d16155e674584d791d1673327b45863096d1616c26b4587ad92d161db673458bed94d1611b6634584ed90d163fb67d45841d9751614f66d45867d9351613767545847d95516154e6545977091516867279459e80965161b4a2a42b4a2c383c928b088f38a2d8514a28b0f2d2f2258516f48a0bf6a0a2c383cfc8b7905079757916151e3dc2b722c20049c8b099d3b22c25a4ac8b0d693322c27dc8c8b21cf1d955e91615424820ad22c2004d48b0a210528529161c367245858d949161266624586598ed72848b0aa13e22d00e463055c4584ce9b1167f3a0812a622c2674e88b08132a22c2dacc88b0ceb2222c24ccf08b0cb32c22c2bacd08b085b2422c2c6ce08b0b432822cfe741a85604599509011616867f85855097e16133a6f8585ec93e1675da3910bbc2c204caf0b0c9333c2da4148f0b271d3dc2cddc4b70b0c9513175ae161d4a4b8586d29ce162f3e5385858f98e16a50a438584999f61614565d85b0c29b61611664d858ff99d61614b65585a91c996161612458584099e61618925985868a9a61612aa498586729c61619265185b4828ddc2c30b0f3320c2c27ac85097e85858497a16133a6e8586f493a161eca768584aa95a161a2a6685858a91a16122a7a85862496a1667426a859bb092a16100672858bee8fb32a50b0e333142c2bac850b32a13c825f216114a5c85a0dc9b2167eba4c8590689d216578232a0aa42c3634c90b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c0d84aa9b0361e2a0eeea606c3674e81b600d2a06c20ecc81b08db2206c3d6cf01b097b2c06c2fecd01b39992406c3374e01b5df52806c3d649d29600d84e890036b2727ff58fc897fd6afea6ff5ad3a93fd61bb277f5874c85ebaafeb0b0933fac262c8feb178b3dfac24ccb7eb0cb335fac2fcc97eb090b39fac27cca7eb0c4931fad85d487eb0e713efac2c741c115df584b79b7d61a3e4df5af3282fbaebeb0c012afac3674cbeb42b122fac33ecf3eb0afb2cfac3184d3eb08db24fac2b6ce3eb0f5b28fac34ecc3eb082720fac3e1cfdeb39992f7ac37c4ddeb0d35277ac2cd4edeb08b52b7ac2dd4cdeb0ae305e651bd613d27af5b07a96bd618026af5858492bd6154272f5841094bd617b262f5878c90bd613167cf585c5973d614f66cf58499933d6116674f5846d953d617e664f58495913d61eb678f58624963d6733268f584b7923d61a3e70f585cf943d61a2a2b28b07ac2c2481eb0d913fbad4dd4beeb0aa137bac2f649eeb098b3bbac5e2caeeb6cb533bac24cc8eeb0cb33dbac2fccb6eb09f335bac312496eb0e0939bac34a4e4c95375858e98dd61802437585849f5d615425d7584109b5d617b24d7584c59d5d61266557585f9995d61216457586249e5d6fcea597584e89a5d63f224975b0ba9c5d6173e5175852f9d862c2eb0d1520bac39c411517e7586ce979d610766e75861d939d611b67675856d959d61eb66675873d919d673327a7585ae83262b4eb0dd9353ac2f6494eb0de927845c9d61d320dd8a93ac3004c4eb0d9d213ac23a4f8eb0ce92e3ac2ba4d8eb0ee9263ac20dce8eb0d4f2a3ac233cc8eb0dcf223ac20bcf0eb0c2f2c3ac3104d0eb0f5d243ac2b74e0eb08ad283adc2d4c0eb57b5203ac3aa4ff6b17d52fdac29a4df6b0df727dad0e94ef6b088d2dda55ed68f6a67b5845292cd28f6b73b5259a5eed6ab6a4034addadace4159d6bb584aa92ed61dca58b4b9dac2ea4a76b43a531dac3c34876b088d3edac2b3cbb6b4db536dac2f54d6714db5b4da9ace2eb6b0b871161556d61e1265b5867d916d6ce2279b5846d966d61ca238e8b4dac3c24936b0b5538dac2b54a36b0da530dac3a94836b084f3f5ac293cbd6b7b65375ac363c9d6b17913b5ac3ae4ad6b0cfb335ac2bec8d6b0dfb3d5ad9c44b56b08db355ac2b6c956b1fdb395ac3944a56b0abb315ac30ec856b0f873e5ac331cb96b554905645b2d613164cb58bc59d2d6126654b58659992d61c6644b585f99e2d613e67238ac5ac5fa4d16b0d39245accb841c8570b5b59a942d617524b34b05ac2004816b0de93f9ac3b64be6b2059379ac2f649e6b0d813b9ac2b04ae6b0cc1339ad5e948e6b0b393d9ac2c14b66b0e99041c5acd6ac6a4b358570837dae66b0801299ac204cc66b0de9219ac3d94fa6b09552e9ac28acda6b0e2b269ac24acea6b09332a9ac2cccca6b08b3229ac38ccf26b0e4b2c9ac2b2cd26b0c9b249ac2e2ce26b0bd9289ac8164c26b0d81209ac2b04fc6b0cc12f1ac2114dc6b0ab9271ac2e4cec6b17fd0411558d617e26635a1d2918d6114a7a358786968d6111a6a358567928d61d6a7235a972948d6afaa6235851a908d611aa7c3584ea970d6106a6c359770930d615767435875d950d611b66435856d910d619f678358503960d62ff668358783920d69d2a70358bc7940d6ffaa603586c7900d62f220eb8bfead9454bfab5a6537eac293c9fab66d53beac3d8c2f8957d5860999f56188647d5a7aa9ef56186a5bd587aa9af561daa4bd587029cf56120a53d58bc798f561b1e43d5ad6a9f756149e5dd5b36a9b75612464dd587b19d7562f8a55d58583997561e0e45d584439e75611b659d5856d9a7563fb649d586a39c7561b4e51d586b3987561c4e41d587819fb5613265ed585da9bb56183a4ed587669db5615a256d5862682832cdab0a63236ac5f14f5ab3c2906f156b5618266ad5862192b56b4ca72d587b294b56ca2a62d5842790b56140e7cd5870397356120e6cd584519335611b674d5856d9535613b664d585da91356174e78d584b39635610ce68d58fdd923561bc670d58568943562f4660d584c99035610867f55857697d567a4e6f558bd8830a29eab6c153baac363caeab769533aac236c8eab0abb3daac2fecb6ab0b0735aac2a1c96ab0ba739aac259ca6ab2e4131aad465486ab7b953eaac293cbaab595536aac38d49aab7b653aaac261caaab084f32aac2b6c8aab08a33caac381c1489595586099a5561c2a4955bb2a9c55680aa51558451985561246415584279f95613265e5587b29b956172a4e55ad3285e3aecab0c132b2ac2f4cccab0993232ac2bb4f4ab0bb52d2ada154d4ab0951252ac9604e4ab09f9292ac2e44c4ab0883212ad64e4f8ab0c3b2e2ac2b6cd8ab0e07262ac2d1ce8ab65152a2ac2834c8ab0955222ac27f4f0ab0d2b2c2ac83041c856855878492156188670558bca941561086605585248f49a80ab48d93fcac378cbf2b086737cac319c9f2b0adb3bcac276caf2b0e0733cac361c8f2b65152b8a5ee561e125b9586099ae56c42a4b95874a9ce56132a5395856498e561326439587769f65612465d9585319b65691b24d9586f19d65610ce5595863399656d9b24595856d9e65613b6599584279a6561c0e499586c39c6561eca5714a8cac2d94c32b0d5520cad3a54fd2b178f2f4ad6994dd2b4a65052753a5612a2250abb4ac304cad2b083b334ac281c8d2b0c873d4ac3a1cb52b0d47354ac369c952b1fa7394ad9454a52b5715314ac3754852b0d553e4ad8254b92b0a4f364ad6994992b7b653a4ac5e3ca92b084f324ac2544892b250b3c4ac228cb12b1fe5344ac5fec912b0de3384ac2b6ca12b0d67198458256be2a409584e89fc561ca25914af8ac2e44de2b3bc9278ac228cee2b0923050a55c5660766715842791c561bd27b15ba8a96c56b4ca6b15852792c56842a7315870a94c5612aa6315851590c5612567d1584999745611666d1587199345617163588ba8ac5e3caa2b6d652c9c5945616ca451587b29e4566076) (ReplayFast.packedGroup 6 0x63ed87ba8dd2287db0f5b3ef6c236ceb695ded85849b7b618ae4ded843b83122ebdb0dd714e1557b6fdda0d0eb2f6c30048bdb0d9d3cf6c23a4b3db0ce934f6c2ba493db0bcf38f6c363ca3db0acf30f6c5e3c83db09512cb25fbb619c20caeaf76c264cdddb0c152d5253bb6100276ed858495bb617a266ed8be891bb614120bd6bd76c264cb5db0c1d3576c5e8c1d994aed85509cbb61dc252ed9631838dac5db0e9d2176d08e415397ced8402973b6180a0a2eb676c5fa499db17fd3a76c3b64a9db0e433276c31e41e7144ed84ce9e3b6150658ed84bc9a3b614f248ed84ae9c3b62fd250ed879c983b66b820ed8a076c324cfedb095d2fb6c3a0cdedb17fd072153db61316776d851595db61c36676db5da83b628edb39993db6c3cb443515b6d84099adb61bd24b6daf329cdb65652536d841c98db6162a436da0828324afadb0bd52eb6c2d54dadb0ad526b6c3694eadb0ea52ab6c5e94cadb4a6d22b6c203cf2db0c0f2cb6c343cd2db516d24b6c2c3ce2db52ad30b6545b6111a4244b0b6c2e3482db5a6d3f36c5fdcbcdb0c613736c2d849cdb39993b36c3d6cacdb08db3336d61b48cdb0a7b3d36c33ec86715a6daf329a9b6aa2a1ff6a536d0e94e4db0f0d2936c2234c4db64cd2136db1b4f8db0b9f2e36d51b42f3d6c6db436931b61a3e746d858f951b6b0da646d851c911b61872786da9568c30ab0db7089047d5a1b6c69a486db7d69c1b61872506d847d981b613b6406d876d9feb673325fada266825badf5b0c0127d6c2c24ef5b0d9d2bd6c38e4cf5b592d23d6c28a4f75b08892dd6c3454d75b0e7125d6daab4e75b0d3529d6c3cd4c75b093f21d6c2904fb5b0cdd2ed6c2f7cdb5b179126d6d66b4eb5b09d12ad6d64e4cb5b1f9122d6c2a84f35b7fcd05f7566b61e1269ad8609926b6107671ad861d946b611b661ad856d906b615767ead87bd97ab612ce6ead85a393ab6159276ad851c95ab6101a66ad84a891ab61bda7aad906696ab61f060992b556d92b4955b62ad3956d72b4a55b24c3041d58ab61b2242ad87489f2b618c255a8ae56c2744d95b59392656c7e44e95b0aa12a56dff342fdd64ad8bc8912b6d15a78ad9861962b6d0723998b456c3c24915b083b3856c30eca15b08db3056c2b6c815b0abb3f96c3decbe5b0bc73796c2b249e5b0a393b96c21e4ae5b6d2d3396c83448e5b0e333d96c34ccb65b0f333596c24cc965b0b333996c22cca65b0a2b3196c7ecc865b0d0b3e96c296cba5b5a4524165b4b61b3a4d2d86099d4b6bf9a552d8761994b61b86452d971b9e4b6155a6364ac96c2c24d25b0c492496c2cc4e25b08e52896dc8b4c25b4acd2096c7fa4fc5b08192f16c8084dc5b0dd92716ca704ec5b098b2b16c362ccc5b0b152316c24ccf45b0b332d16cff44d45b0bb32516c382ce621722d8409948b641a2622d85d0908b61c667c2d8799970b612666c2d8459930b61b66742d8505950b61456642d852d910b61522782d8414960b612aa682d84769de92905b08133816c3454a05b61753016c2554805b1fed2ad25ff36afea7274afe6c20ecdf9b0c3b27e6c236cef9b0adb2be6c3deccf9b0b2723e6c259cf79b0afb2de6c28e4d79b087925e6dc734e79b0bd929e6c262cc79b0b8b21e6c5e2cfb9b57f52ee6c24ccdb9b08b326e6c32cceb9b17b32ae6c272ccb9b092b22e6c27ccf39b0a512ce6c2554d39b0c0924e6c2e646a4571cd86ce94736182661cd84f4907363fd27ecd840c97b363f726ecd901093b36120676cd868195b36538266cd86ee91b3613267acd867296b361a7a6acd85a98cad2959b0bd93966c362ca59b0b8b3166c5e2c859b0b333e66c22ccb99b0cb33666c2b2c999b092b3a66c27cca99b2a9304c259336c91a5f4ca266c37a4f19b5e652c66dc234d19b0b312466c2a84e19b08012866c2f64c19b75652066c262cfe9b5f8d0bc557d36d89a6f4d871c93d368e9a774db2a695d361a3e674dada682c7a8e9b0b9f3da6c5e7cb69b7bb535a6c3184969b0b6139a6df9d4a69b7e652ad458d3617e6434d8ff99f53612665d4d84599b53613164d4d87999d5366b12554d90689b322ca9b0c0122a6c2a84f29b0c612ca6c2d84d29b5a4d24a6d56a4e29b08c128a6c3944c29b0f5b20a6c336cfc9b08db2f26c2b6cdc9b083b2726c35ecec9b17fb2b26ccb34cc9b7a4d2326d0a342fdd7a4dba468942ab49b0f093526c3674949b0b5d3926c2f7ca49b7bb53126c3264849b7e753e26c29ecb89b79b519665b13610024c4d85509d13618c2544d85b099136f71a444d84b79e1361a3e584d85cf9a136b4ea484daf329c136e11a504d84c5981362f16404dbab29fe3616625f8d84999be3619664f8d85889de361c66578d84f999e361b02478d84b883022f71b0c012dc6c2c24d71b55a925c6c2304e71b0a2929c6c3d6cc71b0cdb21c6c236cfb1b0adb2ec6c20ecdb1b0d7b26c6c5feceb1b6a8d2ac6d69d4cb1b098b22c6c362cf31b178b2cc6c24ccd31b0b3324c6c32cce31b0bf328c6c382cc31b09f320c6c3124fd1b25232f46c2b94dd1b0e512746d3234ed1b09d12b46c3844cd1b08292346c2cc4f51b0c1f2d46d699415dd6a8d843792a363f5e728d872894a36991a628d8bd790a361d327c8dad32972361bb26c8d867297c22991b5df93a46c37e4a91b0b8307ac592361e12448d85249e2361d92588d87969a2368dea488dbafa95432e11b08012846c3d94c11b0de92046d7994fe1b4b0d2f86d69d4de1b75652786c262cee1b0d8b2b86d5fd4ce1b09332386c2cccf61b17b32d86c2eccd61b3381052852c3641a2730d85d094c361c66630d879990c3612667d0d8459974361b666d0d8525934361096750d86488aa82aa1b0aa13286c31848a1b610d3c86c3844b21b0b913486c35bc921b179f3886c2c7ca21b5e653ab2584361612410da6069f836173e5e0d860f9b83610de4e0d9ccc9d8361eca560dad3a998361eb6460d84c59e83617165a0d846d9a83612664a0d84599c8361076520d85f9988361256420dac9c9f0361892)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc01257ec3674e5fb0935297ec34d4c5fb0b35217ec21dcf9fb0b5f2e7ec30fcd9fb093f267ed03f4e9fb0ba92a7ec2954c9fb20e1227ec2fccf1fb1ff32c7ec24ccd1fb08b3247ec262ce1fb0e1b287ec27acc1fb60452af6503f6bcfa7f7d8fe697df6454e6f7d846c93df61b1a777db52c95df617e2677da1d291df6c30a7b7d845296df6a50a6b7d85de92df66542737d863e94df68bf2637d845990df612667d7d85ba975f61dd66d7d85f5935f64f8e757d8ff9955f61256657d8679915f61666797d8759965f61b4a697d8752925f6bbda717d86e5945f61566617d868f905f6173e7e7d90688ca8abcfb22a7373ed7974d4b14e7d87709d9f61e5e567daf2e999f615c20e0ea33ec3b84f4fb098f2d3ed797496696a7d8602929f6b672727dbd9c949f6454e627da39c909f61dc27c7d85d7971f6126e6c7d84d7912f298fb08013a3ecc0bca8fb44bd323ec240488fb08813c3ec22bcb0fb0c05343ec204c90fb0aa1383edb574a0fb090f303ed781480fb08a53fdeda6f4bf7b53bd37dec2a749f7b0e9d3bdec2b4caf7b3f5d33dedf8148f7b0c933ddec24ccb77b0e5b35dec33cc977b0eb339dec302cc07153bd85b598ef611d643bd84999f6f611665dbd87799b6f61c124dbd84849d6f6f57a55bd9ccc996f62fb645bd8fed9e6f6154e59bd9e8098ce2d37b0bbd24dece664e37b0f5b28dec236cc37b0b8720ded8af4fd7b0b6b2f5ec23acdd7b0933275ec22cced7b0ef32b5ec3824cd7b0909235ed9be4f57b0da52d5ec3a94d57b091f255ec367ce57b0b31295ec39c4680162bd840990af6153a7cbd874e972f615a66cbd8556932f6458674bd86ef952f6900a64bda99c888c2897b0c753c5ed7cf4b17b17f9345edf3b4917b3999385ec5f6ca17b1fdb305ec2a9c817b3d013f9ec2ab4fc495f3d87319bcf615424f3db61e9dcf6f67a573da1d299cf61e5a473db71082fdaf67b099d2d9ec3674d67b0c13259ec2ef4e67b7c3d299ec2fc4c67b5e05219ec220cfa7b0b3d2e9ecca24da7b0bdd269ece664ea7b0f5b2a9ec336cca7b0edb229ec5f6cf27b08db2c9ec2b6cd27b09db249ec7f6ce27b1fa7289ec379cc27b0b67209ec2a9cfc7b2e412f1ec3774dc7b6339271ec2894ec7b0b552b1ec3a94cc7b0d2f231ec2cb4f47b08632d1ec3b8cd47b0923251ec264ce47b0833291ec5fb4c47b0a9d211edfde472697c3d85fb970f67d063d2cb61edff64987b32a13a1ed7974a87b1fbd321ec31f4887b0bbd3c1ec2bacb07b09eb341ecf60c907b0933381ec22cca07b0a4b301ec28ac807b0b6b3feec7fccbfbb084b37eec296c9fbb0e9d3beec22b4afbb62ed33eecde8c8fbb0a253deec3694b7bb17a535eec3a9497bb710539eec203ca7bb0c0f31eecf57487bb5b6d1c045f776115a2730aeeeddb74dbbb1fcd26eedbb74ebbb0e8f2aeec2a84cbbb7fd922eec2ef4f3bb6e212ceec27dcd3bb08a524eed17e4e3bb6e7928eec262cc3bb093320eed1074fdbb0c4f2f6ec3a946f456edd846c93b765ace342ebb6ed9b74adbb302f074759b76161246dd846c9eb76180a5addbeae9ab761e1a4add84469cb76199e52dd855098b7615c242dd86309f37673325cdd84fb9b3761eb64cdd876d9d376114a54dd846d9937613b644ddb73c9e376107658dd84dd9a376131648dd85c59c3762f1650dd977098376126640dd84599fd7619665f5d85f99bd7612964f5d87359dd761256575d847599d7613e6475d87049ed769c3a5b5d86249ad7614524b5d84949cd761c52535d911098d761af2435dac9c82e3afabb4d5d2eaec27dcdabb09ad371053576114a755d855095576f4f26e78b2aec3d948abb0de93caedb9741671595d85759a57613d6495d84999c5761166515d8525985761456415d84259f97614b65b6caf2ed399487496e5d8525939761c96765d8499959761666665d85759197610b67a5d848d88f82b4bb0813352edd17494bb0aeb392ec3baca4bb09eb312ec24cc84bb0b333e2ec22ccb8bb0a4b362ec352c98bb0a5b224e5d1761026545d995099176df3a445d8fca9e176112a585dbfce9a1761006485d8bfe9c1761926505d995a9817618b6405d9c6092c72ff3b0cb92fcecb604f9396f9d84ce93e76a43a779d84ae95e76a63a679d852591e761c967b9d849996e7616666b9d842d92e761c56739d848d92a72a73b081331cec324c873b085b3ecec296cbb3b093336cec22cc9b3b098b3acec292cab3b0e1b32cec27ac8b3b6ced3ccedf274b33b081334cec2154933b0f1538cec2254a33b0c9330ceccad4833b085b3f4ec316cbd3b0d99374ec24cc9d3b0b333b4ec262cad3b1fb3334ec352c8d3b0ed93d4ec3764b53b0939354ed8e9496394a9d84ce9ca761026529d84aa98a76a43a429d8772903b2f93b44ed0721572761a2a592cb64ec898412554c9dac4e9d276113a549d92508ca82c93b0f65305a5127664e2789db3d28324ab13b0ba9344edc874913b20a1044e5c27615d6509d84f5982761bd6409d85f59fc7612665f1d84599bc7619664f1d87599dc761316571d852599c761996471d84259ec7611965b1d8559982d2d63b0eed161b52c761506731d86cc83de2a63b17e9318ec5ff41171431d84ce9f4761a365d1d84599b47617164d1d85cd9d47617b2551d86ec9947616c6451d86b19e476187a591d865e89a12d23b0cf3248ec3bcce23b0df3288ec24ccc23b08b3208ec3accfc3b0aeb2f0ec216cdc3b0d1b250e538761612761d84448c98aac3b0e33330ec2acc8c3b09333d0ec3accb43b0d9b350ec2fac90394a1d8fcd92072e43b0f33221c548761b32621d8541908764e424f6cbe0ec2544f4995c1d84c59b0762f164c1d84999d0761966541d85759907610b6581ca20ec2fccf03b09cb114c560762f36481cb40ed7bb41825481d84ce9c0761026501db55c980765502401d85b19ffb6cfda5fed86499bfb615464fed87a99dfb612ba57ed8fee8390acfdb099d23f6c204cf7db1fc32df6c2e4cd7db095d25f6c3cf41c8573ed85b694fb63ffa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f63b48e9bd8e863a4f63ae0e9dd8e11665763848499d8e1c12476386ec9ed8e17b25b63852d9ad8e1b824b6386909cd8eac3a0d80a9b1c3004c6c70d9d21b1c39a4fac708e92eb1c2ba4dac70a1726b1c245ceac708372ab1c28dccac70d4f22b1c233cf2c70bcf2cb1c30bcd2c70ee124b1c263ce2c7566328b1c398cc2c7527520b1c2ef4fcc776632f31c2234dcc70acf2731c2ab4d6717663a8d192cd2acc70a253331c2f548cc717d53d31c2b54b4c762633531d19f494c717a53931c37dca4c7092d2b915898e111a426385679f18eff465c6386c79b18ecbda4c63bdda9d18e85625463b3889918e3f224463a93a9e18e1d4a586399509a18e1486486385279c18e1dd65063874c9818e1666406386a58bc22ff4752752fd1c3694df470ea527d1cca84ef47084f2bd1d6574149d67a38bfc91e8e3ff27ba3840296e8e180a5a02b5d1c3d949747733539d1dc274a747089531d1d4e74874708033ed1df274bb470e1b36d1c246c9b470d1b3ad1c24ccab470b3332d1c22cc8b470e333cd1c7e2cb3470b4b34d1c392c93470acb38d1c2e2cc93951a385849868e17e241a3a9a19fa8e11b25ea386029ba8e114a4ea3ab919da8e10ae56a38bdb99a8e169e46a386af9ea8e16be5aa3a73e9aa8ec30a4aa3a9429ca8e874a52a3995098a8e3f9a42a385169f28e11665ca384999b28e177a4ca385f59d28e3fe654a384959928e155644a384d59e28e11d658a3852d9a28e1ce648a386799c28e8bf250a387599828e189240a385599fc8e41a25f2386a89bc8ecd864f2387af9dc8e87da3998ab91c2c24ce475cc32391d7974f64761852d91d4a14d64743a52591cca84e6471fcd2991c28b4c64708b32191c24ccfa470bbd2e91c2facda471ff32691c24acea470aab2a91c26acca4708eb2291c296cf2470e732c91c33ccd24745f92491c3acce2470c492891c2accc2470a292091c8344fc470d512f11d9b0cdc4777852711c364cec4752232b11c2f3ccc470c2f2311c2b3cf4476b392d11c3694d4470ea52511c213ce447658505275488ed5fa6223baf69088e18027c2387849708ea0466c2384189308e1c62742387a49508e12ee642385c69108e1d6a7823bc949608e1b4a682387529208e196e7023b2c283adaa0470f093011c304c80470c433fe1c3184bf870b6137e1dd70c9f871fad3be1c31b4af870a6d33e1c335c8f870b3f3de1ce664b7870eb535e1c2e3497870f5b39e1c236ca7870d4731e1c371c87870da73ee1c2034bb871ff536e1cdc249b87179107815d70ec38655c386ab9970e176a45c3ab8c9e70eeb4a59c386d29a70e1d4a49c3844b9c70e132e51c3bf4282e5ac38737a320e1ce664fd8755a92f61c2f54dd8717d52761dae14ed870f5b2b61c8884abf966c3858491b0ef74a7ac384aa96b0ef10a6ac3864e92b0e3fda72c3869494b0e721662c3860490b0e19ca7cc3b9f6826c2b98709353661c295c99870c773a61c233ca9871fdf3261c28fc89877d033c61c7f34b18739993461c318491870f5b3861c336ca1870edb3061c5f6c818708db3fa1c2b6cbe8709db37a1c7f6c9e870b873ba1c7e9cae870b3b33a1c309c8e870b673da1c2a9cb6872e4135a1cf40496872add39a1c3a94e8855343863a98d0e8a864343849a9f50e14ae5d43863b9b50e119e4d4386af9d50e3fbe5543851f9950ef08608aea2a1dece4f28758432ca1c7f34d2870ee124a1c263ce2870baf28a1c2c5cc287093720a1c26bcfc870caf2f21d910cdc871fd52721c3a94ec8748432b21d0e94cc870bbd2321ce664f4870c612d21c3d6cd4870cdb2521c5f6ce48708db2921c2b6cc4871fdb2121c2e1cf8871fa72e21c2cecd8870c272621c2a9ce8870bb52a21c3634a771644385509110e908663fcbc21da7f4fa055843b0219a10ed4fa467ca421c5fe4e0871ff92821c2014b405604384009010e16127f83b24197e0e1d026f8384f093e0e1bc277838bf095e0e17ce6783862b91e0e1eae7b83876b96e0e3fce6b83b9c192e0e180a5382b9c1d8e0ca7070ee1068b58e0e11b2438384529f60e15425d839ec89b60e1d3a4d8387369d60e1e12558386309960e16c245839ccc9e60e1eb65983876d9a60e2fb64983846d9c60e13b651838fed9860e10764183871d9fa0e14f65e83867d9ba0e13764e83847d9da0e154e5683977099a0e7a024683beee9ea0e17aa5a8386d29aa0e1d2e4a83b2ae9ca0e1e2e5283855698a0e8672428384ab9f20e16da5c839c859b20e16a64c83b15c9d20e10e2548386c691212c9070b092241d540cf10708d92c41c3014d1076afd2441df40ce1076b032841c2624c1070bd72041c2294fe074eed2f81c33ccde070ef32781c24ccee0708b32b81c39acce070aeb2381c23acf6070d1b2d81cca84f4c96b03af2e92c0e1cc67303840b94c0e151e63038beb90c0e111e6f3cbe81c295cba071fb73681c31dc9a071fdf3a81c28fc98f95503a4819940e126a4503852b9e40e18ee59038fef9a40e147e4fa4a481d840ce2076a7d2881c3b841c6d6103b57e9040e8e727e0387709780e1c6e7c7cb701c2ea49c070e553b01c7f9cac0709f73301c283c8c070f0f38fe5e80e139e4bfcad01d88e4d4070ee12501c32bce40708af2901c3a3cc407098f2101c2ebcf8070f2f2e01c38dcd8070d172601c3abce8070e2f2a01c28bcc8070b172201c24dcf00709af2c01c2cbcd00739992401c3d6ce0070edb2801c5f6cc00708db2001c276cfffb1fdb2ffec20ecdffb09bb27fec2a9ceffb2ee12bfed6ff4cffb427d23fec2234f7fb30c3055756ff63f9a6bfd9e809f89297fb1fcf2eee5cff611666184a9fec228c10e163fdbefe90ff6ebfa4038befec3b84bbfb3d2d36fec2fdc9bfb43a53afec2ef46f4555fd846d997f6107645fd85c39e7f61a8e5548acfec5ec44e3d69fd8fe6927f6174a342eb8fec2ea4a3fb0a5530fece70c83fb24633f7ed6bf4bdfb20e1377ec2fcc9dfb1ff33b7ec24ccadfb08b3337ec262c8dfb0e1b3d7ec27acc0895afd857082f5ad5fb) (ReplayFast.packedGroup 6 0x99d32b9c26048ae70d693cb9c2da4b2e70c1734b9c7f5c92e70c3738b9c393ca2e70ecf3d01585cea346090ea0b9c3744fce70be72f39c2edcdce70b772739d468c2fad76738446959ce151a6673bd398333a8ce70e5533d15e9ce131a5a73867a9a9ceb0e64a7385129c9ced8e652738452989ce5186427387709f1ce73325c73bc3989f2ad8e724632639c2c94e8e70ae12a39c2a3cc8e7080f2239ce664f0e708ad2780561cebaa668738570921cef5a67073b444941ce133a60738409901ce83667fb387a197ece11866fb3856193ece1dc277b386d795eceab7a67b385ea91ece16aa7bb386d296ece1d4a6bb3ac3692ecea26673b3864f94ece18be63b3855090ece73327db38630976ce18726db38477936ce1bd275b39e5c956ce19b665b38565916ce15b679b38599966ce1af669b38bfd926ce1b1671b3be0e946ce15b261b3874c87fba836767333f59c28fcbd670ee13759c22bc9d670aa13b59ce664ad670c613359c3d6c8d670cdb3d59c3b6cb56717db3559c236c95670adb3959c276ca5671fdb3159c7e9c85670d7b3e59c5fecb96708fb3659c2a9c99673d013a59d92cca96708ad1858592ce17aa44b385aa9e2ce1b4a58b387529a2cea26648b3848f9c2ce1b3e50b3861c982ce1cde40b386f49fccef83a5f3386f79bcce122a4f33874c9dcce56525733b64e82b62ce6708012399c2674f6676d332d99c35a4d6670b692599c7f5ce6670e4f2999c3b3cc6671fcf2199c3b84fa670e8f2e99d60cccdb96d33a719934ce518675339ccc954ce1eb665338bed914ce11b679338fed964ce170e69338553924ce7a027133855688b0aa2670b613099ce66482670c613f19c3d6cbc6708db3719c20ec8cd94e33846c9d8ce84665633861a998ce17aa463384569e8ce73325a3387ad9a8ce11b64a338fd39c8ce8eda523386ce988cee8d20c12a119c2c24f86708132e19d61b4d86768332619c2eb4e86717ad2a19c35dcc8670cbf2219c3c3cf0674c9d2c19c7f34efc56833b019920ceab7a703384569cf8aa067595d1950580ce1b4a403387529ff4ea7a65fd384db9bf4e51924fd3874f9df4e143e57d3851599f4e125647d384999ef4e11665bd385759af4e17164bd385509cf4e65425cc8a9e9d774cc7a77d6d21e9c2ef4fba70aad3b915774e156e6dd3845b9374e16c275d39ccc9574e18c265d3a5769174e1eb679d386799674e15e669d387799274e11b671d384999474e166661d384599074e10767ed3853d97b4e19f66ed38fc593b4e10b676d3872595b4e125666d3a19c91b4eb6da0d36bd69c2004b5a70b093569c2a0495a70e813969c3784a5a70be13169c5f8485a70b893e69c3e24b9a70ad73669c3b5c99a70ee13a69c345ca9a768893269d4d4c89a7586d3c69d56f4b1a70b553469c369491a70ea53869c2d84a1a739993069c318481a70f5b3fa9c336cbea708db37a9c2b6c9ea7083b3ba9c29ecaea70cfb33a9c35ec8ea717fb3da9d0ce4b6a70c3935a9c3c5c96a75a5d39a9df074192d5353848298d4e1c0a4353878b9f54eb4ba0c96aea9c2ea4daa70aad26a9c3ad4eaa70bb52aa9c830ccaa7399922a9c3d6cf2a717db2ca9c236cd2a71fdb24a9c2e1ce2a70aa728a9cf40416e9615386009054e1b3a7e53849a9794e1a6a6e53859a9394e1e6a7653845a9594e18ae6653843b9194e1e9e7a5384af9694e107e6a53871f9294e127e725384209494e84a6625385d49a96284a767a33e29d03f4b8a70f0d3629c223498a70bdf3a29da964a8a70bf13229d614c88a708a511535e14e14fa60e2ac29c398cd0a70ee12429c32bce0a773932829c2ef4c0a732a12029c2ab4ff270b752fc9d5c64df275b1327c9c2e1cef2717d52bc9c3a94cf270d1f23c9c236cf7270b9f2dc9d6574d7270abb25c9daa4c12dd7393845694e4e3f1a6d92b1c9c20348727094d3ec9c3534bb270b9129fe5b64e18264d93ad899d64e1a3e5593ab499964e5dc2459386349e64e15765993875d9a64e17764993846d9c64e15b651938fed9864e1c76419386e39fa4e184e5e9387b39ba4e10e24e93ad769da4e8a260d4cab49df5b4cd2770932349daa4cf527096f2d49c2a84f2256a93848292a4e2f227293a24994a4e11b66293841390a4e12ce7c9392db9724eb5da6c9387769324ed03a749384069524e1dce649385ed8231a89270f093c49c20ecb1270d473449ccb3491276b1d04065c24e15765093875d9824e17764093846d9fc4e15b65f138fed9bc4e11ce4f1386139dc4e1ece5713ad7699c4e15424713b40e9ec4ef226096ead89c304cd62708a32589d284ce6270abb2989c3aecc6270bbb2189c236cfa270adb2e89c7f6cda270dc72689c309cea270f672a89c2534ca275aed2289c2bb41325791386f49644ed7466913bab29244eddc6711385ec9444e17de611387089044e173e7e1384c59784e1b166e13ac9c9384e14c6761384999584e16666613a46c9184e16967a1385659684e2f866a1385828f2e2942708a33909d304ca4270eed3109c2e44842759fd3e09c2034b82717c73609c276c1e8d4c1387849d04e1826541392db9904e15924413846d9e04e143a581387289a04e1b8e481384869c04e129a501387639804e138e401385769ff8e15b65fe384ed9bf8e1ace4fe385139ebb2efc739992bf1c3d6ccfc717db23f1c236cf7c71fdb2df1c2e1cd7c70aa725f1cf404458573e3878494f8e1b3a63e3860990f8e1d867de384e19778e1b866de3845f9378e176a75e39ccc9578e1eb665e3866d9178e1db679e3846d9678e15b669e384ed9278e1b8e71e3859d9478e184e61e384dd9078e8a5a7ee385e697b8e74e62942b771c20049dc7634d3b71d7324adc7098b3371c362c8dc70b8b3d71c5e2cb5c709333571c2ccc95c708b33971c32cca5c70e333171c7e2c85c709cb3e71c216cb9c70e4b3671c24ac99c709f33a71d6db4a9c7592d3271d727489c70e713c71c2554b1c70c093471c22c491c70a853871c3604a1c70b9905625838e100240e384969fd8ee43a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1f972725c295cec9708d72b25c275ccc970dd72325d19ccf4970c132d25c2a84d4970ae12525c3b84e49708172925c2c5cc4970ba92125c2294f89778532e25d468cd8970f0d2625c2234e8970d572a25dee2cc89709752225c35d4f0973d012c25c2c9cd0970f272425c229ce09708db2825c2b6cc09709db2025c351cff170ec72fc5c2d9cdf17080d27c5c3034ef17090d2bc5c3434cf17095323c5c5f4c13257b8bb5c596e2e115a2212b5c5c2f54971717d539c5c2744a7170a3b31c5c276c8717084738995f62e93165d8b862b9b62e14ee4d8b87a79d62e12be558b841f9962e187e458b871f9e62e8ce6598bb57e9a62e151a6152a4c5d2a2ce3170f4328c5c2b5cc3170af720c5c2afcfd1746732f45c3544dd17768b2745c2ea47ae9768bbd3995a2e1e7e668b844691a2e533e7a8b85de96a2e7aea6a8b85f892de295170ae13945d19cca51775f33145c3c348517088d3e45c2a34b917608b3645d222c99175df33a45d922ca917788b04475922eb116448b8beb9e22e17527f0aac45dfc2cd1170ba93ef95222e17ce708b87ab9422eb4e60956b045c30dc811709cf3b395fc2e18025f0b87849bc2ed4164f0b86e89dc2e1062570b861899c2e1c62470b87a49ec2e176e5b0b863b9ac2e1dee4b0b8beb9cc2e12ee530b877098c2e126e430b84529f42e15425d0b84569b42e1d6a4d0b85da9d42ea216550bbad29942eae32450b859b9e42e1b4a590b87529a42ecc16490b865b9c42ea0660eb6a885cf404c2170b272085c3c9cfc1708db2f05c2b6cdc170dc72705c309cec170f4d2b05c3d8c1799660b86d29182e1d4a7a0b865b9682eddc60eb6b505d482c94175a733905c3afcc415520b845f9882e7332420b85b09f02e18c25c0b87ad9b02e19b64c0b876d9d02e2fb6540b846d9902e15b6440b84ed9e02e3fb6580b871d9a02e170e480b86a39c02e1b8e500b8fd39802e1676400b86139ffce16ce5ff385539bfce7a024ff3bdf99dfce5c8257f3845699fcee88647f387528eaa2f7e70f092df9c304cd7e71fad25f9c31b4e7e70a6d29f9c2cfcc7e708ad21f9c3ad4c7257df3ad3982c3abbe70dad36f9c2ddc9be75a73069f5d7cedc0655f3863a997ceeae645f3bf799e7ce16ae59f386bb9a7ce2fbe49f39e409c7ce1e1e51f38770987ce11d641f3b9fe83abafde70b092f79d1bccdde70b892779c2f9cede70f572b79c3b5ccde778c3302151bce1cc67af3a0b996bcee5e66af38fdb92bce1cbe6172b979d53cca5e709b73179c283c85e70ee13e79c2cbcb9e752853679c229499e709333a79c28ac519154f3b021993ce3f9a44f3b6b99e3ce154258f3a1b99a3ce95da48f387709c3ce733250f38679983ce1de640f3871b9fdce1eb65f738bed9bdce12664f7384599ddce11b657738fed99dce15d64773842d9edce1a365b7385c39adce154e4b7399509cdceb94a53739e8098dce45860e76a1b9d468cfae731832eb9cfb2495716d73867b935cea3460a8ebab9c2004aae7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcdf2ba5c3b7cce9743a523a5c29f4a3457b4bb6a596d2e10ae6b4b8bdb92d2e169e734b85af94d2e13be634b844690d2eea660f5ebea5db52cba970ba9333e5b52e8a964d4b86e79d52e105e554ba3399952ea16a5362a2a5c3004f2970f092ca5df62cd297094124a5c2784e2971fe128a5c2044c2970a1120a5c3324fc9717e72f25c385cdc97) (ReplayFast.packedGroup 1 0x2265d19ccf1977d4b2c65db52cd1977b4b2465dece4e1976d4b2865d99f4c1976d4b2065c7e94fe9717972fa5c36dcde97094f27a5c357cee97))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = true) (b72 : f 72 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 78, 86, 97, 106, 113, 128, 137, 145, 193, 201, 207, 213, 215, 234, 249] := by
    by_contra hno
    have : (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 137 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h78, h86, h97, h106, h113, h128, h137, h145, h193, h201, h207, h213, h215, h234, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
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
theorem Packed34Bank.L0Proof : Packed34Bank.R3.H1 := by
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
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b56 b64 b68 b72 b96 b100 b103 b106 b107 b117 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x4c600c687a341d1837fb034605fe82a3407f8391b877f032341bfa048c05fd8223027f4011a01fc1efde0efc1f0d037e86bf02bf602fc1cfd067e813f023f7007e0fbe83df40e18361b03be01868743436f81a1be050c0b7d0486804307836037c0e0d03068283008370ebe06be815f412f802fb0e060606810343cf8101bc00183fea0ff5073e033ec17e807ea1df50d3e06fae05f409f5053e809f071f601f41ef5077a037afc35e815ea02f50e7a067ac18f809ea08f5007a0fbae0f7407750dba82dd00dd6047c1d7506ba815d025d7805d079d41cea087c007d87ef009d41f7a04740875c00e83f6a07bd0dda05dac07683b6a0db504da00daf87ad03ad40d6a1bbc1ab582ad00ad4396a0cb404b5c1168016a1f35079a039ac3668166a03350e9a069af029a049a82ef40778026b0f1a071a818d43468146b808d070d4186a04340835800d07f543b781fabf81f506f5417aa03d41dd58375036f40baa09d401d5c3da81daa06d50d6a056ac05a839aa0cd5026a046af006a0faa83d540ea80b7b0daa05aa80d541378037b8755035540aaa095401558795039540caa1a540a55f012a0e2a87af408a810ab002a0fca83e540f28372b82e500e543b2a0d9405958265006543d2a0e940695e1a940a95014a83af01af61c940c95024a86af02257004a0f8a82af41e280e2b0d8a058a80c507457e0d140515048a8045078560e140615050a808507057060a020a800541fc80fcb0df205f280af407c83bcbc1bc80bca01e50f720772c15c8397a0cbd025e045ee00bc0ce50472803907d9607641b6501b20eb2f83590159412ca01641f3d83990199438ca0c640f3dc0e78367a0b3d05d201d2c3b48134a033d00d20f52f0752035286a941548054b0e520652874f41a780a7b8129022943e4a07241b25824f02c940278064bfc3a483c7a0d2502920492c02481c7a063d0f120712e06241a250d1e8289008961c240c2502128209028f7800907f14047a1c3c03c5877103714187a05c409c5c03883d8a0ec503620d62c1588058a1cc506620262f810f02314107a00c41f4583d101d14068a1d44003dc1a880a8a094500a20f22c1c880c8a1a4505220122f0fee0e22831141fb80fbb0222042286f7417b83f0b83e101e14370a0b8403dd80e1076141b080b0bf0eee04c2806143d081bbb0742034286a141508050b81770721413ba01dc0c85822107b741dba008406dde1f041add056e83c100b761cdc0cdd026e823701c170d82006e87d741608060b0e82068283d701417c1208020a1e05070203aec0c08140a02050e020602e04040805000286d707fe60ff80b5d03fc86fe00fe780d7077e43aba0df805f9827e007e43df20ef806f9c35f015f202f90e7c067cc1ab809f208f800f9fc3ef01ef207790dbc01bcc3af01af2057904bc00bce1e780e79033c869e029e6055c027904ae871e031e7811e0057410f200781e5d839703ee40f721bb80bb9c07703b720db902dc04dcc03703d720eb9015c0e5cf832e012e4117200b81f3983ce01ce4367203381d39c1a700a720939009c0f1cc1c700c72065d0d2e0d1cf051c052e808e438701873012e021c820e438b8007387f603f640fb21bd80bd980f6077641bb00bb3f062e00ec81b6435b015b3022e016c8736419b009b38236003643eb20f580759821706d6400ba03581d59e0d58055904ac8056079660e581f9d07ce81960696703ce0dce82e7404b038b3062c022c821600167c3f301f3207990dcc05ccc07303b32039d0ece06cee0d98059d02cc806607a6606981a99054c80a60726781260226401321f18099d83c601c6436320b180319c3a301a32051900ce0f0cc143038320c180419ff040c0f4e800643fd01d3b07f403f481a743538153b80fa00a74393a0c9c1de9837a012740bd2089c09e9e009c1f1d00f487ba03c76071c1b1d037482c700c770e8e0d7482ba41a3805d3028e0e74833a409d011d3e00e81f6907b486da02da61d68091d06b48047015a704b400b4878743cd01cd3070e0334869a414d004d3c38d018d204690434030ec00d0143a1fa9010e07d4e07a81c1d0dd482ea00ea61da80da902d404d4fc03503d520ea903540d54c155005521ca906540254e0c1c08a9005487ca03ca607281b29059480ca034a7824a010743c5206281a298207028a404521c280c29c0850105200290fe407e4c07903b920dc809c9f00e40364800743fd81fdb03f60df686b24159019938232003243e920f48074982fb00fb43a921dec0dede01481e49072481920692605ec0a4904f6809207127062400f687bb41f101ddb03760d7682bb00bb7f0e760676813b411d801db0fb600c483db40ed836db82db00db43ada0d6c056d87a203a2435120a88096de016c1e6d014487220322604880889004487c203c2703840d8482c2406103a13068402848242402103c13e0e0806090504839b019b61a6c0a6d01368082070270e3602048202400103fe3063607f881fc437e017e3c07e03be20df102f800f8c3de01de206f10d780578e02f01cf10678813c023c600f01f7107b803b8fc36e016e2046d043601b8c3ae01ae2057104b80036e01701e71073887eb03eb606701a710538809c071c7831c011c410e200701fb183ec01ec4376207ac1badc07603b620db102d804d8c175803621eb00eb1f03580d5882ac40560396301d60ed6832c409601163802c07cc41b5a0f30073186cc02cc406621d300d31e05ac053104d6824c006b601301ead0f18838c018c70d180518808c438601d5b0618021881ab020c7f800c07f441fa21bd00bd180f4077441ba205d009d1c03a03da20ed103680d56c35a015a202d10e680668f0556026880ab411a001a30fa807a881d4436a016a3872b00d443aa20d5005518254079441ca206501a51f052801288314408a010a300280fc883e440f20372382e400e443b2205900991806407a441d220cac04ade06901a91054880a4072460c9004910448802407c470788038886c441620062304560e88834401447e091001110f08802b0384606100a110108870407cb702080408800441e583fc307f003f086f8417c00e5bc07c03bc20de102f004f0c03c0365a1ee107700596e1ae00ae101708238003861f600f6103b00196f874b034b40a5a1b600b6180d8075841ac2092c0561c12c002c21e6100960730c0cc034c21e2d05300716f01300e308318408c000c30fd007d0818b40f40345b86e802e8407421da00a2d808b036840b401343f806803a840d421aa01c2d82a8030b4085a02a0082dc39401942002d02500450c01403e420f2103900d90f05900190874843f981a4302900490804843c401f9b81f30708418421bcc042182f300f34104200201dcdf06e602e6827343f801f8300e603e086f043d981d9b82f000f043b820dc006cd86b30270403821ec00acde0ec006c10d6080b302b061ccc0ccd016083300130704600266803043e801e8303a0046680d000337e094001410fa68690029060f4c074d0da6809002d370e20062080d343a98088306a60420801040a98129bc02983c9a1f8107c00726c0c980f021b8105c001c0e1a4c0a4d0ec080930360605801c4d06260226f826000604109a0e80004d81a006a0415021f8c0f8dc05003902078d06400240c110001021f010dc60180f05c606808140407183b1b04800080878041c000c0382800080438020d8c058d83000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b1938c370c44e309c31e38c220c58e30a831a38c217448e30b131c38c290c50e316431838c2b7440e31f931fd8c5c6c5f6308b304ed4dec615da1f9c93d8c5d24776316e915d8c7ba4125133b186f988ec62fe63db184058b6c61a6635b18459896c62d6639b1842d8a6c62e3631b186ed886c610ba3eb185898bac61b8636b184e189ac611063ab185418aac615ba32b1862187e4a45631769070e4f2c61c3a0b9c9658c200469632b311258c34cc716309331458cb4c4616317811058c220c7e630b611798c370c6e6317391398c296c766308b304c54acc61002333194188217246630d331e98c5a2c2e712d3184008d4c610ba253184998e4c61a3629318bc08c4c615ba213185b08f8c613b22e318bfa8d8c6167226318f458e8c613162a3185c58c8c62e66223184598f0c62d662c318f958d0c614b624318bd58e0c6560221809418c5a2c6063085b1018c5ce47fa3093917e8c370c6fa309c313e8c2d8477a30a7d15e8c220c432133d185c588f462d6617aa9ee8c5a8446012dd1870a8d7463d3225d194e8820d273a30c6906544a746145631d18495887461a663ed184598bb461a3636d184c589b4649a209389d68cb54414b52ad19eb0828aa65a30d331168c5ccc79a3178b1668c292c69a30ab9043c4934610ba38d186fe88a4251a317330f354c346103620d1860d8fd461a662f518b998dd463f5627518f358ed463e1a1f8c95a8c24a466a316d10bc048d465a220d1a9ea8c2a5418d12d51845982b6a6aa3165b12a8c32cc1c35395184598286a52a3093918a8c2c842e7121518f4a87de27ca30e1b0bce4b9461a6636518f25820124ca30c011d28c5eec54a31fbb1928c31ec44a3163b1e28c24ec58a30cbb1a28c28ec48a30b871c28c5e9c50a30d411828c284c40a31ef11fc8c7cd417892f9186008de464a021f4893c8c24cc2f013b91856c8e1825723171319c8caf8447230d131ec8c244c5b2309a31ac8c7d8c3ca5259184008e64610ba29918f6c8c6462db22191856e8fa462f022e91844d8da462d660ab29348c2cec75230c6715f04aa4615e232918f788a40245231ffd056e4f2464bc21e8a9648c5c241951349186998216a492308011c48c27a4512308351848c28ac4123092b1f88c34cc5e2308b31b88c24cc4e23098b1d88c2ce4562309611988c7d842f0123118b418f4466bc22b009688c34cc103535118b998252a4a230d2b1c88c370c52230cb30b2d4c44614762111869d8f8462c762e11859d8d846134e261186338e84657c209129508caf841a253211868d8884616363c1186998b0462e663411840d8904617d63811870e85e7250230d611808c23842f01201195f0836d27fc3165b17f0c20d46fc30cb3069549f8619523be184188c98257c3171319f0c78cc47c316330f294f78610b2174496f0ce78417d535e198b0859e24bc3173305254e7862e660b1a94f0c7d2463c316bb10f0c7aec7dc3163b1770c24ec6dc30a7b1370c341c75c30ca91570c7a541af132e186a088b86107a3ce1845d8b386197617269a70c58ec124d24e18f4a833e271c30b511470c2d54195130e185008294241c3085d1fb0ce1845ec30a431bb0c25f44ec309c31db0c383456c30a5b19b0c22cc1b552361856e8f5861a660d1a96b0c21e46ac30c7912b0c5a0c14a13961863c8a5861b8631618525885862e660c5a9f30c58f417c52e6186548d9863d72266184bd8e9863e760e069530c35f4107932618fa48898614f63c618b838b1861952346185aa8381248c3093b0f834e1861486286184e18c18617f22061842d8fe861a661e4a97d0c58ec2e0d37a18b1d829ea4f431eab1dd0c5a6c5743085b19d0c5c34474325211ed0c25d45b4317751ad0c7a0c158525a184008e6861a3629a1844d8c6861a6621a18b598fa863d562ea185598da862e1a26a18fba85e02754308011550c21746543170d1150c2c34794338a11650c31f4694317811250c23d415b938a1842e8a286126630a18559882861a663f218b598bc863d563721842d89c8611363b2185868ac861386332186e188c8618fa3d218f1e82b725a43252104e14d48610b609c29290c21747243170d1490c2c34624317751090c31f415b93e218b5d8b8862c760a3a9b10c21744c431efd1d10c2ff415b92a218418832a2644317491110c2c4c78430a6d1610c59b4173934218ba48908610ba382185898a0861386302186e1880866b823fc18f1e8bf0615ba37c1862189f0618fa3bc185868af06115a33c18b7a88f06151a3dc185ce8b7062cda0e1c9ae0c21744b830d0d1ce0c31f43fe929c184008c70610ba21c186088fb065c022ec185428db06490226c19d208eb062f022ac184998cb06166622c18f998f30615662cc186998d3062e6624c184598e3062d6628c185858c3062d1620c18f558fd0610b62f4185558dd062fe62741844d8ed0665022b419b408cd062e9a234186018f50613862d4186e18d50662822541852e8e5063c7a29418ffa88c026283085d10a0c2b747c830a7d1720c34e46c830b391320c219414b13a4184008a90610ba32418608889065c023c4192408b1062f0234418499891063e66384185598a1061a6630418459881062d663f818b958be063d563781842d89e062fe63b81844d8ae06650233818ba688e0618063d8184e18b6061b863581958089606110639819b408a60615ba3181863e8860646023e8185868ba06115a16f49b40c5d244d030b131d40c364c55030b9304944ca062e92228186af8f206123e09289640c317469030abd05ac4920610023881842e8a2062f6a30818fda88206103e3f0184cf8bc0668023701918089c061a661eaa9d80c7a642e712b0185a68cc062d060dc29180c5d347a030c0306864b406120635018701820f24a030d511c80c5d4452030d411880c32a442030d3b1f00c2cec3cf52e0184008d8062e92260185678e8063d9e2a018be78c8062f02220184948f0063e662c01845985fca680308011200c5d24700309331400c37cc600317811000c2e7c1251) (ReplayFast.packedGroup 6 0x1fa71d1cc5e9c54732be105094c8e62e92223984288f0e62d523de0961cc200468731739121cc24e470730b21141cc33842f0130399724880e62e723fd99e648bf662f3208949beccb9242e7127d9870a831e277b31f91053c4af6618ba33d9853d88f663cf63dd986bd8b7662c7635d9859d89766197639d984d38a766164e31d98b338c36243b30ce51bd44fb6614661e52976cc368c6db309a7068949b661b460d129d6cc5c4c55b30a7b196cc35ec45b3163b1e6cc32ec59b309a71a6cc599c49b33f9904094e366127628d9857d833a261b3083d106ccaf844f313f59840d8bd6656b21f9c9bacce5244eb32e4917844ed662c76082695acc217466b30b1311acc5a6c7ab3085b16acc7b0c6ab30a3d132c4956611c6083c9cacc794c52b32be118acc2d8c122521598b1d87e9a7cb317fd172cc27f415b93659849d82b1a4cb317530f414e96649a22a5997488c12264b31713112cc249c78b30b27162cc58ec68b30b3b122cc269c70b30c67142ccaf8460b31e53102cc5d8c12253f9986d18794a5f330d131bccc5e8c1079279984718244a773317550f294ae661bda16d299ccc5a841a71239985758f6661036219896ccc316c6b33165b12ccc5ccc73330cb314ccc5bac63330e1b10ccc27b417393e9986b18278a5d3308471b4cc311c4d33163b1d4cc24ec55331e47194cc219c402122999f3087a0a7933085b164cc886469330d331de4492662c7608469c4cc590c51330c550ffc4c2662e92209985898fc6611da2f1986768dc663f26271984948ec662c862128958cc2c4c6633085b118cc88647a330d33168cc2bb46a3316db0fc9494664f62179c9c8cc5f4c2f3929198f8189da262330b13108cc22147c331fd5170cc5e746c3317d3130cc790c74331f93150cc5e6c643317330f6d4886610b63c198b2d8b0661a6634198659890661be63819870d8a0664f621f9c980cc9fa44033179d1ff4c7e745fd316ed1bf4c2bb44bd127e9842e8efa610362be9870d8cfa61a6623e986598f7a61a362de98b2d8d7a645d20adc92f4c5d2473d3085d14f4c2c4c63d32c4910f4c34cc7dd3085b1774c8ba46dd30add1374c5c6c75d308b31574c5fcc65d309db142448ba62ffa3ce98f8182b0a59d316ed16244d3a615da24e986418e3a63f3a28e99aa882b0a61d30a310f57483a6136a3f699f388bda6182637699594829ea4ed317fd06e14eda63faa2b6993d88cda65ad209c291b4c7a242d493d69869982bca5ad3349106f94d5a65a22179c92b4c200472d3085d14b4c216c62d30a5b10b4c34cc7cd308b31734c24cc6cd30d1b1334c36ac74d317811534c2b7464d30d611134c27f478d317f505864b1a6162634698bc5891a63c9638698b6d8a1a6197230698fc9881a62c860bf89fd4c7c345f530d330fd54dea61a7627a9845d8eea616762ba9865d8caa26753093b061348ea618023da986f08b6a63fc235a9868f896a616be39a98faf8a6a61b2e31a986a0886a614763ea9869d8baa6117636a98b1d89aa616763aa9865d8aaa6134e32a9863388aa62e4e38a89e54cd884595309ad1a54c346c49532d110fce4e2a618ba28a98b898c2a6622220a995f08fca611c62f298bb18dca61a262729841e8eca613461e529594c58ec134d3329849d8369a46530c110b7b4f4a62e922d2985898d4a615da25298b768a52272531f9d1494c5d4c3f2531298bde830ca42530a550ffc4f8a610022e29842e8d8a613fa26298bfe8e8a615ba2a29868d8c8a61136222986998f0a62d662c2986398d0a61566242986988e0a6166228298ba08c0a63cc217809014c320c3f253fc98b8a831e25f9317491be4c7e744f9309a904a44ef262e922bc985898cf261be623c98b6d8f72642e2092896e4c24cc6b931f3312e4c2acc73930d3314e4c22cc639316b310e4c216c7d9309db1764c226c436136c997d887cca4d930aad1d64cefc455931f9d1964c23b445932c490bce4f32610ba2cc985898d32614ca24c99e788e3261a6628c98b458c326145620c9842d8fd262e722f49859c8dd261b86274984e18ed26127a2b49853e8cd26150623498bdc8f52615ba2d49841a8d5262e3625498fe989a2272930aad1bc44a526125231498fc98852610163e498b598376a5c932b1104004d92612522649960085c6a74930a431524c590c64930add1124c5c0c3f253c49861283112589317491a24c2c4c48930df31c24c5b6c509323f104944c126100220498b308fe262ec2178097c4cde847ce137898ba489e2616263b8984998ae263e663389869988e2611663d89840d8b6262fe6358984ed8962677e239898fce8a6262f3a318999f8824a243130d3315384fa2617d22e898ff4832a26d131fd3041a49a2611663a8984ed87e4a551308ed1944c5f4c3f25228984948f2263ce209489644c24ec3f753489840089226155a388984a48a2263c92308986b888226101217809f84c269c1c252f09840d8dc261a662709868d8ec2649a23e089584c22cc3de53309840d88c261c363d0986998b42619663509868d894262db639098b2d886c252131e491884c25a42f39210986f882d227c13085d1704c286c6c130e1b1304c22cc74130cb31504c262c6413165b18044882610ba3c098b398b02612e634098459890262d66380984c58a0263cb63009859c880262e723ff186e18bfc6138637f1853e89fc6127a0adc9df8c2ab457e30ced0fce4cfc611da23f1850e87e4a7be309731d784b7c6100235f18ba4897c61a3639f18b8d8a7c6113631f18699887c611663ef18b598bbc618e636f18bf989bc615663af185988abc62e6232f18f4888bc61b222b509e78c200459e3085d1a78c24cc49e30d1b1c78c5b6c51e321b11878c296c41e308b31fb8c262c5ee317391bb8c2ce44ee309991db8c366456e3178119b8c276415b923719268886c27ae30aad0fce4b5c63ea235718bc2895c62ef239718fbc8a5c6192a175898b8c347419d121718f7687e4a7ce31f491738c5fa46ce308190654499c611f23a71859a85de254e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d5586628d5561716255584e08e5562d6629558bd58995262ab080110aac7a2c7cab09ab172ac5ce46cab0dc1132ac5d7c74ab1ff506864a956100232558600889563e923c5586388b15613e234558b7889156198a385586548a1565c0a30558f3d881562f023f95859d8be561c423795869d835024f2b16831dcacac04572b085b19cac316c472b0a5b1ecac596c5b2b0d331acac5ccc4b2b08b31ccac32cc532b1fab18cac79ac432b098b1f4ac34ac5d2b1f0d1b4ac20d44d2b0a151d4ac3854552b176f194acac54452b176d1e4acf814592b08631a4ac37c4492b082f1c4ac5ce4512b1699184ac2ee4412b1fc51f8ac5e345e2b1f871b8ac79d44e2b0cbb1d8ac7f1c1c592b158fc68cc56177223158b9c8f4561822082e968ace8546a2b08af128acac04722b085b148ac596c622b0d33108ac32cc7c2b0df3170ac34ac6c2b3681130ac2c5410693a1584dc8c852542b0b61141c4c8562e92221590728f0567dca2c1585ce8d05610362415860d8e05614362815848d8c0561a6620158b998ff9611662fe58b598df961be627e58fd58ef962e162be58f358cf96131623e585958f7966d022de58f868d796106a25e586d48e796122a29e585c68c7964eca21e58b9c8fd927dcb16ed1772cda046dcb0df31372c34cc75cb168b1572c372c65cb0a2b1172c59ac79cb085b1672c20d469cb09c31272c304471cb082f1472c5ce461cb2465059c483966eca3f659f02820ba5ecb26c50b864dd96634a2b6493b2c200476cb0dc1052c4ad96100233658ba488d9616163d658b458b5961b9635658515895962cd63965842d8a5962e723165859c88596106a3e6584e18b99648ca36659b40899962dda3a6586d48a996122a3265852c889961b823c6585c68b1963e1a34659f52821aa48cb08011c32c2fcc50cb17f31832c7fcc40cb17331fd2c22cc5f4b0cb31bd2c5e6c4f4b1f331dd2c29ac574b1e4319d2c7c34474b0cd91ed2c5e045b4b0dc11ad2c2b044b4b2e051cd2c5bb4171929a58b9982cca634b0d3310d2c37ac1c393ea58b998ba9617d60e1c9b52c20044d4b08c1042c4ea9616a20c689552c7a2c654b098b1152c5ccc794b08b31652c2f2c694b092b18fc492963eb238a5866c8a2962db230a585d7882962fde3f258f428bc9619123725857189c963caa3b2584d28ac966d3228849992c2004464b0b391e92c230412712d258bf78d4961be22525843188492724b0b251492c5c94624b16d907044849619123e2585718d7e25c4b2e050bc04d896408a0ca89312c5d24744b38251512c20d4644b17a91112cda04784b0df31612c34cc684b169b1212c216c6f89382587158a0961a5630258b998809619663fc58f4d8bf162cb637c58f418370a4f8b17a9041a4ef1614362bc5870d8cf16123623c584598f71619662dc58b598d716131625c58b2d8e716165629c58b9c8c7161b8621c58bdc820d27d8b1eab1762c206c6d8b0e0d1362c2a343f393ac5865085e02558b0d0906244cb16170e22c5964482d22798b295104004b31616ea17809a62c7d6c2cc524c59f2c82172718b17e11462c27841a8130c584b18831611b229f89fa2ce5443de52f4584628dd162cf20a5893a2c2924768b094915a2c7e941a113345860088d1643523d458ff08b5161bc20d409aa2c79c44a8b16710b514e5161b4a29458fb28c5161a1e21458b3885d127c8b1fa51b224b9161b560e0c9b22c20044c8b17491d22c2174548b0d191922c5c64448b088f1e22c213c588b09291a22c5e54488b0c0906924e11653722845926889442608b0b3b04434811615c63f8584aa8be163d1209a49bc2c249c4f0b32591dc2c58ec570b1e33176c4ce163e922385849a8f6161aaa2d8584aa8d61675b20ca892c2c29ec195139858b6c8a61614121f2498c2c7db47ae1218586008fa16108e2e8594428da16134a26858f228ea163fe22a8584c48ca161892228586a08f21616820cf09642c24ec690b1f3b1242c311c710b098710424a2162d0e3085842388216148a0aa49f82cfa243e912f058b898dc162f4e27058b338e562760b3305062e4ac16132217309982c28ec460b08bb1e82cdce45a0b31111a82c58ec4a0b0cbb1c82c58cc520b0b631882c269c420b172717cc4f816540a39389702c26646c0b0b99044a49816174a3a05870a820d2540b0c5d1902c28ec440b0d3b1e02c22ec580b163b1a02c2cec480b0cbb1c02c269c500b0c671802c5c9c400b2be11ffcc87e45ff309131bfccdce44ff30d131dfcc2d8c6f312bf99c9c8cfe6117623f990d48f7e619762df98b93887e26bf3213905a4497e6493209a69cfcc2cf42e8929f9929c830ca63f30895041a487e65a020c5c9f7cc5c4c5df309271b7cc2c9c4df3163b1d7cc2cec55f309a7197cc319c45f32be11e7ccd9e43ca52cf986338a8e269f316d9127cc33642ca938f98f6a8a3e610ca30f98b518fee241f30c011fbcc5c4c5ef30b431bbcc27844ef317e11dbcc304456f30d4119bcc28ec46f30d3b1ebcc86a45af3163b1abcc2cec4af30ca71cbcc269c52f30c6718bcc340c42f32be11f3cc794c5cf317a31b3cc5d8c14252679903c87e3274f30ae505fb4a9e62f763279863d889e62c763c79865d8b1e63f4e34798bd38a84248f31e9913ec4e1e660920b30943cc2cec13753079866685f3240f328d1062d4fee616262fb9842d8dee618b627b986998eee62e662bb98b6d8cee62fb623b9866987e4a7b730b23056e4b6e6100235b9842e896e62f6a39b9843a836325373174918dcc2c4c43731ee51f5cc279410692eb984008dae61b1a26b98b6087e3275731f23155cc3454118932b9840088ae62e923cb984888b2e62e221f8c9a5cc7b6449730ad90b2a4e2e610c60a12945cc34542e8930b98b2282f1241730c2d1f9cc344c5e73332905e34dce62e262739851d8ece61a762b398b1d8cce61676233984d38f4e618ce2d398f298d4e657c226d8929cc349412c5393986008a4e61022313985f083502427317bb1f1cc31ec5c73163b1b1cc32ec4c73) (ReplayFast.packedGroup 6 0x239d85158f67610b62d9d84ed8d6765372259d90148370a733b085d14cec2c4c633b1f5d10cec23747d3b0bc3174ec5f0c6d3b1fc3134ec208c753b0d93154ec2e4c653b0957114ec5a7c793b165f164ec377c693b165d124ec3574713b0893144ec5a4c613b2f2d104ecf8747e3b3681178ec37cc6e3b0bf3138ec34cc763b1733158ec5a2c663b0dcb118ec28ac7a3b166b168ec216c6a3b38ed128ec5ce4723b0b39148ec270c623b0835108ec919461e93e1d92d68b87611aa361d9b9a89876496a3a1d9c768a8762e66321d8fc58887614963c1d86658b0763d36341d9e588907619da381d8b768a0762e92301d8baf880761c3a3fed85ce8bfb6135237ed85d489fb6118a3bed8bb78afb669da33ed937688fb652da3ded859c8b7b62d1635ed84c5897b61a6639ed84598a7b6173631ed852d887b613863eed8f218bbb6183236ed85ca8b4924ddb17391d76c21e455db098b1976c2ae445db08b31e76c7be459db0a5b04e14d3b651da24ed8f418bcc271db179b16d64a3b6100230ed8b85883b619963f6d8f4d8bdb6118a376d8f4189db64eca3b6d852c8adb61b86336d850088db610b63d6d852d8b5b61a66356d8459895b61956396d86d58e95252db080118b6c266442db1e991f36c5dbc5cdb08631b36c37c44cdb386d1d36cb6b454db17331936c2ccc44db17811e36c5b6458db17ef1a36c849448db0c8912864e1b61002286d85cd8c1b62f36206d86998feb62e662fad8b958deb63d5627ad85998eeb62dea2bad86868ceb62d42178091d6c5c347b5b0dc10b7a4b6b63d1635ad862d894d24b5b2d151cd6cc3d4535b3d0d18d6c34cc435b1f731f56c5b2c5d5b0deb1b56c5d244d5b39251d56c3874555b17ef1956c2e74455b0c891e56c5ea4595b26251a56c20d4495b0e2b1c56c9434515b35251856c5ccc415b176f1f96c332c7b192f2d8ba48dcb614d2272d84648ecb62ebe2b2d9e468ccb6115a232d9c668f4b6191a2d2d94e68d4b61832252d86008e4b63e92292d862e8c4b62e26212d85a18f8b64f2a2e2d84578d8b613c2262d8bf08e8b62f0a2a2d86a08c8b61476222d869d8f0b62c762c2d859d8d0b6120e242d8f238e0b63d4e282d8f3d8c0b6140e202d86338ff3619522fcd95f08df363d2a27cd85a88ef361b6a2bcd9d6a8cf362fda23cd907c8f7363ca62dcd8b6e8d7362eaa25cd8fc18e7363d721f7894e6c2354639b179510e6c21547d9b17ef1766c32246d9b250d1366cd494759b176f1566cb334659b17331166c5e6c799b0c5b14ba4b336100234cd85b98933619962a349c66c5d24519b334d1866cdcd4419b17951fa6c5da45e9b17ef1ba6c2e744e9b0c891da6c9434569b298d12da4cd3661ea234d86998f53612662d4d8b658d5361736254d91068e5362fde294d86448c53615c6214d92868f9366a4a2e4d8bb78d9366b1a264d8b998e93619962a4d85e58c9363d36224d9ec68f136704a2c4d8f418d136106a244d86e18e13654aa284d852d8c1361692204d84598fe362f762f8d84c58de362c76278d859c8ee362d0e2b8d84238ce363eb2238d852287a927b1b1e9916c6c38543e89358d8400896363d16398d862d89ad2531b09ed18c6c2274431b16eb1f46c27ac5d1b2d991b46c5ccc4d1b0cb31d46c370c551b1e8b1946c366c451b3b010f414f23610022c8d85668d23667ea248d9e068e23669ea288d86998c2361956208d9e868fc363f3a2f0d84f68dc362dd6270d8b998ec363d162b0d84d58cc361672230d9cda82c327a1b0c1b1686c386c6a1b3bc5181249436136a390d8f1a8a4367e0a310d853d884362cf63e0d8f3d8b8362c76360d849d8983616763a0d84d38a836188e320d8f438abd2441b33750ba44f03618322c0d93ca8d036536a240d8fce8e0361036280d860d8c036436a200d86998ffd62e662ff584998dfd6195627f585e58efd67bea2bf58f228225267eb174911facdcd451e93df584008b7d64f2a35f594da897d6115e39f58fce8a7d6143631f590da887d611663ef5850a8bbd67eaa36f584c589bd62f023af5925282ce255eb0ae3197ac5a9445eb0a131e7ac218c14892cf58fbe820f269eb1749127ac206c71eb30f5147ac5da42f3930f58b45883d614563f758b4d8bdd610b637758b9c89dd6106a3b7586e18add62f721e8299bac95d446eb39751ebac25a45aeb1e431abacb664138525758bca85c9272eb08d905924a5d63c8609c298bac300442eb2a910fa44f9d618ba2e758bdd8d9d618f626758b1d8e9d619762a7584938c9d63f4e22758bd38f1d657c22c7584898d1d6572224758671820f270eb0df3143acf04417e53075846c881d618060b389fdac7e8c10792fb5852285a926f6b0c7113dac37c4776b08c50bb74aed657c233b5868988ed62f463db586d18b6d65e0a083c9adac790c3d8525b59a9285dba736b16a10ffa4a6d64f2a31b59a1a822ba436b091b1f5acdcd45d6b16b31b5ac2cac106926b58b9c8ead616722ab584e18cad6173222b58f218f2d619b21780965ac33645c4934b5845085e02496b0deb1c5ac7fac516b0d33185ac32cc416b168b1f9ac216c5e6b1f9b129a4dcd610362735850d8ecd61c362b3586998ccd61166233586598f4d617362d3584c58d4d62cb62535859c8e4d61386293586fc8790a626b0df3109ac2fcc7c6b0d33171ac5ccc6c6b081b131ac2fac79613a358b8e833a2546b1f45191ac2314446b1ec10fb84f0d61a660932961ac2da4173934358bb6890d67eca383584008a0d66daa3035841a880d614563fd584958bf561a5637d5869989f5611663bd586598af56126633d585cd88f5613163dd58b2d8b7562e7235d5859c89756138639d58f218a75619b231d58bc08875617323ed58bb78bb56192a26d49b6ac28544dab09e11d6ac300455ab1f49196ac5f8445ab0d411e6ac28ec59ab0d3b1a6ac58ec49ab0b3b1c6ac2dec51ab1e7b186ac32a441ab16f11d524fd5610022f5585008dd5662aa27558b998ed5619962b5585e58cd56112a235597028f5562e72))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fcb1149c5d6c7927098b1649c36ac69270ceb1249c2b6c71270e1b1449c5ce461270b391049cc8847e27093d1789c7e646e27173d1389c2cf4762717811589c3364662716d91189c5a847a2723011689cd84c6a270bd31289c20cc72270a551489c278c62270b9d1089c5e747c2709291709c33b41b593613951e8984e7f723a138b2a8a84e11da3213985e8cfd2442717491e09c2c4c58270dc31a09c270c48271fd31c09cdcd4502724b51809ce3b44027322118f14ff8e10022fe38ba48df8e10ba27e385898ef8e2f6a2be38fda8cf8e173e23e3947e8f78e1b862de384e18d78e3fa625e39b9a8e78e496a29e39c768c78e2e6621e38f6d8fb8e3f262ee38ba98db8e45620b9c9371c200475c7085d1571c2c4c65c7317d1171c7a4c79c709931671c7c4c69c733431271cf98c71c72b011471c5a0c61c7085b1071c316c7ec70a5b17b1c596c6ec70d3313b1c5ccc76c708b315b1c32cc66c71e6b11b1c262c7ac70d2b16b1c5ce46ac7083512b1c246472c70bb914b1cf3c462c717b510b1c21d42f193e6384008b98e10ba36639ed18998e176a3a638bda8a98e3f6a32638b4b8898e143e3c638bcf8b18e1a5e3463947e8918e1626386384e18a18e2fa630639cbe8818e2e923fa38bf98be8e125637a3850d89e8e106a3ba385ce8ae8e142a33a38bb688e8e2dda3b229ed1c5d245b47085d1ad1c2c4c4b4731c31cd1cef0c534709c318d1c5f4c434723231f51c5ce45d47168b1b51c262c4d470d331d51c22cc55470df31951c346c4547092b1e51c286c59470add1a51c20d449470b9d1c51c7b9c51470c8f1851c7a3c41470c4f1f91c303c5e470a151b91c5ea44e47176d1d91c24a456470a691991c30644da9232384008f48e2e922d23842e8d48e1232252397848e48e15ba292385ce8c48e1a362123858d8f88e2e362e23844d8d88e2dda262386998e88e2e662a2384598c88e2d6622238b458f08e1b962c2385158d08e1a1624238bf98e08e15662823859c8c08e106a202384948ff0e5c0a2fc38bc08df0e114227c3865087da27787080115e1c21746787085b11e1c296c7b870d3316e1c22cc6b870d1b12e1c262c73870add14e1c24642e7131c38ba48870e10ba3ec38f818bb0e1b8636c3842d89b0e18b63ac3852d8ab0e2cb632c3869988b0e2e663cc384598b30e196634c38fd58930e179638c38f358a30e131630c386958830e3e1a3f438b9c8bd0e106a37438b9e89d0e2f323b438bc68ad0e1b52089499a1c2004468717491ea1c21745a870b131aa1c8bf44a873e031ca1c257452872f0918a1c9a0c4287085b1f21c316c5c870a5b1b21c596c4c870d331d21c5ccc548708b31921c32cc448709331e21c25ac58873cf11a21c2f2c4887176b1c21c262c50870dab1821c33ac40870adb1fc1c34ac5f0717391bc1c2ce44f0708351dc1c7e645707173d19c1c5e6447070b3d1ec1c5e045b0708951ac1c5a844b0717a91cc1c7aa45307230118c1c7e7443070b9d1f41cc1e45d070dd31b41c278c1b5926838ba48ea0e10ba2a8385898ca0e1b86228384e18f20e127a2c838be98d20e2e72248385ce8e20e3d16288384c58c20e2e66208384598fc0e2dd62f0384958dc0e106a27038bd48ec0e159a09ec9581c7bec660709071181c5d6419f13d038fa48b40e169235038bdd8940e3f7639038b1d8a40e12763103853d8840e2ef639d09f01c20045c0717491b01c21744c070b131d01cff74540730f51901c246444070d191e01c5c64580708811a01c34cc480717391c01c7ecc50071f731801c37cc4007090b1ffec5b2c5ffb1e8b1bfec262c4ffb17331dfec22cc57fb1e9b19fec59cc47fb092b1efec296c5bfb08351afec370c4bfb09c31cfec7a0c53fb09d318fec5f4c43fb16431f7ec7ee45dfb0b151b7ec2c944dfb17311d7ec24a455fb0dd1197ec24243ed122fd84008f3f610ba2cfd8bda8d3f63f6a24fd8f2e8e3f661fa28fd9cbe8296a61fb0dc3107ecedf47efb173917bec2e2c6efb16b313bec5eac79b93b7d92be8adf6106a337d8bdc88df63d063d7d8f4d8b5f62e66357d84d58f3724afb092b1cbec22cc52fb0dab1e6e4c5f61002217d842e8f9f616262e7d9aee8d9f6767a267d86498e9f615262a7d905e8c9f61166227d8f998f1f62ee62c7d84c58d1f61b56247d86b58e1f63ed6287d86758c1f62e36207d846d8fef615b62fbd8b9c8def6167227bd870c8eef6477a2bbd8bda8cef63f6a3cdc91dec20047b7b085d16dec2c4c6b7b0add12dec5c0c737b1f9914dec5cf4637b179910dec2cf47d7b0dc3175ec5e046d7b165b135ec5b64757b16a1155ec32cc657b2301115ec34ac797b0835165ec234c697b1f15125ec8864717b1771145ecc1e4617b3e9906d6482f616263f3d84958bcf614b6373d841a89cf63ea60dc29d9ec2174567b0b13199ecdf74467b253d1e9ec223c5a7b084f1a9ec257447b9253d842e8e4f65e12293d99108c4f67fba213d951e8f8f61a662e3d8b458d8f610b6263d8b9c8e8f6127a0dc2951ec2174647b0b13111ec346c787b16db161ec7e4c687b29b9121ece114707b092b141ec24f4607b08b3101ec262c2e713fdd842e8bf7646c230f49beec21744fbb0b131deec207c57bb0b9f19eec797447bb1f931eeecc3d45bbb0d330b6d4d776100225dd842e8e776162629dd946e8c7766aba21dd8bda8fb763f6a2edd840f8db76173e26dd966e8eb763f262add8b6d8cb761a6622dd8f558f3764602099e966ec320c69bb0aed126ec370c71bb207916dc4a376100230dd842e8837616263f5d848c8bd76111e375d842789d762e723b5d8b458ad761316335d869988d7611663d5d8b6d8b57614b6259c9aaec21744abb0b131caecbc2452bb322118aecde7442bb0add1f2ec7c0c5cbb0dc31b2ece1144cbb085b1d2ec316c54bb0a5b192ec34cc44bb17331e2ec22cc58bb1fab1a2ec5b6c48bb1e6b1c2ec262c50bb1f0d182ec7e4c40bb17391fcec2bb45f3b173d06c64de761626279d868d8ee762e362b9d86998ce761166) (ReplayFast.packedGroup 6 0x179d1c8dc5d7c523708ad188dc8c0442370a8d11cc4f86e2e922e1b9a7c8d86e3f96261b84158e86e1a662a1b8b998c86e2e56221b8f558f06e17e62c1b84948d06e19da241b8b768e06e2dea281b868685d7a60370801100dc5d247fd7296b17f5ce3ac6fd7092913f5c5bb477d709a915f5cabac67d71e8311f5c26647bd729eb16f5c32846bd734f912f5c312473d73d690fe54a7ae100231eb8bc0887ae12663eeb85998bbae1a6636eb8b9989bae15e63aeb84798ceca55d7169b1975c7a6c45d70d331e75c5ccc59d71f731a75c7f2c49d716f310954e3ae100228eb86f98c3ae17e620eb8bf98fdae1a662f6b8b998ddae1166276b85798edae11e62b6b84158cdae3e66236b9a7c8f5ae2f022d6b8f608ceca6ad7085d12b5cc1c41625396b845985c6a52d7174918b5c232442d717691f35c79a45cd72a6b1b35c2ab44cd72c6b1d35cc4ac6ab92a6b8f248c9ae7e8a179c9135c34cc78d70b9b0f214b1ae13da346b8b75891ae2e6638ec9c35c200450d717491835c217440d7085b1fd5c316c5f570a5b1bd5c596c4f570d331dd5c5ccc575708b319d5c32cc475709331ed5c7dcc5b570df31ad5c222c4b57178b1cd5c2d2c53571fcb18d5c37ac43570d1b1f55c5d6c5d5716db1b55c2dcc4d570a0b1d55c5c2c55570a4b1955c332c45571f2b1e55c356c59571ef31a55c262c49570dab1c55c33ac51570adb1855c386c415717391f95c2ce45e5732211b95c24644e5716991d95cf6cc56573af31995cef2c465720b31e95ce12c5a57262b1a95c2fdc4a57212b1c95c5da45257179d1895c7ab42ebd212b8ba48f8ae12522e2b9a7c8d8ae135233b29315c2004745717491515c217464570b131115c7e4c78573bc91615c7bb4685708ed1215c5da470571e691415c5e746057374b1015c31247f971ec117e5c33c46f97178113e5c5e6466e13bcb8ba48af2e1b1233cb97f988f2e3e5a3dcb99c58b72e5e9635cb8b1b8972e136e39cb8fdb8a72e139231cb9a5c8872e77863ecb86cc8bb2e2f3236cb84eb89b2e2fae3acb8bb28ab2e192a32cb86f888b2e18323ccb8bc28b32e10c634cb8fe28932e1b0e38cb85c38a32e2c7630cb849d8832e3f4e3f4b84a3880425e97384b1ba5c20044e97085d1da5c2c4c56971f9319a5cf3c446973bc91ea5c7bb45a970b531aa5c23b44a9717531ca5c21545297179518a5c311442972ccd1f25cc92c5c970a5d1b25c5cf44c970dd91d25c5a8454970d0d1b094c92e10ba224b856e8f12e4eca2c4b84be8d12e3cfa244b86868da0a709708011425c5d2460970b9d1025c5da47f17092917c5cd3e46f17178113c5c7b0477170ac10fd44ae2e5516080099c5c217447170b131ec5c2f0c5b1717c31ac5c208c4b1709571cc5c5edc5317087718c5c353c4317169f1f45c597c5d170ddf1b45c35744d173a791d45cf22c2ebd2a8b8b988ca2e1662228b85608d2d2791717491645c22b4691737b51245ca22c711708c914e64a22e6d02308b9c858f2c241170c011f85c7d245e170c191b85c27844e1717e11d85c350456170a3b1985c34ec4617163b1e85c2cec5a1717bb1a85c79ec4a172c9105a44e42e1002290b86008c42e2e92210b84d48f82e118a2e0b8bb78d82e1832260b84318e82e6a4a2a0b8bf78c82e13c2220b8bf08f02e2db22c0b86a08d02e2f02240b851d8e02e1332280b8b1d8c02e115e200b86c38ffce192a1fc497f9c20046fe7174913f9c217477e7179d15f9c7e7467e7176911f9cd2e47be721f316f9c5edc6be7165d12f9cda0473e716ed14f9c33b463e723ad0baf487ce10ba3ef39de48bbce778636f38b9e89bce2e1a08b69d79c200455e717491979c217445e70b131e79c2a0459e716e71a79c5c5c49e70a971c79c215c51e716571879c795c41e70e011fb9c5c045ee70ac91bb9c37244ee71f931db9cd2e456e7095319b9c2b7446e70c3d1eb9c36645ae7093d1ab9c5cf44ae717991cb9c2cf452e717e718b9cfee442e70a171f39c23b45ce70c951b39c33c44ce733b31d39c239c54e70df11939c5d9444e72c731e39c5c34132d2c73862e8d1ce3e5a247384318e1ce3f8a28739f7c8c1ce1b0e207385c38fece107a2fb38b1d8dece127627b384718eece3f4e2bb386d38a8e267670c4911d9c24941a113db385898b6ce2d2635b38f89896ce17a639b384198a6ce14aa31b3862a886ce3f2a3eb385ce8bace2f3a36b38f9689ace78663ab390598aace796632b3847388ace3d5a09969e59c217459670ab91a59cf4cc49670add1c59c25f4516709d91859cd74c766520b384008fcce2e922f338b588dcce3d622733862482d5a766717491599c24a4666738531199c26a455893d3384008b4ce2e923533842e894ce14ba39338b9e8a4ce167a313386ec884ce13c63e338f808b8ce2d4236338650898ce12523a3391808a8ce19da323384d4888ce18920dac9e19c2004586717491a19c217448670d891c19ccf4c50670add1819c37644067173d1fe9c2cf45fa717011be9c7c044fa716a11de9c8c0457a709e31f094cf4e10ba23d3852e8f74e12fa2dd384ec8f34a6ba7080112e9c5d2473a708ad14e9c5ab463a70d0d10e9c228c7da70dc11769c5e046da716f51369c5ac475a709b11569c5a3465a723111169c231414b13cd39ca98b34e100234d38ba48934e150238d38b8b8a34e10ae30d38f2b8834e1c023f5385648bd4e122e3753862289d4e1aca3b53860c8ad4e132e3353845688d4e2d5a3d538fb88b54e114635539a928954e118a0a169ca9c200452a7174918a9c2ae442a724531f29c22b45ca716ad1b29c34344ca708a31d29c370454a717811929c5bd444a716b11e29c26c458a70a8d1a29c5a345e892453845b8e14e100228538ba48c14e2f02205384948fe4e17322f9386768de4e3d46368293c9c20047727174915c9c217467270b1311c9c9b8c7b2709e516c9c23546b273fe312c9c884c7327085b14c9c296c6327165b10c9cef0c7d270d331749c22cc6d270cb31349c2574752709331549c37cc6527)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b316f3c2bac6bcf081b12f3c376c73cf09ed14f3c7e4c63cf17d304ce4879e2e923ee7842e8bb9e162636e794b389b9e1a663ae78b458ab9e145632e7857588b9e10363ce78b4d8b39e10b634e78fce8939e2f3a38e786e18a39e138630e784f68839e3d063f678be98bd9e2f523767852e89d9e127a3b678fc98ad9e106a3367849c88d9e3db63d6786fc8b59e2e6635678bcd8790a4acf36590f5d4e59e2c760dc694b3c5d2462cf0b1310b3c7ecc7ccf1f731733c37cc6ccf090b1333c222c74cf0b4b1533c5b2c64cf0d1b1133c5b6c78cf1f931633cf69c68cf35871233c5e7470cf0c1b1433c386c60cf091b1033c5ccc7f4f0cb317d3c5acc6f4f16eb13d3c596c774f0b2b15d3c27b4674f09c311d3c5ea46d113da784008b69e2e9235a7842e8969e162639a78fce8a69e443231a7860d8869e14363ea7848d8ba9e5e1236a798bd89a9e1b863aa784e18aa9e2e6632a7845988a9e2d663ca78be98b29e13a634a78fe98929e2c8638a786218a29e199630a785e58829e13663f2784c58bc9e16563727856e89c9e106a3b27849e8ac9e2c7a33279e6288c9e12723d278f708b49e1ba2352786ec8949e3e8239279f138a49e11923127848a8849e108a39249f13c5d245c4f09291b13c22544c4f1f691d13c389419892a27842e8c89e162622279b838f09e440e2c2793238d09e600e242785498e09e578e282786998c09e2d1620278b4d8ff1e10b62fc786e18df1e3d0627c7849e8ef1e14c2173895e3c2004678f093311e3c346c7b8f20c716e3ceb1c6b8f0a5b12e3c22cc738f098b14e3c36ac638f2c3910e3c2ce47d8f170d1763c2c346d8f16a11363c37042f013ac7842e8ab1e1b8632c784e188b1e7e8e3cc784598b31e133634c78f418931e127a38c78f1e8a31e587230c799e885c32418f2a1504004fd1e10ba2f4784c58dd1e1156274786d58ed1e53f62c3895a3c2174668f0aeb11a3c5bac7a8f09eb16a3c34cc6a8f173312a3c32cc728f093314a3c7a2c628f0c5b10a3c366c7c8f2c391723c370c6c8f093d0f414991e2e923a4785898a91e3f3a32478bce8891e608e3c478b648b11e1526344794dc8911e13da384787158a11e2e6616ea9823c5d24408f0b131fc3cda1c5f0f0d331bc3c5b6c4f0f35871dc3c7c4c570f175319c3c234c470f3bc91ec3c370c5b0f17691ff04d61e2e92258785898e61e3f26298796248c61e2fa6218784198fa1e2f522e879ff08270a6d0f085d1343cebec16253a8785898aa1e690e3287869988a1e10b63c8796038b21e2ea60dc29a43c5b6c490f17491c43c2c4c510f1f9d1843c5e74410f277b1f83c7e4c5e0f20fb1de44dc1e10022707842e8ec1e16262b078bda8cc1e3f6a2307840f8f41e3cba2d0787068d41e3d56250784d58e41e1b56290786998c41e2e66210784598f81e1be62e078f4d8d81e14362607852d8e81e4f622a0786e18c81e4cb21f9c9103cbc24780f0ce11ebd4b01e10ba34078b4d8901e10b63807866d8a01e45320dc29803c2174400f27b11ffdceda45ff70df31bfdc5fcc4ff70d331dfdc22cc57f7168b19fdc5cac47f71eab1efdc216c5bf71f331afdc5c6c4bf72c391cfdc370c53f7093d18fdc2b7443f70a7d1f7dc31f45df733251b7dc5bd41c1926fb86e085c3275f7168b157dc5a6c65f7085b117dc370c79f709c3167dc5d4c69f71e83127dc5f4c71f7093d147dc7e4c61f736c9161c483ee2ed23f7b85a98bdee417a377b96a882f8a4ef70b131dbdc5f4c56f70dd319bdc270c46f73ad106f14f5ee10022d7b840d8d5ee5e12257b86998a5ea72f72ebb067c4a5ee16c2279098bdc206c42f736bb17844f9ee3d5e2e7b8f4282cba6cf717d30f21499ee13da3a7b869982baa54f70c73193dcf5844411227b8b4d87a0a78f70a6117844b1ee119a347b8fa8832c248f71f9d1c3dc5e7450f708ed183dc33b440f72c491fddc34cc5f77168b1bddc9e844f770b391dddc5b644b412bbb840d87e726777086511ddc5e943f5d3dbb86998b6ee2d160b389addc31744b7717131cddc2d0c53770c2318ddc288c43771edd1f5dc340c1c252ebb8f4a8b2426d770d33135dc24cc60913abb86008aaee2f820b48995dc5c24169122bb842e8f2ee127a2cbb8b818d2ee2e7224bb951e8e2ee1a66168a945dc20046177085d105dc2c4c7e77176d179dc5d4c6e773d3b139dc246476771e4f159dc5ce466771f93119dcb7742d153d3b842e8b4ee1626353b9f6d894ee1672393b8b458a4ee3d16313b84c5884ee1b163e3b86998b8ee2e66363b8459898ee19663a3b86f98a8ee1736323b8b6d888ee19963c3b850d8b0ee13e6343b8fc9890ee2f86383b84118a0ee12ae303b843b880ee1a9e3fdb8b4f8bf6e2cbe37db86ef89f6e1aba3bdb9eed8af6e47b633db98958bf2247b721db1b404f76e17ee2ddb9d3c8d76e2e9225db90ed8e76e125229db85548c76e6f6a205a90edc21543c853edb842e8bb6e14fa36db86fc89b6e65b63adb8b9c8ab6e44d6168a996dc200445b717491e6dc217459b70b131a6dc5a6449b7093d1c6dcd5ac51b70bc3186dc5f0c41b708231fadc255c5eb708771badc353c4eb7169f1dadc597c56b70ddf19adcc06c46b70bf71eadcbc6c5ab73a9b1aadcfe6c4ab709291cadc2aa452b716ed18adce16c42b70d331f2dc24cc5cb717811b2dc2e644cb709991d2dc5dbc54b71e83192dc5d9444b70df11e2dc266c58b708b31a2dc2b2c48b7086d1c854e16e1196285b9bda8c16e74f2205b84368822a7f37080117cdc7d246f370df313cdc5fcc77370d3315cdc22cc673708cb11cdc7ccc7b37178116cdce9e46b370b9912cdc266473370c1914cdc7eb46337176f10cdc22bc7d370c95174dcded46d3726d5134dc34a441153a9b84008aa6e14d2329b8bca88a6e1bb23c9b86458b26e2e66349b85998926e2f02389b85cc8a26e1332309b860c8826e2ede3f1b976a822ba5e3708011b8dc5d244e370a011d8dc5a8456373e1b198dc2324463717691e8dc89ac5a371eab1a8dc206c4a37) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b6e9877c5d2441df165b1fb7cb6645edf0cb31bb7c34ac4edf0e1b1db7c89bc10692b6f8ba48cdbe1256236f8f758f5be14362d6f841a8d5be173a256f8bd4827b272df0b1314b7c9ec462df3c6f10b7c2c4c7cdf1f931737c5d246cdf0b131337c7f4c74df17d31537c20d464df23991137c5ea417393c6f8f898b1be2ea6346f9807882f248df0bd10f504e1be1002286f842e8c1be14c2206f9dd78febe705e2faf85478debe131e27af96d782e3a775f080115d7c2174675f1e3711d7c5cdc7b5f0cb716d7cbc246b5f24af12d7c2974735f22cf14d7cdb3c635f0d3310d7c24cc7d5f0deb1757ccabc6d5f0a5b1357c22cc755f098b1557c36ac716d32af842e88abe16263caf86e18b2be138634af9ae78e1da495f085d1c57ce33c515f38571857cad1c415f332f1f97c370c5e5f292f1b97c24f44e5f27b11d97c5ce4565f38bb06f94ccbe10b6232f852d8f4be1a662d2f84598d4be1266252f84c58e4be1b5631369497c5d24625f085d1097c2c4c7c5f0dc31717c270c6c5f093d1317c8aec745f17391517c5f4c645f1fd31117c262c785f0b9d1617c22cc685f09ed1217c24ac4f89382f84008a0be10ba302f96e7880be2f6a3fcf8fda8bf3e103e37cf85ae89f3e133e3bcf91808af3e3d5633cf869988f3e1be63dcf93d889e4a5b9f2f0910674d73e2ea625cf86218e73e14fa29cf85ce8c73e167221cf84c58fb3e11662ecf970b882f26d9f085d1367c5a2c759f085b1567c2ce4659f0a7d04e148b3e10ba3ccf93d88b33e76d234cf86f98933e14fa3dba9c67c2c4c519f1f131867c2a4c549d20cf86008fd3e16262f4f8bc28dd3e3ea2274f84f08ed3e2fc22b4f86a08cd3e1476234f869d8f53e11762d4f8b1d8d53e1676254f865d8e53e3df6294f84838c53e1b0e214f85038f93e2e4e2e4f997b8d93e3e26264f85498e93e4a1e2a4f93478c93e1b86224f842d8f13e18b62c4f852d8d13e1a66244f8b998e13e1166284f84998c13e1be6204f84458fe3e16962f8f8fe58de3e12d6278f868d8ee3e2eb62b8f8b6d8ce3e16e6238f85058f63e2e162d8f8bb58d63e1316258f86d58e63e19d6298f856d8c63e4f62218f8b9c8fa3e16722e8f91de8da3e11aa2f4a9347c2174751f0b131547c5c0c651f1f531147c5d4c791f0add1647c346c691f0b1b1247c5c6c711f089b1447c34cc611f17331047c22cc7e1f16b31787c302c6e1f168b1387c28ac761f082b1587c5fcc661f0ab31187c5ce47a1f0b391687c9ec46a1f384b041a4943e10ba390f85898a43e1b7a310f90078843e1b863e0f84e18b83e3ea6360f8ba98983e14fa3a0f859c8a83e2d16320f84c58883e1a663c0f84598b03e1be6340f86f58903e1256380f93d88a03e106a300f970b82e72401f08011ffbc21745fef0c5d1bfbc216c4fef0a5b1dfbc34cc57ef08b319fbc24cc47ef098b1efbc36ac5bef17391afbc2ce44bef16991cfbc25f453ef09d918fbc5e0443ef0b991f7bc37045def23011b7bc79bc4def0c951d7bc20f455ef0b83067c4cbde100222f7842e8f3de776e2cf7933b8d3de10b624f7852d8e3de1a6628f784598c3de126620f784c58fdde1b562f778b9c8ddde167227778b4c8edde5cee2b779c2b8cdde12fa237784ec8f5de2f022d7785cc8d5de1b82257791808e5de3cde297786f88c5de192a21778bb28f9de10c61fc4973bc21746cef0a5d13c9499de10ba3a7785898a9de1b86327784e1889de70ee3c77852e8b1de4576347784c9891de3fa633429c3bc2c4c50ef3825183bce15c40ef1e831fdbca6e45f6f0c431bdbc5a6c4f6f2ddd0fc94eede10ba2bb78b748cede3dd223b7979b8f6de70ae2db7975b8d6de1b8625b784e18e6de3d0629b7853e8c6de3d3621b7859c8fade2e661e8a975bc20046d6f085d135bc216c756f0a5b155bc34cc656f08b3115bc24cc796f0df3165bc262c696f0dab125bcca04716f2c39145bc2ce4616f097d105bc27647e6f26c711804bcde10ba3737852e89cde187a3b379f1b8acde10b63337852d88cde1a663d3784598b4de1266353786f9894de1316393786d58a4de65023137961c884de7b2e0b389f1bc5d245c6f085d1b1bc2c4c4c6f0dc31d1bc270c546f0b03191bc24f4446f2d711e1bc5ce4586f1eb91a1bc5a2c486f0af91c1bc34cc506f0df3181bc2e6c406f09291febc264c3c852fd786008df5e3e9227d7862e8ef5e16262bd786db8cf5e149e23d785cf8f75e19262dd786af8d75e440e25d799108e75e15ca29d785748c75e1baa21d78bc28fb5e3ea22ed785308db5e13c226d78bf08eb5e1a822ad7851d8cb5e1a7622d7845d8f35e760a2cd78b1d8d35e167624d7865d8e35e2f7628d78f7d8c35e120e20d784d38fd5e3cce2f578f3d8dd5e18ce27578b938ed5e57c22b579bcb8cd5e1b7a23578b6e8f55e16fa2d5785098d55e1a46255784318e55e1ade29578bac8c55e70ae21578bcc8f95e2e722e578f458d95e131626578b998e95e11662a5786658c95e14b6225785628f15e1b862c5786388d15e160624579cbd82d2270af085d142bc2b7460af3bc3102bc346c7f2f0dc317cbc34cc44f53797862e89e5e107a3b97907c8ae5e17063397865e88e5e132a2b989ecbc20045b2f085d1acbc7e644b2f173d1ccbcf7442f0129978fa48c65e106221978baa8fa5e19522e978f4a836d26d2f1749134bc2c4c752f2c97154bc29b4652f166d114bc2e7c792f3c7b04ce4b25e544e349784cf8825a492f0c1b1c4bcc0941c3528978b998c25e3d361e82904bc2c4c7e2f2017178bc7c4c6e2f0a93138bcd85c762f3317158bcf1ec3f3933178ba488c5e16263d178ba98b45e11a6351786e18945e2cb639179e4c8a45e1966311786958845e1c363e17947a820d25c2f22b10ba44d85e162626178b748e85e4f622a179e4c8c85e1be6221785f98f05e1b862c1786998d05e2e6624178ba98e05e1036281785f58c05e1c3a099c900bc2c4c7fcf091f17f3c879c6fcf1ee913f3ceda477cf27b115f3c37cc67cf080b11f3c34cc7bcf) (ReplayFast.packedGroup 6 0xd3327a0c5cccee830aeb2ba0c2facce8309ed23a0c23241c397b418b8996d06108e6b418fd392d066b2216a4b9a0c3004a6831f4931a0c590486831e413ea0c2ec4ba8317b136a0c7ec49a8308713aa0c2ca4aa83172932a0c31dc8a8308413ca0d5a04b2831f9d34a0c5db492830bad30a05c5062e1a51418f1e8370ac2835c4120a0c3194fc830a652f20c7f5cdc831ed72720d6904ec8321f92b20c249ccc83163b2320c371cf483086306165690684826a41843192906f882724185e29490657c2624190ac8361a84831f353e20c218c41715c418bab9b10697024c41860c9d106169254418bdd991063f764441863d9e1062c765841849d9a1061976484184939c10613f6504185c398106af024041bb409fe063fae5f81862e9be0654f24f8185d19de063f462db4abc0c87e4cf031ed723c0cb204f70308652dc0c7f5cd70308630be252e061832738185a494e062f7663818fdd90e0618f67d818b1d9760612766d81865d93606124e758185c3956069302658190fc916063dae79818432966063fae6981864a882fa93030c5d38c0dda04a3031fd730c0c325483030bc53f40c2714bd0309593740c20f49d030ba317825da06174a5a00ab40c2174cd03081b2340c286cf5030e1b2d40c34ccd50308b32540c32cce5030d1b2940c5b6cc5030dab2140c596cf9030dc32e40c270cd90364812640c5c0ce9030add2a40c89fc196d6481842e91206162678818fc99620618866881975f922063c7a70818b86832daa10308013040c5d2481030b133f80c7e4cbe031fd33780c20d49e031ea93b80c2254ae0309293380c25c4411147018b6d8d61af603085d2d80cd21cd6030d332580c216ce6030cdb2980c370cc60309c32180c2f8cfa030de32e80c58f4da03087d175f5340618fa0b0cba80cbc24aa03179d3280cd21c8a032bbf3c80c9decb2030d333480cdb3c6ab9490185899c4062db6510196349840618aa1f92a080ce7fcfc0326c92f00c7e74dc030d332700c2bccec031eab2b00c2524cc0316cd0b8651806107a7a018fd18304ab4033e75061b5a8061b8e4a0185e39c8062c765201849d988063f4e420186d39f00657c25c0184899b0061a264c018bd18defae8031ebd1bdf550062e9264018589910061752780184c68eefab0030b133400c7c4c662d48018ba49c00669122288a800c5d24c0030b132000c7e747fff179d17ffc23b46fff0ced13ffcb12477ff0d3315ffc31cc67ff085b11ffc2cc47bff09c316ffc2da46bff17d312ffce1d4125139ff840d8a7fe143631ff870d887fe1a663eff84598bbfe196636ff868d89bfe1b563aff8b2d8b48255ff0b13197fc7e7445ff2a890bce4f3fe10b62cff8b2d8d3fe443224ff86998e3fe196628ff84768c3fe19da20ff870d88b227eff080117bfc5d246eff2df113bfcc5fc76ff21b115bfc5b6c66ff09db11bfc376c7aff0d3316bfc22cc6aff16b312bfc31cc72ff1f3314bfc202c75e1317f8400885fe2e923e7f842d8b9fe3cb6367f8699899fe2d663a7f84998a9fe1be63df0993fc9c041619227f842e8f1fe16262c7f86e18d1fe1386247f86218e1fe18fa287f8fc98c1fe161a207f8ba98fefe1b562fbf9ca887e726f7f0c5d13dfcde144ab13bbf8ba9827b2577f3a870fce4cefe10ba23bf85898f6fe1b862dbf84e18d6fe523225bf86418e6fe5d7e29bf86218c6fe18fa21bf8fc98fafe5bba3ec4975fc21746d7f0b13135fc2b74757f356b155fc346c657f17d31ab448afe18ba3cbf8ffd8b2fe1b4e34bf845c892fe1a2638bf84898a2fe19fa3798985fc58e4633d20bf843182f127e7f0c01179fc2b946e7f3b051c6249cfe18023b3f862e8acfe3e32333f844c88cfe19323d3f856b8b4fe151e353f84c7894fe3f1e393f85278a4fe1832313f99cf8b8fa427f1f031f1fc320c55612e3f8fa48d8fe2e26263f85c78e8fe2f0a2a3f9d6f8c8fe1b86223f84e18f0fe6abe2c3f948c8d0fe1606243f86418e0fe1086283f9a388c0fe16a2203f84878ff7e14622fdf86828df7e116227df99308ef7e3e0e2bdf85438cf7e2c7623df849d8f77e19762ddf84838d77e2cf625df84638e77e10ce29df84e38c77e16f221df86548fb7e111a2edf8f268db7e132a26df8b8e8794a75bf0801156fc217465bf085b116fc296c79bf0d33166fc22cc69bf0933126fc346c71bf098b146fc36ac61bf20c7106fc2ce47ebf332f17afc2b746ebf09d913afc25f476bf178115afc2dd44601335f9e6285e0246bf267906e14f57e1b862d5f903c85e326abf1f4912afc5c4c72bf0dc314afc270c62bf0b0310afc7c0c7cbf0c83172fc210c6cbf3471132fc99c474bf090f152fc241c64bf0b07112fc7a1478bf163b162fc7cec68bf0a7b122fc5c1c70bf1fa7142fc23ec60bf0905102fc30d47f3f0b5517cfc5d546f3f0ca913cfc794c773f16f115cfc5fb418d1339f860182e3a473f08011ecfc5d245b3f3a591acfce1e44b3f17311ccfcac14533f0b9115a84c67e191a219f8bd68fa7e5bde2e9f86018da7e1006269f8ffe8ea7e1bfa309e954fc29ec653f1e7b114fc35ec793f163b164fc2cec693f0cbb124fc269c713f0b27144fc599c5fdd309f842e8827e16263f1f920f8bc7e123e371f84cf89c7e1abe3b1f856e8ac7e1a36331f858d88c7e2e363d1f85308b47e1a66351f8b998947e1166391f97848a47e1456311f84758847e15d63e1f85f58b87e13b6361f86d68987e3f3a3a1f8bce8a87e7eb2321f95f78887e13da3c1f8be98b07e5c2e341f8469820d2483f16e91c0fc7ba4503f085d180fc267c403f32811ff7c992415b92fef862e8dfbe15ca2bb493f7c7dec77df0b3b0be34afbe56b233ef8f76885ba47df17051ef7c918410cd2def9b4b8d7be5fae386e92f7c29844f2539ef86be8a7be3efa170498f7c7d543ca521ef8f4a8fbbe2de232ee9777c2c4c6ddf1f931377c7a0c75df16db1577c34cc2d3532ef85f6831a245df1e3106744f3be2e262cef8fd38d3be16ce3ed89277c20d471df0833170b4a3be417a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29b8b328d29448ca3098f3d28c287cb4a37ee13528c339454094a51a12889312e4a30acf2928c7b3cc4a37fe12128c346cf8a30b1b2e28c5c6cd8a349a12628c34cce8a317332a28c22ccc8a30d732228c2bccf0a3172b2c28c7aacd0a3081b2428c23cce0a30aab2828c5fccc0a309db2028c7e74ff2359912fc8c2004df23174927c8d8e44ef2308c92bc8c5bb4cf2309a923c8cbf24f7230a492dc8c7e94d7230d0925c8c2804e7230aa129c8c5bd412196391840090e462e927d9184949764612d26d918f24936461492759186329564619e26591850091646138279918ffa82432b323174934c8c2c4c93233bf118c45c6469d2251918b67986463cee419184079fa4615ca5e9190d49de82dd230c110fbb53a46182276918b3b95a4611ee6691bf7091a4619ca21a8bd48c2e7cb5230d5f3548cc8849523235112625ca46106a5291841983872c52308012148c5d24f9230b132e48cf8a4d92324c52648c346ce9230b1b2a48c5c6cc923089b2248cb7c4f1230d332c48c5cccd12308b32448c5acce1230c732848c2bacc123081b2048c5a6cfe23085b2f88c2facde23179b2788c5fccee230ab32b88c5cc4ce2375112388c2324f6230b692d88c5b44d6231ed12588c5e74e6230b9d2988c5e04c62308ad2188d5004fa232b052e88c27b4da231ec32688c7c4c3c8575118ba495446162665118494914461752791185c896446173a6911a3e0924461c3a71118f61944463e261e82b088c5ba482231ee93f08c27a4bc236fe13708d10449c2356113b08cf45417ed56118ba499846e422461185679e8462f9e5a1186f39a8462dae4a119b249ff82e42342112908df044c4230c1105ab50846182208e6be08d6044b823171b3608c22cc982317f33a08c3044a8231f773208c27dc4f6144118ffb9e04618220a76ac08c2004d0237fe12408c8ca4e02324c52808c2c04c0230c812008ca70419ed7fe186e797f863d9e24c4b7f0c7ff49fc30dfd3bf0c300cafc3175f33f0c265c8fc30d8f3df0c22dc503d5be1862e9af862e264be18bee9cf863fba53e185e198f86184643e185119f7861c465de18b299b7863cae4de18fdb9d78618ee55e184a799786153e45e1852f9e78613be59e18f6e9a78618a649e1a3309c786bdc251e18faf98786180641e1a170830bafdc33d45060057b869ac26ee1b43093b8686c276e18bfb95b86a9c266e18faf91b863d5a7ae1a17096b86185e6ae19e6492b8614ca72e1a08094b865e125fa0b170c23b49a4142e186009f3861bc25ce18ff09b3861a824ce1851d9d3862c763f08aa70c3004c9c31f052270c2214f1c30c852c70c2a14d1c317af2470c32bce1c30c2f2870c3784c1c31fe12070c3504fec30a3b2fb0c34ecdec3163b27b0c2ceceec316bb2bb0c5d1ccec30dc723b0c389cf6c31e7b2db0cf9c4d6c3536125b0c7d24e6c31f1d253054d8614622c7ab1b0c32244211436187099f586134e5d618b1d9b586147677a0a6b0c2174eac309e92ab0c5f54cac31fd522b0c9ec4f2c317f72cb0c37ccd2c317f324b0c3044e2c30d3328b0c22ccc2c31f5f20b0c30bcfcc3168b2f30c216cdcc3171b2730c5d34ecc322cf2b30c5ce4ccc327f106e1519861b4a5c60bd30c7924b4c32fc93530c25a412514a6186fa9c986105a526185169898610d2081ca130c2a14f8c33cc93a805718615ca6c6185b29318619ca74618bfb951863fde646186179118613d2786185429618690c268618ba687d7a90c32f093830d3e84a0c33cc93030c7d7c80c31ead3fd0c91ecbf43264737d0ceb7c677d4fa1860187d7aef4338c5060055e861a7667a1934890e828f432be135d05ee862c7636d8add0d168418b96ba18b8992e86122673a1868994e862ec663a185d18794a87430c5d3ed0c28ecbb4308bb36d0c58ec9b430cbb3ad0c269cab43172732d0d3e041a2545a184899e6861a2659a184718fed2d343232906e7526861a3671a18b8d946861a6661a184599068610367ea18bf989462bd43085d3750c2ef462514ea184b2820d2ed4308012b50c2174cd4309192350c2c64f5430d0116b056a8610026aa18ba492a8610ba72a184c094a861b0262a18b5890a863d627ca1856e972862c926ca19eb48346a99430a831fe45d2861a3654a18b8d992861a6644a184599e286103658a19fac9a28613b62afea450c5c0ce1430b2306695428610ba60a18589902861b867f2184e197c862ea66f218b8193c861aa677218fce95c8615ba6721850d91c8610fa7b21845994c82b6430b133590c7c4c96430c833990cac641b855321856d87b8ac643085b2190c596cfa430d332e90c32ccda430e1b13645348610ba752185899548673fe65218bce91486b24226c8bc90c21b42ded592186999a4863d564921842d9c4862e1a5121858698486138641218bba9f88618fa5e218be98d5aadc431fad0b7b538863f3a7621910c9588610366621860d9188614367a2186e19688613866a218699928862e66722184599488612d66221868d908862db67c218f95970862ed66c2186d593086199a742184009508610ba64218589910864a427821a6e09608615ba68218621920863f2670218641940861aa660218f66900861b9a7fc184e0833d2bf83080137e0c5d249f8316913be0c5aa4af83178133e0c7c84149147c18ba49ef0616265bc18be99af0616d20e1ca5e0c34cce7831eab29e0c216cc7830b0d21e0c5c34fb8309c32ee0c31f4db831775175f5370610ba75c18f1e957062c7a1eccb2e0c20048b8317493ce0c2c4cb3836ac134e0c7c4c9383175338e0c7bb4a3830dc330e0c316c83830a5b3f60cf264bd8317333760c22cc9d8309693b60c2dccad831ef33360c36ac8d830a493d60c5c34b58309c106785ab0610024ac18ba49cb06d18252c1842d98b0614b642c186999f30611665cc18fb99b30658924cc18f799d3061b5654c1846499306135244c185869e306149258c1855083422d18317492460c2c4ce18309c32860ccefcc18317d32060c7e4cfe8316db2fa0c7b6cde83) (ReplayFast.packedGroup 6 0xb2f3424c7e4c90931ff13824c2ab4a0930a9d3024c5f4c80931ec33fc4c7c34bf13086337c4c2c0c9f131e833bc4c2e34af131e7533c4c2bd48f130b413dc4c3504b71317a135c4d35c4971337bf39c4c2564a71309bd31c4c7c9c871308a73ec4c58ecbb13093b36c4c7e9c9b130da723d05d6262e925589858999626e5124589846a9e6262f525989848a9a626162a49898f8a9c626173a51898f3798626165e4189865c9fa263f265e8986a69ba26169a4e898fa19da262f0a56899c4c99a2612be468986199ea2661d25a8984319aa263ea24a8986319b822e51308012944c20d4c5137a092144c3534f9130b4d2e44c7d34d9130cc32644c257ce91366092a44c3674c9130aad2244dec24f1135df12c44cd514d11316a32444c3124e1131fa92844dbc24c1130a092044c2894fe1317812f84c2b0451716f09840093c26188a7709868495c2651726709850091c263d321650bd84c5d24b6130b133584c7e4c961308a33984c3154a6131f953184c7abc86130ab93e84cc3a4ba131eef3684c31149a130d853a84c2b8caa1351093284c5aa48a1316713c84c59e4b2131e6f3484c2cbc921308633884c7d44dc1151098fd498426118a410985489f8263cde5e0984319b8261c264e0990749d826174e5609943c832c2cc1317492304c7a744f917a098600968262e926a0985899282677e2720985ce948262eda620984d4908263dda7c098624970263f266c09845193026d40274098fca950261a1264098622910261c4278098462960261a8268098f3792026104270098be09402610c60e2cb004c5d2480130b133ff8dbf84bfe3348937f8cec149fe370f13bf8d27c4afe30d9533f8c23548fe30a553df8c5e54b7e31e6935f8c7e4c97e31eef39f8c3124a7e31e4931f8c2b8c87e34df13ef8d95c4bbe30cc336f8c7a7419a54df186919d7c62d4655f185a2997c61c2645f18f1c9e7c6134e59f18fac9a7c62c762184a4f8c2004e3e30c0128f8c2c4cc3e3083520f8c7da4fde30a152f78c7fc4dde308092778c3024ede351712b78c5e04cde31eef2378c258cf5e30b9d2d78c2d04d5e30ae32578c7d0ce5e30d412978c30ccc5e30ba12178c7e4cf9e317152e78c3454d9e30b2f2678c32e4e9e31e6f2a78c5e14c9e31ff92278c218cf1e31eaf2c78c83a4d1e31e552478cba64134970f18600943c62e9260f18589903c6183a7f718bb497dc612d26f71850e93dc6106a7771862495dc63f2667718b3191dc61a2a7b718f3796dc6108a6b71867892dc610c6737192ba94dc6168263718f7790dc61a827d718571975c61b426d718bd0935c61c2675718b96955c676b209a6b2b8c2c4c8ae30b9d3cb8d45c4b2e30a5534b8c215492e31f9338b8c5d4c6b6951718400985c616264171841a9f9c63ed25e7184699b9c610124e7186049d9c63f2656718bc0999c612c6467197029e9c618665a718f1c9a9c668e20dd8a538d7344e32172718ba98b122a4e308473138c311c84e3163b3e38c24ecb8e309a73638c219c74214c7184279ea42e8e341312a38dd2c4c8e359b12238c206cf0e30c1b2c38c286cd0e30e1b2438c34cce0e317332838c22ccc0e30cb32038c24ccff630cab2fd8c346cdf630b7327d8c7bccef630dab2bd8c79cccf630b3123d8c5cc4f76375b12dd8d2ec4d763088f126252ec6100273b18ba494ec6125263b1b1c890ec62cd27db19535976c614926db18632936c619820cf0bad8c2004ab63174932d8c5b248b634f313cd8c2204bf8159b184009a6c62e9249b18bce9c6c63f3a51b1af58986c62d9241b1a7989fac611026290af58c5d24dd630b132758d6ac4ed63088f2b58c2f24cd6309932358c9314f5633ea5058d56ac62e926ab1849492ac616d272b1859894ac618e662b1853990ac62ce67cb18699972c62e666cb18459932c63ee66d30ba58c37cca9630bf33258c34cc896317333c58c31ccb1630aeb3458c206c9163085b3858c2faca1630b313058c5cc48163179d3f98c7e74be6354013798d1f043d854f318ba49dcc611925731a69899cc62f3a47318fce9ecc617525b318b989acc618e64b3185399ccc62ce65331869998cc62e66433184599f4c63ee65d3186f99b4c6195652d0a698c5d24ea63081b2a98c286cca630e1b2298c34ccf26308b32c98c32ccd2631f732498c7bcce2631e732898c5cc4c26316a913a2504c610027e318ba4978c610ba6e31a368938c612327631868c958c6163266318447918c61a027a318440968c6aba26a31840d928c618367231850d948c61c3662318699908c62e667c318459970c619666c318fb9930c61be674318b65950c6195664318bad910c62db67831841d960c6176668318525920c63de6703186d5940c63ce660318598900c62e627fd1a7e897f4611926fd18f3889d129fa317493be8c2c4cafa3092933e8cf9148fa30b693de8c35a4b7a3166935e8c258c97a32a6b39e8c7fd4a7a31ed531e8c243487a309753ee8c2544bba34ca136e8c31e49ba31f933ae8c5d0c186555d18ba499746162645d18bce9e74677e259d193649a7461a6649d186399c746166251d185b498746125241d185f99fb4670ea5ed18b999bb462fa64ed184199db4610e656d184a599b4617f217d0a368c5d24f5a30b132d68d8a44d5a30bc92568c264ce5a33211126254b4616e662d18f9590b463de67cd186d597e42b9a354d13668c353c99a3169f3a68d9a44105d54d1ac68993462dce44d18b8b9e346cd220de6ac68d4344d1a30a192468c323ce1a366910ffb54346d6a260d185c7903461a3e7f51ad288373abea30d9d37a8c20d49ea308d304f65dd462e925751858999d466502475184d49ed463d525b51b94883672d6a3174d25a8c5ff4e6a309fd29a8c7ab4c6a37a9121a8de544faa308d72ea8c58dcdaa316d726a8d6a84eaa30da52aa8c3194caa37ee122a8d5e842fad7951b92896546cca269518b7292546151e7151840f94546498a6151bf709054619ca7e51868d97946af426e5186999394610de765185159594618ca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2be12accc7a24cb33204522ccdea64f3334d712cccc3184d3330afd24ccc3504e333083d28ccc30e4c33309f520ccc5fc4fd330d592f4cc38b4dd3309bd274cc7f14ed330ad32b4cc5cd4cd3352e9234cc281419d17a998b8996a66183a6a99858e92a66173a72998f2994a662eda62998f7690a6677927c998b4a972662da66c9986999326616067499842d95266b8d2649986e1912663ffa356abc4cc3004b1330c5d344cc226491330a99384cc279ca1330ad7304cc2c3c81331f0f3f8cc2b8cde315f199bac8efc2de333385278cc218cee330aa52b8cc97e41c256719860091c6618ba7b198f2296c662ce26b19848a92c66b0327319aa8c94c6611326319854c90c6613ce7d19856b974663e1e6d19857193466670a7519a93882a92aa331f49328cc7bbc8a330dcf3c8cc367cb2330d97348cc32dc92330ae3388cdb3a4a23373e9308ccde14823333853f0cc7bb4bc332e49370ccbc249c330b9d3b0cc3074ac3377e9330cc7d248c330c5d3d0cc384cb4330913350cc5e8c94331f35390cc7ad4a43309b5310ccaf848433083d3e0ccaf64b8332e99360cc219c98330ca93a0cc24eca8331e89320cc811488330c273c0cc2bf42e59581985899a06677e24819840d9c066183650198699980662e66401985a59ffa62db65fe986659bfa6188a4fe99d5c87e4aefd309a72bf4c58eccfd30a7b23f4c5a1cf7d308472df4c32a4d7d30a4511b452fa65c9273e9849994fa6166663e98f9990fa615667de98699977a62e666de98459937a62d6675e98515957a6103665e9842d917a617d679e98bf9967a613b669e9844d927a649a27fa8b8f4c7d24a3d30a3b30f4c78ec83d30d3b3f74c5cecbdd3163b3774c24ec9dd30b3b3b74c7cecadd309a73374c311c8dd31e7b3d74c261cb5d309133574c32a495d30a453974c24d446d152e9870998ba6134e42e98b1d9f3a63f4e5ce995f08f3bad9d30b132674c7e4ce9d316db2a74c276cc9d30d332274c22ccf1d3168b2c74c232cd1d30a2b2474c256ce1d31f332874c5d2cc1d308352074cb924fed30c452fb4d98a4ded308c527b4c5e64114577698b3895da6122a6769846291da618927b698512820d2b6d34e690fe25ada61c264b6984d39cda62c765369853d98da6108e436986549f5a612aa2368aeb4c3004dad31f4926b4c3174ead30a752ab4c59d4cad31e9722b4c7cdcf2d3166f2cb4c5bbcd2d3086324b4c2b8ce2d30e1328b4c269cc2d3163b20b4c29ecfcd308272f34c32a4dcd31e890596539a62fe20d40bb34c260c5731566986d585c32ccd31f492334c29ecf4d30cfb2d34c33a419516a698fa4929a614f672698423949a61952626984aa8269284d30a3b3e34c58ec15755c69842e9b1a63d864c6985de8370ae8d331a5042d551a63d720b78b234c200488d317813c34c2964b0d30ca10f1c5a1a63e1a0b8ca434c2c4ce0d31f932834c228cc0d31f952034c311411897fa986e197ea613866fa99cb793ea6fb5277a98b7682e72af530b1333d4c7e748f53179d3dd4c7bb465115ba984d69aea66c424ba9a8509ec02e753171329d4c294cb7c163a98bd490ea66d123bc8bed4c2c4cbb5317d3070e5b6a610024da98ba49d6a6162655a984d4996a62ce245a98f549e6a614e259a99aa29a6a6173a49a9841a9c6a62f0251a98419986a669f241a98fc99faa63c725ea986699baa615060a58a754d8444ed534a712b54c200ccd531ffd2354c37f4f5530c032d54c5d7cd55309972554c247ce553099f2954c2e3cc5530d5f2154c347cf9530d8f2e54c22dcd95324d12654c346ce9530b1b2a54c5c6cc9531f1b2254c226cf1530d332c54c5cccd15308b32454c32cce15316b32854c36ccc1530c732054c35ccfe530af32f94c302cde530b0b2794c5a2cee530c4b2b94c232cce530dcb2394c28acf653172b2d94c59acd6530aeb2594c206ce653169b2994c216cc653095b2194c2f6cfa5308732e94c23ccda530d0b2694c322cea53094b2a94c7b2cca53082b2294c2facf253179b2c94c7d6cd2530c3b2494c5fcce253084b2894c31acc25309db2094c7d2cfc530ab32f14de8a4dc537e910b7b538a6126a762991f78af82ac531f4d0598598a63c7246299e2485d12f45308012d14c2994d4537fc92514c7d94e4530b652914c79bcc4531eef2114d60a4f8536fe12e14c59c4d85309152614c3124e85308352a14c2824c85333b32214c5e04f0530b990f1c560a6181268298bca920a618927029841a940a6128a602984b8900a64b220d24bfe4c2004bf93174937e4c2c4c9f9321a93be4d0324af936fe133e4d80248f9334893de4c2da4b793166935e4c35a497930ad139e4c3124a793083531e4dfb2487930b9d3ee4c234cbb9309ed36e4c8e7c9b9345c93ae4c3514ab93097132e4cd2d43c7145c984009e72619e259c9844a9a726140249c98f609c7262d0651c99dec987261ba241c984fc87b0afd930b132f64c3534dd930b4d2764c7d34ed931f432b64c257ccd9374c92364c7e4cf59316632d64c3454d59317152564c79bce59308452964c2cbcc59308632164c95d4f9931f512e64c5e14d9931eef2664c2b8cdc1174c986199532612c664c9b464913264b2278c9867896326128a0d24b464c200491930a013864c25c4a1930dd13064c2114618940c984009fd262e925f4984649bd2682924f49b4a49dd26e69257498f5499d26189247498f909ed2696925b4985ce9ad263e9a09d0a5a4c3074c4917349840094d2616266349841a90d26e5127d498419975263f266d49b32493526100275498624955263f5265498f90915262f02794999d99652615821e38b4a4c5d24929309a938a4c5ea4a293094930a4c2274e5114149bac49f926183a5e49bb249b926113a4e49b3048bf22ec930b132b24d892449dd66498538919262ce27a499aa2969262f026a4986699292669f2724985419492614b21e38b124c3004849317493e24c2c4cb8931ea93624c245498930da93a24c2c54a8931f153224c3124889309493c24c79bcb093) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9552142c7a2455e97c85a9ac87d22b90b16ed3642d5ee4990b0b9d3a42d60e4a90b0e1d3242cd574890b657906f55e2163cca65f8ac42d77e4d10b0da52442c2984e10b16e32842c3394c10b1f652042c2d94fe0b0bad2f82c373cde0b08012782c2174ee0b0b132b82d2414ce0b08dd2382c5f0cf60b1fc32d82c208cd60b176f2582c5fbce60b16712982c2454c60b08c52182c232cfa0b0ccb2e82c34ccda0b17332682c24ccea0b1f732a82c5b2cca0b16f32282c7a2cf20b0e2b2c82ce614d20b6429041a5241610ba7105aa02944165e126105af8c90416e7d27e0586cf9781616be6e0586cb93816196e76058faf958169d5266058f779181679927a05abdc96816db726a0584e1928161b867205bebc94816173a62058f769081698b27c059c3b970163f2a6c05849e93016607a2b6eba02c33943fed540584009901610ba4405848c9e0161a3258058b8c9a0162eba48058fb29c01616ca50058687980162e1e4005848a9ffe6728a5ff984659bfe619964ff986999dfe62e6657f98b6599fe62eb647f98f459efe61c565bf9860d9afe63c724bf9841a9cfe63f2a53f99de498fe62cc643f98fce9f7e63f121f24aefcd46e4dbf31fa526fcc5d7cebf30bad2afcddbe4997165f98589917e6135a79f9af7c967e6103669f9ae6c927e61a6671f99de4947e6793261f9868d907e62db67ef99e5497d62bdf30b13377cc26b49df34eb927ac5dbe61b1e56f9af8c99be6e7d246f997249ebe65e125af9bbdc9abe6171e4af986cf9cbe616be52f986cb98be6196e42f9868f9f3e63ebe5cf990d49b3e66f0a4cf9a2bc9d3e69d5254f99e64993e6db7244f986e19e3e6af7258f984e19a3e6165e48f985819c3e612be50f98421983e62f0a40f98fa89fde6119a5f79b03c9bde62c764f798b5d9dde6198e5779bebc99de6173a47798bb69ede63dda5b7985269ade698b24b798f7a9cde62c86537995ec98de661d243799f388b1eafaf30b132ebcdf6a4daf317d326bcc37aceaf34c592abcc9a3ccaf30d331b67515e6100279798600965e610ba6979862e925e617ea71798406945e6181a6179841e905e61a827e79861e979e616826e798bc0939e64b2276798504959e684f266799268919e615ba7a79b6dc969e613866a798521929e66d9e72798699949e63d6662798fd9891ba84f30d1b3e3cc2c6cb8f3171b363cc34cc98f317333a3cc22cca8f30af3323cc2c2c88f3168b3c3cc28acb0f3095b343cc2f6c90f3082b383cc276ca0f36da90624581e63e924079853d9fee62d8e5fb986549bee61a3a4fb9861882532ef7309ad306c55ee62dda67b985ce91ee616267bb9b6dc96ee61b866bb984e192ee6190673b98be993162a77308a331dcc5a8c87731f153edcc2e64bb736629041a5b6e610024db9852d9d6e6116655b984c5996e6167245b99bec9e6e63db259b98b6c9a6e6778649b98fcc85e02e373086306e2546e6175a5eb8b0dcc596c8373386b17f05fae65bc27da8af5cc2d7cdd730d1f3b5c53ae63e2646d8bb5cc2c4cad736b59335cc5a4c8d731f133d5cddb64b5730d8f355cdcae495730a65265c5cae6b97252b9840d98ae61a6642b984999f2e64eb24cb8ae5ccefc4d97344b9265cc373ce9730b8f2a5cc367cc9730cb711d4512e62e9278b9b9f4962e65c9268b9ac1c922e6173a70b984d4942e62f5260b98b76902e6fc727f39869997ce61b666f39857993ce618167739862595ce611966739851591ce610b67b3984ad96ce617b66b39973792ce6106a733984e194ce649a263398ffe90ce616367d398b8d974e63e366d398b99934e6116675398659954e611e665398425914e613b679398fa5964e690d26939acac924e6bad27139bc4c944e64352613986cb904e6196e7288bf1cc222cbc730d1b371cc93449c733cc93b1cd18e4ac7330ef331cc3654c471463985899e8e613865a39a11c9a8e62c864a398fe99c8e61886523986ec89242c473386b1877508e610ba7c398589970e613866c3986e1930e63fa674399c3b950e656de6439849e910e61166783984c58f312b0730801341cc5d2490730b13381cc20cca07317d3301cdb76480730d333fecc2bccbfb30b0b37ecc5a2c9fb30a2b3becc216cafb3083533ecc270c8fb31ea93decc2454b7b30b1535ecc934497b31ffd39ecc3124a7b30b1b31ecd91a487b317333eecc2804bbb308f306845b76610024dd98ba49d7663ee655d9868d9976649a245d984e19e76614b659d98b2d9a766116649d986599c7663de651d984c5987661a5641d9859c9fb66106a5ed98f549bb6618924ed9865083422edb309ad2b6cc7994cdb30d8f236cc5d24f5b30b132d6cd7364d5b3179d256cc7e74e5b37b01296cc20ccc5b317a9216ccd884f9b32ad1041a5736616266cd9840d93366143674d9870d953661a6664d9845991366196678d9868d9636615b668d98b2d923666c4270d986f19436613a609c2b06cc200c81b35f193facd2fa484c15f59a85087e4adeb30deb3ed453d661626775984d695d663cca67599e4c91d663f3a7b59add496d663dda2070b5acc5b8c96b3595939acc5d7c86b15359853d98d66108e3624a1acc2e3cfab365592eacc367cdab3755926acc32dc66897559860095566188223a8b2acc363c8ab36e593cacc29941b9d59598fa49a56618ba49598b899c566184651598511985661246415986ab9f96618ee5e59b5b487fbadcb36719272cde264ecb30acd2b2cd75a4ccb30cb7232cc373cf4b373e92d2ccb924d4b32f09252cc86a4e4b33785292cda804c4b37c59212cc2b8c3ddd7c598f77971661b2e4058b62cc36141c094c5985899d1663f2654598b6d9916613b6445986999e16611665859842d9a1662e36485992689c1666d9e505986e1981664576356aa02ccce14ff331e6f2fccc3004df331f4927ccc3174ef3317132bccc218ccf330e1323ccc269cf7330da72dccc58ecd733093b25ccc29ece7330cfb29ccc37ecc733084721ccc7e9cfb330b872eccc229cdb33096726ccc32a4eb33) (ReplayFast.packedGroup 6 0xa5b3e8ac34ccba2b08b3368ac32ac9a2b098b3a8ac36acaa2b170d328ac2c348a2b173d3c8acce643fe95915842e9a4565d7e4915856e9c456138651159a488346ac22b0b13208acbc24fc2b1f9d2f0ac5e74dc2b1eed270ad1c04ec2b4c592b0ac34cccc2b17d31a905185610ba7a158589968563eba6a15846e928561786721586c9948561726621584ab908562f6e7c15843b970561a9e6c158b4f930562cbe741586ef950562cba641586ae91056112678158b4996056c34a6815853092056f7ca70158f9694056bfca6015b7f2900563f5a7fe5b03282fdabfcb4fe537f2c29948fc94fe5b3f29df963f5a57e5a2f282fdacfcb496523f2c7eb417ed7be5ae7296f9687ca6be586d292f9615ca73e5b6f28e9e2a7cb0aa931f2c24c48c4943e5b2729f79685ca5de585fb9b7968bca4de585549d796c0ca55e58498997963d5a4624a2f2c2004f3cb17492cf2c24a4d3cb0df324f2c5fcce3cb5da528f2c34ccc3cb08b320f2cc3d4fdcb0af32f72c5a2cddcb0dcb2772c28acedcb085b2b72c7ccccdcb2b012372c5ce4f5cb0b392d72c20d4d5cb2e052572c2254e5cb17812972c3514c5cb0ca1062450b961b12399cbe72c2b8cad895ce58ba49b39611924ce5a7b29d396beca54e5a0729939614ca44e58bd29e396faca0bf6ac72dde84d1cb09e12472c28ece1cb31752872c58ecc1cb17bb05a45039692ca7f659cce82fdabecb0da537b2d259474f14f65adb29a692eecb0d952bb2c2354cecb386b23b2c270cf6cb28bb06e156d961b126b65857292d96733a73658bd294d96934a63658bf790d961a92250cbeb2d2694bacb246d0bf75b59615524624a6b2cfc14eacb0ca92ab2c2c241691656584c5915961b5679658b9c96596167269659f638200292cb080138b2c5d24a2cb5b2530b2d219482cb0d333f32c24ccbccb0b9b3732d31949ccb08b33b32c5f2caccb092b3332c286c8ccb0a5b3d32c20d4b4cb179d3532c270c94cb09693932c790ca4cb1e493132c27cc84cb0cb33e32c362cb8cb17393632cb2d416714c6584009d1963de6546584c599196129244658f249e1962e725865859c9a1963d823ac4a432c5d24e0cb0af32832c206c52116065840090196f74a7fa5845997e963e666fa58f7993e96131677a584a495e963c9267a5859c91e9614e23ac4bdd2c5d24b74b092b35d2c286c974b0a5b39d2c7e74a74b09c331d2c370c874b17a93ed2ca2ec10695da586f99b6961a664da58b459d6962e7255a59c7582ce2cb4b0d1322d2c244cf34b17632cd2ceca457b169a5989582fda934b086538d2c5e94a34b2d250bb758696aa4a082ea0d2c2004fd4b17210ffa57a961aaa1e52b752c2c7414654ea58fa49da962e2656a5851d99a961a7646a5845d9ea962c765aa5859d9aa9619764aa58f239ca96134e52a58f3d98a9618ce42a58b939f29619525ca59f389b29657c24ca590fc9d29612aa54a58609992961b6a44a58fb19e2962d2a1e52ac52dfb84d14b0bad10d452296103670a5850d942961a6660a584599029612667f2586f997c963de64800b792c206c9e4b0a1b3b92c34ccae4b08b33392c32ac8e4b0dab3d92c7fd416195b258ba49ac962ed24b258f348a9aae64b2811040054c96da4a3e70b192c2004864b1e493e92c5c34ba4b0aa116625b4963cf64d25859d9d4961a767ee0aa92c3394ca4b0bad2292ca814fdc17925862e96496136a69259f389249614f671258b3d944963cf661258b1d9049612767e25859d97896134e6e2585939389643f27625848995896457e6625ba008344a8c4b58853d12c5bf4b44b175f3512c2e3c944b0d9f3912c2d7ca44b0d973112c32dc844b0d1f3e12c363cb84b1f5f3612de214984b44253a12c257ca84b78253212c2994bd094425a8129e0961b9e582590fc9a0962e4e4825865d9c09611767ee0a812c58e4c04b0a652012d7c64ff8b73e92fe2cb924df8b3cc927e2c2eb4ef8b2f092be2c2cbccf8b178523e2c7d44f78b08cd3aa256f1618ba6bc585a192f16120e73c5865394f16134e63c5bae290f1614267dc58f9a977165d326dc59022937163efa4f84bae2c3174ab8b171332e2c2d0c8b8b0cbd3ce2c368cb38b0d0334e2c7df4938b177d38e2c8114a38b0c4730e2c591c838b093b3f62c32ecbd8b08673762c289c9d8b1e533b62c2c742e5956c5862e99b162e2646c585a19eb1614f65ac58b3d9ab163cf64ac586bd9cb162c7652c5849d98b16167642c5865d9f316194e5cc584d39b316188e4cc58f439d3162cce54c595f099316142644c584319e316197a58c586d19a316148a48c586819c3163ca650c58fbe983161aaa0aa4a062c3174fe8b0b432fa2c26d4de8b1e3527a2cf9c4ee8b0a7b2ba2c59ecce8b1e7b23a2c58ecf68b093b2da2c2cecd68b0ca725a2c269ce68b0c4729a2c7a1cc68b0a1321a2c218cfa8b0cbd2ea2c2914da8b0d0326a2c7df415497545b2a2955162c764a44b2a2c7d248a8b0a3b3ca2c29ecb28b168734a2c211c928b092738a2c7e9ca28b0ca930a2cf9c4828b2be13f22c30c4bc8b0cb13722c26ec9c8b0b3b3b22c2e9cac8b65853322c7bbc8c8b6db93d22d15e4b48b09c33522c210cc0f14a458fa49c916157652458b5d98916120e424586539f116134e5c45ab429b11618ba4c4585a19d1162cf6544584bd991161af64445849d9e1163e765845865d9a1163d8e484587039c1162cce504595f098116870a40458b9a9fe16196a5f858f989be16cf0a4f8586819de16157a5785845e833e2cf0b0c5d23c2c5c4cf70b0b7d2dc2c35f4d70b177d25c2c284ce70b094d29c2c368cc70b091d0f2950e1618027d85865897616a6c26d858fe8936163d7275858508956163f827a84b2c2c2d94c50945858532824e2f30b168b2cc2c262cd30b0d3324c2c22cce30b0deb28c2c286cc30b0a5b20c2c2e74fd0b7da904e157a16be326e85b9f493a165c927685978497212ad0b3e713342c32a48d0b0c3106585ea161af25a8593389aa16142a4a85861a9ca1616065285b0dc8370ac50b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5874b506c78dc941b0db73906dcd04b0e9520daa0698836183e420d8fcf9f036b0ea5c0d85329b03610ca4c0d8bd29d036e72a0af6aa06d69d4c81b67f52206cc884f01b081b2c06c286cd01b0e1b2406c34cce01b08b32806c32ccc01b0d1b2006c262cffeb0dab2ffac596cdfeb09c327fac357cefeb170d2bfad33d4161967f5b1ba91fd6b0ea7bf5843296fd62f4a65f4b5fac284c97eb093504d25cfd6162653f58b4598fd6131643f586999f7d611665df5850d9b7d614b64df58fce9d7d62f3a55f5b9388370acbeb68f522fac296cf3eb165b2cfac8864d3eb08b324fac32cce3eb176d28fac36acc3eb0e1b20fac5e74fdeb0c1d2f7adb254ddeb170d277ac2c34edeb1e752b7ac2fd4cdeb7495237ad0bd4f5eb33bb2d7ac2b8cd5eb0c89257ac5cb4e5eb0c27297ac24ecc5eb1e3b3bd050bd610c67cf586f8973d61c5a6cf5aeb08371a99eb08013a7ac2174a9eb3aa1327ac31f489eb16a13c7ac2b74b1eb173d069c5a3d6162648f584e19c3d61b8650f5b3ba983d61a3640f58b8d9fdd693425f7586999bdd611664f758be99ddd61036577584ed8e4a2ceeb0acd23bad4dd4f6eb4b752dbac7e74d6eb55b50bce52dd61036737596ee99ed2a6eb0d9735ca58dd63e2e7174a1bac2174faeb29b92ebac28acdaeb092b26bac34aceaeb0d332abac22cccaeb0cb322bac346cf2eb2a3d2cbac262cd2eb165b24bacab3c15b97175848f945d6ecea617594dc905d614567e758495979d61a666e758459939d612666564bb3ac2194aceb17a5333ac21bc8ceb439504775e9d6fd722520ad3ad62d4d4eb4c75253ac7ddce4eb0a65293aca6e4c4eb0a2b213ac24acf8eb0d332e3ac22ccd8eb09332632531d6b0ea74758532951d610ca64758673911d616ee787584319c1d2b0eb2f09343ac7e7490eb4cb50bce5c1d6159a5075bdda981d610364075870d9fed61a665fb586599bed61a364fb58b6d9ded62cb657b58b7b99ed610ba47b5bb8a96152f76b1f9d2ddac5e74d76b176d25dad32d4e76b086529dac5e94c76b0b7721dac5ddcfb6b16f72edac2b8cdb6b55b526dac296ceb6b3b313cda556d6162665b586e1916d62ea668c0bcdac5d24b36b085b34dac296c936b0d3338dac22cca36b0df330dacb124836b0dab3f5ac24a4bd6b5b21375ac5c349d6b0a693b5ac7bdcad6b1e75335ad4ad48d6b0a953d5ac2fc4b56b0819355ac5d44956b0e2d395ac9fbc18d152b58fa498ad6195242b5be6a9f2d6ad8a5cb5ac1a9b2d6d4020e2ca65ac2c4ce96b58012a5ad3164c96b56151624512d6f90a78b585d083502b16b09f7345acc884916b0a6517845c2d62e9250b58464982d62d9240b58f649fcd615525f35b08a9bcd61b4a4f3585329dcd610ca57358bd299cd6e682473585d69ecd6df2a5b35b3aa9acd62eee4b3585bb9ccd62cee5335847b98cd62fee4335857b9f4d61bee5d3586739b4d618024d358fa49d4d618ba55358571994d610c64535be6a9e4d6b06a5935b51a9a4d62c764935853d9c4d619f6513586fd984d6104e4135be429f8d6adaa5e3586549b8d63f024e3584aa9d8d63d125635868e998d62e5a463586749e8d615fa5a358f18830e2d46b1f49251ac361ce46b09a7291ac284cc46b0e13211ac24d4f86b1f352e1ac7ad4d86b56c5261acba64e86b1fc52a1ac32a4c86b1699221ac8114f06b1f59069c560d6180268358fa4920d618ba70358bf8940d6adaa60358b1d900d6120e7fd584d397f5614266fd5870993f56126a77d58f9a95f563d6a67d58f1991f5657c27bd5ab6296f565d326bd59f7c92f5610ce73d5863394f5614ce63d5865490f5612767dd5859d977563e766dd58f4493756408a75d5857d957561a7665d58703917562d4a79d58fbe967561a8269d58b6292756107a71d58bec947563f4261d5845e907563d727ed5867497b5616f26ed5860e93b5612ee76d5998485e72adab0c01336ac7d248dab0a3b3d6ac29ecb5ab0cfb356adf21495ab0d41396ac32a4a5ab1689316ac7e8485ab095518b85f35618025cd58fa49b356136a4cd58b9a9d356142654d584d3993561b4e44d58b1d9e356127658d5851d9a35614f648d584139c356f90a50d585c398356195240d58fac9fd563d125f5584749bd561a724f558b969dd562d325755863096da2ceab1f4923aac5c4cf6ab55552daac79b4d6ab096d25aac35b4e6ab0bef29aac2dbcc6ab0ae321aac3224faab0d2d2eaac218cdaab0df126aac209ceaab3967061655556a2aa6555b8aa9155692aa1f5ebcaac26d4b2ab3f0534aacdda414254955be2a82172e2ab0ced2710545563e9261558b8990556159a7e55b12a979562fca6e558ff293956102a765586779595618de66558431919561be27a5585e2969561b0e6a558b1d92956108e7255857194956191216a4b12ac217484ab64953e2ada154b8ab081b362ac386c98ab77153a2ac34cca8ab0cb3322ac346c88ab16db3c2ac596cb0ab227f056e5a15610ba48558fce9c1562f3a50558f7698156d18240559e4c9fe569d2a5f95852e9fc52df2b168b27cac262cef2b0d332bcac22cccf2b16db23cac286cf72b0a5b2dcad5ea413856b958f3792e56872a1eeeb9cac7a5ca72b16ef31cac59bc872b0c893ecac94346a495d9586009b6563e924d95862e9d6563e325595854c9965613ce45958b479e6563e1e599585879a65610c6499586f89c6562f8a519586c398656170e41958b1d9fa5612765e95853d9ba563f764d64a74ad6454ed2b0c432b4ac270ccd2b0c5b234ac296cf52b22192d4ac5cccd52b08b3254ac5bb4e52b0ced294ac7cacc52b098b214ac36acf92b58952e4ac7d7cd92b0b5f264ac347cc9297495868b95256f12a0e16b24ac79bc892b1eef3c4ac30646a49589584009a25610ba48958b869c256161a50958b7a9825612fa409586e0834e2fe2b77152f8ac7e74de2b179d278ac33b496297715842e95c5614366715870d91c5611667b15865996c561b566b158b2d9c502962b0801398ac2174a62b68c1318ac216c862b) (ReplayFast.packedGroup 6 0x77ed867795fb610c667ed857191fb619127bed86f896fb618326bed932882d2297db2fa10b5d5cfb62e4e53ed865d98fb6117677a0a1f6c5d24fbdb0b132ef6cbc24dbdb2a7b26f6d09b4ebdb0d892af6ddbb4cbdb0b9d22f6c33b4f3db17a92cf6c7bb4d3db16ed24f6dcab4e3db4c5928f6c270cc3db1fd320f6c310cfddb08352f76cff74dddb0e2b2776ca11c525d76ed8ba495bb610ba66ed858991bb6113a7aeda6b696bb63e266aed8be992bb61ba672ed841994bb6138662ed842d90bb618b67ced852d973b62cb66ced8699933b62e6674ed8459953b6196664ed8499913b612d678ed868d963b679e268ed8b85923b62ed670ed86ad943b6131660ed86d5903b619d67f6d856d97db61a566f6d866693db62e72776d859c95db6106a676d848a91db63d527b6da1b696db6195a6b6da9b692db62e7a736d859e85f32a6db276531b6c328c2f99436d842e9f5b6fd5a5d6dab569b5b6665e0daca6b6c2174eadb4c592ab6ce33ccadb36cf22b6c34ccf2db09332cb6c37ccd2db1fcb24b6c37ace2db16db28b6dd9b4c2db09c320b6c29f4fcdb0b392f36c262cdcdb08b32736c24acf459766d862d959b614b6666d8b2d919b62e667a6d8459969b619666a6d8505929b61316726d8695949b62e72626dbe3682ce284db0acd36365f1b616265c6da2d687e4ad8db0b132636db4b4e8db08b32a36c7cccc8db0cf32236c7bccf0db1f0b2c36c2a2cd0db098b2436c2b2ce0db08ab2836c36acc0db0ceb2036c5c6cff5b0b5b2fd6c2b6cdf5b173927d6c2ce4ef5b2b8b2bd6d72b4cf5b0dc323d6c216cf75b0c5b2dd6c596cd75b0d3325d6c5ccce75b0cb329d6c37ccc75b1fcb21d6c5b6cfb5b3cf12ed6c282cdb5b0d2b26d6dcab4eb5b0b9d2ad6de6b4cb5b1f1322d6c7c546a1d79ad842e966b6162669ad8fc9926b61ba671ad8419946b6106a61ad848a906b6dd5a7ead84f197ab6167a1ea2b756d5ab49d5b332f3b56d18941b5956ad842e99ab615ba46ad93b29eab612fa5aad8f6c9aab61a1a4aadac1c836b2e55b17492956c2274c55b17a92156c7bb4f95b16ed2b1c572b610026cad8ba4932b610ba74ad8589952b6127a64ad856e912b63cfa78ad9b67962b614fa68ad856c922b613b270ad8f6c942b61a6660ad84e1902b62f027f2d86f997cb62f166f2d8fd593cb679e2772d862d95cb61582672d86e091cb63d827b2d8b9996cb614166b2d8f3592cb63d36732da19694cb62ea6632d8bd48f2ca865b1fa93e96c7c54ba5b68690f415b4b612564d2d8bf59d4b614b6552d84ed994b61386452d86e19e4b6d69a592da4969a4b61a667a2ca496c2174e25b0b132896c5a2cc25b36cf2096c5ce4fc5b093d2f16d98b4dc5b1f132716c7f4cec5b17d32b16c8c8c70ed662d8589918b64d1e1f92bd16da8b4b45b7da905ce5a8b62e924a2db1d482c4ae45b08012916c5d24c45b085d2116c2464f85b0d192e16c5c64d85b0c8f2616c213ce85b0c4f2a16c253cc85b0d012216c2204f05b095d2c16c5d74d05b0d392416c5a2ce05b1e8b2816c262cc05b0b8b2016c34ccff9b17332fe6c22ccdf9b16b327e6c7eccef9b0df32be6c242ccf9b0cab23e6c5b6cf79b0b732de6c332cd79b1f2b25e6c5bace79b0d5b29e6c59ccc79b0a1b21e6c296cfb9b17ab2ee6c270cdb9b0dc326e6d6d34eb9b7acd2ae6c29dccb9b0a6522e6c2ab4f39b1ead2ce6d2734d39b08c929f2527362e9271cd858994736125261cdaa6690736819a7ecda1a697b362f126ecd85ce93b362ea676cd8fc995b363fa666cd8b2191b361ba21f68bd66c5d24b59b0d893566c2b94959b6f4d3966c24a4a59b574d3166c7dc4859b0c193e66d5334b99b08653666c5e94999b0d0f3a66cd4942e1d54cd858999336819a44cd85ce9e3362ea658cd84f69a3363f2648cd84519c336560250cd8fe998336198a2aa4a066c5d24fe9b2c492fa6c5da441796f4d8ba493d361192774db3a695d36115a0d8eb3a6c363c8e9b634d3da6c5bd474a95b4d8b568363ad69b0b1325a6c2a0ce69b0b1529a6cda243f25634d8b769e612869b17493ea6c5cc4ba9b562936a6d500458694d4d84009d53610ba554db326995361232454d868c9e536111e594d84279a5361a72494db7ca9cfd2e29b0cd110f75453612aa0ce8b0a6c206c829b085b2dba5f9361be65e4d8bf99b9361a664e4d84599d93610b6564d8b8d9edd2cc9b70b52326dc934f49b0da52d26c2b94d49b58b52526d8934b0e9724db50694936175a744cb126c2c4c849b0a933e26c264cb89b1f773626c299486e94c4d84c185b4ae89b710d2a26d2134c89b0c6d2226c293cf09b089f2c26c7e7cd09b09df2a0652136ff1a704d8b7294136151e604d8f8f90136153e6374bfc6c7d24bf1b0c5d37c6c5c4c9f1b58753bc6c2194af1b17a533c6dba348f1b096d3dc6c35b4b71b164f35c6c217c971b0bdf39c6c2dbca71b0bef31c6c2b8c871b0c893ec6c34b4bb1b082736c6c309c9b1b0a273ac6c58ecab1b093b32c6c32ec8b1b17bb3cc6c269cb31b0d2734c6c591c931b210938c6c26d4a31b1e3530c6c284c831b5ba13f46c2694bd1b1fa3167a5ba3618024e8d862e9da361686568dac4699a361132468d854c9ea362d1e5a8d85a79aa3613ba4a8d85ee9ca36161e528d8f8798a3615c6428d86449f2363d4a5c8d84239b236188e4c8d8b1d9d2361276548d865399236134e448d84339e2361a0647a0ac46c7d24d11b17132446dac34e11b520d2846c7f94c11b08152046c31bcfe1b0cef2f86dc954de1b0ae32786c3224ee1b08472b86c58ecce1b17bb2386c269cf61b21092d86c26d471716b0d862e92c362e26730d861194c361446630d8b2990c361aae7d0d86ee974363ede6d0d8ff793436f2aa750d8644954364212650d843d9143618f6790d8f9d964361976690d8b53924362f4e35bab886d62d4a21b460d3086d5834821b4e0d3f06d4834bc1b0a9f3706d68342fed4e0d85479d836b41a1676ab06c5b94cc1b5a0d047b518363e3e7a0d86fb9683614ca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1328fec384cc3fb093520fec7ad4fdfb1e332f7ecaf84ddfb56c5277ecba64edfb3ef92b7ec319ccdfb0ca9237ec8114f5fb0b3b2d7ec7df4d5fb0d3b257ec20f4e5fb0959297ec22f4c5fb1fc5217ec2de4f9fb17f12e7ec7ae4d9fb17d906a0533f6180274fd8fa4953f6147664fd853d913f6124e78fd8fd3963f6f90a68fd8654923f657c270fd84aa943f63d1260fdbdbe903f614267f7d86d397df612766f7d85c393df63f8a777d8bf895df61a82677d8fd091df61a3a6668bdbec3004b6fb0c5d35bec256496fb1e5939bec20f4a6fb0d4131bec2a2486fb083935345f5f618ba5d7d8b899b5f6ecfa4d7d86119d5f61446557d8491995f61aae457d8f6e9e5f61bba597d8fb79a5f6195e497dbcaa9c5f6192a517d86f8985f6178a417db23e9f9f6170e5e7d8b1d9b9f612764e7d8fdd97ef2ecfb5a7d2b3ede9f4ccfb0863233ec368c9bb97a7d84318385ab4fb701d353ec2b8cb0f94a7d862e9c9f61686527d8b9a989f67e0a427d853d9f1f6553e5c7d8b1d9b1f61b0e4c7d86539d1f63f8a547d855e8340ac8fb0b43223ec329cf0fb09a71f5d561f6f2aa687d909c921f6bf7a707d8b1d941f6134e607d8509901f63e6a7fbd8644938f2bf7b0c0137dec7d249f7b0a3b3bdec29ecaf7b084733dec32a48f7b09553ddec2c24b77b09a535deceaecf1694bbd86009cef63e9253bd862e98ef62e2643bd8f369f6f61ada5dbd852b9b6f6176e4dbd8b279d6f610be55bd85ef996f61bee45bd85b79e6f617de59bd8f979a6f610c649bd864a9c6f61be251bd8616986f61b8e41bd85e39faf63f8e5ebd8b1d9baf612764ebd865d9daf6147656bd842399af6124e46bd86d39eaf63f0e5abd8fe29aaf612b24abd8f2c9caf6107a52bd86a098af619c642bd8f849f2f610726bf4ae5ec7d24d97b1713265ede2f4e97b17e52a5ec7f94c97b0815225edd95411ed78bd8600962f63e9268bdad9e922f6bc7a70bd8f88942f6192260bd86ab902f619ce7f3d868b97cf61c2e6f3d8ff393cf610c6773d864a95cf615c6673dac8e91cf63ef27b3d8b5a8d492b67b0c01359ec7d24967b0bb1399ec7ec4a67b0c77319ec7f5c867b0c373e9ec5adcba7b0dd7369ec218c9a7b0c953a9ec2f14aa7b0d87329ec2e1c8a7b17873c9ec58ecb27b093b349ec2cec927b1fa7389ec369ca27b0d67309ecaf84827b6f1d3f1ec7d8c14255e3daa1e9b8f6bb2a1676a71ec3004ec7b21392b1ede554cc7b3abb231ed30f4f47b163b2d1ec269cd47b0a13251ec24d4e47b1eb5291ecaf84c47b2e99211ec319cf87b09a52e1ec2cecd87b0ba11bca530f61802743d851d912d2a87b1f49321ec3174887b17133c1ed4174b07b63dd341ec308c907b0a23381ec248ca07b1f6f301ec7fbc807b0caf3feede554bfbb0df137eec32549fbb0bc53beec361cafbb0b8733eec58ec8fbb093b3deec29ecb7bb1fbb3ab25af762f764bdd86c39cf76169253dd865282f12c7bb62dd21eec218cfbbb0da32eeecceecdbbb166f26eec7d24ebbb0ae32aeec3224cbbb250d22eed5b74f3bb0ca92ceec2554d3bb61dd24eec58ece3bb168728eec2914f68161dd8bdd90776194e7edd84d397b7675766eddbae293b76cdba76dd8f9a8244aadbb56c5154f59b76180246ddbae29eb7612aa5addb8f49ab7612264add86a09cb763d6a52dd85d08ec92c5bb4cdd216ed2d74f9bb096f2e6ec2b8cd9bb79551a92533763e9274dd8b17953763f5e64dd864a913761be278dda7ae963762c7668dd8bdd923761b0e70dd85e2943762c8a60dd8f439037616767f5d8f3d97d7619526f5d9f828caea9ebb1f493baec29ecaebb168733aec32a48ebb3f053daec5914b6bb170935aeccb1417894b5db6ae9cd76872a0a2ea9aec3004c6bb0c5d21aec59d4fabb166f2eaec37c414596d5d857193576b2ba755d8f5a95576166a655d850991576134e795d8b1d95a72b2bb1f4934aec84e492bb795538aed4974a2bb09a730aec2e9c82bb163b3f2ec2cecbcbb0a7b372ec5a1c9cbb08473b2ec7e9cacbb0d47332ec32a48cbb2be13d2ec2554b4bb0b09352ec36d494bb16a5392ec32541489525d8fa4989761c26425d85099f176ad8a5c5d849a9b1763e6a4c5d95f09d1761952545d974c9917618ce445d85849e1761676585d85a49a1762d4a485d8f439c1761be20a44a82ec3004c0bb1f49202ec3174ff3b0af72fcec5fdcdf3b097727cec2ddcef3b17772bcec7bdccf3b0c9523cec218cf73b0ae32dced6474d73b6d1d25ced3274e73b569d29cec58ecc73b09a721cec384cfb3b0a132ecedf394db3b093526cec26d4eb3b1e332acecaf84cb3b0ca922cecba64f33b3ef92ccec319cd33b204524cec7a24e33b5bc528cec2cecc33b1f7d20cec2344fd3b0d3b2f4ec20f4dd3b0d41274ec2564ed3b17d92a3455a763e92669d853d91a762d0e7a9d842396a763f4e6a9d85b392a761952729d95f094a7612aa629db2c290a761b4e7c9d849d9727612ce6c9db7529bc72993b1f493a4ec7ad4a93b1635324ec284c893b09a73c4ec369cb13b163b344ec24ec913b0a7b384ec7e9ca13b0b67304ec259c813b0ca93f8edbc74be3b0d1d05195bc762e264f1d95f09dc7657321e52ab8ec3004ce3b0c5d238ec2b8cf63b591d2d8ec33e4d63b1f79258ec2564e63b1e59298edb474c63b1eb9218ed4474fa3b791d2e8ec5f6465c16d1d8403934761c0e751d8b1d954763e76651d84d39147614ce2a38bc8ec7f64a239591d84839a4761a0e491d8b1d9c47612763bb2a88ec7d24c23b7c85208ec58ecfc3b09a72f0ec284cdc3b0e13270ed38a4ec3b7ce5151055876120e661d8683918762c767a1d849d9687614f66a1d8f5d90de2943b16510fd45c8761802521d86a09887684d20a10a10ec2174f83b1e832e0ec2b74d83b3d610b4d5307612be741d8597950767cf6641d8f57910761b3e781d8518960761832681d963d92076bac216bab80ec7d24a03b1f2937f6580763e92401d8b899ffb6102a5fed870f93fb2dfdb0d573a4a53fb618de) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd973471c32dc983948e3a62c9c38e143a50e385ce9838e159a7262a071c296cfec76fa32fb1c22ccdec71799101e53d8e10ba7763858995d8ef6c667639aae91d8e3e2665a2bdb1c2004b6c7085d35b1c297496c736cf39b1c34cca6c7093331b1c7eac86c71f0d3eb1d118cbac7089d36b1d4e8c9ac74c593ab1c2954aac76fa332b1c310c1385456384009e58e2e925963842e9a58e155a4963b9319c58e173a5163850e9858e12d241638bb49f98e98b25e63bc519b98ea2464e63905e9d98e2e725663859c9998e1892466384599e98e3d825a638f999a98e2ee64a638b8d8bf2ae4c7085d2931c2274c4c753a32131d3164f8c72d992e31c2954d8c709c32631c370ce8c778a32a31ce1dcc8c7093d0b9c5118e173a786396249618e819a686386419218e1166706391af9418e131660638b9c9018e16727fa3856097e8e13b21780b7d1c21749f47085b3bd1c296caf473bc333d1c34cc8f4708b33dd1c310cb747083b35d1c262c97470c3339d1c79f4167153a3858998e8e3e2643a38ba99f68e11a65da3bbb29b68e7fc20dc2a6d1ccea410cd75a386009568e52021f48b2d1c29548b470a1d3cd1cc70cb3470add34d1c8c8c93472331068d5c68e1b7a083ca8d1cac0cc3470c6920d1c2b4c3f057ea38b9c97a8e16726ea38bcc93a8e17322590bb51c7d24ad4716bb3351c7aec8d47163b3d51c24ecb5470a7b3551c341c954724e106545ca8e162652a3be8198a8e79e242a38b9c9f28e1a665ca386cc9b28e10b64ca39b679d28e138654a386e19928e560244a385419428af147168b2c51c262cd1470d332451c22cce14740cd14775428e6ad660a38fe98ff72814730753f91c2364be47168b3791c262c9e470d333b91c22ccae4720bd163459c8e3f5e472386cc9ec8e13322590ad91c3004d6470c5d2591c2504e6471f192991c2a64c64709e72191c5a3cfa470b4f2e91c2774da470bdd2691d308cea470da52a91d248cca470a0f2291cf324f24770232c91c59dcd247176505875248e13727123b61196f0aa2470af33091c5bcc82471ef33f11c27ccbc470d333711c5ccc9c4708b33b11c32ccac4709333311c346c8c47170b3d11c2f2cb447092b3511c296c944720bd3911c362ca44708353111c270c844717393e11cb814b847303918a05b08e1b126822a611def0ce8470b0f2a11c2194c8475bc32211c3624f04770232c11c283cd0470acd2411cc2fc4e7d70238f4c9408efa061738b011c37cc8047080b3fe1c34ccbf8716b337e1c216c9f870ddb3be1c270caf87492d06e159f0e14620cb0a3e1c5e1497857bc3b9e196f0e2cee6bc38f5682e3a97870b5106bc5cf0e168653c386f898f0e10c643c38be29f70e1b0e5dc385c39b70e2c764dc3849d9d70e3f4e55c385539970e1b4e788ca2e1c5d24f38738cf2ce1c23b4d3871ed924e1cdb3ce3870b9d28e1c2ce4c3870d3320e1c262cfd870df32f61c22ccdd8740cd049453b0e2e9276c3846495b0e155266c3a1f691b0e1b4a7ac3853296b0e10ca6ac38bd29330a95871e353961cfc14a587167b3161c79ec8587093b3e61c2cecb9870c473661c7a1c5f694cc38fa49d30e2e2654c3bc819930efa0644c3a7a19e30e3cda58c386b69a30e14ae48c385db9c30e2c9e50c3842f9830e1bee40c385b79fd0e10c65f4386f89bd0ed9ea0c2ca7a1d5d0cee870ad7371e55d0e3e926743b9a191d0e16527b43863b96d0e3fae6b43861b92d0ef12a1756b9a1dd50ca6875d4331a1df20c86871e9f3ea1d350c18dd5d438bfb9b50e16ee4d4384319950aea870e1f2aa1df20c15ed65438fa49150e2e267943af219650e2fca6943840a9250e112e7143847b9450e18de614386f89050e178a7e43aeb08361abc877c833721c339c9c870b773b21c5ddcac874d833321c5fc48c8708013d21c3004b4871f493521c2b8c94877cd53921d5e0ca487163b3121c269c84870a133e21c384cb88709353621c7cd498871eb53a21caf84a8877ce53221cba6488870c673c21c32a4b08720453421c2cec90871f593821c34eca0870d393021c3504808709993fc1c3884bf0717d937c1c5e049f070d773bc1c862412655783840099e0e18024783851d9ee0ef90a5b8386a09ae0e3eb24b8387109ce0e2fb25383869c98e0e1aee438384cc9f60e64e25d838bc09b60e786a085aa6c1c7d24eb0717132ac1c2b8ccb077cd522c1da8d4f307163b2cc1c29ecd307082724c1c7e9ce3070b6728c1df214c3070ca920c1caf84fd071f592f41c2554dd071e892741c284ced070d392b41c369ccd0716992341c24ecf5070b872d41c7f14d50716952541c794ce5070b1d2941c28ccc50766692141c59342e597c838fa49720e18ba6c838b899320ede06748386119520e1446648384919120e1aae78838f6e9620e1bba68838ff79220ec8fa70838b1d9420e14f6608384239020e19527f0384aa97c0e161216a4b781d140c9e0773953b81dc074ae071f493381da9f48e071faf3d81c37c4b6070c193581db5849607163b3981c5eeca6070b493181c5c24860731013bd05f40e2d165d0384c59b40e1a664d0384599d40e1a3655038b6d9940e14b621b0a281de9f487b97903a5de9640edc066903b71e9240eb80671038bbb9440e19de61038ff79040e1a2e7e038fd79780e10c64cdcb701c30049c071f493b01c2ec4ac0717b13301c7ec48c071fd73d01c5d5cb4070dd73501c3254940708633901c2f14a4070b873101c24ec84071fbb3e01c306416915c038fa49b00e2e264c03b71e9d00eb00654038bf29900e3fca4403840a9e00eacaa08f6ac01c3004d0071f492401c3174e00767fd2801c31d4c0071e972001c59bcfffb0af72ffec218cdffb0df127fed4d74effb0dc72bfed0654178d67fdbebe91ff62fee7bfd867396ff612ee6bfd85bb92ff610c673fd864a94ff615c643fcb1fec5e0cde3943fdb68e9f7f6b23a5dfdaafe9b7f6136a4dfd85099d7f65f1209a6aafec3004cbfb1f4922fec3174f3fb4cfd2cfec58ecd3fb0d8724fec269ce3fb) (ReplayFast.packedGroup 6 0xb4329b9c3224c6e70ae321b9c2694fae779552eb9c244cdae71f7d26b9c7e8c1a057573862e955ce1bba35bab2b9c31748ae735253cb9c3774ea195973851d9a5ce1a7649738b1d9c5ce1676517384d3985ced7ba2cf8a0b9c31dcfce778950feb579ce3e926e73af2a85c4a9ce717493b39dacccace709b93339df40c8ce733b13d39c24a4b4e70a693539d7acc94e762733939c225ca4e709372709589cee03a427386009f1ce3e925c73b7d99b1ce3c824c7385d89d1ce2f6254738fd8991ce18ee447384209e1ce186e58738feb9a1ce1832487385a49c1ce3f7650739f3a981ce1276407384fd9fece170e5fb396409ae02df671f4927d9c3064ef6772132bd9d4b4ccf6765b323d9c7ebcf767096f2dd9c3224d7670ae325d9d5b74e7670ca929d9c5d44c76716f121d9c2fb4fb6721252ed9c2d24db673d0326d9c368ceb6717bb2ad9c30d493b965b3a969916ceb36679b39a92827bab3671f4934d9c37c49367430338d9c5d44a3670bed30d9cf544836777a13f59cb88416f55eb38bab9bace2fee4eb3857b9dace11ee56b3867399ace3dee46b38bbb9eace16ee5ab385719aace10c64ab3a6499cacec56652b385f69590ac5671f492159d22ccf9670e132e59c284cd9677ce52659c7cd4e9672be12a59c32a4c9671fa72259c5d44f1670bf12c59c58ecd1670b7b0634522ce3e9270b384d3942ce1b4e60b38b1d902ce12767f33853d97cce2ef66f33865493cce2ea25792bb99c5aecae6709bb3399c58ec8e670b3b3d99c7e9cb6670ba7151c5acce2e924b3385899cccecba65333849498cce1be6433385f99f4ce2fe65d3384059b4ce1a664d338b999d4ce116655338b59994ce2d164533840d9e4ce2d365933842d9a4ce17d649338b8d9c4ce1bb6513384e1984ce1b86413384219f8ce16065e33bc199b8cef4664e338b7b9d8ce115a5633bed4998ce173a46338ba988e62f4670c012d19c7d24d46750332519db80ce46768332919c2244c4670c912119c7f9cf86717972e19c345cd8670c172619c3064e86717852a19c7954c86753612219d2fb416097833842e960ce74920b12b419c7d2490675cbd3819c34a4c3a550338fa4980ce162640338b899ff4e3fca5fd3840a9bf4e182a4fd384979df4e19de57d3bde999f4e173a47d38be98c4d2f7a7085d2de9c2c4cd7a7175325e9c7e4ce7a71e8329e9c590cc7a7093d21e9c5abcfba70d392ee9dc954dba71e8526e9c7d64eba70a472ae9cc114120965d38fa49174e2e2679d385349674ee32669d3ba5e9274edc0671d3ba699474ee03a61d3b9099074ea5a67ed3a76997b4e145e6ed3bc4a858ba9da70c193b69d778cada717e13369c27848da777a13d69c7d44b5a775a33569c28ec95a7163b3969c2dec43dd52d3862e98b4e2e2642d386119f34e14465cd38ff79b34e3ede4cd3bcaa9378ae9a717f72a69c2bdcc9a70ce72269c7bdcf1a717772c69c2ddcd1a709772469c3254e1a716f72869c22b4c1a70ae32069c218cfea7591d2fa9db4749ea56f5384be87fd29ea709313ba9c7d44aea7178533a9d324c8ea71f493da9c2c4cb6a7171335a9c233496a74d1339a9c28fca6a7085b31a9c316c86a7165b3ea9cb664baa70d3336a9c5ccc9aa70cb33aa9c7c4caaa7095332a9c7eac8aa70d1b3ca9c5d6cb2a70bb334a9c386c92a73ef938a9c7c34a2a71e6330a9c794482a70b9d3f29dcc4cbca70d3f3729c5f7c9ca7176d3b29c2d4caca71fff3329c2cfc8ca7093f3d29c5cfcb4a717ff3529c7cfc94a70bff3929c22fca4a70dff3129c32fc84a71eff3e29c2afcb8a716bf3629c7afc98a709bf3a29c2efca8a7087f3229c59fc88a7097f3c29c2dfcb0a71f7f3429d9e4c90a7163f3829c2474a0a71e533029c7e9c80a716673fc9c58ecbf270cbb37c9c2dec9f270d7b3bc9c32a4af270bf11ea859e4e18ba4793867f9ee4e15fe5b938b7f9ae4e11fe4b9384ff9ce4e2efe53938f1f98e4e1afe439385c19f64e3cfe5d93841e9b64e14fe4d93863f9d64e101a55938fdf9964e2f7e4593861f9e64e1b7e5993841f9a64e109a4993850687f7ae327089d28c9c2874c3277e1320c9c5d5cfd2717f72f49c2bdcdd2708f72749c339ced271ef72b49c5ddccd270b772349c25dcf5271f512d49c2b8cd5270c952549c5e14e52716f72949c22b4c52708632149d6474f9276d1d2e49dd24cd9274d132649d031441d1749384009524e10ba6493842d9124e18b67893852d9624e1a6668938b999224e1166709386559424e1a36609396249024e1ab67f1384c597c4e1b566f1384a993c4e7df27713b98995c4e7f7267139c7c91c4e14ba7b13859e96c4e1a7a6b13869c92c4e736a0d0cb989c2174a6270c5d3189c2c0c862717033e89c33e4ba270add3689c2564e3454d1384e19d44e1b86551384219944e16064513ab8e9e44e3ef2591385f89a44e17da49138f5c9c44e18d25113a9b09844e2ef64113849d87aeafc276e032f09dc074dc2776132709c2784c0397613b9099584e18326613b5099184e195e7a1385179684e6a4a162eb509c5e1494270c1929095c84e3cbe7394a909c3174c42717132109c5f84f82709e12e09dde84d82775a32609c28ece8270d3b2a09c5cecc8271e952209c2d44f027163b2c09c2cecd0271f3b2409c5aece0271efb2809c241cc0270d872009c281cffc709872ff1d778cdfc7536127f1c7ae4efc71f792bf1c35e4cfc70b0323f1c2e0cf7c70dc32df1cfee4d7c7175925f1c348ce7c758e529f1cc5d4c7c70bc521f1c248cfbc70c890b225778e13de6de384b79378e191258e4baf1c2004abc7174932f1c21748bc70b133cf1cbc24b3c772a334f1d808c93c7092938f1d3d8ca3c7456330f1d238c83c71f133f71d4e8cbdc70b9d3771c5da49dc720bd3b71c22ccadc71f333371c5dcc8dc7098b3d71c36acb5c70d6b3571c7dac95c70ceb3971c5c6ca5c708db3171c2b6c85c717393e71c2ce4b9c723bd3671c25f499c709d93a71c2b64a9c717813271c370489c723013c71c5bdcb1c7)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9333535c7cac94d71ef33935c2524a4d763253135c27042de9426b85869f1ae15865c6bb19287a0ad8d70bad2538531ae1036746b8699951ae19561ff4b235d61ac88d717fd3c35c27f494a1586b842e9a1ae1626486b8b869c1ae161a506b863e981aeaf56406b8be99feae3c865fab85cd9beae1a664fab85799deae10366a2aabd5c2004cf57085d23d5c5e74f75749a12dd5ca9acd757081b25d5c2b74e7570aa129d5c34ccc75708f513c850eae1b567dab85d5976ae11666dab8659936ae143675ab84f998aaaab570d332432596ae418e4eaaa2d5c21141a4979ab963d966ae3ea269aba9b0926ae186271ab8f5c946aeeb4661ab90a8906ae3d2a7eaba3e197aae17061758b755c3614cf854eab8ba69daae18064a2aab55c216ccd570a5b2355c596cf5570d332d55c22ccd5570cb32555c37cce5571ef32955c386cc5576a2b0bce50aaee64a6a2abe55c300cb95720c732b25b2ae13da0d9ca655c206ce95748a52a55c34ccc95709331724512ae1be678ab8bf9962ae1a6668ab8459922ae15e670ab8f99942ae5c920948b055c216c81570a5b3f95c34ccbe5708b33795c24cc9e570df33b95c7bccae572e49240059cae2d86472b842d9ecae9a560a5aad95c2324dac96b2b840092cae10b2732b9b5289beaa657085d3195c2e7c865732213e95c8d4415b95d2b8b459b4ae3d567964a695c34ccea5708b32a95c24ccca572e492632514ae156620c6bc95c78ecb2572c850b9d5a4ae5372492bb9159c4ae1456512b9e1a8831ac257174d048f504ae2d720e04bf15dee8414f55e2b85219b8ae11060adca715da8acec571fa52b15c3194cb81662b842e918ae73fe7a2b8bce968ae97822c48b515de9842e914a2b8b1c9c8ae2e92522b8589988ae9a9a422b8f969f0aec0565c2b87149b0ae2dca4c2b8f8b9d0ae3c6e542b8447990ae151e442b8f8f9e0ae153e582b85499a0ae1326482bb1269c0ae86ea502b86d29d9d2c057722d2015d8f2cff970c6d2fe5c315cdf970db727e5c293cef97089f2be5c277ccf97322123e5d62d4f7972f092de5c2b94d797086525e5c5e94e7970d6f29e5d0e541bdd63cb8fa490f2e2e267dcba7619772ee8966dcb8f369372e12da75cb86b69572e14ae65cb85db9172e2c9e79cb842f9672e17be69cba9259272e1bee71cb85729472e2e9261cbbc659072e16de7ecb843297b2ee0466ecb978493b2ec04676cb849495b2e9ec666cbbd6591b2e115a0b5ebd65c2004b59717493565dc98c95970b9d3965c5da4a5970a1d3165de28c85974c593e65c5ce4b9970b393665ce33c999720bd3a65c2e64a99709d93265c22cc89971f330bc05e32e3c8a58cbaaa59a32e17de48cb86449c32e10c650cb86009832e18ba40cb86f89fd2e185a5f4b86e39bd2e178e4f4b8fe39dd2e2c76574b849d99d2e1976474b851d9ed2e104e5b4b84939ad2e3f764b4b8fc39cd2e125a534b869698d2e1692434b847e9f52e2e6a5d4b8bd09b52e107a4d4b8fe29d52e1ab20d40aaa5c5d24ca9717a522a5cbc24f29772a32ca5d808cd297092924a5c5e54e2974f6328a5db92cc29738cf20a5d170cfc971ed92f25de28c16716e4b84009392e10ba764b95529592e2e72664b859c9192e3db27a4b8b6c9692e70ae6a4b849e9292e3f32724baec18370aa49717493125c299484973cc93e25cbc24b89760233625c24a498974f6322b15d12eb646544bbaf19912e1b4a444b8f6a9e12e2cca584b85329a12e10ca484b8bd29c12e9ce6504b86469812ef016404b8bab9fe2e2fee5f8b857b9be2e11ee4f8b86739de2e2eee578b85bb99e2e15c6478b84319ee2e2e925b8b8fa49ae2efc164b8bb9459ce2ec316538b8b1d98e2e1476438b853d9f62e124e5d8b8fd39b62e19524d8b95f09d62e14d2558b85099962e1252458b86d39e62e6762598b849d9a62e12ee498b85c39c62e192a518bbdbe87f12c3170c0120c5c7c74fd170d872f45c371cdd170e272745c269ced170a132b45c7cd4cd1709b52345c78ccf5171fc52d45d382cd517081d2545c28841c59728b860094a2e18ba628b854a90a2eb6167c8b8b1d9722e1b0e6c8b84d39322e3f8a748b85099522e1c26648b8b4c9122e126a788b8f5a9622e136a688b8f199222e57c2708b855e9422e9016608b974c9022e7df27f0b863397c2e107a6f0b84bb93c2e1676770b8fbe95c2e3cb2670b869d91c2e134a7b0b84c483502b6170c013585c5c4c96170a3b3985c209ca6171fa73185caf8486170a133e85c369cba17093b3685c2e1c9a171f473a85c2f1caa171fc53285c5a648a17480b3c85c25dcb2171e593485c256492170d413885c37d4a2170c0d3085c26248217580b07165f82e2fe25e0b85f89b82e99264e0b86009d82e3e92560bab6a9982e2c76460b84d39e82e14265a0b87099a82e126a4a0b95f09c82ef9ca520b84339882e18ce420b86549f02e12765c0b859d9b02e3d124c0b868e9d02e15f6540b869d9902e19d2440b8b1883502f0175e7339f95602e2fda680bb1c285cb2901708013805df40ca0172b013005c5a0c801739613ff9c34e4bfe7085b37f9c316c9fe70d333bf9c5cccafe7093333f9c5e2c8fe70a4b3df9c2ae4b7e71e7935f9c336497e71f910bc05cfcecde653f399dd98fce3fde43f3861b9f7ce1a2e5df38b779b7ce1be24df384319d7ce8be655f3bcaa997ce11c64a7ca2f9d67ccf3e75d610bdd567ce169269f38b84927ce111271f3bbd0947ce2fc261f3bad1907ce14767ef38b9d97bce152a6ef38b1d93bce3e7676f386c395bce130e30b8b379dc0748de741733d79dc84cb5e77f733579c7dbc95e70c893979c2b8ca5e74ac33179d73cc85e716f13e79d0f74d4f95cf38b899b3ce424a4cf385a49d3ce1b4654f38bdd993ce18f644f39f3a9e3ce2c7658f3865d9a3ce3fc648f38b439c3ce108e50f38fd3983ce2f4e40f3af528abd2fee765732fb9c26d4dee71e3527b9cfc14eee70a7b2bb9c59eccee7163b23b9c24ecf6e70ca72db9c269cd6e70c4725b9c3174e6e7) (ReplayFast.packedGroup 6 0x1edb3bddc7ef4af77173333ddc252c100947bb842e9eeee16265bbb868d9aeee2db64bbb841d9ceee589253bb856e98eee3f2643bb8bce9f6eebd423308aeddc2c4cdb770df326ddc202ceb770d332addc5acccb77085b22ddc376cf37771bb0fc9566ee88d669bb9262926ee5d227324b8ddc2214a377164304e1586ee190a4ca0a0ddc2c4cfd771f932f5dc790cdd7708852d9053aee2e9276bb842e95aee162666bb849991aee16667abb8f9996aee1a666abb8b9992aee116672bb8f5594aee103662bb8b4d90aee10b67cbb8555972ee2fe66cbb84ed932ee3f3a74bb8bce952ee158664bb8ba9912ee3f2678bb850e962ee125268bb8b76922ee3d0670bb852e942ee3c7a60bba0d283832817708013f9dc2174be7717b5379dc7ed41c194f3bac0091c02ee77679b2b9dc3694ce770bd5239dc3354f6771ed52d9dc2994d6771e65259dc3194e6771fa5299dd536cc6771f9d219dc5e74fa77723b2e9dc5bf4da7709c3269dc216cea770a5b2a9dc34ccca7708b3229dc32acf2770dab2c9dd58ecd2770dcf249ddef6ca275713b85768b3a2a2770c5d309dc380c827709033f1dd476cbc771f5f371dc2e3c9c770d973b1dda0941079563b8400998ee10ba463b85869e8eec6d65a3bb81d9a8ee11024a3b8bae87fd2e4777c3b291dc7fdcc4771ecf211ddc0ec1b9d7c3bba1d970ee14326c3b84c7930eee0760b8eba1dde0eca8771ee7321dc5a5c8877703b06cb5e0eea076583b86479a0ee143e483b868f9c0eeb5b643daa81dc24c4c07751db201ddef6cffb74fdb2fedc7d7cdfb70b5f2c5253f6ebbb677dbb9ed95f6eb14a67db84a791f6e14be7ddabdedc335cb7b7173735eddcd0497b7446b065b5cf6e189e53db8bcf98f6e16be43dbaeed9f76e88d665c0aeedd8c84dbb726c926edcc614ebb73bf12aedc270ccbb70d3322edc36ccf3b70c4b2cedc7aacd3b73f5924edd8dace3b776a122355476e176a61db8f479076ecdb60d9ebf6dc78ecbdb70d3b376dc24ec9db70b3b3b6dc7c1cadb70a07209559b6e88d646db84e19eb6ec64265c0ad6dc2004d5b7085d256dd336ce5b75001296ddd2c4c5b765c1216dc2204f9b7095d2e6dc5d74d9b74f312d585336e13fa74db8bfe95daaa9b7085d326dc206c89b70a1b3c6dc386cb1b70d33346dc22cc91b70cb3386dc792ca1b70d1b306dc36ac81b70a9b3fadc596cbeb709c337adc7b0c9eb716fd3badc28f4aeb77b5b33adc2d748eb7636b05015ed6e10025b5b842e9ad6e94b64b5b850c9cd6e1a32535b858c98d6e3dce435b866b9f56e191e5d5b8f479b56e189e4d5b84a79d56e3fee555b8b879956e1a1e455b85fc9e56e1c1e595b8f2a9a56e17b2495b84c29c56efdc2515b851d9856e1a76415b8b1d9f96e16765e5b8bfd9b96e3c8e4e5b8f3d9d96e18ce565b845c9996e7ce2465b95f09e96e1b6a5a5b854a9a96e3d8a4ea4a52dc2174e4b7446b292dc2b74c4b70dbd212dc367cf8b71f5f2e2dc2e3cd8b70d1f262dc32dce8b70b5f2a2dc365cc8b77fe1222dc79bcf0b71eef2c2dc2b8cd0b70c5d242ddfb84e0b70a3b282dc34ecc0b708bb202dc58ecff370b3b2fcdc32ecdf3709a727cdc319cef3717272bcdcaf848c01679bab5591e6ec5367b9b84cf9966ab737080135cdc21749737091939cdc3464a7371ff731cdc2a143c71439b8b459f66e13165d9b86c59b66e1a664d9b84599d66e1966559b86f9936aacb370d9f22cdc7d7cf3370b8f2ccdc363cd3370d1f24cdc32dce3370b5f28cdc365cc3377e9b20cdd54941b9d7e9ba54d97a6e93426e9b854293a6e9536769b978495a6e1a36669b8b8d91a6e1a667a9b845996a6e15e66a9b8bf99a8aa95371639394dc2a14a53724d1391558a6e1002429ba48d9f26e1be65c9b85f99b26e2fe64c9b86999d26e2e66549b84599926e15e6449b8b959e26e3d56589b840d9a26e90ca489b84799c26e3d96509b85559826e3e66409b84a49fc6e3c925f1bb1b59bc6e3f3a4f1b8bce9dc6ed636571ba23599c6e2e1a471b85869ec6e13825b1b855085e02d6370801258dc2174e6370b13298dc3464c6371719218dc3404fa3708812e8dc2574da37175d268dc7fd4ea37090d2a8dc5b34ca3716f5228dcf4a4f23708332c8dc374cd2370b2506845246e1002711b842e9446e8756611bb1b59046eced67e1b850c9786e1a326e1b858c9386e3dce761b866b9586e191e661b8f479186e189e7a1b84a79686e1a026a1b84409286e12ba721b8bae9486ebdd6621bb1f59086eb8367c1bb60d87fdab8370a853b555b06e19ca4c1ba20d9d06ec836541ba6359a8aac837746b05795106e161a781b84869606e2dfa681ba7f59206ed456701b84a49406e3c92601b840d9006e3fe27feb869997fae3c966feb8b659b3aa9fd70af33bf5c5bccafd71ef333f5c34cc8fd717333df5c22ccb7d71f2b35f5c286c97d71f9d39f5c9b24a7d716ed0b7a58fae2e9243eb84949f7ae90ca5deb84b49b7ae1a664deb8f249d7ae195655eb9624997ae2de645eb8f799e7ae3fea59eb8b999a7ae116649eb84869c7ae3e5651eb850d987ae3f3a41eb93649fbae15da16f4af75c5e74ddd72a6b2775c206cedd70a1b2b75c7fc4cdd70d332375c22ccf5d71e4b2d75c5b2cd5d70cab2575c7bcce5d709492975dec94c5d716fd2175c300cf9d71ff72e75dd014d9d77ee12675c78ece9d7093b2a75c311cc9d768eb2275c59c4f1d70d0f2c75c2eb4af4168eb8ba4923ae125270eb9f22943aeb64a60eb8b34903ae2e1e7f6b860297dae1c1e6f6b857193dae3caa776b85ec82692aed716853a3859dae10ba476bb6b59edae88d65b6b8bce9adae2e1a4b6b85869cdae1586536b8f1e979aac6d7080121b5c2174fad717b52eb5c7ed412196d6b842e935ae1626756ba235955ae2e1a656b8586915ae1386796b8561965ae190a696b8f1e925aebcd6716b8fce945aed456616b8546905ae2ea67e6b944b85bcabcd708013735c206c9cd70c1b3b35c286cacd748a53335c34cc8cd717333d35c22ccb4d7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5aa7b9539aa9e3f3a4aa7ad95989eae54f081b2953c306cc54f0a1b2153c246cf94f0d332e53c5cccd94f08b32653c5acce94f09332a53c37ccc94f16db2253c2f2cf14f1ef32c53c2cacd14f65c72453c3694e14f1e492853d4204129160a7847b9029e1bee7f27a59397c9e175a5826b793c21749e4f5d273b93d0c9cae4f0d333393c24cc8e4f0d1b3d93c5b6cb64f0add3593dcc9c964f5d470f3b5cc9e94f65327b49398c9ee64a227ea193c206cfa4f085b26935749eac4e6d27ba93823da9a4f68270fce5d49e14c25527868f9949ed24e4527b5839e49ef6ea59279eb098532d24f08012493c216ce24f0a5b2893c95a4c24f0d332093c22ccfc4f0a012f13c2384dc4f0d1b2713c36acec4f3aa13b9d5589ec04e66278fce9189e2f3a7a27a3a39689ed04e6a27842d9289e14b6722786999489e1166622784999089e1be67c27a79d9709e3de66c2786d29309ec84e742786fb9509ea4f60b5eb213c2eb4884f58273c13d49eccb8d58278bfb96942d04f0b132413c370ce04f09c32813c5d4c968d6027842e9009e10367fc7850d97f1e1c366fc7869993f1e116677c7865995f1e126667c7868d91f1e2db67bc786d596f1e2cb66bc7856e92f1e138673c7863e94f1efb8e63c786fb90f1ebb8e0b5ebee3db71cb38d5dc7b99282c32db8f0a6126e3c2eb4eb8f227f2ae3c3394cb8f7ee122e3c7d7cf38f567b1d825671e2dee69c7853082c32938f080138e3c2174a38f091930e3c3464838f0c8f3f63c313cbd8f08813763c25749d8f175d3b63c29dcad8f178f3363d16148d8f1ff73d63c2984b58f7ee13563c363c958f0a3b3963c34eca58f163b3163c2cec858f16bb3e63c241cb98f1e7b3663c281c998f3e713a63dbc94a98f1f493263c7e74898f47473c63d4d84b18f2c7b3463c7ae4918f0c313863c32a4a18f0aa93063c7a54818f47c33fa3d89ecbe8f165937a3d60049e8f0c6506875dd1e1b125747b6a399d1ef0227d46a3a3cf3fcf68f08ed2da3c370cd68f09c325a3cbbbce68f0b1329a3c7c4cc68f17d321a3c925c2f397d478ffb9751e14c24d4cb6a3c5eb4a48d4d4786009d51e18ba55478f8c9951e1932454784f39e51e2d1e59478b279a51e3f1e494785079c51e101e514784879851e3ea2414785c29f91e14625e47ab0e899c2dc8f08012723c24841ba1764786da9591e3e9266478b899191e186a7a478f4a9691e132a6a4786549291e3ca672478b8e828caa48f6c473123d511c848f0a613e23d28acb88f0c1105f35b11e14c24c47a5159d11e18221ed6aa23da11cc88f50472223c2984f08f4a2b2c23c30443f9d684785309211e94567047860885b3aa08f4f873023c3044808f09cf3fc3d3534bf0f0d9f37c3db81c8f0d4f87aac39de1e14c25787a51599e1e1822080ea3c3c2c4cf70f65ab2dc3c24ccd70f1f3325c3d3aece70f0d3329c3c22ccc70f081b21c3c216cfb0f09db2ec3c7e74db0f57a926c3c370ceb0f1753313d5561e14c26587a5159161e1822798785e79661e18324ffab4c3c2004930f0d3138c3c5cc4a30f09210be85861e10b641878b2d9fa1e1a665e878659883fadd0f0b132743c2daced0f085b2b43d6a1ccd0f0dc32343c23b4f50f0d5306e656a1e10ba6a8785b592a1e2d367287842d94a1e1b8662878f4190a1e2c7a7c878f1e82f32b90f0a493643ce7fc990f0af33a43c5bcca90f1ef33243c27cc890f0d333c43c5cccb10f08b33443c32cc910f0cab3843c37aca10f0d1b3043c7cac810f0a5b3f83c2eac68415f07bf709bc1e11764f07865d9dc1e2e4e570790fc88ea2ce0f37892383dcc94d60d7b07842e96c1e427e0b12b583c22b4960f7e073983ce7fc9c0d5307affd8370ac60f17132183c35e4fa0f0cf92e83c36d4da0f1eb92683c5e0c77317507842e9541e16266507840d9141e1c36790786999641e19666907868d9241e2db671078b2d9441e1b866107909f8270a820f1eb923e15f81e3eda5e07910c8cefadc0f16393c035381e10ba76078bce9581e3f3a660784769181e19da7a07b3159681e58926a0786999281e3d5672078b4d9481e10b6620786e19081e13867c078f419701e55fe6c07852e9301e3c7a74078f6d9501e1c1a64078b999101e155641a4bc03dc8acb00f08ad3403d96ac900f09333803c7ccca00f4ebb3003c34cc800f08b33ffdc206cd1415ffbbc198270adff70c210bac53fee14c277fbbbd095fee147667fb8f1d91fee1a767bfb845d96fee2c766bfb849d92fee167673fb865d94fee2f7663fb85bd90fee134e7dfb8f33977ee184e6dfb8f3d937ee18ce75fb8b93957eeb3f665fbb915917eeb83679fb8faf973eab3f71f4934fdc30bc93f7174f38fddc534a3f70ca930fdc5c2483f70c5d3f7dc2b94bdf72be1377dcbfbc9df70b493b7dcde5cadf7177d337dc2df48df70b2d3d7dc7f3414255afb86d29abee16924afb86f89cbee119e52fb85d298bee199e42fb95f09f3ee12aa2af4ae7dc5bf49d516cfb8574933ee2dd274fb8f74953ee2faa64fb93d8913ee1be678fb8bf9963ee101668fb8699923ee116670fb8b59943ee2d1660fb842d903ee2e367f7b86ed9bdeabef77da904ce5bdeebaf64f7b85e79ddee14c2577bbbd099deeb022477b851d9edee13865b7b86e19adee43624b7b8b1d9cdeef066537b8ba798dee2d76437b8fa79f5ee2f0a5360aebdc9344daf70dc326bdc2984eaf7085d2abdc5ce4caf722cf13f8515ee72d624d0bcbdc5c24eb45597b8f999a5ee2e36517aa4bdc24cce2f70d1b28bdc9344e4f5617b8532905eefd367e7bac00979ee5c926e7b9748893429cf71ead2cdd5d9ee19ca58a4ab3dd29ecccf70cb7233dc367cf4f71f5f2d3dc2e3cd4f70d972c12529ee1b9e727b97249c8aaa4f773252715589ee98f6427b84f69f1ee2f3a5c7b8b759b1ee2e660c1aa63dc99ec5891747b849082742a8f71749323dc217488f70b133c3dc2324b0f747bb343dc34cc90f7081b383dc216ca0f7179d303dcc9c480f70b693fddc2874bf771f9337ddcd5ac9f77) (ReplayFast.packedGroup 6 0x37d92a9bc2ce4ca6f09991e5a514de10ba79378589964de126669378f99924de156671378699944de116661378b59904de14567e3785ed978de13b66e37844d938de106a7637862a958de3f2666378476918de15067a378b61968de19a66a3785218f6e2946f085d391bc2c4ca46f1715311bd3f5c846f09393e1bcdf64b86f0ad9361bc7ccc986f0ab33a1bc22cca86f16b3321bc276c886f089b3c1bc7e4cb06f0add341bc590c906f088333955c0de2d16503786c5980de1a66403786599ff5e12665fd786f99bf5e13e6572aa7ebc3664efaf17b92bebcd1c42d8567d78fa491f5e14f627e0bdebc2d2cb7af16cb22d55af5e2e9a4bd7a86b9b81ae7af1f4929ebc5c4cc7af0a7b21ebc7e9cfbaf31ef06545775e81ae6dd784f49375e2faa75d793d89575e2cee65d7afab9175e9eae33b0bcebc2004b3af1e9934ebc24e493af3cc538ebc5ce4a3af178130ebc7d0483af17413f6bd6a5cbdaf0879376bc31149daf08d9055c5db5e100256d7858999b5e3d3246d7870a9eb5e106a5ad785159ab5e1c564ad784959cb5e1a6652d78b9998b5e116642d784999f35e14965cd786659b35e1ab64cd784c59d35e2e7254d79e629935e2f0244d78fa09e35e2e8258d785629a35e3cf248d786a99c35e110608a2a86bc5d34c1af2dc932d55035e14c27f57a75582e3abeaf0a0f37abda08c9eaf174d05c75dd5e3ea20d78ababc29c4125167578f4c91d5e1c2a7b578b9c96d5e2d166b57996887a2a96af1f4939abc7d44a6af536131abc5aec86af29e13eabc58ecbaaf0d2919305b55e172a4d57846c8b742eaaf0a6139d45555ef60e0dc2b2abc93448aaf0a653cabdfa6cb2af089b34abcda445c914957bf4285e72e2af16bb28abcd384a4ad61578ba69055e18067e5785679795e105e6e578ffb9395e2f9e4e7abb2bc5d34acaf0ae12e0d5995e2ebe46578ba691852f4af16332d2bc7d8c12256a57b75587aba94af08d9392bc2e5449215257862e9895e2d76425784dd9f15e17765c578b1d9b15e16764c57865d9d15e3f4e545785d38aed2c8af0ae3222bc7a24f0af75c505095615e2e926857a5cb9215e18aa7057842a9415e125260578bf99015ebb4a7f97845997e5e3e662e48b7cbc5d249f2f4b973bcbc79a4af2f092933cbc5fcc8f2f44ab3dcbc22ccb72f0b8935cbc7ccc98c94b97aacb9ce5e9a565397becb98e5e3dd64397850d9b2aafb2f0b132ecbc24acdb2f0a1b26cbc20d4eb2f08d306ce5565e1626659785159165e15d67997840d97d42b32f0c0334cbd54943d9d49978f969c65e3d5a5197867b9865ed4a23938a0cbc3854fd2f0c652f4bc2dc4dd2f0835274bc5924ed2f1f952b4bc29541a116697853091a5e175a5cfabd4bc7e543f255a978f4c85d12d52f0a83254bc5c542cf172978b7082c32a52f1f33314bc2acc852f3adf3e4bc22ccb92f16b3280b5b25e2e924c97aa4b824a2e92f747b04005525e64e26497842a9125e10b67897841a9625e1a6668978b8a9225e58922d98b84bc7c24a12f0b093ad15825e42c209c2a04bd96942e257f17842e97c5e16266f17856e93c5e6ad67717ab0a8346aae2f0801338bc216c8e2f0a5b3d8bc34ccb62f08b3358bc24cc962f098b19af5cc5e3e9253178f1d98c5e1a764317849d9f45e16765d17857d9b45e3cf64d1798b8832a2ea2f0c012a8bc3504ca2f75a3228bc78ecf22f0c312c8bc347471b1691786009245e18ba711786069445e101a32e0b08bc2984822f4a2b34d05f85e1112797aaf0bc370cdc2f3d5f270bcfea410b576178b899585e1686661785a89468a8c2f55e73d0bc7cb4b42f1ead350bc2ab4942f46e72c0b5c85e1266521785999885e3e66421786999f05e2e665c1784599b05e14564c17842d9d05e17d654178bf99905e13b6441786e19e05e72de09c2ac0bd7f9c1b9d68178b899205e3ca6701786d198ff2a02f09db300bc226c802f0dc33ff3dec1c13855fe7a4bd9bf9e14ca4fe7acbd9df9ee4f657e7869999f9e116647e785599ef9e14565be7840d9af9e10b64be78bf99cf9e2fd653e784ed98f9e2d6643e786e19f79e13865de7844d9b79ef60e396ea6f3c28acebcf3d0906955579e162665e7a4a69179ec5ce79e7ba839679eb64269e78fce9279e2f3a71e78b769479ec30e61e784e19079e677e7ee78be997b9e175a6ee78fc993b9e13b676e7845995b9e3e6666e7a53d91b9e16be7ae7865b96b9e1b2e6ae786cf92b9e171e72e7868f94b9e3ebe5a50b173d7d9c85cf33093e73c7e74b9cf179d3673cb72499cf50e73a73dc39ca9cf0cb73273c365c89cf0d9f3c73c2e3cb1cf1f5f3473c339491cf0bad2f835c39eccce0dcea873dcc94c1cf62e12073d56d4fecf45a7349357d9e86ce6f67859793d9e171e7767865b99d9aaecf6d4704bb59d9e96ce47678f479ed9ed6ce5b67b6a382bdad6cf436706cf52d9eacce73678f7394d9eecce636786cb90d9ece0e7d67a0b39759ee64a6d6784999359e3e667567a75d9559e1a66656784599159e10367967842d9659e864e696784ed9259e3f3a7167abd49459e1b8661678b81989ea82cf45a73f33d0c9cbccf69273733c34cc9ccf0d1b3dba5d99eda8e0ce6ab33c5e14f4cd6667b93d9199e72926c66bd33c2174b4cf77473533d271c94cf6f273933c2974a4cf60a73133c24c484cf0acd3e33d819cb8cf0d1f36d35b19e92f64c6785329d19eb2f6546786999919e1166446785159e19e10365867842d9a19e13b648678fce9c19e13865067b0bd885bac0cf0b132033d169cff4f73252fd3c24ccdf4f0b3327d3c7cccef4f0ab32bd3d3aeccf4f0d3323d3c5cccf74f08b32dd3c5accd74f081b25d3c216ce74f179b29d3c276cc74f089b21d3c5e74fb4f0dc32ed3de0cc6cf56da785309369e945675a785d69569eee7665a7b0d39169eee2a79a7bf269669e3f3a69a78bce9269eab6a71a7a7159469e56120a5ab0d3c373c834f0b5f3f53d1a9cbd4f0dc33753c216c9d4f56ab3b53c34ccad4f0da53353c24cccb8d46a78ba49ea9e2e06))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5b3e17c370cb85f5e2b04e15b0be10da4394a617c7e5ce85f1eb72a17cc884c85f081b2217c286cf05f091b2c17c34ccd05f08b32417c5acce05f09332817c272cc05f0b2b2017d96ac9d417fcf842e97f3e14866fcf86fc93f3e3df277cf856e95f3e1b3267cf863c91f3e79220938bde7c2174b79f0b1335e7c37cc979f17f339e7c202ca79f0d3331e7c22cc879f16b33ee7c216cbb9f59cf36e7c5c6c9b9f0ddb3ae7c2b64ab9f1f9332e7c2b748b9f16433ce7c220c2d8559cf8b459a73e145649cf842d9c73ece6e0938a8e7db8846a4961cf8f968d492839f08253f67ddb3cbd9f0b4d3767de63c9d9f4617308b5db3e9b1e56cf84af99b3e3ebe46cfb5a79eb3e8c2e5acfb5bb9ab3eb9ee4acf8ba49cb3e137252cf8fa898b3efd1e42cf84649f33e2f2a5ccf85309b33efd464ccfb23b9d33e131654cf85689933e116644cf963d9e33eac3a58cf84959a33e2d7648cf8f5d9c33e1b7650cf841a9833e2c7640cf849d9fd3e3e765f4f850a9bd3e14f64f4f84039dd3e3f4e574f8bbd99d3e13f6474f84b39ed3e168e5b4f95f09293ad69f0a6125a7dfa8ce69f168b29a7c7a2cc69f098b21a7c34ccfa9f17332ea7c22ccda9f178b26a7c5b6cea9f0a4b2aa7c24acca9f764f22a7c2cbcf29f16f72ca7dde84d29f09e124a7c5f84e29f0a3b28a7c34ecc29f163b20a7c2cecfc9f16bb2f27c7becdc9f09072727c281cf355764f85899593e3d32664fb6ab9193e4c0a7a4f855c9693e3f2a6a4fb0dd87e4a949f0b133927c5c4ca49f0db53127d8c1c849f0d953e27c5a64b89f404f3627c7ae4989f1eaf3a27c7de4a89f08d93227c5e0c889f09393c27ca744b09f1e533427c5a2c909f08353827c7b4ca09f0d333027c34546a31404f86009fe3e3e925f8f8b899be3e16aa4f8f8baa9de3e1952578f8f2999e3e3fda478f8bc19ee3e2da65b8f86349ae3e13466ffaa5c7c22d4e71f0ab529c7c28d4c71f0d3521c7c7d94fb1f0b652ec7c2b94db1f498f2cc75363e2e9a758fb5eb9563ecb56658f91039c85a8b1f17410b285e63ea52e65aaacc7c5bdcd31f0a6127555263e8c2e718fbb2b9463e1a9a618f85a69063e811e4af6bf47c5d24bd1f09293747c59c49d1f09153b47d323cad1f71f73347c2e648d1f17993d47c9644b51f0b393547c9244951f168b3947c7a2ca51f1f953147c34cc851f17333e47cef24b91f0bb33647c282c94394c8f85899d23e5c92548f8fb09923e1266448f8f999e23e1a66588f84599a23e1b66488f86059c23e1456508f84ed9823e2ca27b0ea047c7d7cfe1f095f2f87c79bcde1f1eef2787c367cee1f6b772b87d73dcce1f1f512387c2984961d7b0f8fd496c3e106a6b0f8f769ea5a961f17493987dffdca61f0aa93187c24a4861f17953e87c3024ba1f650f3687c32c49a1f0ad13a87cc3a4aa1f6477255b5943e2d76450f8f5d9e43e2c76590f849d9a43e100e490f84939c43e3f4e510f86839843e3d72410f857c9f83eb81e5e0f8b9c9b83e2d164e0f84c59d83e1b16560fb23b9983e1a66460f84599e83e19665a0f8fd99a83e2d964a0f84959c83e13e6520f86e89883e106a420f86249f03e2db258c8ae07c3174d81f17132607c5a64e81f0b992a07c5e64c81f0cf92207c9644f01f0b832c07c5e0cd01f24912407c20f4e01f1e532807c3454c01f0dbd2007c7b4c6ad57ff78ba497fde3e926ff7862e93fde2e2677f7a59b95fde8dee67f78b5d91fde2c767bf7853d96fde100e6bf7849392fde3f4e73f7865494fde3d7263f7853490fde12527df78b38977de122a6df7b8fb937de2d3275f7867c957de170665f78bc1917de107a79f78f29967de128669f78b8e927de16c63ceeb8fbc5ce4a3ef1e8b30fbc262c83ef0d8b3f7bc5cccbdef08b3377bc32cc9def0ccb3b7bc24acadef09f3337bd1da42e8946f78fa49ebde19625af7a9b09abde18622e60a57bdbedce5ef095f297bc79bcc5ef1eef217bc367cf9ef70f72e7bc2cbcd9ef1e99267bdb55ce9ef51772a7bc59c4c9ef0a61227bc2004f1ef17392c7bd9d5cd1ef168b247bd35dc1b1570f78600943de18ba60f78fa8903deae6e7f77a59b97dde3ef26f778b5e93dde3f827777b90e95dde2eb267778fe891dde13f67b77a0898b1eab6ef0d8b0b9c5adde1be64b778bf99cdde1a665377845998dde2d1643778f999f5de6fb25d77972497a8adaef4977362c535de1a6675778659955de2f2265778499915de13e679778bc0965de14120c48b4bbdfb6c92ef0b0538bbc250c147151778400985de1c2a41778f4c9f9dedaae5e77b93b9b9def56e4e77b3ab9d9de2d1656778f45999dec8ee467786999e9de2e665a778fd99a9de17664a77987083742e4ef2e49293bc7d84c4ef0933213bc7cccf8ef0d332e3bc22ccd8ef0db3263bc312ce8ef084b2a3bc294469a164778ba4911de2d16787786c5961de1a6668778659921de1be670778485941de13e660778494901dead6e7fb7860497ede153a1e48b7dbc7d7c9f6f095f3bdbc79bcaf6f1eef33dbc367c8f6f17513ddbdf6dcb76f08d935dbd295c976f6d5739dbc3454a76f490131dbc34cc876f0a6116dd5f6de18ba5db78b899b6de3d5e4db798749d6dedd5655b78b5d996de3d7645b78b1d9e6de127659b78b839a6de124e49b78fd39c6de12ce51b78582986de128641b786a19fade107a5eb78f299bade13464eb78ff693132ed6f096937cb55ade2f2a66b7860487da28d6f3d6904995eade16725ab78b9c9aade3d326722a55bc2364167172b7860094ade128262b7846b90ade151e7cb784c7972de149e6cb786a7932de169e5dd6ba5bc2004a96f0b13325bc2ce4896f17393c5bc7924b16f0af3345bc34cc916f0933385bc242ca16f16db305bc7e4c816f0a553f9bc20d4be6f1f69379bcb81469694f3785a69dcdeaaae3b68ab9bd2cdceead6737841a91cde2e2a4fd6bd9bc2ab4b66f60ab359bdc0dcfa6d4b378fa49ccde120e5337ab0e98cde2c764337861889612fa6f4a372e9bc2004da6f4537269bcb924ea6f) (ReplayFast.packedGroup 6 0x80131efc5d2487bf0b133eefc2ac4bbbf16b136efc26c49bbf1f673aefc235cabbf163732efc2cdc8bbf09b73cefc7edcb3bf09c934efddb7c93bf69ef38efc5e74a3bf1f9d30efc21b483bf08333f6fd5004bdbf0a8d376fd1dbc9dbf20e134c35db7e15d256df84f499b7e1baa46df85ab9eb7e118a5adf85729ab7e10da535ea56fc2004e5bf1749296fc370cc5bf09c3216fd127cf9bf639f2e6fc2ba4d9bf16e9266fc7ba4e9bf09e92a6fc3754c9bf795f226fda4bcf1bf75072c6fca464d1bf0ab1246fc5ac4e1bf09b1286fc7d9cc1bf08d7206fc58dcfebf0b372fafc26dcdebf1fb727afc2d5ceebf0ae52bafc21b4cebf635f23afc346cf6bf0d332dafc232cd6bf095b25afc228ce6bf08c529afde1bc2fad635f842e90d7ef60e7d5f856e9757e2db66d5f8f6d9357e18fa755f86999557e2e66655f8f559157e17d64d1ebcafc2174b2bf0b1334afd9e7c92bf6a5f38afc9ec4a2bf0df330afc2fcc82bf33b13f2fd76ecbcbf0d33372fc5ccc9cbf632f3b2fc2bacacbf081b332fc5e6c8cbf0a5d3d2fc27b4b4bf31e70f215a97e10024a5f8b1b9c97e136e525f8fdb9897e1202425f855b9f17e88be5c5fb1979b17e43624c5f8b6d9d17e1a66545f8b959917e3d5653eea22fc2174f0bf0b132c2fc78f4d0bf0883242fc275ce0bf1785282fd5e7cc0bf0d33202fc5b6cff3f1f932fcfde0ccdf3f1ed327cfc2f5cef3f641f29b055e7e3d56451eb3cfc2c4c8f3f0d1b3dcfc5c6cb73f0d3335cfc22cc973f0aeb39cfc206ca73f09db1cf358e7e677e439fa2cf9f67e1a365d9f8b8d9b67e1a664d9f84599d67e1456559f840d9967e13b6216ea2cfc2174f33f0b132ccfd1a7cd33f1f9324cfc86c4e33f1fd328cfc5f4cc33f0c4320cfdcd1cfd3f2b6f2f4fc5e74dd3f1e3d274fc22cced3f4b752b4fc5aaccd3f0dab305d51a7e2e927a9f8b6d96a7e3db66a9f869992a7e2e66729f857594a7e1036629f85f590a7e2f3a7c9f8fce9727ea65e09ecb64fdb51c993f57673a4fc2bdca93f1677324fc5d5c96cd449f84009e27e2e92589f85899a27e2e2e489f842b9c27e3cae509f87009827e2e02409f85649fc7e1b925f1fbc8f9bc7e3f264f1f8b6d9dc7e3db6571f84ed99c7e1a66471f8b999ec7e11665b1f8b959ac7e3d564b1f840d9cc7e17d6531f8b8d98c7e10ba431faa8f9f47e6ad65d1fa9f79b47e18fa4d1f87069d47e151a5f7aaa8fc2174ca3f1e3d228fc29842e19791f85899647e3da6691f8be99247e1886711f8b219447e102e611fb50f9047e1a367e1f858d9787e1a666e1f8b999387e3d56761f85759587e1036661f85559187e133a7a1f84f69687e151a46eeb50fc2174943f0add390fca464a43f0883310fc2e5c843f17e73e0fc7a14b83f641f360fd507c983f179d3a0fc298496e9541f857494d82c83f1713220fc5aecf03f1ebb2c0fc58ecd03f093b240fc7e9ce03f0967280fc794cc03f0995340b5007e13a67fef843e8d5aabfdf0c110bab5bfbece360800a7f7c59dcefdf0a312bf7c306496ad67ef854b91fbe166e7bef860f96fbe1b3e6bef84e792fbe855673ef860882bdaa7df085d31f7c2b7487df16f53ef7c31f41c195defa1d59b7bec8d6773aa6f7c2c4cebdf1f132af7c5d4ccbdf1e430561517be162679ef8f89967be2fa635a0b4f7c200493df174938f7c5ac4a3df1eb130f7c592416ad41ef84ba83832fddf0d1b2f77c226cdddf0d332777c5acceddf0ab32e9555bbe2e6666ef85f59f6a28ddf1ff507065ebbe10ba5aef8bce9abbe93424aef850d9cbbe15ba52ef845998bbe2cfa2e44a177c7da4f9df09292e77c5bb43f516cef95f098c1a99df08013a77c7db4a9df09753277c7e7489df081b3c77c306cb1df0a1b3477c34cc91df17333877c22cca1df09333077c25ac81df176b3fb7c36acbedf0ccd37b7c27349edf0e0d3bb7c5c34aedf1f4133b7c5c842f01476f84009edbe2e925b6f85589adbe2d624b6f8f589cdbe1362536f8fb398dbe11ae436f8b1b9f5be166e5d6f84db9b5be3f6e4d6fa2b79d5be16ae556f8f56995be14c20a48a2b7c3064f2df526f2cb7c2984d2df77a124b7c3044e2df0a3b28b7c34ecc2df73ed20b7c5b5cfcdf163b2f37c2cecdcdf09072737c791cecdf0ca72b37c269cccdf1e7b2337c319ca75d7a6f86e1969bebc2e6a6f862d929be18a2726f8b9982ecaa4df2b013137c316c84df17333e37c332cb8df0ae53637cf81498df16d73a37d21bca8df786f3237c5f5c88df0e152d4b5e1be1be2586f84319a1be872a45f2a437c5e94e0df08652837c20dcc0df35250beb501be14c27fafbbd097ebe18226faf851d93ebe2dae77af8b1d95ebe2f7667afadd791ebe2fae7baf8bb29aebab75f086538115aebe1be24baf84319cebe872a59f2a9d7c275cc75f7caf21d7c5e14fb5f0ae52ed7caf84db5f38a926d7c7d24eb5f0c5d2ad7c5c4ccb5f0b4322d7d6abcf35f4c592cd7c7b4cd35f1e5324d7c2654e35f0da328d7c36d4c35f0a1320d7c3654fd5f08e32f57c2b8cdd5f0d032757c20dced5f0d832b57c2af4cd5f40a32357c33e4f55f38e105eb56abe2f4a6aaf843292abe106e72af8beb94abe1be262af864a90abe10c65972be57c5d24b95f0b133657c7c4c995f0c833a57c2bb4a95f0dc33257c2e74895f085b3c57c316cb15f0d333457c5ccc915f1fab3857c37aca15f0bb33057c79ac815f1f0d3f97c3874be5f235f3797cbae49e5f08c906285dcbe1906572f857688d7ace5f085b2397c596cf65f0d332d97c32ccd65f0deb2597c34ace65f2e17041a54cbe11927da8b197c7a0c865f421d3e97cbbbcba5f1e9b3697c310cc12d4d2f84009d4be2e92552f8488994be1a220d30a297c2b74f25f08832c97c366472c1692faf1789ec2925f0c853897c2a142e9d512f8476984be19da412f8fc99f8be14aa0928af17c37ccdc5f17f32717c202cec5f0d332b17c22cccc5f16b32317c216cf45f171b2d17c376c9e6d6a2f86cc928be1106722f849c948be2d86622f8b7c831e2845f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd81f580af6061562dd818b58a76063d62ed8184d8ab6063ececd81846ba36062c6ef581859bad606136ed5818fdba56061202e58184e4a96071902c581d640a16061b86f981842dae60618b6d981852da66062cb6e9818699aa6062e66c9818459a26061966f1818b65ac6061bd6d1818665a46063de6e18184c5a86061c36c181ce40a06072d02fe81d940afa0616a6de818462a7a062faeee818fb2aba078d02ce818bcea3a0615d2f68184f4ada06175ad681bc3782d5b2d030b137340c37554d0308d30fce71a0610ba8681d940bea06193aba81b4f7b6a0615ca9a818436baa0614c2aa818b86b2a062e7a8a818b9cbca067c0a16d6d940c7e75a5033fb94940c27a5c50316d55140c5c8d85030b574140c5c95f90317d75e40c2b95b9036c2f041b672077102ec8185768c05b590317036640c320d71018c818589bd2063d56b48186d5b52061a6694818459b92061436a481852db12061b868481f600be2062ea6099cdc40c2c4db103df014c40fc205d103179d5440c7e75910317534440dd1a41b85f081840dac2061836d081870da42061a66e0818b99a82061966c081868da02063e56ff018b2dafc06a7de09c2ef80c2c4d3e030ae97780c27a55e030dd56780c2d5d1e030ae57b80c21b56e0382016b80ea4052e030b137380c316d4e03165b6380c5ccd0e030cb37d80c332d76030e1b6d80c267536030b5339af7ac061626ab01d600b2c062dd28b0184f4bcc061baab3019d0bb4c06100293018ba4b8c061626a3018708b0c06122283018b88bf4062ecebd018b73b74062e2e9d01854bbb40610aead018f2bb34061c028d018473bd40615cab5018436b5406ee5e9501e300b9407bc02a501cc80b14061b5685018459be4061436b901852db6406590e099ccc80c2c4dd20381015480c370d920309c34480c5d4de203099d5880c206da2030c1b4880c34cdc20317335080c346d82031f2b29f76040618b6fe018b99af8063e569c00ef00c21753c0317037700c370d5c030a5b6700c22cd1c03098b7b00c36ad6c030a616b00c5c352c03173d7300c5ce54c033e0506f37180610ba8601864ebe807e402ba018b81b68061b869a01852dba8067f72aa018459b28061a7a8a0186d59147be40382015900c7aada4030dab4900c34cdc40308b35100c37ad84030a5b3f4260806e8d2fc01f600af0061a66dc018b95a70062dea451ef600c37acfd09ac01c600b3006ea0e37b0c600e9005e80346175a00d6005a803494d4a00db27dc80333090fce690061002c4018ba4a10061c02f80186e4ae006dffed8018bcea60061036e801860daa0061436c801870da20061a66f0018b99ac0061166d0018659a40061a36e0018f95a80061b56c0018b2da00061b867fff84e197ffe2e0653eeb7ffddffc9fff31a5040d5dffe162657ff8fce99ffe2ea647ff84699effece5e0dc2adffc5d24d7ff0b1325ffd2b7ce7ff085b29ffc316cc7ff0a5b21ffc596cfbff1e5b2effc34ccdbff173326ffc22ccebff0cb32affc5acccbff1fb322ffc7dccf3ff0df32cffc5e2cd3ff1e4b24ffc2d2ce3ff16cb28ffc32acc3ff1fab20ffc346cfdff16db2f7fc20ecddff0b73277fc5c2cedff0a4b2b7fc332ccdff0bcb237fc79acf5ff16eb2d7fc356cd5ff09b3257fc7bcce5ff098b297fc36acc5ff0d2b217fc386cf9ff09732e7fc7e4cd9ff1ed3267fdf9fce9ff537f2a7fda3fcc9ff179d227fc7e74f1ff09ed2c7fc2b248e0168ff8400923fe10ba70ff84f4943fe4f6260ff8708903fe2ece7f7f8b7397dfe2e2e6f7f854b93dfe10ae777f8f2b95dfe2e02677f847391dfe10da7b7fad2896dfe1bce6b7f853092dfe161a737fb7a982ce2a6ff080131bfc5d2486ff085d3ebfc2ac4baff16b136bfc26c49aff1f673abfc235caaff163732bfc2cdc8aff09b73cbfc7edcb2ff0cc934bfc27b492ff1f9d38bfc3754a2ff76df30bfc228c82ff39f905515f9fe10025e7f8ba49b9fe10ba4e7faf1f9d9fef37e567f8558999fe2d62467f8f589e9fe13625a7f8be49a9fe3ece4a7f846b9c9fe2c6e527f859b989fe136e427f8fdb9f1fe3e025c7fa03f9b1fe2daa4c7fac3f9d1fe1866547f8621991fe15ba447f8ffa9e1fe1aea0e0cac3fc2174d0ff0c9d243fddb7ce0ff1f0d283fc3634c0ff0d3d0451501fe16267fbf8b8997efe2f3a6fbfb4f793efe183a77bf841995efe15ca67bf843691efe106a7bbf8b9296efe142a6bbf841b92efe191273bf857194efe4a1a63bfae7990efe13e27dbf8b78976fe9c7a6dbf8bd1936fe1b4675bf8fe6956fed22e65bf8f29916fe9b46092cbcdfdaf7cb37f080134dfc5d24937f085d38dfc2c4ca37f0e1130dfc2444837f0d113f5fc2c44bd7f1711375fc5d9c9d7f16e73b5fc5c5cad7f0a97335fc215c8d7f1e573d5fc3804b57f1701355fc2b24957f0dc9395fccae4a57f178d315fce264857f176d3e5fc35d4b97f0817365fc2b74997f0c433a5fd04fca97f179d325fd34bc897f08333c5fc20d4b17f0bad345fc2854917f6b3f385fdbcfca17f0a79305fc3854817f0c593f9fc33c4be7f0ae104a45bcfe10ba4f3f844a9dcfe14c2573f858699cfe1292473f8f249ecfe12fa5b3f84a29a46ad67f1f49259fc239ce67f0e09299fc2b94c67f0c19219fde1bcfa7f0a172e9fc3854da7f17e7269fd24fcea7f09172a9fc3224ca7f1e55229fc2784f27f17e12c9fc9b54d27f0d293a8b524fe10ba713f8452944fe3db2613f84be9ca5a827f16d53f1fc327418655e3f84009b8fe2e924e3f842e9d8fe3e06563f8b41998fe15ba463f84519e8fef7be5a3f85409a8fe1c224a3f8bb39c8fe2dce523f8b8b988fe152e423f842b9f0fe3cae5c3f87009b0fe2e024c3f85649d0fe1b92543fb3ef990fe15d2443f84f49e0fe2daa583f86ea9a0fe11ce483f8fb89c0fe15ca503f8436980fe1c12403fbc379ff7e142e5fdf84629bf7e158a4fdf86229df7ed65657df8f6c82292cfbf1f9d23efc2a348a3d7bdf865c96f7ea7be6bdf93d892f7e443273dfa38085e72a7bf) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85d44d0c24cde3431f7358d0c37cda3430b4b48d0c5b2dc3430d1b50d0c20ed83430add40d0c310dfd430c335f50c2b0dbd4345ef4f50c2875dd430b035750c7a6d9d43099b4750c5ccded4308b35b50c5bcdad4309ab4b50c306dcd431f0b5350c2b2d8d4308ab4350c2d6df5431f9d5d50dacadb543bb214d50f0a85d543f2a15550c2ac595431ed74550d0aacbfddf2a1a6a3aca87b942d2a18fb3a4a8617cee2a1a155a8a8618220ce6e150c58dd054316cf7e50d0aad79430c11047b77286cfde9ca1fa50bb286136eaca18fe7b328685568ca18608837dbe943f8a15a50c32d5a9430c194a50da7bdc94342ab5250c5fdd89431e774250c2eb4f249f8a1cc50ae286d3ded8a1860885b5b314308017450c5d25514309296450d0aad11430aa97850c33b5614309a96850c228d21430ac57050c21154143a7216050c280501430b417f90c38257e4317256f90c2eb53e43af217790f3c842fedaf21f390b3c8618228f2184f0bdc86199eb7218fa7b5c863caa9721b84b9d45bce435a510f3b69c861002c7218bc0a1c862deafb218bfa8383376430e116d90c5d9d364316e77590c5c5d56430a976590c215d164308177990c5f9d66430de76990c2e5d26430a317190d4c9546432c7b6190cf884fdc183218589bf487b182bd21da90b748615869d218f41bb4865ddead218f4db34861ba68d218b99bd4861836179cda90c2c4daa43085b4a90c596dca430d335290c32cd8a4316db4290c386df2431f935c90c374c2f39d9218400a64862e92e921842eaa4873f02c921e5e0a24861502f1218708ac4861222d1218b88a44862ecee1218b73a84862e2ec121854ba048610aefe218f2baf8861c02de218b80a78861592ee2186e4ab8876842ce21d310a3887f702f621ec60ad8861386d621842da58861a66e621868db9d034c43085d6310c2c4d0c431f137d10ddcbd7443ca216d10c270d3443087d7510c2b755443efc1058d7288610ba8a21842dbc88618b6b221852db48862cb692218699b88862e66a2218459b08861966822186f5bf0861a36bc218f95b70861b569c21870dbb08615baac218b3eb30861c1a8c218b7abd08611da3016da10c2175a8430b134a10c2975c843ebc15210f008588431f134210c5c0df0430dc35c10c316db043165b4c10c5ccdd0430cb35410c5f6d90430e1b4410e5a05e043ef815810eb005a04309e94810c239dc0430ae55010c21b5bc01c0218589a00875f82ffc184e1aff0613a6dfc18fc9a7f063db6efc18b998d3135f830b1367e0c216d1f830c5b7be0c596d6f830d336be0c5ccd2f830cb373e0c5b6d4f8316eb63e0c386d0f831f937de0c374d7783099d6de0c27b53783177557c07af063e06abc186ba8f57b9783080145e0c5d25e7830b1359e0ef105a7830ab149e0c5ac5c7831eb151e0c26c587830db141e0c7d9dfb8308d75ee0c58ddbb830b374ee0c26dddb831fb756e0c24059b831f0146e0c3325eb8309c95ae0e3505ab830ae94ae0c27a5cb830de952e0c5b558b830dd542e0c2d5df3830ae55ce0ffd05b3839cc14ce0f1b05d383750754e0ca46593831f0344e0c35d5e383085b58e0c316da3830a5b48e0c34cdc383173350e0c22cd838316db40e0c332dfd830c9b5f60c356dbd8309b34f60c36addd831f935760c5c359d830dd34760c5b85ed83099d5b60c7db5ad837a6f4b60d6a5dcd830d995360c2a8c3e79c6c1e560a1b061626fac186e1aeb061386dac18441a6b0613a6eac1bcafaab064f6e5a86e560c2c4d1583085b7960c316d6583165b6960c34cd258317337160c32cd458316db6160c5bad05830e1b7e60c7e4d79830dd36e60cec0c13399cc1842ebb307f702acc1ec60b330613868cc1842dbd30618b6b4c1f460b53061a6694c18b99b93061a36a4c18f95b130615ba84c18b3ebe3061c1ab8c1856685bd3b183085d4c60d007c1625e8c1842eaa30610b6c8c1862da23061a66f0c18b99ac3061a36d0c18665a43061ab6e0c1856ea83062cfac0c1a0f7a0306175a4b5effa0c2c4d7e831f136fa0e32053e83b34177a0c216d5e830a5b67a0c34cd1e8308b37ba0c5b2d6e830d1b6ba0c5d6d2e83098b63a079d0615baa7418b3e9a71b8e83ab4143a0c2985f6830c115da0c5b5db683085d4da0c5c35d683173d0b9c6ad0610bacb41856ea2d063cfaf34186928798b6683085d69a0c2c4d26830dc371a0c270d46830c8361a0c5d4d068317037ea0c21f57a830add6ea0c346d3a830d3376a0c206d5a83a78166a0ff00413398d41842ebd5061626b541eb20b55061b86954184e1b9506677ea54184e9b150610fa8541f4a0be5062e06b9418541b650615ba99419eb090c9bd2830b1354a0c7e4d9283356b44a0c5b6de283088358a0c34cda2835a87234f6450610bae1418589a8507dc82c1418fc9a05066ad6fe418b6daf9063c7ade418699a79063d56170cf720c2c4d5c8317536720e32051c8317037b20c7e756c8339ff78407590616269641842db990614b6a6418b2db19061a6686418459be9061966ba418b6db69063de69a418695ba9061c36aa41b4f7b29062f3a8a418572bc9061ba6b2418fc9b49072d029241841ab890610daa24186cab09067c0a82418530bf10670d616d6de20fa105b883d4414e20c216dd883165b5620c886598830d334620c32cde88358015a20d1c047ca1d441842ea51061b86e44184e1a9106677ec441843ea11072f02f8419984ae1061106d8418541a6106fe2e179cf420c217550830b136420c5ba5108327b17820ceda5608317f36820c202d208309d37020c21f5408308b36020c5acd00833c997fc0c5c6d7f030ddb6fc0cc9241b859f818566a4e03df0308ed24506be0610b6cf81852da3e061a66f7818459ade061956d78186d591bbb2f03494d73c0d185cd93da781842db1e06dd0e878185418370bf703085d5dc0c2c4db7031eab4dc0c36add7030d3355c0c22cd97030d1b45c0c5b6de7030a5b59c0c2b75a70365630fc964e061002e3818ba4a8e061626c381adffa0e063e26) (ReplayFast.packedGroup 6 0xfa9186e1aea4672c2da91852da6a462e7aea918459959a35523085d6548e5c4515230a617948d14bd6523085d6948f2c45252309c37148c31f545230a7d6148e1c44161982919d6f8ac03f923085d5e48c78bdb923f7114e48f8245d9231f775648c2b9599231fad4648cf815e9230acf5a48c881da92397114a48f4245c923d7115248ceb7d89230add4248c370df12309c35c48c31f5b1230a7d4c48e1c45d1230e0d5448c2c3591230a8d4448c831de123099d5848d5bbc1665d091858fa4246159a319ef048c27a5412308356048c28ad0123092b7f88c34cd7e2308b36f88c24cd3e231ef37788c36ad5e2373256788c25251e236fef0f247dc46150ab711aa9282b3bae233adf148c65c461136e711bf77a9c462d66452ae388c228c118987118f55bec462f56bb118699b6c462d669b118499bac461716ab11906382ce39623085b4588d44ac5d6df311842eacc47b242d3118f82a4c46110ae3118642a8c46150ac3118b42a0c463faafd11856aaf44613aadd11cdf0a744614baed11861eab4472a22cd118b8ba34462c6ef5118b67ad4461822d511f7f0823db2a23fc117288c379d4a2316d76288c273d0a230c2f7c88c2f9d72231fcf6c88c7b5d3223080f7488d24bd522389116488fbf843ced8911862ebc44615cab111860cb44463f5a91118530b8446ef42a1118bf0b0446147681118f1dbf8461a76be11845db7846e7da9e118b1dbb8461276ae11859db384619768e11841ebd8462f76b61185bdb5846134e96118f33b9846184ea6118633b184611c6861195f0be8461426ba11d508b6846179e9a11a0fdba846e29a7e16d508c5c4d94230d754508cc065e423170d5908c7aada4230da34908c34cdc4231e535108c2e6d842316db4108c7b4c8375fc118608af0472822dc11da08a70471822ec11f7f0ab04615eecc118babb1043182317677a08c2a5d8821b4118558b5046166ec410ca08c5b9dc82308d75208fbf842cedc4118672a10477fc2f811cc08ae0462feed811867399493302388117408fbf8550230e116408c795cca4988118400bc0463e02b011b4f7b404615e6901184f9b80461a66a0118659b004614c280118655bff8617567b24dff0c215dbfc309b74ff0c37dddfc3a9e157f0c34cd9fc3081b47f0c216defc31f9d5bf0e9f85afc331194bf0ddcedcfc34ebb399269f861626c7e18f89a1f869bdefbe1e6f0aef862f36dbe194d29cc9337c30b1375f0ee38557c31f1365f0fc78517c3a3e179f0c384567c3176769f0c5b9d27c31717487078f863f5a2bf8d1f0c298587c3bde141f0c5b5dfbc3d9e16e706f7861822dde1fcf0a77879bc2ede18babab78619ced4e0e6f0c20051bc317497af0f67856bc31eb16af0c27252bc369ef72f0ca9ad4bc30e1d62f0c2bcd0bc30d3306f57e7862c6eb9e1847bb6786bbde99e1d4f0ba786ab563874d4f0c24cd93c30df344f0dcc94bbddf1e18400ac7862e92d1e1842ea478615dae1e19a74a87861906c1e18fcea07861036fee1860dafb861436dee18699a7b862e66eee18459abb861266cee185a5a3b862d96f6e1868dadb861766d6e18b85a5b861996e6e18f35a9b861ab6c6e18beda1b861b56fae1856eaeb866572dae18669a6b8618faeae1843eaab8614facae18586a2b861c1af2e1a0f7acb8661a2d2e185baa4b862d46e2e18628a8b861992c2e1991ca0b862f02fce18622af3861a4208a4ee70c273d39c30be77670c7b5d59c3080f6670c2f3d19c31e777a70d24bd69c3781d0fa775386182294e18f7bb93861beea4e1857bb13861aee84e184bbbe3862cee9320dc70f2185b1c39c614c70fed85d1c3f0e15470c5c5d91c316374470e1d8411edf0e1c070ac3861c22d0e18b73a4386152ee0e1842ba83863caec0e1aa928379b01c3df617fb0c5b5d7ec387610f3b77d87eec29f618fb3bbd8611aeaf61859bb3d86136e8f618fdb95493eec387615bb0c37ddaec30af74bb0c339dcec317f753b0c2eb58ec316772d2861d8768c20b12fdb0c362576c367876db0dc11d36c30c1975b0e2d8556c30c1165b0c379de6c18b6186088273be6c31f4959b0c3045a6c3f56149b0c5b5dc6c30be751b0c7f3d86c3492f41b0c34a5fac30aa95eb0c7a55bac34cef4eb0fa585dac32c4956b0c9b559ac30d3346b0c5db45775f5618600ad5861822d56184f0a55862fc2e56185f3a95863f9ec5618fa7a1586eb46f96186a0ae586fc2ed9618518a658616aa7316f4b0c200552c3174964b0c217512c30b1378b0c5e7562c349a168b0c206d22c30c1b70b0c286d42c30e1b60b0c2b7502c30d337f30c5ccd7cc308b36f30c32cd3cc31fb37730c37cd5cc3090b6730c2d2d1cc316db7b30c20ed6cc30b736b30c282d2cc3170b7330c332d4cc30d5b6330c26cd0cc30dab7d30c596d74c31f936d30dacad34c308a37530c310d54c30c336530c2b0d14c30a637930c59f564c37aef6930c7a3524c30c457130c2c3544c30b756130c7d1504c316e17e30db91d78c308f16e30c348485dd9c618558bb1862eceac618f6bb318618228c618589bd1862eaeb461fc30b5186e64a94618f99b91869d76a4618459b11865d7e846184ed8cac3f0c3085d5c30ddcedb0c35def4c30cbafdd0c30c7d5430cc9fc1be5c861842ea21861626f061c190ac1879b42d061842da418618b6e061852da81862cb6c0618699a01862e66ffa18459afe861966dfa18499a7e863ee6efa186f9abe861696cfa18b65a3e861a36f7a18b6dade862e16d7a18665a5e863e56e7a186ada9e863de6c7a186d5a1e861c36fba1856eaee863f26dba1b595a6e863f3aeba18bceaae86143acba1dd90a2e878542f3a1d550ace861802d3a1862ea4e876542e3a18f8ca8e861132c3a1864ca0e8613cefda1846baf6862c9edda18507a76863f1eeda18487ab68685564feee6d0c21751b430b137ad0ee6856b43356b6ad0c7e4d2b432eef72d0c5b6d4b430ac362d0c34cd0b430c7d7cd0c7aacd38db9a1e4d0b66861a6699a1840dba6862d36a9a1a2f785e739343))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e97258c7ba5496309e96258f5cc5096342117c58d88441251b8b18ba4b62c63f3a98b18bceba2c79a62a8b18676b22c63eda88b18476bc2c6e942b0b19ab5b42c6143a90b1eb98b82c70162a0b1854bb02c6166e0928c058c5d25fe63cf315f98c24a5be630e114f98c5d9dde6308575798c795d4e61cf318558a3cc63ecef73184dbadcc63f6ea730eb98c5d252e630de77398c5b5c1251a7318400b1cc62e9287318530becc6b9f6bb31c598b6cc612529b318b58bacc63d62ab318524b2cc63f5a0b56c598c2005e66317495998c2a05a66309114998c2c45c6630e015198c5c05866342114198d065dfa631ff55e98c3165ba63090d4e98c21e5da6316cd5698c7b541291cd31cb18a34c76462f5318ba4ad4c63e92d531f298a54c619929930f298c2c4d4a6309ed6298c7c4d0a6317497c98c7d2572630e1d6c98c272532634e7b7498c2eb55263e1316498c22a5126308977898c24dd62630e1f6898c7a7d22634e910b67784c731a2a131fb18b04c7fc62813186ab9d55bfc63ee315f18c279dbc63164f4f18d3a44101dee31e718ab8c719421fcee718ed8c51c63d6317b18d7fbc3dadb631d15082f9bac633f3f7390658c61002e6318ba4a98c62ddac6318576a18c65d7efa319ab5ae8c63d86da31850ea68c6151aea31d918aa8c61252ca318f80a28c63feaf23185308243364630e116918c5d9d246316e77118c5c5d44630a976118c215d04631e577e18dd9ec1bcdbc318400b70c62e929c31d7c8bb0c61b4aac3185eab30c62faa8c31866abd0c63daab431f8e8b50c6150294318708b90c61222a4318588b10c6185284318514be0c62eceb8318b73b60c62e2e9831854bba0c610aea8318f2bb20c61c0288318b80bc0c61592b03186e4a00c3a0630a654818c2195c06308e75018c285d80630c193c37600c614c2ffd1cfe8aff479fa2dfd19188bbf433fa3c69177e8c5f9d5fa3b5d1607073f473ba28fd1842dbdf4618b6b7d1852db5f462cb697d18699b9f462e66a7d18459b1f46196687d18fb9bef463e56bbd186d5b6f461c369bd18b86baf463f3aabd18b7ab2f462d9a8bd1dee8bcf4611ceb3d1a108b4f463f5a93d1860cb8f461bcea3d18bd2b0f4610ca83d1848bbf7466a4a0a16dee8c7e95bba30d092e43677461626edd186e1ab7461386cdd1ece8a3747b9a2f5d19cffb2b436ba30a656ae8c5e952ba3086572e8c239d4ba3091762e8c285d0ba377a17ce8c21b573a30c19295776746162699d1d568ba7462ea6a9d18fceb2746143689d199b0bc203e3a3080158e8c5d25a3a3acd148e8c2ac5c3a316b150e8c7ac583a31fc940e8c20a5fda31f675f68c235dbda316374f68c2cdddda309b75768c7edd9da309014768c2725eda386d15b68c2d5dada3e6d14b68c2985e5a1e6d1852da9b461166c6d18f79995bb0da3ead17d68c5e9575a308656d68c20dd35a36c2f0beb7ab4715a216d6d568d9e7cb8bdcad18ba987e7315a3086d1f027cb4610bab2d18589b4b461b8692d184e1b8b46677ea2d1f720b0b47b9a282d1852ebf346ee2abcd19c8ca4503b9a3085d4e68d6455d9a3fb8126806b34610baccd1c528a3347b1a2f4d19910ad346a656d4d1850da53461c36e4d18459a93461966c4d186d5a13462cb6f8d184e1ae34618fa69c6ec68c2985d1a198d1c5b082bdbd1a3d7515468f434591a397814468dd41de1a31f9d5868e41442f39d0d18ba4a434610bae0d18589a83462d92c0d185e4a03461526ff5184c9afd47b6a2df5186e1a7d461386ef51f1a8abd47daa2cf51b7aca3d461a66f7518f55add4610362f64eba8c5d252ea30b1373a8e55454ea316c963a8c2f250ea30a937da8c264d76a3f3516da8c216d36a3165b75a8c34cd56a30cb365a8c37ad16a30e1b1c087cd4610bab35184e1b4d4656029351f6a8b8d462f3aa351840db0d46143683518699bf5461166bd51868db75461b569d51a68082b73daa321a556a8c34cd9aa31eab46a8c2badeaa3081b5aa8c7e75aaa37a7504f6655461626e55196e4a95467efec5519984a15463f3af9518bceae54792a2d95186e1a6546ab6ae9518ba9aa546e2aa662ae4a8c200512a3085d78a8c2c4d62a3085b68a8c316d22a30a5b70a8cf3fd42a30d3360a8c5ccd02a308b37f28c7ecd7ca3178b6f28c792d3ca30d1b7728dc4ed5ca30a4b6728c7cad1ca30dab7b28c2b756ca3a7216b28c2c352ca3170d7328c31f54ca3097d6328c5fd50ca30dc17d28c5b0574a31e796d28c21e534a317537528c2ae554a3547b6528c274410098a518ba4bc94610bab2518589b494614c29251bb8ab89466442a2518fceb09462f3a8251fc28bf1461106bc51e348b71461b869c5185f2bb14610b6ac51862db314614b68c5198bfbd1461a66b4518b99b514611669451b89db91461766a4518525b11461b568451e02885c33f0a317495c28c2175b0a30b134c28e4145d0a30bc95428c264d90a374694428c370de0a31e3d5828c5c35a0a331a50f5564146d60ee051efc8a81461a66614ce028c5cf500a308f57fc8c79e57f230ba9052877e46e2769780cfc8c5e95df23086526176be462e92cf91842ea3e461626f7918b71ade47e322d7918536a5e462cdae7918fcba9e463d6ec7918649a1e463d26fb9184ceaee461036db91860da6e461436eb91870daae461a66cb918b99a2e461166f3918659ace461266d391868da4e461736e3918f4da8e463de6c39186d5a0e462cb6fd91ccc8af646110add918642a7646150aed918feaab6462f9ecd91f2c8a364614baf5918530ad64610bad5918b86a56463c7a65eef2c8c21754b230add62c8c29850b230c117cc8c2c35732309f76cc8c31f484d59991842eba6461386a9918530b2646161a8991bb8a88483e323174958c8c2c4da323f31148c8c5b95c3231ee550c8c279583230be540c8c2c5dfd231f175f48c28ddbd231e374f48c2a3ddd230c1f5748c7c7d9d230a9f4748c5b25ed230bc95b48ff245ad230c854b48f8245cd23aa915348dba44159dc691842ea1a461106) (ReplayFast.packedGroup 6 0xcb098fe7a0c2316130b5f59847cc261806bc30d984d5495a61383094984c7b3dc6130a855184c267d8613a509058960c279a12fd09de18af4262dfadd09a73da74261806ed098f3bab4263f5a3f3ee684fd4251a130a8506e77d42614c2b50986e7b5426e4569509c004b9426dc425cfad284d665d8a1340bb4284c7aadf2130dab5c84c34cdb21308b34c84c5b6dd2130a1b5484c296d9213179d4484c7e75e2130dc35884c270da21317d31494644261002e109842ea84261702c109850ca04261232fe09868caf8263dcede098faba782619aeee098647ab8263d1ece098627a3826129ef609eb04ad826150aaa08eb04fa8252c131f2d7304fe8254c131ff76304c29850c135cfb39157e8273412ba09853bb68263d5a0d8ecd04c2395c7c1ea09e104aa826aa4a1ff6e504c28ed141308bb7904c58ed64130cbb6904c269d241317277104c87e544130bad10ec708262c7282098542bf027b812bc098ba68363bb813c4094e04c29ddd813e4095604c3695981317a54604c2195e813170f5a04c343da8130c194a04c7eb46a49e409e004a902618060d8ee204c299508130a617c04d0e6cb735b809870ab60263d329809eff8821e3d0130d1b5404c5c6d90130d334404c22cde0130c4b5804c28ada013084b4804c276cec9de009840da8027a3e27506e004d253412718009b2ab9185bffe309b55ff8df8ac7ce1dff18625a7fc61496eff18699abfc62e66cff1868da3fc62db6f7f1862d88dc36fe317f36bf8d15ec676197f18589b9fc797e2a7f1868db1fc6163687f18b8dbefc61a66bbf18b99b6fc611669bf18625bafc61296abf184edb09c397e30b1345f8c9345e7e3edf159f8c2355a7e30c5549f8f77c5c7e30a8351f8c220d87e31f9341f8cd5adfbe31edb5ef8cd445a0e1ddf18b3ca77c662c2a770f6f8c21755be3ffb166f8c2b751be3e0717af8c312d6be30a4b6af8c34cd2be3173372f8c5b6d4be30e2b62f8c316d61e185f18556be7c69956b9f1c038b67c6116699f18bf9ba7c61856a9f18bf5b27c613b689f1f438bc7c7bce2b1f1fe38af1c3a3e33d611268647c61506e1f1a650a87c62cf2c1f184cc8294303e30a653d9b7fbc610babef1841ab7bc649229ef18515bbbc61c56aef18495b3bc61a568ef1856cbdbc61a66b6f18b99b5bc6116696f18659b9bc61a36a6f18525b1bc6131686f18b2db61c3f5e30b135d78c7e4db5e316db4d78c276dd5e30d335578c22cd95e3168b4578c312de5e3085b5978c5c6da5e36a2f4978e9dc5c5e30b135178c335585e308554178c3155f9e31f935e78cd5adb9e316db4e78c7b6dd9e30ad95678c34cd99e317334678c5a2de9e308735a78c252da9e309394a78c2ce5c9e30db95278dd25da0e1c4f18b89a13c614f6f8f186bdae3c62c76d8f1865da63c6134e88f0f478c2ab551e3089b6478da55dcb6188f18b33bc3c657c2d1b0d878c2175a1e30b134878c20d5c1e3ffb15078c5c54ab9dc0f18ba4a03c61c2aff718f4cafdc7d8e2df71b6aba7dc6edaeef71842aabdc618aacf71e3b8a3dc74ee2f7718541addc6d9d2d7718b38a5dc61092e771aed2824a34ee37fcf0b6171dc614b68771ab8bbedc61166bb718fb0880f3b6e308014db8c5d25d6e30b1355b8c32e596e3ad7145b8c20d5e6e3085559b8c3155a6e3092949b8c7e4dc6e3167151b8c7bb586e3887141b8c7ea5fae309f35eb8c5945bae30cb34eb8c7d85dae30ac12dbb6b5c62e92cd718589a35c61a2af571848aad5c63f26d5718494a55c67132e571850ea95c62cd2c571b1cba15c6e06ef97185b8ae5c6e96ed971e038a65c68d6e2e48f4b8c5e54fd1da9718589b25c61c2a89718f4cbc5c6ec9eb171923cb45c6106a9171a650b85c610f2a171ef38b05c63f268171aa00bf9c610660d9cdf38c2b042ca1de718ba4a79c61626ee71f438ab9c61b3ace718419a39c62ed21654fb38c5d256ce34a576b38c2e552ce308d97338c5c554ce30b156338def3d0ce359cf7d38c24a574e30d336d38c3024f7ad9a718ba4ba9c61626aa718b8ab29c6162a8a718fc9bc9c61252b271850e9615ba4e3bc714938c3675c4e323511268689c61c2a79d6e138ce26504e36a970fc97f1c63f2a2e16de38c27a5b8e380714e38ce5441b39ec71868dab1c62e36cc718f8da31c61136f4718699ad1c61166d4718659a51c62d66e4718b45a91c61896c4718465a11c61096f8718fa5ae1c6156679d6ec38da8bc15b9987198cf878bbd0e317495438d44bc1625c871a4dc82b7310e308017838c7ea560e3458f04a4741c614869071856c85fe3c0e30d995038c220c14f1c07184f48592300e31f3332957fec615b2bfb18521b7ec65ca259cecfd8ce7bc18b9efb1864a879bb5f630c1f575873ec62e268fb18f29bdec6e7ae3a34dbd8c2e55af632615364b65ec63e5a5a50f3d8c32a54f637e1763d8c34750f630b5511777eec63d5a9bb0ddd8c7cb5b7636e214dd8ef0c5d76316fd55d8c27f5976317fd45d8c9315e7630d1b59d8c2c6da763171b49d8c34cdc763173351d8c22cd87630af341d8c2c2dfb630c4b5ed8c28adbb631eab4ed8c2baddb63081b56d8c216d9b6308f346d8c2aadeb630beb5ad8c5fcd6961d5b1841aa56c63df20c78f2d8c346d4b63171b62d8c226d0b630d337cd8c22cd736316b36cd8c2bcd336317f374d8c2acc9001a9b18400b26c62e9289b18499bc6c61be6b1b1abab85e03a36335910609646c62f2a0928f0d8c37cd436317f360d8c202d03630d337f58c22cd7d6316b36f58c216d3d63171b7758c376c802daeb18ba4b3ac616268eb18b72bdac63e2eb6b18447b5ac6151e96b1840fb9ac6193ea6b1854fb1ac6179286b184c9beac6c256bab18672b6ac765629ab18b7ebaac6123eaab1de18b2ac63e5a8ab18f56bcac67c0a1f76d958c247da56382b14958c7cb5c5631ead5158c86a5856339390fbb60ac77862fcb19262af2c61a36dcb1858da72c61a66ecb18b99ab2c61036ccb185f5a32c614c2f4b1b0888e043696317496a58ee2c52963)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9298b1cb44a39253084f4494c2e7de2537a915894efd2413edd1298fc2a44a77452e129c094a84a63c6ec1298f8fabec3025308017f14e38a57c5316816f14c7a053c539bb17714c22155c530c856714c298530518e29c884bd8a7ac52b62985daaa8a3ac53bc314b14e6ec5cc5309fd5314c5ff58c530bd54314e1225f4535aa105ab6e8a63d5ada298673a68a62feeea29857badc23545316976514c5cdd1453179f7914c297caa49b229de64b48a62e9a9229fa14b88a73052a229850cb08a62dce8229846bbf0a6151ebc2984c7b70a6149e9c2986a7bb0a6101eac29c244b30a618228c298f56859dbe85316e55a14c5c5da85316374a14c323dc8530a1f5214c227d8853169f4214c5b3df05384895c14c3045b0531ead047b660a72b92e82986f0aa0a63fc2c8298608a20a7cf92f029c814ac0a62cbed02986efaaf232053efc97014c2ed540530a976014c2cdd00531e8f7fe4c307d7f931f9f6fe4c2bdd3f931ead60447bf275792afc98636b3f2610ae8fc984dbbdf26189eb7c98f8fb5f262f3e97c9c1e4837dbcf930e1153e4c7d9d8f931ee743e4c7c5df79316975de4c315db79309574de4c339dd7931ead42446af27bb92cbc9fee4a2f261562f3c98bb3acf2619aed3c98f1ba4f262e6ee3c986dba8f2610eec3c98baba0f263d5abf08fee4c30057b93ca0906a07772617869dc98f2bbb7263f6eadc984a7b3726153e8dc9852fbd72613beb5c98bfbb57263d5adf08cae4c5c4dcb9309cf52e4c7b3d8b931ff742e4c30bdf39316d75ce4c379db39317cf4ce4c7d3dd393174f54e4c2f9d9393082f44e4c7b5de3931fcf58e4c2b3da393830948e4c7cb5c3931ead50e4c79dd83930ae540e4c3065fd933f3f5f64dde85bd9373ed4f64c28eddd931e3b5764c34ed9d93163b4764c24eded930b3b5b64c791dad9309a74b64c799dcd931f075364c79ed8d930c674364caf85f5938ac95d64c238db5930a134d64c368dd5931e535564c5d55959329974fd862b263e92f2c9862eacb26107ad2c9907ca4b262f46e2c9845ea8b26132ac2c98b69a0b261b6afcc98bf68a3837993175f6e64c373d39930c017664c367d59930de16664c7f8519930cb77a64c2e3d699309976a64c357d29930d1f7264c365d49931f5f6264c247d09930b5f7c64c22dd71930b2f6c64c363d31930d417464c28ed51930d3b6464c58ed11930b3b7864c5aed61931e7b6864cf9c52193a0c97064e5ec59e11a0c985a6b032661d280c9963d8257bfe9376577dd86fd263d5abc30efa4c253dac119f498456bcc23de931f4957a4c233d9e930ba547a4c333dee930ae35ba4c3225ae937ce54ba4d2b0dce930ca953a4c5bc4b9e5c7498456a1d269d569bb0fda4fad2576939b496da4ead2566119b498ba68267bd693499704cf6ad261002cb498574a2d262dd2f3498f74acd2613d2d34986f4a4d262daae34986eaa8d262faac349f6a4a0d261a6efd498580af5261902dd49867ba752614c229c0f6a4c7d255a93171366a4ee6251a9316397aa4f79256a9382496aa4c7f952a930c1572a4c58dd4a9327b162a4c37cd0a9317f37ca4c202d7293b7f16ca4c34cd329308b374a4c5acd5293092f64a4c216d1293171b78a4c376d6293178568a4c93452293692f70a4ceda54293530760a4c5c7d029308437f24c5abd7c930a313219779263e929e498b89bb9263cdaae4985b6b3926136e8e4993d8bd9261be6b6498bf9b592610169649dbf8b99261a66a6498459b19262d6686498f97be92610b6ba498b8db69261bb69a498bc2ba92649a2aa49b497b29261b868a49a983bc92619beb2498581b49261b5e92498466b89263ea2a2498626b09264ace5360c124f5125f8930d575e24c7eddb8930c774e24c5fddd89327b15624c5fcd989308b34624c5c6de89324d15a24da4bcd9f5d449cc24a51264f62e44986f9a91262fe6c4498699a11261166f8498b45ae12610b6d8498b8d975eb309308017424c5d2550930ab16424c5ac5109309b17824c7d9d609309016824c2d5d209316e37024c2b95409308b76024dbf850093f3097fc4c22b57f131f2d6fc4c5a753f13786f77c4c5f5d5f130a6167c4c5f851f1377a17bc4dc08d6f130a3b6bc4c78ed2f130d3b73c4c22ed4f1309d763c4c58ed0f13093b7dc4c2ced77130cbb6dc4dcfb5371317bb75c4c2ded571309a765c4c799d17130c2779c4c319d6713938969c4e6844156d93898589b8e27eb12a389842db0e2618b68389a071bf6261a66bd898b99b76263f569d898b6dbb6261766ad898f86b36263f268d8986289dcbbeb130dc35ac4ca465ab130c834ac4e1625cb130d3352c4c346d8b1316db200b616261196f98984adb1c43731399896cc4d88442dad998993d8ba6262fe6a9898459b26262e368989d8c4bc627794216ced8c4eb8c5a313e18934d064626ca4a0dcef0c4e6ec5431324c560c4c7cb50313692f7f44fba257d130ce76f44c5d5d3d1317f773907ba26e88eae898608b3a2617ce6cfac744c2ed5ed130b375b44eaa25ad1309e94b44c5f55cd1327b15344c37cd8d1317f34344c34cdf51308b35d44c5a2db513085b4d44c5c6dd5135d7b4c686aa27e512ca8986cfa2a2614c25c1af944e2d8565130af76944d185d25134e7b06cf78a273762a28985f3b0a26185e828984e7bf2263daebc898fe7bd423b913cc894e44c5b3dd9130a615644d3aac1a3dcc898b1ca322737620d1efa44c32dd69130d9f47847522614c29489d244b9226feae080ed244c58e589139bb105c761226150af889d444ae226101ed88985c7a62261822e889e444859db511387094444722269cf6bc30c444c2985e11397095844f0225a113bf094844c339dc113773b5044f1c241b2dc089857ba02261b3eff09a235af0c37e13eb096f84fdc253e13773b7784c230d5e13bc316784c32dd1e131f5f45847dc262feeb7098babb5c261bee5524cb84c23ddce13773b5384c347d8e1308c35e1861c261b12fb09ae23aec2731a2db09b823a6c261822eb098617aac263dae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe219bc37a8866142ec219dc04a08662fcefc198bf0af06613c2dc19bbd0a70661476ec19869dab0662c76cc19859da30662d76f41985bdad0663df6d4198483a50663cf6e4198503beba348336fe145f47106610ba84198589be0663ebab819846eb6066178698198b2bba0662f6ea81986aeb20662d26881985fbbc0666d02b01985f9b40662fe690198b99b80661166a0198bcdb00663e6680198572bffa62ebebfe98ba6b7fa6ec229fe9b7f0bbfa6418eafe99ac6b3fa6f0de176ec7f4c37cdefd317f35bf4dbf85afd30d334bf4c22cdcfd3168b53f4c7ccd8fd3171b64f461fa6dfc2fbe9ddd4aefa757d2dbe9a208a6fa75692ebe98ba6a97a357d31e5765f4cfcfc11cd8be98400bcfa7c7d2b3e984c0b4fa7569293e98ba6822dbc7d3174951f4c217587d3092941f4c37cdfbd317f35ef4c34cdbbd308b34ef4c5a2ddbd31f3356f4c5c6d9bd3b5e946f4c3375ebd39b4955a46d7a78bd2d5e9a208a57a75692e5e98ba69a6834bd31f5f48c4717a6100285e9842ebe7a733d2b9e9848cb67a61a320938ccf4ead25d3d3174d54f4c5bdd93d30a6144f4c2785e3d377a158f4c2ce5a3d3173948f4c28edc3d31f5950f4e93a583d3163b40f4c7abdfdd330e95f74c5aedbdd30d854f74d4d85ddd37edb5774dbaad9dd30b5517c863ba6152ef6e98f47adba6183ed6e98fcfa5ba62cbee6e9e374a9ba63faade68e374fb5a5bcd186e98bc28b1ebf5d31f495d74c5e15b5d31f514d74cb1edd5d379ab5574c30c595d39969065462ba61a3af2e98618acba63d12514ce974dbaad25d30d857174c28c545d32f916174c347505d30b557e74e1ec579d31e8934bb773a62e929ce98494bb3a771d2ace98f24b33a615e68ce984f9bd3a61a66b4e98659b53a61b1694e9f474b93a62e2a91f0d274c200589d3085d4274c3365f1d30ad964386e3a6ed6e1748ec74c2bcd31d309690f247a3a6589274b6d474c217591d381f14474c3665e1d385f15874c2b75a1d308354874c29f5c1d317b90b61683a77ce20800e074c200501d36b777fb4dfa8d7ed3168b6fb4c7a2d3ed3098b77b4c362d5ed30d3367b4c5ccd1ed308b37bb4c32cd6ed309336bb4c5e2d2ed316cb73b4c5b6d4ed30a4b63b4c24ad0ed309f37db4dd93d76d37e8f6db4fa5c536d30c0975b4c20d556d30c4965b4c25c516d3094579b4c5e0566d316d9069274da7cf621f48c9b4c2915c6d363610b2268da62dcec369846ba0da6131efd69fab4af5a681ae080eeeb4c2e3d3ad30c03395b7b5a63e0aad698442b35a6190a8d698542b95a3ead30b8f5ab4c5d35aad30c114f94655a6b88e9f28f2b4c29856451a56985afa46238ad30d1f42b4e6ea5f2d3174d7fa46e5a720d2d969855caa5c332d30bed2bc97a5a63c8aa969edb8b25a6839e89698f57bc5a63ddeb1698baab45a61a8691698fb19d91bc2d3d32950b4c365d82d3099740b4c22dde911fe69855baf9a7c012456eef34c367d3cd3174d47447b9a61952ae6985f6922cb9cd317494734e01c5ecd308b35b34c5fcdacd3164b4b34c24adccd30a5b5334c276d8cd31fdb4334e69c5f4d3fef15d34c2155b4d30c554d34febc5d4d309295534c7bb594d30a834534c334de4d3672b5934e9dc5a4d3d5b14934c346dc4d30d995134c34cd84d3095b0b51609a615c67732fe34c21859f61bc69862eb71a616869c6984dabb1a62e6aac699f38b31a7ffe28c69853dbd1a63cf6b46986bdb51a62c769469859db91a61976a46986c3b11a6194e846984d3be1a63cceb8698f43b61a62cce98698509ba1a616faa8698681b21a6157a8869845ebc1a6e372b069b78eb41a63ec61644c834c3855c0d376d75034fb1c580d30c554034febc5ff530a835fd4e9dc5bf53085b4fd4c316ddf530a5b57d4c34cd9f53173347d4c22cdef5309335bd4c5e2daf530b4b4bd4c292dcf530ccb53d4c262d44e1c7a98ba6a7d230f530ae77dd4c223d2211bba98672b6ea615ca1e76cdd4c23ddd7530d1f55d4e2ea597530a85382362ea614c2f3a9a7559c11b67530d8969d4f66a527530a8571d4e0ea547530a1f61d4dd95c1a3d83a9cf94bf6a6133ebda9c004b76a68c2e9da99268bb6a63e5aada98b7eb36a611368da98b59bd6a61566b5a99724b56a71d1295a98b89b96a70b52a5a98529b16a61aae5be0c2d4c32ddf3530d975cd4c2d7c9d51d9a9c754a66a7c352e9a985daaa6a62d2ec9a98b9ba26a6131ef1a9850fac6a62f3ed1a9852fa46a7ad521ecef0d4c347d435396a960d4c7cb503530dcf7f54c33957d530b8f6f54c367d3d5364b97754c5bf55d531f396754f1aa48c2d8ea9cf94bdaa63d5ab6a9850fa9aa3ad53eb496a5465aa7f552e6a9c244b52234d5384896e4471aa6110a86a98642af323f55309975d54c5d25b55384a94d54c58e5d5530a855554e3a259553d4a94554eb2a5e55309c95954c2d5da5530a654954da7bdc5530af35154c7bcd85530d334154c22cdf9530deb5e54c346db9530a1b4e54c296dd95324d124ab6b2a70012cca98673a32a62feef4a98babad2a61beef508ea54c5a5d29530d377254c5cdd4953179f6254c297d661184a9d454be2a6176ab8a98b4bb62a62e6e98a98bcfba2a614be6996d454e22a5915308b74244622a71d12b0a8f854c5b5dd611b0a986cbb42a6116ecf08c854c27a5c1531fd55054c239d81530af74054c29ddfe531f775f94c27ddbe53167755a467ca79252ef29d294abca7b652cf29e394a3ca75252f7298f3badca63d9ed7298ffba5ca62daee72986f3a9ca6159ec888e394c28650e5316e77d94c2a3d7653098f6b1476ca6150a9b29e994baca61432ab298b73b2ca611ae8b298547bcca6131eb329c004859dba653bd294994c2ed5c65316975194c5cdd8653081f4194c5e7dfa530a5f61846f4a61002dd29842ea74a7e612ed29848cab4a61a32cd298573a34a63dcef5298fabad4a619aed5298447a54a63d1ee5298627b7d234a531ead6294c239d0a530b577c94c33dd725316776c94ea4a532531e777494c2a14d31d) (ReplayFast.packedGroup 6 0xf8398f9dae0e62fc6d839853da60e619f6e83986fdaa0e6100ec8398b83a20e63f4ef03985a3ac0e61b6ad0398654a40e62d72e0398b4aa80e6cfaec039fe349b5db007308017fecc30057fb30b136fecc2a453fb30bc177ecc59e55fb3087967ecdc8751fb30a837becc26656fb30e216becc7e4d2fb3178173ecc20cd4fb3093363ecc36750fb30d337decc2bcccc11bbd98600b6f6613729bd98fa8baf6767b2abd9963db2f6709b28bd984d0bcf663f82721cd9ecc5c4da7b316bb49ecc36edc7b3641f51ecc58ed87b31f3b41ecc214dfbb316335eecc29edbbb31fa74eecc2d9ddbb373d756ecc2d1d9bb3e96946ecfbec41b69f5d98ba4ad76614d2d5d98464a576771d2e5d98f24a976615e6c5d984f9a17661a66f9d98659ae7661266d9d9868da67661b16e9d99becaa7661672c9d98b4ca276749d2f1d98f57ac7661572d1d986c2a4767b9d2e1d98597a87663ea2c1d9e56ca832303b317497f6cfa3c57db370376f6cc5ce53db30b39776cc5a655db3a8e9676cc2cbd1db30cb97b6ce83a56db317856b6cc7d452db39cd9736cc29a54db3cad9636ce83250db32c7b7d6ce93a575b30ad16d6cc24cd35b33099756cc34cd55b3d8e9693872b662d768ad98f5dbcb661b76b2d9bb51b4b6653c292d98b1db8b661276a2d98f9db0b6612f282d98403bf3663f4ebcd98683b7366168e6ceece6cc5d25d9b30929566cddd4599b30aa9466cc33b5e9b34b375a6cf49c5a9b31fa94a6cdf6a5c9b30a15526cc5b0d89b30b03067c613668deef8d9d064ae366ae6ed8d9edb8bbec331b30bc3746cc595d51b36697332b723661b1288d9860cbc36615cab0d9e06cb43662cae90d9b32bb83662ebea0d986019d84381b30801406cc5d25feb3ad595facc5a05beb31e814facc30a5deb30a2957acc795d9eb30ac947acc3725eeb309975bacc5d35aeb3ed594bacdbf85ceb3d32953acc29858eb317e143acdde85f6b31f2d5dacc28edb6b31e3b4dacc34edd6b308bb55acc58ed96b3093b45acc2cede6b30cbb59acde1bda6b317bb49acc2dedc6b309a751acc799d86b30c2741acc319dfab317275eacc285dbab39a114eacdc08c2fcded59ddd8a98635ab3b99966acc5d251ab390597aacc58e56ab3e0596aacf65652ab30a3772acc207d4ab316c962acc2f250ab3091f7cacdbf8572b3174d34957656610ba9959c8acba5661a6ea95985aeb2566133e89598ba6bc5661806b1598530b45667fc626e2c8acc2985c2b317e150acc278582b377a140acc28edfcb30d3b5f2cc58edbcb30b3b4f2cc5aeddcb30b7b572cc7bed9cb30907472cc329decb309a75b2cc79edacb30a074b2ced165ccb37573532cd73ed8cb39a59432cc5d35f4b34eab5d2cfeba5b4b3406f04eb66966116eea59dc2caa96704b2ca59841aa29661b2af259f12cac96760b2d2598554a4966fc2e7516f12cc29a544b30855612ccbe44d4ad8259ca2cbf16760b2bc598534b7166eb469c59d62cbb16662ea71b2d62cc79bd98b30e15462cc2cbde8b317853cd56d1663e5ad459df0cb85a328b31f49722cc2aa548b30b15622cc32a508b30b2f7c2cc30c50dd1b8598515b6166125698598699ba1661166a8598499b21661a36885984c5bc16649a2c9e8d82cc5d25a0b38fe904946416740b2e059de04a1ea340b3a691602ce3e6500b31f2d6fcc7fe674bd2bf998ba6aeec3bf330c114fccda685df331ecf57ccc5b5d9f33174d758463e6614c2f7998608ade66d342d79984f0a5e66ef42e7998f67a9e662daec7998617a1e662e9afb99851daee663c76db99869da6e662e76eb99bcc3aae66b9f6cb9999d8a2e669bcef399e3a4ace662c76d399849da4e661676e3998f9da8e661372c3998b5da0e662f76fd99857daf66617f6dd998f83a7666188eed998503ab666130ecd99bc37a366726d2f5998b5cad666119ed599e974a56661c2ae5998fa7a9666106ac599dbd8a16661b2af999b92a8333b733317496cccc2c4d33330a6d74ccc59b553331eb764ccc213d13330b9f78ccc357d6333174d68ccc2e75233322077d4c786661626a1998574b06662dd281998f74bfa6613d2be998b6ab7a661baa9e99e84cbba662f26ae998fcbb3a663d6e8e998427bda66173eb6998f6fb5a6613be969984fbb9a6615caa69986afb1a662e9a8699dd4cbea66182217cedd4cc2175b53316394d4cdbf85d533f309554cc7cb59533786f454cc2985e53317e1594cc2785a53377a1494cc35bdc5330a3b514cc78ed85330d3b414cc22edf933163b5e4cc24edb9330b3b4e4cc32edd93316bb564cc5eed99330b7b464cc269de9331e675a4cc2beda9330bfb4a4cc7c1dc9330c27524cc281d89330c67424cc5c9df1339a115c4cc5ae5b133172f4c4cf4ba5d1331e99544cfb1c5913309af444cc5ce5e133098b584cc22cc845dd0998ba4a42661626e099dc8ca826617cac0998447a0266103eff19864fafc66153edf198fbba7c6610baef198572abc66dd22cf19848fa3c66159ef7198ba6adc66dfc2d719f984a5c663e5ae719bc37a9c6610dec7198530a1c662fc2fb1984f0aec66ef42db19851da6c663c76eb19869daac661176cb198b1da2c661276f319859dacc661976d3198b5da4c662f76e31985bda8c66134ec3198f33a0c6615f6fd1985fdaf4663e0edd198613a7466140eed198633ab4662e4ecd19cd08a34662d72f5198f17ad467a5d2d5198f4ca5466155ee5199cb0a94662e72c5199dc8a14661106f91991b085a2b7233085d6c8cfb86532331f2d748cff86552331f5d648cc237512331657788cc5edd62333681688cc5fcd223308b3708cc7ccd4233175f608cc5d3502337cab3b087f8663f5ade18df0cc5d34dc41de19c854a78662e9a7920f70cf10655c33f619670ce42a51c33174d0b7b7d86615cab619dd0cb58674c329619c5f4b98662dfa87e8d30cc795d8c330de7430cda095f43321f955f46e8661002da198ba4a68662c72ea19d20caa8662d02ca198f40a28661222f2198588ac8663caed21984cba48662e9a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ea56ffcc5d4532d19ff9c7fcbbfe61b12aff98532b3fe781f2a5e8c7fce0fe5eff3e5f95bfcc3065aff3ff994bfcdde85cff30c1153fcc28ed8ff31e3b43fcc34edf7f3173b5dfcc30bdb7f33f3f4dfcc58edd7f3093b55fcc2ced97f31f3b45fcde1bde7f3ef4959fcc5eeda7f309a749fcc311dc7f30c6751fcc261d87f317092d7d60fe62c72fdf98bd2af7e610caddf98530a77e7cbf2edf9860cab7e72bf2cdf9f0b4a37e62e9af5f98f77ad7e63cded5f98faf9473b2bf31f2d52fc797e781f216f6d2fcdde858bf30a3b42fcc58edf3f30ca75cfcc269db3f375734cfcea7e5d3f3486f27556a7e63ddec9f9b0e7879bb13f3e19978fcc5b8d63f3c8d960fc747e62f0a91f986c2b87e62fcea1f9cbf88205b83f3c8f940fcc26d5fdf317355f7cc32d5bdf33e714f7cc29edddf31e7b577cc35ed9df3163b477cc2cededf30cbb5b7cc269dadf31e674b7cc2c9dcdf31667537cfebe58df31657437cf03e4132dfaf9842eaebe765f2daf98ba6a6be781f2eaf9a30aaabe63ebacaf98bdba2be617eef2f9b6929855b65f30c5d697cc5c4d25f30d5f717cc5bdd45f3175f617cc247d05f30d8f7e7cc22dd79f3099f6e7cc7d7d39f3419b767cc58e559f30a61667cd1a5d19f30bad7a7cea3e569f31e6f6a7cf03a529f31eef727ce63e549f31e53627cc368d09f30d137c7cc284d71f376696c7cc2df4107998f98fb1ba3e6ad8a7a56d47cc218d78d1c8f9cc6ca23e781f2f0f986afac3e62deed0f984cba43e6123ee0f986c7a83e6116e80f8e07cc5d353e5180f98ba4bfde76752bf798ba6b7de6133e9f798fafbbde68336af798b1cb3de74af28f798fb2bdde616cab779a5c7b5de63cde97798f77b9de63ffaa7799268b1de61a368779858dbede62e36bb798f8db6de611369b79f478bade7d012ab798699b2de62e668b798459bcde61966b3798b59b4de61b6693798579b8de61816a3798b45b0de6119683798515bf5e612b6bd798f65b75e62fe69d798fa5bb5e61566ad799724b35e6b0528d798494bd5e62ce2b579bbb4b55e6122a9579b304b95e6a7724a1cd2bcc29858af30bad42bcd73edf2f381395cbcc2ab5b2f31e9d4cbce94e5d2f39fb954bcc7d4592f39e7944bcc7abde2f3dbb958bce8325a2f30ded48bcc5aedc2f3641f50bcc58ed82f3163340bcc5d8dfcf3091d5f3cc350dbcf317551e77679e618baee798b89ab9e615f2ce79e63ca39e6966ef679e53cad9e62d76d679b8aba59e6c83ee6798b1da99e610a6c6798b19a19e62ec6fa79848eae9e6124eda79b9eba69e6ee66ea799e77aa9e62f462a60e53cc300514f31f49793ccb1ed64f346f7693cc268524f30c31713cdc87544f30ca9613cc7f0504f326717e3cc35e578f30b836e3cc285538f32bd9763cd295d58f37ce50f77731e618028c798fa4bd1e61a52b47985f6b51e63d2a9479f83cb91e658f6a47984d0b11e6e43a84798be0be1e63f82b8798634b61e616f69879847dba1e62c76a8798f9db21e6100e887985839041be0f30c01583cc3175a0f31ebb483cdc55dc0f3cad9503cc24ed80f31fc1403cc2af5ff73177b5fdcc27edbf7357930bac67ee63e92efb98597abee79d72cfb98534a3ee71b72f7b98654adee62ea2d7b985f6a5ee7b772e7b9c834a9ee7ece2c7b98f37a1ee63ddefbb98431aeee615c662b2eddcc317537731eaf75dccc3a557736eab65dcc5aed17731ebb79dcc26ed6773715769dcc58ed2773093b71dcc2ced477316c761dcc249d07731fa77edcc2b1d7b730ba76edccaf853b73678576dcc20f55b731ef566dcc22f414998db9862ebd6e62e26b5b9853db56e62cf695b98f3db96e61af6a5b98b1db16e6127685b9859dbe6e61976b9b984d3b66e63cce99b98f63ba6e6164ea9b98b33b26e657c289b9a04bbc6e6f9cab1b98f77b46e781d291b9fb38b86e63cdea1b99874b06e610c681b9b3c2bfae61426beb9841eb7ae62ec69eb9845ebbae63ca6aeb98b4a9bc739d730c01475cc7d25ed7383395b5cc2aa5ad730b154b5cff2e5cd7316bb535cc58ed8d730a7b435cc33edf5730dfb5d5cc201db57317074d5cc32a5d5738ae9555cc5ae595730c31455cc3475e5731eef595cf03a5a573f671495cc7abdc5730b55515cd9f5d85736d77415cc21850f61fcb98600af2e7f172dcb9841aa72e7fde2ecb98515ab2e61c56ccb98f57a32e61a66f4b98b99ad2e6dd56d4b98505a52e61522e4b985e0a92e63f52c4b9b90ea12e61c42a9b0fc5cc300571731f496c5cc36553173db39745cc32c551730bc1645cdc87511730da1785cc2e856173e739685cc7abd2173af39705cc32a541730d1d605ce1ec501730afb7f9cc5bed7e73093b6f9cc7ced3e730c07779cc321d2e71af398b3db3ce612f68f39849dbdce63e76b7398f83b5ce61c0e97398b5c9b163ce739069539cfd9c58e731e6f439cc7bbdf67308635d9cc2b8c9c15db398fa4a6ce661d2eb398618aace720d2cb39fb38a2ce618aaf3398654acce63cded3398f77a4ce7f5e2e339be72a8ce610c6c33984a9b13c3067308017e9ccca057a730df36e9cc5fcd3a730d33769cc22cd5a73168b669cc7ccd1a7317397a9cc2ce56a7309996a9cc36652a731781729cc2764503da5398fa4b14e63d6a85398bc2be4e61b0ab9398597b64e63d5e9939e078ba4e7ece2a9398f37b24e63dde89398431bc4e615c6b1398509b44e6134e91398b1db84e614f6a139867db04e715d2ee68c09cc5d25fc7380715f1cc22cdbc7317b34f1cc5fcddc730e0b571cc212d9c73164b471cc352dec7317cb5b1cc30adac73092b4b1cc7badcc7317eb531cc286d8c730a5b431cc276df47381d95d1cfd765b47309294d1cc2aa5d473d239551cc5e1594730d85451cc2cbde4731eaf591cee5a59cd1d2398600a48e63e92e239ddeca88e6165ec239dcb4a08e6162afc398f37af0e79cd2dc39841aa70e610c6ec398f57ab0e661d2cc39855ca30e61b2af439c01cad0e6dd56d4398b5da50e61b76e439b8aba90e6ee66c439c134a10e62c76) (ReplayFast.packedGroup 6 0x1ee94de2c5b55d78b0dd555e2c5f55978b6fe145e2f8f15e78b0cdd59e2c325da78b081f49e2c2e7debd1e3c58400a8f1610bac3c5e5a2a0f171b8afdc5848caf7161a32ddc58573a77163eaeedc58447ab7161272cdc5959789ec31b8b08017ae2c5d256b8b0c5d6ae2e73152b8b091172e2c2c454b8b0c2962e2c265d0b8b174d7ce2ebe45738b1f2d6ce2cfcfd338b786f74e2c285d538bb80964e2c5f9d138b178578e2c2985638b17e168e2dde85238b73ed70e2c28ed438b1e3b60e2c34ed038b08bb7f62c58ed7d8b093b6f62c2ced3d8b0cbb7762c5eed5d8b0b7b6762c791d1d8b0ca77b62c7a9d6d8b09a76b62c799d2d8b0afb7362c309d4d8b1e7b6362c319d0d8b9a117d62caf85758b0b976d62eb915358b09177562f8b15558b30756562c205d158b8ac97962f4da5658b16dd6962c5bc5258b1e953b0b78b162d16a2c584c5b0b161a6682c58459bf3161a36bcc58b6db731614b64016ce62f5315d98b0d4d5662c2d35998b174d4662c247de98b095f5a62ff865dc31d4c58ba4a53161626e4c5f6a4a93161bcac4c585f2a1316146ef8c58549ae316123ed8c5d7c8a63178f52e8c58f96aa3167e7ec8c5bc37a231610def0c5dfa2ac31730e2d0c58f4ca43165962e0c59cb0a831619c2c0c58441a03162e72ff459f5bbad137e8b0b1f6fa2f5c453e8beb4577a2c5ccd5e8b1e8b67a2c29851e8b77a17ba2c2ce56e8b7ea36ba2c28ed2e8b1f5973a2c23bd4e8b163b63a2c2b8d0e8b7ce57da2de4ad768b0ca76da2c269d368b093557227ad161ab6ab4584518b333968b085d45a2c2c4de68b179359a2c7e5da68b1eb749a2c213dc68b0d5f51a2c5d35868baf9141a2c7cb5fa8b3f3f5ea2de1bdba8b0d6f4ea2c2985da8b77a156a2c28ed9a8b0d3b46a2c22edea8b163b5aa2c2cedaa8b0cbb4aa2c791dca8b0ca752a2c269d8a8b1e6742a2c79edf28b0c675ca2c5c9db28b2be14ca2eb915d28b0def54a2fd915928b7ea344a2c237de28b168b58a2e0a45a28bd71148a2c34cdc28b172f50a2c5e2d828b0d1b40a2c5e15fc8b0cb95f22c2b75bc8b0dbd4f22cee45dc8b8ac904d76b9163e92ce45b22ba39161912e748fb22c23351a09b645ed22b59163f2e96458427b9916173ea64586afb1917733286458ba6be91619aaba458f6aa7e43b48be0594d22e7115d48b17a55522c2195948be2454522c267de48b0a6f5922c2bbda48b174d4922d873da651e245e122a89175c0a8ff8e122c265d048b09177e22c285d788b174d6e22d873de6119c458400bb1162e92ac45862eb31162e268c45fec2bd1163d02b4458488b51161a2294458588b91162e22a4458614b11161592844586e4be116132eb845e8fcb6116dfc298458ba6ba117e612a8458530b21162fc28845bbd0bc1163e5ab045851db41163c769045869db81161176a0459f9fb0116f0de80458b1dbfe161276bf85859db7e1619769f85850bbbe162f76af8585bdb3e16120e8f858f23bde16134eb7858f33b5e16184e97858f3db9e16140ea7858633b1e162e4e8785add7bee1657c2bb858bf3b6e1734229b8585cbbae16ee5eab85a62cb2e163da68b858f29bce161b46b38584cab4e161426938585beb8e16107aa385c564b0e16117a8385855e951a3fb0ba5855ec2c247dbb0b099f4ec2c22dddb0b77a156c2ed6159b0b0d4d46c2c2d35eb0bc0d904af6d617ea12d585b08ba56163e5ae5858b7e886a34b0b085d62c2c5d350b0b0c037cc2f4ca5730b1f2d6cc2ea615330b0d3774c2c2d744bdda985c4c2b2616146e692ac4c2c2005e30b174958c2c2985a30b17e148c2dde85c30b4eab50c2c28ed830b1e3b40c2c34edfd0b08bb5f42c5ac5bd0b09b14f42d01bddd0b163b5742c24ed9d0b0b3b4742c32eded0bfe695b42c275dad0b17bb4b42c2dedcd0b09a75342c799d8d0b0c274342c319df50b17274d086ea162e92da85d2b4a6a162e9aea85d582aaa161822ca858b6ba2a163feef28586f3aca16159ed2858be7a4a16179ee2858f67a8a17c512c2858530a0a162fc2fc8584f0af216ef42dc858f96a72161476ec858f1dab2161a76cc858b9da3216b9f6f4858b1dad2161276d485859da52163e76e485f0d8a9216f0dec4858bdda121616f6f8858f53ae216188ed8858f3da6216130ee8858467aa21726d2c885e382a2217810af085841aac2161b2ad085c92ca4216e4aae0858554a821723620ccee042c5d25010b1f497f82c31757e0b0a156f82c24553e0b0e157782c24a55e0b174f6782c29a51e0b17857b82ceb556e0b0ca96b82c21a52e0b17ed7382dd85d4e0b16dd107c71c16145687058695bec161a66bb058659b6c161a369b058b6dbac162cb64016d582c5d35960bf3054582c30441bcdf305fd4cacc17c0b2d305d348a4c17860ae305869ba8c17f6921ecee182d9495060bf0a97e82c7cb57a0b77a16e82cfcfd3a0b0a3b7682c78ed5a0b0d3b6682e6fe42e758d058646bd41713f2b50586d2b54162faa9505866ab94163daaa505c082b14163f2e85058f5bbe416109eb90585cfb64163dbe990584efba4161abea9058ba6b241664428905a638bc4161036b105f8e8b44161a6691058f96b84161266a105b2d5b0416b4a217cec082e9815fc0b081f5f02c327dbc0b0a9f4f02eb815dc0bc0f9048f6b8161b12ce05860ca38174d22f605848fad81610cad6058ba6a58177a52e605e102821bb4c0b085d6302e08150c0b0cdd7d02c325d740b0d376d02c317d340b0a5f7502fed25540b1ecf6502c2995140b08657902c33dd640b0a6f6902c3065240b099f7102c5d35440bc3096102c7cb4f0dd82058400bf017280abc058b40b70162cae9c058f2bbb0170df2ac0586c4b3016132e8c058ba6bd017dab2b405f0b4b50163e5ad030ca02e9015c80be0594ffc690161786c405fc02a10161b1290d8fc02c2fdd700b0a656c02c7e95300b0c657402c20bd500b17ef6402c5dbd100b1f857802dfb85600b0a3b6802c34ed200b163b7002c2ced400b0b7b6002c79ed000b3e717ffcc218d7ff3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd3b6992ce9e5264b174d7192d74ad464b163b6192c2ced064b1f2d7e92c329d7a4b09a76e92c79ed3a4b0c677692ce4955a4b2be16692cfcfd1a4bae450bf77d497ec8ab525856fb5496169a9525a30ab94962dfaa5258530b1497c1b28525b635be4962c72b925b0ab85d7bb24bc6254c92ebf15d24be1255492c3535924b0b4d4492c5d35e24b1f4d5892c32dda24b0b5f4892e341412bde125c854a849781f2c125f712a04961abefe2584cbaf896123ede25845ba78976752e5f8f712c20055c4b085d6712c2e051c4b09197b12c34656c4b0ae76b12c7d5d2c4b0cd77312c223d4c4b084f7294718961b128625e112be8961562ba258bb3b689619ae9a258f1bba8962e6eaa2586dbb28975f8a8a25d912bc8962e9a0cb6d912ead25a44b0a614912c3045c44b0cb75112d706c3dadc2258b89a08962dc6fc258572af097b04adc258529a70963caeec258fdbab096129ecc25854fa309614bef42584efad0975f8ad4258498a5097884ae42585a6a9097ec8a16dee212ead25084bb8257c12c3044185db825c54487d7bb04b09314c12c3065d04bbfc55412c31b5904b08574412c26dde04b0c4f5812c7c7da04b179f4812ebf15c04b58475012e0095804b174d05af600975692ffc5c54482d7b7f8ba7c56fe2e95a53f8b174d77e2f3f155f8b1fd576b473f1688228fc58608bdf161bceb7c58567b5f162f9e97c5d5a4b9f17ec8aba84d3e2c21758f8b163943e2c2a15f78bb6455de2c5ba5b78b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xafc54952e8da5c54b09e95152c59dd854b0c114152f75a4101dfca58600af297f14adca58520a72961c22eca58fb3ab2963dcecca58f8ba32962d2ef4a5862bad29612aed4a5d7e2a529614c2e4a586cba92962e9ac4a5d5a4a12969d569568fc52e3ba5714b085d6c52c2c4d314bd9257452c7d75514b08dd6452c2f0d114b1fc37852c208d614b0d936852c2e4d214b16577052c5edd414b08776052c377d014bafc57f92c24c57e4bf5256f92c2ba53e4b16e97792c27a55e4b16d56792c5f551e4b27b17b92c2fdd6e4b0df36b92c2fcd2e4b17f37392c34cd4e4b17336392c22cd0e4b08f37d92c7b2d764b1f336d92c2985364be0d97592dd845564b0c116592dde85164b175f7992c28ed664b) (ReplayFast.packedGroup 2 0x3fa975f8abea5f552b7a962dca9ea58b8bbba962c6eaea58647b3a96143e8ea5844fbda962d3eb6a5e2b4b5a97d54a96a58b72b9a962e2ea6a58647b1a962d1e86a5870fbea96113ebaa58b4fb6a9756929aa58ba68347bd54bfca55552c2865954b16e74552c279de54b164f5952c353da54b)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = true) (b72 : f 72 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 78, 86, 97, 106, 113, 128, 137, 145, 193, 200, 207, 213, 215, 234, 249] := by
    by_contra hno
    have : (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 137 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h78, h86, h97, h106, h113, h128, h137, h145, h193, h200, h207, h213, h215, h234, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R3.H2 := by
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
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b56 b64 b68 b72 b96 b100 b103 b106 b107 b117 b124


namespace Packed34Bank.L2Data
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

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R2.H2 := by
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
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed34Bank.L3Data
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

end Packed34Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L3Proof : Packed34Bank.R1.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b32


namespace Packed34Bank.L4Data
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
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 56 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 56) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (pos 56)) (b56 : f 56 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [112] := by
    by_contra hno
    have : (pos 56).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 112).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek

end Packed34Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L4Proof : Packed34Bank.R0.H2 := by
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
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b56


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main (Packed34Bank.R2.main (Packed34Bank.R3.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof) Packed34Bank.L3Proof) Packed34Bank.L4Proof)
