import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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

namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 10939850883)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (leaf 1138699))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293049477) (leaf 112710479093893)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 96217938911367) (leaf 120295719821861886777966726)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 44531361898505) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077)))) (.fork (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782210711) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 48929945346057) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 12550660251) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 95119098552453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 103915460059301) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466)))))) (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412501)))) (.fork (.fork (leaf 64325524299813) (leaf 64325524299797)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322663) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719529) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))))) (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 97926681115943860034904130)))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 99135754527527676485877828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59928551710789) (.fork (leaf 59928551710733) (leaf 51132727140421)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 114912724033677) (leaf 130306155323533)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 52232238784583)))) (.fork (.fork (leaf 52232238784527) (leaf 61028197523471)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 123709085556937) (leaf 140848787191137255437123730))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 121510330671253)) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 135804653068499)) (.fork (leaf 122609976631447) (.fork (leaf 135804116164759) (leaf 122609976533143)))) (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 1826911)))) (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212113) (.fork (leaf 141302345490649) (leaf 141302345474265)))) (.fork (.fork (leaf 141302345474257) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 108203214782563847118569510)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 68727060930637) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 139104127393965) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (leaf 149311710749391465442230478)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257)))))) (.fork (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129722695761) (.fork (leaf 62129722499121) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (leaf 136905641205973)) (.fork (leaf 139104664461525) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 65427854778423) (leaf 113039213249465437307715638)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440295513)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (leaf 250))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8523833451) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4342043))) (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4358455) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4342095) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4342103) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4342105) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4325753))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4407751) (leaf 4456903))) (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))))) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4407791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4522485) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (leaf 1138755))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 116558433779736)))) (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 11543085091)) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 14228414548)))))) (.fork (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 116559775957036)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422)))) (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 117661971955796) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))))) (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd430ff1880a63d061e5306494bf261a8633510ff149f263f620c489de4c324c18461f7899e4c216c3f3523c986448302c3e160c490f9882fa2739331c904d98872263930aeb16b84872619120c0b062487cc412dd26c985ca87f5275930d790be24ab2619120d2505d28312413920b529a64cfd24103616b30bc5878e41a3239489fa4c33b42fc61fe3049e82a8c3c72178b0fc585acc13663a89058d896c27293081b060d8286c2d6609b305d985e2c18960d1b0f858352c2dd6093906a182c94174a16250649821e414a60de90bbc87b9a6f130ab306d985acc1766081b1d4485c6c7b612d89867682b0c3f6e1fe31c588206c431316b305594fa2648e20c089744c2ca416c9368985c085ec418913a898676833ac10360d431e44c30f42fc52c8986768dc241a860c3d04418c2262fc60c93040d8bc262d660d1a9b84c33ac2dd616b305d98346c14360c93055185f8a6a130d29049c49426170208710b988312262130ab306d985acc17660ceb040d85c6c1a8632098bf1888263da60c929e04cafc42d660d1b06498282417e61ff305d9821cc2dd6091b06a187b4c2fc52bf184f98282267e30c9304398226a7be309b3058d4b7c613660acb0be2497c6164a1e8317784a7c654021ea306cc487c672620cec9f78c288c19612ef18676824e42f161f8b0b59826cc19d6081b0b358350c49e31fe31c78c59742e3928f186768597410460c9317b8c2c943d060d43049c8adc619d633718b5985e2a46e30bb30b758b5c6130628709ab8c349416ca0d790f2985f1262e30b1b0649485c619da080b05058382c2d660bb30439833ac10361e6b044d8d4c268e30d291ad0491c673620a8318384a1c63dea1f429838c27cc17e61ff30b5982ecc10e60d1b0b758246c1a863db18bf187f8c154625b185298324a73630ced04f98dd4419da1ff31f18821cc2cba091b0ff14aac619121ec904e482d94164a0c9304118f4427163080105b082b84170120b1867682acc1b661fb30b5982ecc10e60ceb040d85c6c1ad635318ff185c747263165d04118c4c61a8621318f418324a7c630ced04f982fcc3fe616b305d9821cc14d60d1b0b758246c2e3a0d430ff187a0c4063082306494ff4617661e6a97e8c2bb43dba3dd093e8c20042cc2176105c04cf462fe617b304954f7461bba0ad296e8c5d6416720bd904ec4e74610e60cf294e8c2bb42db21f3d0bac4fb4617ea1ee112a8885442c693ad185d98286a55a30bf51e684cb4614d6171c9168cd6042eb13cd198108f8844a4224d185b9833cc2d66087305358346c13d638609ba8c5c744ea316b305354ed46164a0c9295a8c350c66a32c91050d48d463c5a3d51845a831d25aa3080905d982fca4aa31ee105fa82f4252a33e5105f94c5462f661e8a90a8c78ac7ca30bb30fb94b9462d66081a9b28c206c4ca316b30ba54e9462e060ad29528c216c2c760cc89128c216c2fb53c5187098266c3f360d9b042d87d1c134e321116084fe461c260c3b049d8366c3cb617fb0fa382e9c182a08ed0fb682cb4722139918544826a452220c1505968301c11da1e5b05634ea46146a2a918b7582ecc3c5522918b8e8380c11852c9185d985baa6923278106644924615120e130b1d8201c198e09a71608833243eda09a90fd68305419a608529e88c280c16a52d118f528214a6a2308ed12f0831d27223163304294a44615120e130fd6826a410a60c150b538366c2ff52a11842d8331a64231f6d05968f0463f5a08529608c331c134e2c0104764e04615da09c704538317410260b3d05094df8610020b811df0c2a8417a12be18b1283614140923e184008322412220d1104e849786734209869cf0c322419260d1b044d85acc10e61f6b07058340c1b220c489970c79ac1766171a9e70c205458020b6d1270c5a9c71c30d9b0fa34a3862f360c469870c30043e8e364106cd837843fc229a09db0c314c10a52b61867682acc4ac23e209eb0c33b41016302112b0c5acc2dfa1efd15804c58615da1f5d0b6e8284a5cc30b250b1c4d98646821f4313508219416361f1b04d985ecc3f160b8b1bc04e186468231a09430c5dc4134a0da89030c200468020c8897d0c2ecc1b6537a18400825845f013ba1855a87cd257430d0304614ce863db2260091d0c200415021f9718d04d6863db2093892d0c24641ab139a18bcd8231a5343099b05a04c68619da26a10f7e8f28456820c929350c33b416861f430b7e88a8616660c929e50c33b43dfa29c09a50c33b419860857043b8333c1abe0bff18108f8844a420b73067985acc10e60a6b068d827ac7b81252184008d08417021e5104b082f427c430ced0559836cc3f6616b305d9821cc19d6171b06b58f70268430c89047088b0465820c489810c33b410160a0b070585acc176608730675879ac11363dc191a08324c16662b410fa18a7061506171c98e0c322414be0c489f60c32243ffe1f9f062449b06151217a904348332265830d5105e848b063d2217d09e60c260c3e852cc186ed85f6c1b36085b0b538331c41832c010fb64fd0615da177d04be831724e830c890fc48324a56830b3305018230a46830d330f4187d0a5a8309830ba8823d24a8309b306554e5063e1208890478885063d620b409f20c33ac5c8316b304554d90615da1f4706638366c10b6099b0b6385f6c2f760c5d0444825f46b020ad89020c23842d2a163497c0c2384170137818f6c858e24f030d9b061d4ee062e3a0b8106b5821cc3f653d818b598206c2fc53581860082bb42cb21f3d05a088606144216d89f40c20a411d92e8186be82b626d030d9b042d8266c2fb60b41047887c2279030c010bed85eec61020889051085d6261030c010fcd85f6c16821f710f8449c061bb60d9b04cd4ac0619d60b429980c21142cfa0b589e80c3714130a0b649a80c2a2417761fbb06cd8296c18761fdb066482dc43e1126018f5c828e274030b251500c7a0c1a7132018b1285e9410f20b789600c90041c253401940082e0248031f3304598214a50030db305d98282c1891) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x166b050485acc136616a10538831c41142081b0fc587fac740223a8989ac200419da3955070a8b0d4654a1e6904b48353c4a2a2b15141a4b0d610020c89067682a046ac928358400833b4654a1e6904b48353c4a2a2f1505928eb5473aa1fe305298324c5e1222f89ceac206c183631d58b59826cc1a36082b06498240c17293ad5986a8230c19d616eb0b5982ecc1a360a1b06498fc543fc530d591ca838241be609b3041582fd41b293b558ff18206c183616b304d98346c15360b5306494e55610020c89067687ffc76ca1e6904b48359c2ece0b57064787a3c149e1e4f06a782d3c199e25150b448ac545e2a0b250b128f6542d6609f3070488e563e620d0e9ecac7bcc1a360c931f8a87f8c12362fe9043982cc43fe6178f0504825c42e1a1e2d124a8e1e41b1e17f5184a4925615ea30951b0c8363a612b08cd0bca896627e2b0c2306874bc5616ca09cb0b5985e2c54312b15864482e943d920bc507048a79413e5251586448b0543fc6081b048d85acc10e6080b0bc587fcc18920a090692834a414712c1586448f7941c1209f305f985acc1766080b0bc58346c17960c490692858e440520b649ef2cbd944dca0ba506bc8bb9453cb16b30bc58346c426216389772c332c2f8936e585698214a4dcb34e5064982c943d060b650b1c8cdc4139534e586448346c113616b304398272c1c16354497b2c794c1846274506584ed9610020c890676885e470ca16811ab2c34441622099704c485c7448e225f10535879ac1c1216b305d982bcc1036171b0ff18324c18460cb09c32c200419120ced195282454414a0c350515858ac3c56092b0b59826cc176617b3040582b2c179617f3070d838243fc63aa51ab883122754b0c890b448e722654b0801067682e04156620b10b5985bf43dfa0ceb06a14829619121fff050a8385c2c6e089f04ef82f7c3fbe083f0f1f87d7c6a0a1fc319628fb1445f216b304458262c2f160d1b064982c943d0635c505b287b24138a2fe9070487b642fc60df30bf9858e43d4609b30bd9836643e161e8b0bf482d626b8b0dcb05e5826cc17660beb05f98b3e27d8b0a53066f823344ef20e0919ec82fca658b0c891ca28794c1846274506588382413e60bf30b5982ecc10160bcb1aa249d1619120af30b7985acc1366080b06e58d51618920d2505b24e51619123c4506498346c113616b30439827cc10360e0b050489be42fc53c45859287a0c4d0a2fe9070485f8c13e60df305f985fcc3d4616b304d982ecc2f66088b04c585e2c15960bcb0f4582d943db2163906cc82d6412f217c49342c8a142d660ccb04e58cbe2450b0c8904058262c2f160c49064489c1416ca0bcb05d982fcc68e20a089382c32241af21ed9049c834a414122df106f94d41619121fe3040d8306c1436091b17f485acc13660bb3043982cc43de6080b04c585e2c1a3616f305e587fcc14123df90624834941a520b6511fc8324c3d0635a091fcc371419613df9864485a243d920cdf05b2823342c4a09710b8685e543c5a2598937cc31243f622af984388856265f33ac905b248be613e60deb167cc38243e621622927cc294c19be08c3046685bac17660bf3070489de616623b798bca878b461313379864485bac13d60bb3043982fcc19e60e090b6485f4242f30af512dc8e9e46cf3080115b082e0274f308010676824541a2a09830ba887d0c48f33e410fba4e1e619da16351f0c828ac3c56092b0b7e85acc176617b3068d85bac1c36234112d887f8a4b7308010b408cba253730ced0b7687bb413da0ded05f68efa4736220b105048382442720c890538831c45bb21ec9169c87f8c10360c1b050d85acc13660bb3068d82a6c17962ab0969cc33b41046165d1b8c8a6a442b217e2909cc200419120b81068882c44131225f11c1c8288c51e20cb1068d85acc15e538398ff18206c143616b305d98346c2dd60c9305018f76257b30c7906424cf66176616eb1eecc260c1a852dd9840082c042f6231189cecc266c3f360d9b042d87d1c134e20c09b6ccbc24192526d98644833b44cb23399041182d7473623c091b8c838242fc61731188c834941a521fb10438885643d060d43067585bac2d660bb3044585e2c2d160b5914f84856619261fa3058d826cc3fd5265986768597414061fe3060d8286c123609b305d9821cc15960bcb0ff9838242e6208b10be28ee6616ca0d25188c4ce6610021fe31e8c8246c1b8237e892cccba644d822c11042d85e1c148e2298974cc30ec2c760d9b042d8211c2f0e2299840683832793309830ba8827d417a208f5172082dca61330b0d13d48211c4f0226c09b8cc206c143616b305d98346c2dd621f09e8cc7f8c2eba0c1b04d982daa7233087304f54a46673a209ea988cc322442e20c489f0cc58d4552208c29b0cc7bd45ae22a910b1a4a86613061638990cc2bcc10363ef10ff14b0663ffe0cb105168371416a528198f418f28465c20c929ff4c5acc19d52fe9848d8dfa610e61ff307044efa610020c890f40820c418621f8904db87edc7d1139e9840082f0413820e0914a885f425dd30ced06ae8797475d31fe31574ccd44118532e984008322415020d11058882124132e23e112f882dcc19e616b30439829ac1a3609eb11d04cda63f960b9491b4c200419123ed10b1a834442c561e2b0495826cc176617b306b987dcc2fe617d1070485b242d820b909634c5f8c1a7a081b0b5985daa50d30b9b0bcd87b6a40d30d9b0bcd8321c130e3d5093d4cb044161a2ba9842d8291a67530c711ed448ea63f4617e29ed4c29c43f452da985358d6a62d6609f292d4c22c42c4539a98650858e253530b250f418350c7d531eeb0bd985f2c16c926a984c582e2c2d6617b3067587c6c62612ca98f2987f8c3db2081b0b598262a615316b31054c262c3db13f2986118324a5e5308b5043a4dca61c260c3b049d8366c3cb617a705d38b00410a60b2d05694e4a63e160b1b0649837142fd13e29864487a0c5ee20d4306948b5442dd5322984058382c2d66087306758206c1136) (ReplayFast.packedGroup 6 0x254385638796c180d294385d187c3262870aed0b9a8e90c3eba0c5c9b21c7f5446e21e2a9d21c2bb4126a173d0b9a4890e159a0cde9e21cb004151216a705d38366c3cb60ddb069d824ec199217910558878a43cda088899c1c322410360a1b0b5982ecc1016098b0bc58346c17960c490f6c8f4041aa20c930f41824e265070a8904cd87e6c1b36085b06ed87d1c2c7608891eee823b27e07088911288b0426e070c0104e6822243e121f6d0b1085bc43d1a09349a81c2fd467d9250385448384c3f3639d9042d82eb42c7609a71608898b419912a039f968200264070a7d1e684880e1316178b19d04b00e3d060bc506494900e19120b450b9982d926007167105d18fff6141239cd0bf14dff610021e610fb082e0257fb239d1c2e4cff61bb617db041d8366c10b61e5b0b6385a9c198e0aa719ae4fbf679da0b80977ec97b479a136fd86768e17416b23d6d0fa18356412ba163d0b8e4d3f6124a0c92927ec341c2e0e1f0706cd8216c14b616c70b538331c194e335c95bec7ec43c4a080491bec2fd43ebd3d7d864185c725afb16c10bf84d5f62e3632ac92bec2e3c11fa0c01057682da42ed20b8f066c87b34177617bb0fdd8366c10b60a5b0b538331c58220ca71aee4c1f619da083d04cc4fef616e608f30b5985ecc1a3617cb195682d92477b1eb304d98322a5b7b0dc905b24d6f619da0ab306d987ecc2d660bb3043982a2c19d6171b06b582d64655a171d04ae8230a597b08010535835ac2d66087305b987ecc2fa2099105c04dcf615660db30fd985acc17660873067585c6c1ad632ad11484e4f619da0b731eb685acc1c0632d0971ec2e0416b21ec10be84e8f662a20b58951ec2bb42cb625dd0f2d82df43cfa0dc7062e4e0f6156616b30b394c0f610160c48901ec2a2413361f9b06cd8216c1bb6163b1608822247bbb082906644b7764ca20c049aeecf4b43ed925dd84cd87e6c73b20d9b042d85c9c134e3d2d160849b761896174b0fdc8201265bb0cc905d6898b279bb08010b35825ac1ad609b30bd9821cc3e961e4b0fd989d726ebb295d040049d7617021fb906388201266bb0aed0f66823b43eda3d2d12aec79f416fa0c5c94aec2acc585a0b8090aec202c141616b305d982a2c1b660d590400833b41a3225a10b8e8ef341701385d867685ef44359305d8644829ac3cd616b305d9827cc1416219c95cec21cc673b0d6b0b8e48e7610e60d6a9ecec33b44bda32ad0b1a828d411861e5d1af6486761892087105044ba762f720c0e9b4ec7a2c595a0a089d4ec2ee42d5d2a9d8bdc820ba653b08011b8e85acc16e60a2b12a885f442c6a0a3505508270416a220609b8ec322419da0ab30405829ac1a360c491956888743ee60cf31eb682ecc10e61e2b04f5858d4146a1f43150ec7974147a171c910ec2004191225510be8859441a520b8104e085b042c6a33d10ff84dfb67ac22b6105a18a4644a4133ed8f338595c7bdb3cd116f6ce9b44bd935ed8faa85c724bdb0ced043e82ef42e3931ed8400833b43cd2096907078260c2ea21e3905e88deb42f153ced8b288312259db08010676879a412d2084f06aa8260c2ea20a350f1c8cdc414553b6d859b85c5c79a21eae91b6c260c3e5d3d6d85b9833cc2d660873068d827ac5d59316d845a859d242db0c01057682da42ed217589336c2d4417a13a6d8535879ac1ad616b305d9821cc16e60a0b0fd98948250db1f2d1dd64c1b62f721fce9036cbe842e353fad8b5982dcc2fa137ad8b5982dca4f5b085b04e34eeb618da176c95d6c384c13361f9b06cd8216c2f4e09a71b724e6b63fea0d8c94d6c7e443c5131ad90568b042435b0c7d0b8e4fab616a20c489756ccab4118536ad842d8269a4d5b16a704294eab61b9a1ecd0b7b4cab61a6622a09156c5acc2d353cad8bd882e02595b17b30bf94d2b62f320b389256c5d54170138ad85dd82f1c615b0cfd056c482b610b617069f96c33841ac232a51bc482e02765b0bad04294acb63dea0d55149687d0a7a5b0e1305098304c2ea6083304294a4b619d616b30695822ac3e6a1f749b16c2c0c15a5262d8f968214a745b09cd056682cfa645b0ddb06cd85bea785b3fcd04004b0b610020ced0bc5829ac2e3a3ca106fe8ff367352093897e6c33b42dfa1efd06a14ef363dd20b5895e6c2d641766168a91e6ca74418b93dcd8400828241c1233a919664e736123608730ff94c736138e0c5c90e6cea4411853ecd8b59827cc1c1136cd8b6c8a7443efa0c5c9566c5bd41a0532cd92d482e02459b0d7d062e4f3363eda17ad06644d33610020ced17a6824043e020bed040e8c4d25e9b0ced12c688134749a368d0f7e837f43dda17ed06a1887d419d616eb0b5982ecc17e60a09070485cc458e93a4d8400832241a220b1104cb82804160229b9189a82a0c56a23f489026c200419120ced0b7e8da341a220b11050082c045372313505418d3224b1b08010676838541a02088106f687fb476c9368d8400891c414120e091e8685cc4537221f505418de24170216a104508ec34561a081b0ff18294c45f13b0d9d448ac362d66178b1054878e27a1b2c0d18868e43464ea20a89c86cb2a44d521ed89886c88341aa61ed904c585acc1996081b0be28c8361af21fe29106cd39461523ff49606cb3d457ea34e51ffa85acc58ea0a031f7a4ffd61396081b05b287f8c164a25b095fac33b41aa63ef50b59837ac10361fe306bc859742c4531f5845082e0243eb25b519524fbd619120ced04058346c58ea0c49064985bb41a5225f0967ac200419120ced1f3a8c8a4189217b1069487ec410e22f7112ba85acc15662c7505c085bb4178226d892bac206c751217e30ff18794c42b13e759a728a6a419263fb504118b1d464eb16b304e58ea2477312c7586448202c2f160a6b06248f2841a4a35089fdac7f8c10360c1b050d85acc13660bb3040582a6c17962ac905b2496d610020ced0f8082204516a16fd0f7e85c4c1a860ceb0b7585acc176617eb05f98286c141233a90bf14a2d610020ced0b8e891c414d6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b0b6d831ec16f616a706638ff6e13b208531acd85db414663aa30b784cf6e2ff6080706cd8216c133617db16754e76e144a08a50b878ce6c100a16b30fa5833ac103609b30fa185f8c16362208966dc7c241bb60bdb0bed8366c2f36085b047d85bec2d4e1fa704038331c66b70a8907098343c18f22aab192d85d942c520c251acd85db410a6084f04198a06c190a170e992dc384c182a0a250f528229410a6170f0f968ce6c2d660ceb040d8230c3fc60c030fe182b4a6737174b068d830145b371ea306494d66e15120e130b1483094765a176c90cdc2a241c262dcb06878aaac77d61f0906ed85f6c1b36085b061d87cec11f616fb069385a9c198e0cc9063c824a42d4a178f190d8213c2f5a176d06d4824b414a208530b698324c1a3616b305b9833ac118639e106e84c86e2e1a281b0b878321477860ca30b698c22250370ba315a18206c2d66174b068d8d3f418093beb860082a2417623f6b1c25833241876163b06cd8216c1bb61f9b1b554fbae144a08a51f4585c3a4dd72aeb12358c3aa55d70a890524880f45ed62ceb860087c2411123f6b055882d0261d70d0f0fc28b9aa7ed71f711cd54bdae2fb6085b0b968b04276d70c01070987d344a060b410558822247e060ddb166087cb41b360bad13564b9ae18022491042d87e6c2fb61f09044485e3c3d6225ab05a0491ae18020a89160085a9c134e0ba706cd8216c3cb60ddb0fcd824ec199209291da583134529525ab8478886aa7357170f047882e144357084f05d887dc4409536ab85a08bd2c11113aab856685e3a55570c2312958ecac3fc53cab86aa87f5414561e2b0b5982ecc1a3616eb064985a0c3e85372b8ff1823e476570c1b04d98352a66570c010bd08268419712d2b8707827d44455252b8fc28308c1b8a17789895c273442571ef506c74f8ae18160e0b04d9821cc3f16089b1915cd72c1925222b86448e32c79820ceb057585acc1366080b0bc58346c1a960c491ae58324c178a2dcb06878308c2ef12dcb8fc28343a6b971e8317304972e1aa20a390bc587e2c2d6609b304b982dcc19d60b1b06e88230c46820c93048182e42699716b306758f30271970d250fa88260c14722b710fa14bd2e3d62178e9ba5c2d94580616389da5c3004580216a704d38366c10b60ddb0fcd8f92c52971f090444835c44c953e4b8fa682734159a2c0a9325c85042f1d3a4b8fc2827143fc617e305b28308c1ba60c929225c2ec47097177105b88213c4097170f15a182e8c6ca20e0493c5c2a241c260aa904d287c241bb617db06cd8216c2d4e0cc718c5c214c125a176c9f45cad0c17462ddd040d49a2e3c5616349d45c30f42e392a8b84008206c14360e1b0b5982ecc2f6630c29c45c200419d616eb04f585acc176608730559878ac19e62f429985c324c65c2171c9e85c2b7418b92d0b865082f426a170de9067c4942e19da0ab30fd985acc10e60a2b0675835ac3faa08c30f2e85c7264170c9315a08f5f278171f99056c4b02e18020e130499822cc19ca1ee505f287f943e66166d1f51836e442e60abf046f85afc1a2e0937054f8363c3d7e1f5f05c78214c2d4e1ea704d38366c2f36085b05dd822ec3f360b410690835c41b520a510468836842d5e09f504c18cdcc137a0ad899b9c32246cf23d610fa18312413d61e910439833cc1ba1217384008300419da0e130f7a89ecc142a0e15048a8263c107e1e3f0429829f43d4e09a71b2185e6c10b625a3065749ece14fa08010600833b41c263f330534879a412d21e8f05a78333c10a61ea704d385e6c10b608bb0fcd82d041ae20da90528823441c1e2d7104c1833ac66e21e389f99c20041c263dd3050083804586625330567824fc2ffe30330429494ce6c6621330ba7830fc6065213394318ad8c5c671f850bb74d8ce1c260853057e825fc43262b6305c28e24a58670cc305ff82dfc56c60b851d094c0ce180216a704d38366c10b608db06ed87e6c16820d7111a14f74e10020c0106448384c17ea3b53068885c4416ce0a1706cb8215c112e08530f538269c2f36085b045d87e6c16820d7106d48234415ce0d5516b88260c48f13b5384008300419da0e13059b8994c19860ac30b6182b3c127e17ff0f718214c60a6081a9329c200418020e1315c982bf42e9e0c3f05ff8bf3410a60ceb1829c269c2d66085b055987e6c17020d2105a04ae4e50c62b6305c28e84c5526269310c98ba4c151e320304874864e14be32030fd74ba4e1c2627e3042949a4e3e3e320305574aa4e1c263893042985a9c1b360bbb10b688c4a71270aed070982e0c2ffa0803044e85a741a3e17990b9c8df8c16f5231385768384c170608530b5389f8c1b360a9d04ce87fbc17760bc70bcc8c2b274270aed070982e0c1b8617c3064e87a74163e34a105b8831bc190a17990b7d8df8e1b3638ac93f1c2004180216a70f538269c1b4e0d9b0bcd8216c14b61e7b045d87e6c2cf60b410690835c417020da905598294411a216b306ec82dcc19d60dd10fa18230c2d22236d060185f6464061ece95b1c30041c260c7f056f87efc3f1e1e9f04298db0c3d4e09a715a185f8c2f36085b060f8328c11761efb0fcd82dc42d0a0b4106d0836a250c70c01070982dfc12fe1edf06cf8313c10a632030f538269c135e179b042d8968e11761f9b05a0835c411a20da89f51c3004108217410fdf8aa8a754717990b9c4aa8e768622430bc7836e410020ced149182b0c2d861f970fdb85afc1afe1ee305fa8206c1c3616b30bd982acc12560b811bd082354146929238709831fc10a61ea704d385e6c10b61efb0593833ec18f23bc310118bf343cfe091f0b758eb4456852023859b85c5c167e0bf516e185dba77870aed05b8832143e0a16bd06b14b70e3f0a1e9f04df8db0c568617e3060f8328c16e20c849b61c206c14360e1b0b5982ecc2f660ab305358346c2dd6092b1bd08f67261870ab30fb9824ac5e870b811bd08ef8414693b43853e82cfa56870b8505d185f8a46870db106844f50e1146381096a1c7db4182a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a89061e8eabe559a1f429557c200419120ced0534879a412d20d6906b38255c3d1e0d4f048082fb4103a308f0564894bc148a170f06878d23c5556204e9297ce99c525d392f8f9682b4a525f0d0f0bc7834b41b72262f119d8f73a4c5f0c8907078f8ac4b4e26e5062485acc481e09f30fb5833ac10361fe30bf1835e41012087110ac88d047c5223cf86fa8340a7b9f0aed07098913c182a17fb0ffd8201c1b36179b042d823ec2df616c70b5387e9c2f760c7918a78324c2da608531b4785acc691e170f0bcc89c3c3e0a0ca305d885f8c123608730ff98282414c2175918d382b62629f0c89068d82c6c113616b304d9821cc10361f4b070585f8c18920ca31d2b4913e191208a51ac789e3c2e1d204f8b598206c2fc61ea313c7c324c1636089b04d9821cc3e960e0b14474d63e7d1e08a50b5985c3c1036218f8f5185f8a7d1f326712d38383a6d1f0ceb040d87f8c2fc61fc30f6982b4c18060d429a47c32241016174b1447cadf41891308f86dc8ac3a411f0e1304038269c788e0c149387c33ec13f637969587ce3dc74ce2a0f05d28983c2d663df706498226c148a08730b878343c1c16240e9307c346c57ee0c929507ce7dc19263df70b5988fdc124a25f69207c3224174a09c519cd831242d661fb104f98206c641a080895fbcf7dc2d6623f799cd897da7bef081b0bf187a8c4bef0a450b874e7de19120d1b058d8226c2d6609b304398252c3e960e0b052285c3c1a1e2b7d05bc87cc4189138f791db8383c699a35a71d338969c2d660ceb040d87f8c2fc61fc3103382bd47f4e1ec505d2899dc19260b1b04d987e2c2da22600933bc2a242da61e830f5185a8c1a86170f04278300c7f6e0c1506528dca419913fb7854485fec180e0d9b0f2d830ec158e3ccc91dbcd69c516d3db786498346c1636089b0b59826cc10e609f3040d87d2c1c161fe319eb85f8a556f080b070585acc10e60ceb040d8226c64121f42945bce99c7e6d30b786a98794c75d13f37864482a244bae1ec5163382bd46a6e16b304058c99c686d3537864482a2419d6081b0fa185f8c3da60c93058d8226c136608730fa587fac1c163fd71a1bc30542ff60d9b061d8332412523bd69febc32247dd61fa315be8ef5e189209c506874cf5e191222f905048312456fa2af892ebcf05c2eca279712488216c19f609fb192b89d5c2d660d1b1a6b8343a45af08b9059c832f41b0534d7864482a24762e178f0496823b43e8e0d9b061d8845a4eaf0c8904a58272c10360b650bf18374c19460c93058d826cc3e960d0f063c82de43e620c491d2bcadf460ce170e992bc202c1c1616b304398206c113617e306498328c3d46170f0bcc8de5e18f2088493cbc2bd41a1e0c8905448303c104a3b170b59827cc129609cb067582de416ca1f430f9882f4c19260b1b044d826cc10e61f4b07058312412522b7d0594833242e1e0a090bcc829846c4d3b17864482a241c26080b068d8324c2da6085305d38796c127621178664824a418921f3105bc8352c13660dcb060d8e92a782f0d0f0bc78e05c2d6620e69c0bc202c1a360c930b698a99c18020c8905448384c2ff61ffb06038366c2f361e5b061d82e1c2d4e0cdb062382b1c199208530494824b41892176d0f9885eb46e56080d0fe182434141a162104d84839e19120a8904a58272c10360b7905b285f8c3e620a2506e983054192617fb044d8366c10e60c3b07058332412520c489d33caaac1a1d2a67860a8c99e144a08a519cd85c3a58cf0a891fc8833242d4a399116a14c19e2f3208849033c8e9c1c1d3fa786878aaac4b4e26e50b5987cc412960b7891d3c343c555634cb12d34d69e628e3ea692d3c5e2c1a36322a94d3cffa43e8531a7856e82cf418b93ea794a38363c3dc22bc719538aa9e699a0e0e9953c20e41a1e178f155583534109e3003159387f8c2fc616a306498d49c1a360d791f664ac9e1912081b17f485acc3e62303c9a93c324c1a360b1b0b59826cc13961ecb0f9282d926c4f0aed061d828ec2c760d9b0bcd8216c1776177b0f7d833ec138e1759063c8206417b20885062e822f42e712bc7864482a241c2609290b448332477f60c3b049d8383c1b361e5b0bfd82e9c6e8e0c150607820941a1e0853155585b4c2f1e0c9306a68346c109e16b304388afc26e8f0e130f528229410a6170f062987ec473b52d4785b982f426a8f0aed0bdd8271c6d992947846685e3a628f178f0466884aa7c8f0b650bf18374c3e49264793038911c48d60db904fa8b11a788f082504294b11e5a563aab10cd4911e15120a6106dc8cc1c3fc2300704cd82e6c3f360c5b06cd85e6c10b60a5b046d8376c3e8e1efb0593858ec134e0afb06648b00448963aab070985c2463da16a5178385db42f5a1fad04278214c18a60c79190d4bc1e3c5a0db09b83c33ac103608c3052987f8a660f0c01054482bd46f76297b05a087e6c10b6163b04d3833245802312b1e284981e15120a491bfd8b0042d4e09a706cd8216c1bb61f9b17fd8c01e18021fe106f082d025ff73aab16754dfee5d3a2bfa93fdc33ac11853bfb86928972a57f735fb070787ae45a553dfb84d38b7ee4c5a2c109afdc85ec7df63aab1a9d836e459b521fb8ff482d027df70db91d558300456f61fe106f082d0413360b9b0fcd8316c1b36179b042d8296c2ff61f470bd387bec134e0afb19ad4adee18020af51bdd8a5ec1682250318bd8fbac109d297b85f089eea62f7247b0544485ee18020a8905d88fdac6676090906dc8b6ec15ea3bbb1bdd82d0448f7099b0fcd8366c10b617fb16088beee2c520c149bddc20444f770bf506c74eeee18023eeb04278940c3fc20b4096ddc30041c261fe105a08266c17361f9b06cd85e6c10b617fb0fa387b6c2ef60a7b04d38e2ec3d4a3b611ced4e2ee15120e13060a858a4184a1fc51fed4dcee11861fe30bf187b4c4b61333b9d558f4ea46771fc506074f4ee67b6253b1a9dc2bd44dd5253b86dc82a241c260d0f15558e76c182a1fc90b14830943f8a088906ed85f6c1b36) (ReplayFast.packedGroup 6 0x65e1840097d84c3c22fcd2fd085bac2e422bcca8f0c5a2c16b161e1b07087b9cfdc354e1040099b842e4216a11b4e82d62cdc30801217085acc1516330106708a80c170223bd05cc50b8610020ab3044582e0417320ce117a65538610020ced049e8de243e3217e305c08386c19c23a3cb070c308cb18216e1198057d86163217192fd09ed8418460a23249051d862f5a32dcbdb0c200419120ced233082804131249610bf187fe43d460bf9303085acc13e609cb040482d9464321e5319855258610360c1b050d85acc13660bb3303082b2c17960913049285f1416c9466184009f1842fc6081b070d85acc2f660ab30f459ae82f8c308010ffc87a8c17f260610b59827cc13960a0905b2833843ca60b8110368324ac0c30ced05358346c6c7d5fa184008265c5f9a0ceb0b7585acc17660ab30b459ae8617020ce119805ce86be421ee73ee085b5c15de6da0aed0c7a8c4a7d6da18400833b4b542093d0ffc87a8cc3422471044c8bd34654a08c104045868610020ced2be08208c2cba0c931e0482c6c2e4209b3064582662b5430ced0bf18206c18360a1b0b59826cc17660d1b05f582f2c2dd670a1049285894192650210529858f41a8570a185b28794c19264dc110f88588abe430ced06118288cc44249213e90858f4127a3709164487d0c2fc60c1b04d9823ac479d7d218400833b42e3a166b04d98322c3d320d990b90896d2b243080139108322292430ced32808324c3d4617e3040d8306c143616b304d982ecc14d608eb0b7585c742c7a3aaf16445c88610620a3105bc588865f9a0a450b7587bac123e0bb30bd982fcc143617cb0bf182fe43ff2482185b2835e41011502184008206c123616b304398222c3fe64ac104cc55f0610020ced049e87fe42e3a0a6b0b3585acc136609f3064597702fb830a450537577061332172105045370619da1ea30bf18206c183616b304d98222c1896174b05f587ee4140a0c7104cc85bb42c454ec184008206c123616b304398222c3fe616992560c5c842d420a08a960c200419124f4104c0828c4136e7f410b6b8291413ae3f9f328089d02b1830a8b0f4585acc2f660a6b068d8386cfc017f41955585b5abe83372b0b6b5bd061446372aa7a0c200419126a010b40824441a22171104cb828041602098905c4904043dce0ced0fff99404f30209130611837143fc6081b060d8286c1c3616b304d982ecc2f66174b0615822ac10d60a6b0b798352c10561f2b0fd582a6c3ee616eb0495833e4db021fa5222082e8c1b460dad2dc085c7288830ced0fff824142ce209f106d696e042e3a6f8104218590c11e96f81960c85bd419da094306da828f4146a0d94adc0c33b42dda0a031e8c8ed5458320c950f5a833542ee96d81aac08230c1bea2c18aac0d16043f060dd0a2c0c27d43e857981864987a8c7f3e09250bf18206c18360a1b070d85acc13660bb30bd985d2c185608ab053585a6c1a96082b0f9587eac11d61f7305e585bac125609050b38833b4aa025b010b769220413ea0dd0a440c299419f209f10b419dc0412863d190f7a85bd41329770186768590c3cba1f750b1a83352b6030ced0fff85c7411062c690fe982d543cea09430681858b41b2a09b4aa80c59e4417d650186768346c2e3616b305d98206c3cd61fe31e3785f8a82030a4506f35f8064cbe0c92af00ce38418756e019e9f820029c031ed305518e3c41a85660186768294c10463a8b06a15a80619da0a45119f8e6fc80020a6f04b787ee41896164b0f2585acc176617b3040d85c6c12d61fe30bf18368c3d46363ea000c322440fe21ff0b3c829e4138a1fe306248206c123616b304398312c3fe608790fd88202243ff38ff1d7f87a8c124a34bf0bf14ebfe2fde087906258792c2d6617b3040d825ac4cbd38ff95bf821e41896164b0b5982ecc1036171b1f9487f8a56ff0c89163f85acc1a360c93061187f8c18360a1b04d982ecc1a960bcb067c87cc418921e2506dc8f40244ff0d4d0ba682cfa58ff09f3040d87f8c2fc61e7904fc8202240ff080b05058382c2d660bb304398206c2c96089b0ff185f8c10f20c2316cd4e6fe19da16fd0f7e8247c15de2abf1b9f87be413f222be955fc29942cf22fc8915fc92fc3cf21fe31a5fca2fc143524bf840482fcc517f0bb305e5882fe1b720b649f9fc940c2f5a39d89b9fc5f8c14360bb30b75836e45f99233f86dc898fa7a7f173105e487d041c11253f86768282c1c160bb30439879ac1136363f901885c724c7f0c8913cf8c67c12263f9f0bf7829bc78be16b305598202c16160a6b0b4d8997c18360a1b048d826cc1766087306a582f2c3fe6375f176f82de416ca1f310b92831225dbf0c89067682e94138a0c49146f8dcac10120a230b9485c7411061fd2946fc200411620b810bd88bd7e4fa20a089bafc200419120ced06e98274c15460b650b8e8271414460c491b95822c4170217b1050482c841151265f867687f8c2fc60a23055185c7278bf1f6b06758206c3fc617e3051187b4c755e0d429fcfc24943d463d8119cd49e7e5f9a091f0577833ac15d616b304d98d23c1a9609c50f9882de2633f080106768dfbc2d660ab30ba5829ac1a360c931555829bc12de348f05e28d87c2e3a0da30bf18381418360a1b048d831c413660bb3043982e041a1616eb0ff985cc41c121f4105e48254c19060d429b0fc200419120823050187f8c7a323b55060d8bba43d6a09c904d98bfa4105638b10560826526fdf09f304a58272c3ed60ceb040d87f8c2fc61fc312778aaac3ca63707053785dbc15ea2b430fb78353416ca17f9040487bd416623b7905b7493be19120c93058d85c6c3e36089b04d982ecc2f6608730fc587d2c1b66164b0f3582e2c1c1639af06248e9bc14de35af04e287cc464020b649d37c89bc3db22a191a37489be2c4a346e9e37c288c1b46171c9a37c3224735e0c491ad78aebc16ca17f90404828243e62096f13e84aebe1912240f0f64825bc4fa20e089ad7cd49c138a0a6e9cd7c33b456fa17ef05378288c2e3a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b305d9833ac10361e6b12788230ae793171d13a8828aac7930ced3ce485c742cd61e6b04d982ecc3fd6171b0fd19db22f3930ced05018597442b21ee2b8e4c28ac125616b30bd98346c1c360c930f6987b8aed9325b10f7155b2614a61622b364c20043e860ceb0b5982acc11560b81059087dd2c5932ad12fc485cccb6920c450fc282ddae9930ced0b1a8a874146944c98400858d4c19209c11fd6829aae193171d04418324ac19308010676858d4146a204104e085c742fa20a3d06798e4643e855b49a12482384a69216b32ea454d2614560ceb1b8388104f8615d498676829acfc9216350f15824ac176617b30b758386c3e8617e30ff187b4c187a6060bf24c200419da2ee904e085c742fa21f73067982ecc10e61e2b04f5828d4147a1f42b124c5acc66d1424986768aa2c71161fe3046187d0c14a6165d30e851126188a0b850bbb5612610360a1b2424c5acc17660a6b068d85bacb9617f89864187d0abf130a8905768384c159a51712944821741b8617c3063785cccc3120cc9245885a9410b60cc728f882a242d5217ad0f8482dfc1bb636c306cd8ad0c2df60c85058f5862618020c3b0b1d8366c10b60ddb0fcd87c2411121eb1184082d04163e08f1347882dfaa5130c010544923c43d62670939b88332418760a3b0b1d8366c2f36085b06ed82eec3e8e0d470fcd87c24d8121ea510b682d0411e20c6d28f859c2618020a8905769602419920c3b051d858ec3c76093b06cd85e6c10b60a5b0f2d8376c2ff61f470bad85dec3f36167b05d387c24182a6c092b0485da43ed20c41066882ce2ac130c0105768384c1682332b0bd0826842ffa0b3904ec8209410a60a3328f85b0261802090f0b998c2041682172f047898fc2b01343f1048785ccc9162085b066392fc43e120ddb06cd823ec2df60d27063c947c43f5a17ad1de194fc297e30b710bb894fc62e5e63f1b478826ba87e30aed070995bc49162085b053d87dec198e0c2738f885ff41006533128f85c7c6c3e251f18f1685db2c3e30a89057682e0c3f5a1ea910478276445ad56f1860082a2415da17690fb485cccc9e21f0906ed85f6c3c5a0d9b042d82dec198e0b390f5485db2c9e30b710bb887c3c189e68f19b618ad0a91e30a8904448376c17b617db06cd85e6c10b60c3b05bd82e1c2d4e0c4704038331c19927d7139b8c2a241352278b0b5287ebafae30c150f1682bb41c26176d0fd685eb4101a090d0fa98214c2ffa08032998545c618020a8905768384c17060a49069685ac411120ddb05ed85f6c3fb60d9b0bcd8216c14b6099b05ad82dec170e16c70b5382cec2d760c470b138331c3f7617c70bb6823b4c7626db10bce85ff41006089d0b4e87ebc19fa6bb123d8c22e42e720da106685aec61802176514d68f02c168163b185768384c13860bc304865b6c61c266eb1040682eb46b3629ad0429878a418a217b5058682c8c42da41b185769fac618ba5eb1850c8a742dd630aed0486838341bba7ab10bda878a2f5630e130fa985c8ad563171d044187d0ae5630c01046d82eec43020db0be58ccab4b9631f433658c33b42d06320aba58c78b412aa0e0cb258c2bb4be620e12bc58c2a242e4e4f311a48522c618021f9b0bed87c2411120d7110a057cc613860dc3040953cc6151208a705538216c3cb60cc7041d87db42d521f08b998cfd042db15331854487ab42f5a1ea904bf822e41aaa1faf177e8260c2ea2166b12a0833d2d2630a890fe2938c42fb2097b0bcd82f6c118e6e319f40822229c630a890be4828a4111208ed150885f6ab46336611ff48880a94631f9b0bdd82b642db21f9910fd5f0c6c3a21f42ae18c33b4158616c305f185ccc55d164318bcd82e6a886308a304095e0c610b617bb10b65a0c610fe08cd0b5f5c0c62dee5031846687bdac0631f7906e0837a2ffa30cdf046687d7adfa35bd1067653f46e7a2173ebbe8c7a8c3f620de30404879e414095bd18fde836f42e394bd1ac488595ae7a3227f0466826fac7a30bbb10b650f46119a1716bee8c20045fd20a091593822c4795955d18bca878b410e945d18fa3823b2f3a30c8905d2824942e4a52d0b8e8c3094725d51d18b418324ac3a30ced3d688324c1a36171b0b5982ecc10361e6b1d4585f8af5a30ced044187b4c2e3a74d10bf154b4610f20c490f9887de2f9a30819062e5734614d60d1b3f00533463f0a17e2ba68cb94414d554d18611833e2c9a32e8906445134619da1ff31838821cc187a091b0bf15434619da09f305f987fcc2d660bb30439829ac2dd6091b270085f8af6a30801067694b0487220c17061b87f7c11020ded0ff69d544148a17eebaa8dde449ca21fe3040d8286c2d660bb3044582f2c12b209990b12825bc16ca09c519c15394612b2096f0611981442c4a44510bf18206c18360a1b0b59826cc17660d1b047585bac19261e8311a08ab341a8544518f5187fe419260d1b0b59827cc13964820b028c2664a0420c8b0bf1826cc3d463170bbc8c7ae41372099928108322c3fc617e304d9825bc3d460b1b1f9450e4619da60110ff18206c18360a1b048d85acc13660bb3043982acc1016088b04c58312c14d60d1b0b4d82dac11d60bcb0b7587fccd52217ed34888bf32d52350912c48821e4852241012e4850a463d7209b927605724610027ee13ee093b046e5608b11b4685c841701589184008322410620c3104045424619da6811228885bb42c7a0a9906dc8350c3e860801218882e049a2208c10404837e416ca0d53156650c463dce2acd1e8082be455554d1186448bfa41412173113e45144619da171d38889a4463d7209b928105c446100209593e0894084113232a50b128da34158208c10bae8202414061ed90ffc8324c4be21e8311a0825d43fa57c118400832241a220b11058087b9c133225f10b128f4041925681184008322410620a312fa05804610020c8906dc9ce84cbc208310618826dca7c216d6a3f0c27cc3fe616b30439981841236218ea9f0c308c101209f30ff985acc10e60a6b068d8246cfc01) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x889397c87c22bbf30c3d0f1e948a4e3f175f9860082a24199216f1055887b6cc8620b40a4fccde84899171f98fff85a5ce7d208bea0fcc2bb41bb6083b06cd8796c2d8e0aa7391c59be619da1fb32b94821cc187a339ca57cc2dc492f172f9860082a2411e25978a17cd25e416817cf98bfa903e2b9f3163306365b3e61c261f030f69878cc76c20c92a27cc33b41a36171b0b5982ecc19d61e6b1d4587d0a81f30a8919fe9bce2bef30aed04cd8596c1b361e5b0b938371c4aba0c12adbcc229cb4721e7d06095cde618020a890b538269c174e0d9b042d8796c1bb61f9b049d822243e12597985a085dc492f30ab106645c5e66ffa0d58a8bcc79c43c4a26dca0bcc25443ee97e7986d19b162bcf30a8904cd87e6c1b36085b06ed858ec11121f090b5885dc419917279840082384146a163506ba8270413a16c798400832243ffe0831051885e241aae0cb70b5b836dc10ee0e010b8087a241b1248d9049b9f6e4bb721e85067698ee4d8b20c3d0fa185bac17660a1b37cc58ee6f8b22ae90bf15f6e6119a0b36aedcd9ae4580216a706cd8376cfd721f092bcc9b164e37249b9ac2485f8ae3730da304d18275c19e21f36bf5cc595c188a6c5922689e8e2ed7309a30b51937a2cd730ced3e1c87d0c19d616eb04f585acc176608730455821ac14d60d1b0f3982fcc14360cf30b8e95ce4cc721ef10bf182114170a09e104eb97b6417a15f39847882d02de7308891608820a4492157398676878f4cc720aa306498314c13461fff0f9b836b419ea0a510ba88335cb272085b0bed87c2419e20da304eb564e615120e130b1d832ec100e0cc704d38214c3d4a0bad1430830546b360cc8b31cc595cf1b24bd0bd1cc311497a15a3985768271c114e7239862e8304c11ba0812a11cc366c2d8d7c3986769df64187a171d053585acc19d608c3060182cdc2fea48398f1685e5411da1f4704638366c2f360c8704c38bca2efb37dd9046196f6419da76291ebe56f6619da0a53064185c7414d616b3040d87b8afbb30ced067585acc14d63d7cbaecc30042f2a1eb1049a87e84168159d9857685eec138e08a73a6c8fd0418ba1663060957b6614a217513d6c8335aedb30d050bd283812cdb31647236cc366c1bb57ad9845285e647902085b053d87dec100e0b39060a827643f8a350116e85d36615da73311fa082f74142578d98bc285b5ab1b32a110bb65a3662f4a4bd0a46cc33b4e0b279593fac9b664e8517f598fc296124c6b20a5325ac8324c11061f430575826cc17d61622a5acc346c2d660ceb3fc458d6619da1ee3061e878f4154652290fa187f5419d631d505755e56619da171d0535879ac2d660bb304b982dcc3f960a2b06758206c2e361f43212c87b8c3da60c93048182e44172a0dd106ba87f5284b30a5328e85f1663d0a7459362cd37a412267498ba2cdd0a4616e0a530ff18306c13660d4b0fbc85b5ae0b30ced0461833ac2d660a6b3bcc85c72df331fe3334c9d0a2ef3363992bccc7e142dad6799b1cc937a4122674992c2487f8c144616d6a9ccc24b415a56399867685bb4e8525e9936ccc240c14a61fe3060d8286c1c3609b305d985ecc105616eb049587d0c172a0a3d0fea57a66118616eb05d98286c3fc66699861185b5a8d330ced2d8c85f9c2cbe17333d8c90a642dda5498a14cd37a41226749921549e0a419d97499aa14833b2a9337b191bc49d0a4fe320a530ff18386c2f66092b1bd09132484917f1986768230c2dd60bb3050d85f8c3c7a37a110e65ec663f0a1e6ead8cc200419120ced27f4824441a22171104cb828042e664a190b769186411860aeb0b75826cc1766082b0f95878ac14366a1906769d0a42fc61fe30b29878f4176a26c8a30cda864e8520a532c145a8663f0a1ee6a50cd48647ada0dd0a90cc33b49832171d053585acc16e60dd0a60cc33b43cba0a030b2e9612479561ee30ff182e141ba279c905b985a0c13a616b30455823d29fd362e9061f85ccccfd3584929f48320c16aa52292b949cfa66f420a34a9f4d57a4fbd257291bd05f7a62d064de90fc2835ba9bd34fc934145d7a62e360c92aaf4d7ba42d0671e9067688734146a552939e45c7a61aaa7b2931e49daa4170a6828af74c200419da52292b9487d0c2c6a0a35067585d542d660b81053585a542e3962e9867697da42dfa1efd3674c2d0c19d616eb04f585acc176608730559878ac19e637a10b1a983a61002388b04e085f42bed30ced316485ccc85524fa920b48346c2e3616b305d9833ac1bd6081b0f3587d0cd2d2171d27e4879741406165d05c287b8c3da63cab3ce45a5a619da16ed3f34830f4ad921ee2a0b4db9a4a4d17e698fc28de246f416e69840082d54190652290fa187f5419d60ac10b5999b241a563ba0a934c33b4b0d21f43067585bac2d660bb305358286c2e3a165d171987f8ab0d3706928348942c6f417069850194742a0d30ced0b8e829ac2d660deb040d9f6a29f530ced2a949daa4db52171d053585acc14560ceb06f58206c146a1f433ed4d24a41aaa72a8b6d4c33b4d35252290fa1828d415d616eb0f1e918a2d3530ced051e830f411060a350649824ac14a617b3070d87b8aed530d1b0b8d85acc17660a2b0675879ac955374c90fa15caa61226370705c298f22855354a93d945f2a615660db30b5982ecc19d668a8aa54cde8411c20db31c4582eccd153357d0461522a62e360d6b3658542a614561e2b291485acc17660a6b068d85bacd961572985599f8a41b65472985aa85c72f6530801067685ccc118621cd1f0c833ac2d660ab3053582d542e3a75298b4a892b2aa530ced0501879742cba163538e4948a292530c9330e887b4c3f0a16230f715f8a62d660bb3067585c6c985176298f35958a61766171b28e8518a613660bb305f58286c3dc64cd12b64548a614561e2b0b5982ecc1a3616eb2614ccab43e8574299b849f0c2a853171d30e88a69c14d578298b2e960a6b0921fe2b414c33b4192637070b59829acc0c2171d0ff18cd4456814fc986768346c2e36) (ReplayFast.packedGroup 6 0x64352c1a550d6955208c2b21ac5cb43c520c5106e7560d6a06a09b72ffc9c0d62fea0cbea81ac33b41c2657d50f968214c2da64de90b7696952afab1e2937fc87ed415a61fc32c145af562fea172d0faf878a4dff21fd50fda8314ce3a252290fe19c722abab0801060097b543c5216910bc882d041a420b810be8823041982372aaf6ac2a241c261f2d05148214c2fb21ea506ec5eb56b6aa5828ad6ac7ffc2dfe09ff0b5b87e7c17be0db906768384c3ffe4b55040d8286c2d660bb3053585bac3e864f550b76937a4145e16d306288214cdeab16ad0f1453d561c261fff3dca8f28418a62d1105d756d5618460a233dca52d563fc617e3051199452c6ab0a1b05d982f2c16c95d55857a96e54eaa94d55842a82d02eaab1fff05df828bc18a20cad0f145655615121fff0558820a42d620bbf0bc785efc10fe0cdf04fa949543d3e7a5506dc92952f4ab0db92d2adb1e4ca2a49b8a52ac5dbc14465828a92ac7994170a1f850b3785b5c14de5ff9184082dbc10b617f516085e1568d320b3eac2ac7d0c9a2a36d906755c15615121fc90fe28222413b20ddb06cd831ea9f2b1f7d11665de561c260cc704d38f0442ed97b95ba149b162b72b0e1306ed85f6c59820d9b042d858cc2d4e2dfaaecac2a24100e0c07042d8796c2fb60ac737185e65615121fc90b148fc0a932b0a893d4a8216cdff2082906968222417b6083b0bcd8796c2c4e0aa722185ea562fb61e27045382224d82a0812a94ac2a24c92a085b0bed87c24155216a9060a8950c2ed9649585448201c198e0c1504d485db2912b0a892d1c907e410b6088904149bfe2be2b16a7310a87a9a9e2b0a890b938229c154e0d9b042d8796c13360c3b04a38331c107608890f84820a4da2b72f91dd6534563e861fd31156833aaca2b0aed070987ffc19461645227c947941b3a179d0bc98365c3dfe4c152ac28347aec2b0a890f848376c1b360c3b05c38591c19921ff50bd685e32c42b0d9b0bcd87d1c1a8e3bacb60ac5ac411454c15b4f29d794882a17652af25105615120ced3cf2830f4127a09a30fa1825fc19d60cf10b5987c241016178b06ed85f6c1b36085b061d8201c182a0a2506528229419921faf0564834e41aa231c0baf2c3394abcb79e504d19d99412fd79e5b62c87e142ddd69e58fa6825fcd04a16eea8f2dca9419ca1ee524d293b92bdcb088934b287c229dcb0a890709933942f9a1fcd3312956142c3e5ce504d1829fc19e21f09336c85e32b9cb6c590fc2823ba99cb0c01057687ffcfeca176904748253c58021ea72ac285e6c3e1e1efb04425fd9694ca5165065987ccc580216a70f538269c174e0d9b0bcd8216c3cb60ddb0f7d82c9c3f360cfb049d822243e1272f934b29561492ca09a3050f5a596d4ca0a88a4b2db1643f0a4da4a8b2c7ffcab0a1e1f366287ffc1346167f3b32c33c43e120ddb06cd823ec2df62bd8b532d2be461014a65867687d8cab0a5865061e8268c3e86786504e687d342e7e08973dfc8e22af0cb1fff30925619619da1fff0b8e9b16414d6166b0fc285acc13660ceb0ff587d0c3da61fa30b86833bc3e662c010f538269c2f36085b0f7d82c9c3f360cfb26d2c29bc18020c7904e789c3c77860c591e2182d02934b0aed070987ffc2f860dff2ac282c7ccd4a1f4d05bf9a09413dd66a5b2528268c16fe0cf10f848c8b4190972a585768384c3ffe79250be18364c10ae0dff2a929e294c94b6c592252c7e1413dd78a5864482a2419da0c3d049e87d0c19d616b3040585e2cab0a09a3058f82dfc19e21f0906ed8366c187616fb064282894194a08a50664831bc15920d390fa883122aa4b09cd06e697fe43d7d7925ad1299894fc4a1fff2e628268cc24b167f05a682efafc4b09cd0fa683734bff2173f341282dbacc4b1fff0bbf87d34f0495a2585448384c3ffe482505e685f342efe176d06638216c2fb61f092ac28587c19e27825853f823bcd04b1f853b5c5209618020aed39e285da411d26fc52ac287c3adf8b6bc506789ef14189d57c5842985a9c1b3663d0bde2ddae4b78b1f8505875af163e12322d05425cf1619da0aed0fff87d8ca98a66f92ac28787ce58a1f0906ed87f6c1b360a5b04cd85b1c3f767cc52e6287f74187a0aa3062e87d0c19260ceb057585acc13660c4b06a5821e4cc0972c58fff833c42cfe09a32e625f316e98a5cc58fff9b316d8b24cc58fc2833bae98b5df906765531619da65850b8e829ac2cd6096b0b59826cc2f66094b067587fac3c961f430f699ed14bff26c5923a2c7e1416dd7b458709929143e120ddb0bed8366c10b60c3b047d85bec128e16a706338331cab0a1fa30b868324cd8b20c530fc28214c14de0a893b2282a9419921fad367c5d91615120e13052496914920a0852ad22c384c1526286ca522dbe14ab0a087906499b16418a61f8520229a1141876163b06cd8216c177609c739c25a11618020a89053782dc43ee242f8a022c7e6c10b6768505375be1611120ddb0fed8366c14b6099b0b6387eecab0a087939c2c2bb419266c59330287e1418ba0d7d056c8296414dd558585c29f9e2cb0b0ced0fee830f43e860ceb057585acc13660c4b06a58368cdd095e85860c82d02dd0b08792ffc92a12ed0b0e130b1d8201c134e6505042956a1618027085054452a1615da09a305518324c18a6420538829d214c20a1f08ba42c30041512670520428287c3ee20b7105a09c21614420ab115288d51a810b0c01397c823c42c760b41042d828846a8d670585448384c13361f9b06cd8216c2ff61f470b1d8269c10a66505050f82eb42ee23ddd0bb65941615120b710552833243f920c14a482c2a9457b17105857682224c20b0ddb0fed8366c14b6099b0b6387eec18ba6605860087df42db20ad90674830644a560b41062c829ba840b0c0107098207c2e7e0cf10f848376c1b3616fb05038591c2d4e085305d682a94109a1685043083752bff317d5234c5bfe61c26080706638269c182a39110bb65efe610020ced061e878f4a4521fd50560828d287f3))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff0b8691a34d15a76ed0478833c49fda0c15268e827fc3c9e1f9f05ef9027416825e7905df5027615da1fff05588222417b61fdb0bcd8296c12b61f0706dc9387415ea0bf5045f821543f223a430b9a8f42c12414d1db08e82ac411120bdb0bcd82cecf7da0e1335f696c3418660852b08ec384cf29a422d042987cb48c594e1d870987ffc1562088906ed82f6c3fb60d9b0bcd8296c1bf60d27059d87eec903a0baf06d285b4c18666bed0bea825341b566bb505d5520761c261fff0f528214cebda54ad0f1482ab4177d4fed84039a53410b60ab10bed82222f7db17f51db556fb674f20caeb5f6c384cebda0a930f529e534156208890bed8216cce1a744cbaf6c384c3ffe0853211682ac411120bdb0fed85e6c14b60b3b062387e9c3f765b0d223682efaeddb0e130f848376c17b617db0fed8366c2f36085b052d82e1c2c8e0947069382cec188e16270fd38201c198e1fbb060a82894bcda5b95057a96db49eda0853211687cb4dad94f6d870982a4c2c666ff90bc6834b43fe95b6d87098328c18660853062987cb42eda1ead0646935b2dadb0ab114d6535b615da7e6d0f4f85efc10fe722d057687c7416c608a50f5787ae413065854bf36c5ac4dd615e6d85768384c3ffe16ff04ff85a5c2d6e1e4f0fcf82f7cff5a08bf05df85ac498da0c33042982ab494594c6d8fff911b43d4a604d05d7511b618020aed07098214c845a0aad0f1494b34184223ccbfd6c5f54855a77ad3ca6908b2ef5b0e130ba082ac4d75a084d0b19821b2d75b0801057687ffc15aa0c5d052e96ab42da61ea5055282ebc3c3e1eb905c2825341b5617ab0b59821cc1566080b068d8dd7412360b811f608324c1b460c9904f18308ca2f15aad87098214c10da178d0ffa82ab4a59942ad8709830cc10a640ad05589bd54a95b0c0106108a7442eb20b0505b15a2b62d4e737906cd823c4c15b0ddb0f84502b618020aed349687c241bb60bdb0fed8366c2f360a5b04cd82e1c2c8e0947062387c1c168216d5043682e343fea16b1055694b3418ba0b3d0bca834d2d25b0c010478833c41682099b05cd8366c2f360bbb05fd82c9c1b4a574d05b1518b6180208f104c69d432d45b17f52dca528b6a59a722d862e82cf42d7a0ad8a116c30041c2642cd0f848376c17b61fdb06cd85e6c14b6099b063d82dec11f60dfb06438591c128e1fc70b5382cec2d760987062387e9c3f760b41042982bb43ffe55cd05df85ac4155a52cd062e8275410da084caae6c2bb43e5a51cd0f1485ac4fd1a09d532a683172a39b0c01054482e0c2f920c5104ec9cb34fd1a09d505d0821841b061f3906d2831e4d78972cda0d894b365fa20b23058650b3618020a890709823c41682737904cd87e6cbcf2085306cd8216c1bb60abb05dd87a1c144e17a7054382224105217c92ea655d3610b22e80b3a6c33b4158616c304f156d3610020ced048a834542e3e1fdf0b1f9474416e95d4d85769953418ba1f231d2897ac2ca9b2fd105818c5b2f29b0e13061994532d29b0c010bfd8da04100d514d86008384c809a1f0906ed85f6c1b36085b04cd82e1c2c8e0807066382d04182a1ea50b1985e34109a1ff50b6a9d1341a5a176cba26c7ffc2dfe09ff0b4b85adc3c9e1f9f05ef82ebc117e604d8f5c8ab42809b0c01054487ffc11e20b4104cd979e41b36638d06ed87d1c3d1a0889041485db4177d638d86008384cfd1a0d9b06ed85fec3e120c150478858cc16820b9b062d979e42f360a5b0f2387e1c73597e8d86008266c170e164705a087fd411e21f8ca346c5b1c138e0dc706cd8216c3cb60ddb0b1d8596c87f17c8d9b9e833b2b91b085b18405b236100237fd05c082ba416b1648da1da91236e6ea6b0d0558822241bb60bdb0bed8366c2f36085b0b5382cec8e1a0e13054999c362e5a6ff8a386c384c10a65b0d8f968a6b2d61b0e13277a9f434152668f5043192652fa1b7df53e06918343e5a450cba86c2d042eda38e104cd51436821a08f11870825f497ea176d052d85d1c18d9410d860082d041336165b06cd8796c1776172725ba518361c267e75042985ac42d4e720da36c82222a41b0c0105a08a1a42de17c0d86008384c3e120ddb0bed820ec1b36085b0f2d8266c170e164704a385a9c198e0aa705a08214c3e5a176d06368298cb7ea0813049187fd2b7eb0a6304ea87e3297eb0c01062d87eec16821659056c5f7d615da0c5d353a85b1c3d8e09c706e387cb41b36179b042d8796c1bb61f4706a3858ec2cb60889368a87c229deb0aed0f8e9a3d4d4ea1e230f9692bd49e2a0812a57add5d462c20ad315d685e9c3f4e086706cd85e6c10b60c3b069382f6cbdca6d7504445a3d615120e1305499225418660833060a8201c180e085b0f2d85f6c158e0889041485db2b6eb17bb04e390dd296eb0dc73bda5cdd63ffe687531bac5ac4177d437584539ded2faeb0db32b1495ca2daeb1f09397c85d8aeaeb0c010b9382a9c1b361e5b04cd8349c10760b410f84823c43ee21762bf3ac2bb41c260853353a85a9c134e1f1d06cd8216c144e3d42b53ac30041c2608530b5387a9c134e0d9b0bcd8216c1bb60b270fcd8c204b4721f092f9c85d8ad0eb0889243ac376c3fb6083b06cd8296c3cb616c70fdd82a9cef6b0aed1fa09d36418260ad90b5e83172d76b16b305d9829ac1a3616eb18d050ed63ffe595504448376c17b617db0fed8366c2f36085b052d8266c18f616c70b5382cec12f61fa7040387eec182a0a25205a879943f0a0cef2dca82bd4170a1f85365a859bc3dde2dcb04b7992d2d96b0e130f968214c154a0a6eb25ac78a42dae5ff9292a8300415da0c211b6682dbac16b0ad50fc6502d610020ced0fff98cd42cd21e6904b4835a41ace095704478793c1a9e08cf05f68991ac66b6d352eaa87ffcb5aa0ceeb69ad6e5415ea0db90400833b4a26a0e15048a85c7c3fbe163f35ea544d619da7435056187b0c11261f970fdb8344cb8621fe306018206c18360a1b0b59826cc17660ab3056587dcc125e55d50be298d52e86b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a4306be82cd43daa1ebd05a08788419b16da3860082984b3460937060885f8493460b40acd1d868c600e49a38fcd8216ca34764a3059b5868e2cae1ff1375197a8e12ca5d22b751c27cc17e617f30b5982ecc2f660a6b0b75824aca8694aa385449d88c1c2552a38b5887ac485470cc906b882d02b9471ed505a05b28eea4608890f8485ac4d27964a385448384c2c760cc704d38b0443eda092d06969988a8147752305448cff449fa4523044487c2410b6163b06638b0443eda4b2384149cc8e2d520cc8a991c2b542daa0c5d0b2a82d02ba4732ad068d8d6a497a17523860082f8410220b40a291c271c114e7a22ac91c2a241c2616c704e38366c10b61f470b1d8269c58221f6d3b11c5cb4165a66239e08833228c4717a30b8e5e88e15da7c232dbc8284c166a1735055e8377418b97c2392ae82bb2b8470c5d0f118214a98470dbd0fde91124af860cdf067685e3c2f7e171d0535859ac1ad616b304d9821cc13e61f4b0fd991f0aaf871ef70b26826fa8f870801064485c5c87860c3105188275cd1b20804a1e1c7bdc183e09bf0b388bd7a9b870c0105768296418b245c3af4283172f38708732ce1c7ecc4fa169c3b19e827d4e38717332b7e9a30c9d86088f054f9630c1b3d4ec38400833b4e98616690f34825a41ad20d6704ab8353c119e0bed06c78213c149a26470f328b11ae9877c832261836e4ee8544c38faf829342dbd58c385269f20ad1870a892f3c90a0c1bb617db06cd8216c18760cc72c2183322ee870c0105449960cc8860cc9061d828ec2c761e3b049d8366c2f36085b052d8796c1bb617fb0fa385dec1a8e1f9b0b3d82e9c11121f09214187ac4ad064e8305a0834843c5a176d301e830543d8a5609292182934112e1f372a215490e19120937068b85abc13061751246e85a2466e554439901826bac88748b1042d8331cd08558438bd6947c2d0870c0105768384c3c5a483d294a9de542eda1f09041287d4c2f5a0ddb05ed87f6c1b36179b052d82e1c2d8e16bb062387eec101a0a0d37ee858843caa7eb0b2c1c2a243f0a0b852341833249162085b0663878b42eda0b6f0bd6829343edd4e838b5f829341afd5683865f829343cfd4683861d858ec1b36085b06ed822243d623081053750a0e72820c00be41d77f4b7fa7702b641c200419da0e15048a85c7c3fbe1f5f0fea948a414561e2b049585acc176617b3068d85bac1c36373abb81c200419da4ffd348183854122a171f0fef87f541456092b0b5985ecc11560d1b070d87f8c2fc6096f061196d3413a60c92b481dc00c17ce0db906e7832d43c5a5003060082a2419920c3b051d858ec1b36179b042d8376c3e8e177b06a387e6c11121f090bb687ac417620b411840823c41b3e5c3d301e9f5743e06332ab801c36e4c7f95003a45894a5410b608253bca57ff6123e2b430f3f53ff6153e0cbf0faf824dc16de0db9346e56ff63cca1f850b3791d1412de63fd840097fe41c024b5caefec33b4123a0ac30b6187e5c3f6e16bf0f718286c1c360bb30bd987dcc2dd6092b3f7ec36e4551672790fa153bf63dde773d040055bf6166e087f38de85e3c1b721e9f217e9e97419be7854b17eddae4937142fd86008384c8d1a68ad35be892447e7e085b0bed822243e1208f1397c82d041876082105108366c3cf61f47047687db4175a085306698234c3fb20c2eb5bec3004151279bd06cd8376c177617fb0f43822243e120bb10bb8833c411e20cc9051d858ec3c76179b042d8296c13760e070f2387e6c2f0e168705a087fd42e8208210b108288419be17bf059f85c5c2ede584931de8305410020aed070988b442eb20c5d06ea83864c7ba316d05368334c1b1a0853065185b4c13c60c233eba8324c170237a1058d825442eaa09b3053987a82c77b1765057688b44e5621759062e879643eba08dd0f528dca2f37b0a89061d87cec957a0cc8b8dec79943f0a0b8516e5859bc12de0a89305e8216c2c760cbb066492af4f4ba5b1905b752af618020aed0bb885eb43e12761506ed8366c140e0b870b238349c3fea0b8d055e9c2f417420dd4b85ec36a450c2403cb05ec5f6c3e124f3d3d2e833c414dd4f3dad8c91d12ee7b60310bbc55cf615da17bb04e38d51cae9a7cd0b59ec2004e2f237fd058c8b8f2c67b17f512488216c3f360adb04ed85f6c120e1707044487c24ac7a693d860082a243d6248b105a0833243f420c3b049a8366c181a45d0ab1ec36c4180217810b108e90c126a0bd50bb8833c4e5f25e011b815f0f612060b52ae1ec32242e8a1f4506cf837bc2e660ba30fa1828144ca20ceaa41ec2a242d5258d92458580f6b9f20e12a01ec329416c57fdd8fc2859babfbb17332df65bf761c261f53066982432afbb4bf5062e59f7615120a49056485cccbdb96bdd854487f242c520c292eee58f7615da1f5d04ee85b62bbbb088905ed85f6c2f36085b059d8331c6b361e28aceecde844cd969dd86769b234e2f237fd0f8c82d642dd2171caf6ec2a24aaba1fc90b1487f1411120ddb05ed85f6c3fb6083b06cd85e6c10b60a5b0f2d82e1c2d8e16a7059d8311c2c4e0cc70fdd82a9cbeb968ddac2492d5291bb0c891eb08260c18921f4306928faa2bebb1fff2bae8d66c145d775da3d883002aebb1fff0406828bcf32a435d06175ad763f0a4b54a5aec26dc126e535d8b6b87e14cf31435dbbda9f9b2fabb0c5f11b687cbc153e1751159655576c91a448d294e94674d4ba7a5d0b58834b411123f0306ed82f6c1b36179b05c382cec188e162704069bac2f4bb09bf052682cfad4bb0a89382e93174105208890bed8216c100e6a2d060a5317618026ff9042d87e6c2fb608890f8482ac4e73a0b40b82ec384c15261f2d2f8a85fd4bb2a0c15060082a24d45a08890f8482ac41052659d29069ce763f420aed0bfa8b04410b6170704e382cd4126a0cdd1166596761c26308105528216c10a60b47066396912a33b1fff0b3f82934117e0bbf0b58822241bb60bdb06cd85e6c170e0c47040692a762f2a0cad070654a761802) (ReplayFast.packedGroup 6 0x1fff3285c5ee4145d450b8544858ec198e08ed0fb685cb4199278b10b548284c3e1208a305ed85e6c2c4d560ba87998bcacc1708013a79833b2f4170c01057685f6c1b7617bb04e38229cac265a390f848317414260bb905ee833642f4217050f2c5602e177231ecb405c7ffcf7e60a6906478793c169e0ccf0b3b829f41b1e17f504e6828442c8a65f2bdf9d17ccdfa21fff04c78227c17be083f0f1f833dc14fa16450faf85fd4142265f3b0f998bca8be71fff37e882f7c19ee0a7d36995c7ce2f720a0ea8f9c2f94c3e71fe5160085a9c134e6ef386cd8216c1a0e5d32ab79c5ee4179d66f38b839148a8de71e2d0bca823b42e6a20ad06635cbce175a17ad368958bce2fea59232059983cc10b6170737395d3ce1c2a0915068082204d4e578f38f169384caf2568f38f1685e54141970f398fa85fc2a1e75a733079c7e6c73b2085b0b1d8269c95462c10bbb9c32248a666573240985a0c3e860ceb0f75827ac2d6617b30439822ac2f960cf305ba85f442fa62dbcb2b9c324c1a3616b305b9833ac2fa239e10461545ce2f2a3143241c505ce15da5a7327ca9b9ce18020aed0b9a82cd43f2a08553d39d728c18b95a73ba9983002d4e70c892c59926cc196a79b30bfa85ccc188a6db3067582bac2dd61eeb04f585acc13660bb30bd9821cc3de60d1b06b98352c17e617cb067985f4417a20b9105a88cde41b9216c90b2682d942fe2097104b785be4124a3bc8b6d9c230c18064839066f556ce10162ab70b598dc1af3671f5f2cd9c31143c9a2368a4d9c322419ee4cb30faf820d414561e2b291485acc1766080b068d87dcc17a230070fcd8216c2d060b5106498312418a60ac92799912ca996775230bfa87e6c10b640b2a259c2a242c766992ac59ddccc180217f520598216c3f367532a059c58ec198e09a72e898b0429e671e2d066f5dcce14fa1f5eab99c5ee42f9d6733853e91cceee264e92bd99c311414fa6c82b599c384c198e09a718c554cce10b663338b83974ca86670b651a728ed42ba6776931aa35b4ce139a1f5ea699c5f54ffa175338bf083044168165338fc2825ba8a670b5105e88deb4ab256933ad098924292672a3d20515c4ce3e8e0cc73099c366c10b60c3b2f19c5f6ceea56e338ba88260c3ee9763384008322417a217d104c8836447df96a3385ac8200419da17d1359e9a77483c61ec10b7685fa2986708010676859a4555d643386c88fab288670c3b0b1d824ec1b36085b0f2d85c9c138e0ba72bc95ff4e2e6663d3047289b0418d20a3b0b1d859dc2f36085b06228aa9ce7a71efb067d9274ac7a766d306728b0043d4e09a70bcd8216c3df60cfb16e58991c2cee2aa724e9c343c18f22aab1edb8fe7c2e1e1799138787c1419460bb11ffe59b4e5b9626471557859dab5a7218906755ab4e1bb6093b3ba95cb4e2f720dcea969cc01ceea61e9ea169c33b414561e2b049585acc176617b3053585bac1c36171d1e4487d0a91a736ad16005c34e1b726862a869c5acc1a5560d386009984c15d97f5385c182ce41172085906c15dd4e159a4f12aba9c2a241c260cc5056283052b6a70a0939a98382296a7179931715cd4e10020c890f98822c46d117d5386649754e2d4a61f0b6a9c7e6c6d5a6a52baa9c200419120a7112845154e10020db930298de84dca647933e29858d4146a0a952f29c2a8417016e5399568346c2d660b73051585f44146a09911bf05a94e1336165b06cd8796c2e4e0dc72bc95f14eb9260bd0ae29c20042c6a0a3504e0892b2a8a70acd059b5914eb0a64453beba8280cf95158539c589a14e100216353a94828d2a0a70dcd243a5814ef952090306d99f234ae520bb304419d7a2af270ccd1fa09544a8f270ced0515878aca45216b305d9829ac1a3616eb3ec9c230c1c06090338645364ecfba69c2bac9c2d547701559384558346c192609ad0b41823d2d327779506645264e10020c89054085a0412220d110424836e491254e93b3ee9c70aed270aed3bd187df42fba1734bd49c2dcc19e616b30439829ac1a3609eb2e5850a4e120669e306495724e16e61f7306798f5b42d660bb30439829ac3c5609eb25545224e1ba20b73067985acc10e60a6b068d827acf9614f13a2f182222ee2767dd319e55c4e2d660d1b195651c4e16e61f73067985acc17660873053585a2c13d636fcbe89c23b4ba274aa30fb65b44eb4260cc8a689c304c8a260a12aa89c304ca2260a12a289c2bb41c260c6305319708a92271f9b180396dd2a2270aed07098348c12460c5d04318214a9c2724e104765d84e9b860ad8ab09c5eeccbc566138fcc821648b857a138fd882822b4273dfb07095a84e14f21fb8a509c5c9c154e0d9b0f2d8266c1876083b21fc5b04ed15a2c00a609c202cadc616b3070189fea88270c3b0b1d8366c10b675e2a409c200419120ced048a83454186e16830fa1833ac2d66080b045583124135a0b74adf1cb0042d4e09a705d38366c10b61e5b06ed824ec111245e3066f5d78e1776172732f1c271cef6945e38544922c42d620cc8b4f1c33cc727a08730441827ac3e8541e384009c5e46ffa2d0b05cc53b8e90ea5f630f8455b8e19da080b050585acc17660ceb0f359aac2e5c7085b0fcd8c01ac5c708a50f8250b8e1512092d0bb685eb4199216b135ee94b32c9c717db0b839b28af1c70a890709858ec198e09a70664898b42ed940e3867695d8c16f15f63854482dc454a259d8bbb1c36e4cec5576385ae87de2cec70aed28b18595cbd4669630ff28b004d8f216a704d382974188a0d9b042d82eec138e0c5d14e8833a4de8216d6b4b1db18c8cc54963862e9c58e3f2a1734a8b1c2564ecc6093316009a2b43e6e5799317e5d98ed8c67a6304b29198e9f466c78bd31d3e8cd8f2166519568346c2d6616d70b858252c1bd25920b631c297413ea50630b9994d7488c717f5049b5e18e13061751069c5a18e3dc261a2a431c3834151a1708a831db68ca346085b3bd1824dc2e66535ca7d1c5ee43ead77a3860082bb43f3617bb0b838271c18ba))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f306d98382cb6a5733b8676824741a3a1f970fdb99d343fee4d3b840d8246c2d660873055987fccfba1593bb50982812d2770a1104b3524ee2c8a573cb89dc2a241c26163b066389b04179a17cd06b6538ee2c8a54eabb1dc33b410360a1b0b5982ecc14d60d1b0b759f64c3e85523b860082bb42e6a5323059a570ee15120e1305e6820b41b7e08ed0bca87d1c118e0d9b0bcd85b1c130e31432ae8500ee9ed6619abfedc78b411da1f4706cd85b1ca2e557db86dc92f6cfab60a5f0bff9776c97b717e50ff2827942f724eab0f179d6aabbb70aed07099f56c15fa0bfd0bfe87ff41006179306cb836dc169e083f2f6d9076e4d8262db061d57b6eb9b617f727b587ebc90b66e5ab36dc30043f3617bb0b8382b64166a1735043093552c5b70d9b216dc7a1caba21fbeae6dd936cd9b72b6112688f5844fa2766ab26dc7ebc3f7e17950f16821d4130e179b04639bd6c19ca08ecbfadc5acc156627d0b7adc2a242f2a1e2d043a87a1c130e0d9b0bcd82d6c16f608c7045c82db43d52775cbeadc2a241c26715b05e685f34b2b64eab05b682f94e4d5595b840a83794e4d60d6cb8add056c1bca6dab13605056eae360aecbf2dc31a42c8a1f08b72dc2bb41c2678eb05dc8591417fa17fd0ffe8200c2f261f0913809806ac4b70aed07098270c17861645368d5316e15da0e13342d8270c17861645388d9346ad0b7539b242dc2bb41c2678eb05dc859142ffa08030bc998e6c13360b9b06cd85e6c3e8e175b0bbd9f86c19ca681aa9cdc7ebcf1d5639b85768384cf1d60bfd0bfe87ff41006601aaacdc5a3c2c9e1f4f0b67879dc121e5c6b0b2282ee4f061619b85769826c3cbe175f047b822bc2c8a0bb9224d87c241112749b04cd8596c1b361e5b05dd8341c1b8e574d062e87df4e2c5749b84cf87ac4d8d675d8a24dc376c3fb60d9b052d8266c2d8e1f0720b95826ebe360aff270d827dabe370aed358d85fdc101e571bae359beac10b60d7d0fbe8c732d6370aed07099386c13860bc30b229c46c9a366d1bba8d87c229a37451b3a8dc2f6c2f360c47208d5146e11120c7f3aec9a3cc923728e105835c46e13360d9b04239046ed1e60c7ebf0dc2a243eda16a919415386e15da0e133c7582ff42ffa1ffd040185e4c3f5e164505dc9806c13360b9b06cd85e6c1bb6175b0bbd87c24d0360ce50b528ca0ad0370a89045c8ccac19520cd0b00dc2a24d3d60ddb05ed85f6c1b36179b042d830ec16f609870663977ac11da1f6d0b968332413521ea9045c577ae18020ce5045c85ce41b420b41042a829d410a21e2eb4f5c7c2411124aeb06729bbac10b617073aec87efaddd70a890b1d87dece5f208b9199585ce4195217993afc52bae15124ceb042d858ec198e08ed0fb685cb4e6454ceb8b839b28c3f7d54ebb0f99dc4ac9d70a6b068d9b2c2f1d70a89070985914eb560bcd0be6836bc16da0bb9393557dae2e6608453ba553daea6d60afd05cb82edc2e9e165f061f87dfc17fe736b8bfa949aaa6d7173338d59e6acecd655ab36b5c20042ea2098306e887d04c2561f210b909ccac3c721ed904c58362c2d660bb30675879acdfa21f42bb35c322417a232c10f2883124ad1622c137e88d9e2e4d753330663549aec1e65c6b042d85c1cd3955c6b84d3976aad8d70c0105768341c3e0e088706cd8296c3cb6099b0b6387f6c10f60b410f8485e849f2a0ad8b7d5d8bccc1e62c010b538269c1b36085b06838271cdce54bab849a8341c2e0e0d9b042d85a9cbb572c0120595b6ae18766ef30b1d5d6aec1e66caaaad5cdff43f662bfd15b05e6ae16e624d134d5c5acc14d66fd0b8d5c282c89563d60b0d5c218415b141ab870985a3c2c9e16cf2be253aae15120e1305e685f342c9e08ff057f85db42fea1f4706638366c10b6099b0b63992aad95761f320599648c10b664ab8b83905ca89573fd137e85e2ae196677cb37958205c106e0c9f0f2f85d7c11ee0c6937c55bcae15da4b2b0fce8217414ae0a77040785fd418d258caa595c5fd49a55732b8fc58212c13660873059582aac3e6a4178a695c2bb41c265e2b05fe8200c2f2e17b7044e85a4c2fee0c693325584ae10020b811c1e82782bc570c010576988ac2e2a1f15048b878dc15ee0c6920598216c2e0e0a11049a588aee8560c690f2b879dc12ce75cb13605d0ae9396778b3c15590ae3e721f65055c5e0ae18020a893fc587e042c927acb04b3580aed9625728a015c5d4479320bd10f9a9434c16e577cb85448384c179a17cd054b82adc2c9e0ddf047f82bfc13ee17f504a2835b43e8e658b06635d72e1876163b06cd8216c1a0e1f9b34e5c271c82e549cb860082a243c8209410b18878c4169217b7053b8795c2fea094519fe85c22f597094519fe8284411fa66f3044491bcc10b60cc704d38b0443eda3d2d0f9385e6c19b60db0bc65c23f43c6958cb84a2992c42e4e08a706cd8216c13360cc73a91823b42e5a78b0bba5c200419da604b26c585f4417a26c4b05a882544ad16385d3ca58320cd962171d1ade85bac17020bb30b458ef32f29708010fa195ca42dd60b8105d987b04a3c1414b85bd85dec1b36179b0fa3828ec3d4e7d12b325c2514142208fd2379878bc2f7269313c588284c8a1608a3042d8789ad8970d1b058d85c6c2d6609b305d985c2c15160c8b06d9879ac70ba6a32b025c2dccae264712bfc5d648cf846560ab7c5dee2c2d1e778b8f3b85fd4128a0a1112be5ee2ea71608f70bfa9648cf846428aa9c5c2514dd1617f505e79d62c2f725752a6c5da62c17a1758b8bfd8201ccb170d9b042d8266cea4666f2b4c5c322465821e512b458e17442ba3679116083122dd1717f5249953a2e9226085b3e7c55a2e10020c890f35835ac17660873050587ecc189222c105c050a2e11ee17f70f3b85fd4ac154c8b84008322414d61e6b04b585acc176617b304b982dcc13e6094b04e58282c2e361e4b0be882f44192679d105b282714b6170c4905c8834a45af9730b8535879ac1ad616b305d9821cc13e60a0b0fd996d4aaa17) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c870b5f5b05e19da41e70f429005c158608930fdb87fdc3dde17330ff19ccecfeb6081aa00bc36e413ea4fe6aff3c2a3c82e60a9ea7f3c33b4a7ce16fd0f7e826dc17ee0b432fb3833ac43125126a9f3d379c17ae1f773ef3d371c13967f5b2c135379eb3ce45e70b999eb5416ed45e7a0b39389af3cf17f520ad5679e10020c890418830c42cae5ea330635079e10020c8922e382bd4fcce0a612173820c418620a310fc48355c146e09b70fdb98b9e1c027762a173d7d9c89ce1f770f7085fd4153d74e78f9788db42ea20938a273c33b48ece0ac30b6187fdc4fa20ab30b598206c2e661ee2afb3c33b42dfa1efd05fb836e4bd7627d0a3b3c36e482ce4f271bd09229a96cf080106448260c7ac224d10ba8837441b2209910624984ac1a4a17212d185e59e19120b650f128249418920c9306169f0f282cf4f2713e85f99e1b724466af33df1ec19d96e67840083224d8ce0e090504831c43f620b810b9883124101616b3040d85f8c3fc60da32ed05b19e3fe60873048d85f8c9e0e1fe2a233c200419127fa70418830c43f1209b70fdb9868c88c57fa7a5d39269c11261ff73dd382acc2d66757b3afd5ee9ed74e17f50b5f5ae9eeaf67326a5d3c33b42dfa1efd05fb82d0c19d609eb0b59821cc15660cf32893825942f0a5aa730748f862934f64a704b29129c2f0a166f23535fa9e15661fb30b59821cc14560ceb06b5950d28d4f6a472d535ea9e2fea0b8ead53c5fd416dd6aa7b0299d29c2d660b7306759d8cc11860e0b26098240c67e174a784058346cdbf564a7a5939129e3eee4f2728549c29c914f17f50b7b5c29e19da5c533429828d42fa20b551ba882dca9e4f0ab306d987eccae5216b305d9821cc19d648a8a593d609cf04d732784009d49c3ee60bb30f15858d4b17639e905c05d49e100217d105e89714c12a2092b05c085ecc2d82557aa893c5bac13d60bb3043982fcc19e66fc6a713c3224ebf616b304058346c655a422704f58cde410e60c490679899b2844f64eb0fa15f09e191216eb19bc82ecc18920bf33d095909e2d8e1fbb233d5e09e9b8e77c6ac13c272c179617cb0b5982ecc2f660ab305f9823ccdf8f0a09216383822ef8f0ced3afd85acc15660d1b195696124aff61fe3050483824858e3d6d0b2e8294cf7294dc7864485d14480555c7ad3995cf2cb8f0d9b04235171e95f64cc7064482d142e8a0bd70fbb836e42e660c4505b28272c179617cb0b5982ecc2f660ab305f9823cc4fa22f5f0704827d4858f08010be882f442d8231f4a663c200419127f470418830c4136e1fb70b2b97a8c1b7260c6a863c2fd4e1a560c7862295fec10117f47b1238799412ca0c450ffb82fdc15ee4a8722249c51c2dee0bf51a819052c1aee08a505dc85e64c5d20a613e298294419721f030fa1948a4ae5249f91c455c51ea90e5147bf239851e10b61f9b37435f91e100e0cc7160887db4ec8f0a8907099a4cc4922163317dd5691e2f72092eb523c2fd4b926329d11609b1eac48f0ced35c382b0c2d861f1304f68344c3fee0db9382389f44b08f0ab30b598206c17c5704784fa9d7ec2d660ab30405970c417c60c1b050d826cc176608eb0fb99d8cc1a056b87867699a1c2dfa1efd061f82fdc1b724e873ac39a61c197d758785fa82d0c2dd6388b05d98e7a44d1569878bdf85ccc699a64a30bd78216c1772737b3743d69ccc6654e87853087b8482b60cbeb343d921c15ee0db90b999f21ad50f09c12f2952a1eb2465c6b042d8229cf1e61ef6be43d321c2dee0bf52da45321eb2464b7b2b055521e2f720976b243d7c1c1b726cfabc43c30043f3617bb0b838271ced260b4125bd91aec19b15f0786dc9dc1ade0f58bb05c053c1e1b4647e0bb83dec1cb40d570786448312413ea22c0bd83c2004191217332bfd942ec1c120a090b6085cc4f40e16b30405829ac18920d290f6885dcc3ee608f30679826cc176617b3043982b2c143617cb04f587f8c2fc664d1330085f12f40f09f53afd5681e2e667efb0400921ec170257fb0704828242f620c71285d9601c2d660b73057994fec1961580786448202c2d960c490f6494fec3ee608f305d985ecc143617cb1f2355fee13e61ff3226885acc10e6091b0ff194344c0c153fb8400832242d92173118fa87b42dbf7763321498f5b2ebf70801064482dcc13e617d105e883824141216c90b60822841a522060bf7dc27d42ea224d105e853bee18020aed0b8a87c54126a08debd7dc2ee4155d5afb8bdc82ee43d9d4afb86ab82a3c2e9e0acf0f3b836e4d4f64cfab67dc5ccce9f54cfb8b99953eae9f7487b13e8553ee161e487b13e8942eaf1f70b710f848c8b43e0948fb8b9a82cd4fef61e210bee9e9cafef70c013bbd8236410c20b40bbbdc2bb496f61735059a823642caa6b7b8f5e8317296f74f9505765cdee3f36085b3499892443d4a317aaebdd928c10b61f9b32715d5ee2f0a1eeeaabdc5fcc1c11657b860d826cc3e160d4b277e5a5ee2f4a0b850422858e4785a0d98a0bdc214c18ba08ad05918d8b29cf71f9b3b3dc5eec138e467ab33dc296c1b4d467b856c9834c2db15a7b84528d2b2d4f70c450f3b529ee2d621e28b93dc30043e125ee5213dc5e843cb17c7b851a9a14c8e516c7b8400833b43dea50a92b5d9914ceb260a34ac3dd514c2cad687b85668267a90f7407b067687ecc6f122b9ca03dc33b415661fb30b59821cc19d6081b06b585f8c3fc666010b2e8c42297770acd0f4f5ceee13061e39159687e2c7be232acaeddc5ccc5f9a0ceb057585bac2d6609b305d982acc2fd60beb05f98286c716217e31ee687f8abd775ad305a15baee3e8e206904635daee114a0884ab5dc7bd4a15258baa35dc218416697abb9a6682b5ab57742bb2ae85aaee18020a890b18834c414ee5cbaa15dc261cf97739a10476572ee2e6e6cbb8f16823342f2a0e0d15d48b04289773ecd05355e2ee2e0e7fdaac5dc7bd42eaa0a34a45dc260c565970bbbaa982822a1774d3b398587f8c4cbe0c230649973442e36089b0b5982ecc10e6) (ReplayFast.packedGroup 6 0x1e850b9982934d90557cfaee79eb3c17720caf04c19b8cc11560cab0b59826cc19d60b1b26145773e14c2660ab6e7da73c1986087706af82ffc16fe0a4d22529015ad39f61cf3f875273e17726d5318039eb3ac39f76cf274195a0c9d9e6ecfbd3b966da9d9f0a4d0f9b5db3e149a0d9eab67c265c3f2e4992a367c7ac4e9617acf854499f749b265053221987c24907a0cc8a167c2a7cb36d7ccf8b589fe5ab99f0a89070982a4c125a6b330bd683324184a4a7aac67d79e4850568cfbe5d8311a919f0aed04cd8596cbef20d9b0f2d8341c1b8e7c230b9a82cd43f2a0abd062e5ed3e18020a8904cd830ec8545734f860082a243ffe099b061d85b1c96f6467b0fdd8296c3fb61f09044494a8c177d694f8b22837da929f0bb906d75c53e3ffe0ceea8a7ce8b4e061614f86ed8366c11f60c78af27dda3cad1e7a5ca727c2c0ca731764f8bea9193aac9f60531bfe942da8c9f0db904ac85fd413ea57db2e279e13c2c8a1ef130f996d5ab89f638f3c2787bc42c8a4e3b26479355ccaad784f85449be3c10b6163b06638269c580264a30fb69cbccaf856f8f860082bb43f36170704e392deca4760b350b9a95f0c18aa0a553d3958e3e19da1f130fdb827b41a26674d2d238206c2d660ab334c79663e4fa25e96b4c7d38ec3fed498fbd4993c9c4fa249b6b0c7dd84c2db1418f8bdd8271c6a8e4b7b3b0953a3e6ffa7632bb47c2f94d825568f85f28b0042d4e09a705d38366c10b61e5b356954a3e13ea5e96b147c27d49e4e37fd2fb55723e3f3648d3232b5323e911e788f06ed8366c2d4e608ebc47c2cdcbaf648d33ba95223e12761e5b05d39823e58025d7b059b5fc3ef6ee093305f287f94580216a70f538269c174e0d9b0bcd8216c3cb60ddb05dd8341c13761f9b04e3824ec13ea450eaa87c2844d4f5650fb0638595a8a1f0ced2c0782b0c2d861f13044987edc159e093f04f68344c3dc6081b050d8386c2d660bb30bd982acc3ee616eb0495836e4fdfa5e970b5f829844fa21ff73a07d2dec1112467b056c8d604e4f5580f840083224ebee08310618828c43f120d57051b826dc1c02776306dc9831c600e1656bdfbc3114b3665af737ab8bba43e8608c30b5990b4c14d674c8b6fbc7fa4103257dcbafbc33b495ee16fd0f7e85d3c187e0943067585bac2d660bb305598286c1b725257065f96bdc17ee7523345697b94bff95af7862289f44a24d4af786dc9b3dc151e1f1f296987ddc188a7de6b67bde3dcb36d4cf78622921ecebf651270b599089af1ef0a6137bb9059cf4ee40f710b6983de2fea4172a07bc2e3c2dee7753059f5bdde18020aed0b8a87c54b76e67e9046f5edde18020aed360b87bc4872e09f52c3b9aedc2ed21f6906ab82a3c2e9e0db92d3b82984ecee455330298dff496ce090f05dc85cccec766b5d05875b9dee3e64e77bc189f91aecef7a7705c79ea9c9ed6559abd3bd3c9c6f415a77a85b9c9dcc9ae7aa6b93bd052cc8ee2ad1346b9724cf8a67ea7048782944bf6e642ab23bc2e3c9ed60a112acd561de18020aed0b8a87c54146e1f1f061f836e49f6d5fb78f81948a4eead4fb7a85493c9cf76e67b7846f91ede14225bb6bddbcde84e14d5bb78bfa92eaad76f7f5731db836e4a4ae7034b1dbc36e4a26e4937339b996dadb6f0a6b165e85acc12a22d46b2dbd66dc153e0a112c9b566de856e69b7bd49926de10020ced05e88254416a2568b395b85acc19d61f4336588320c1136171d04399114c1c1670b6b95bc20041566080b385b50ade10020b3319569f5d41a36089b0b59821cc16e60e0b2c5bc2f4412a20b51385bd5c1c170150b7b0299aa9c655a0d1b044d85acc10e60b7307059d8cace6f0a610b2292cdc2fea2a9cb59bc5c84c2554b3785449364ccfba78ab2489921d48826085b0f8483324198e16a90bb6878b4167d5937854f85914b6ad4937849b82844c7ad513784009775c14c20961047098f5c17020ab30f59836cc3f6616b304d982ecc10e6094b067587e2c3e96171b06b58591419120a890676980ac168a17450fa282314e9ce0bb926c999f7490ea441327718332411121f0906f7859bc16620bb10bb88261481c60a0523118367ac7af0c890fc48591492ad5dd784008322419da0cb5376b820c418621f89070085914d8c650a90b1a828d416aa171d3124829aaddaf64d70b99833b4fd4e6f570b59829acbcce1e2b049582ecc2f6616eb070d8230c3e860c830b8e85974ffba1fe2b26bda35cfd4e5c9328549dd5ad1af32ad068d85c6c2d660bb306d99bd5afeaf0db933ab91d5adeaf0b7305159dd5e2c6a5e17051a59d5ec1e63006a3abc5914d6ae6d56adabdcb4cee256b57ae358216c2fb608890f4f878b48bc65e0104765b55ea2ae7556a6abc5ee42c5d7557a22b9555ec72e4d92b2abdaa9cb5f608390bdc92d9c3d9d495784009d15c19115157840083224a4ae5c573a2b9115c9b262ad105dc87e14165d465785448266c650639d906cd85aa4c1595257867685bf43dfa09b736745715e10020c89202b9d15e10620c31051898b9a88af59232e358216c2fb61ebb0bdd8229cbf2e0888a02bc5cccb6917f9786289ce5abf2f0c0105769584c2f723f413d058304c3e3a16bd066c82884143173978b9687f143c516397bad58aa72872f0ced056185b0c3d861f13044987edc159e093f04f68344c1b7258970f428259413ea52970f7197a5e10360c1b050d85acc13660bb305598202c11d61f730b759d8cc5741529785309f25cb48e4732be4bd425c6f4208e105598e22c2d6608c30fb5832d41a055897b78b829842c8a5847304b5425ec42e16beb04bcde84a42e16bebf8bc260c1a4a0938b78bc5914842e4a17328b82acc1b6616b305d982dcc14561f6b06758282c2fa20bd1051a9545c1aea0d0305a15545ec8660c88b28bdd85c17660b4b0f15858d410026f07040082f042f8208f90f775785e100217d1354382f42ec2f08010fb98282c17a2095105c096774ae0d4a178b5f82844a42f5a473b895885eb48e4e8aa10bc2bd417ea))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x766b7e009b5ab040361f328a37f0061002175104c18374417a20d9104c8984ac2e421f21440085acc13960ceb0ba185ad412064179219982aac174a087304259e18b10030c8904058262c2f164ddf062478006177217b93fff912ac14157fff8f67829f4dfa279ab3b35829ac2cd61e6b0b59826cc17660ceb0fc58362c2e360c890f6c94dac93fe0d2505928312419260d9104818374418721742a4ffc5d44e3ff080106e88980413226b36bf7fc2a2417521fa9066453bfe15121fff0b99829f4dfa21fbd045f829ac2cd61e6b06b585acc13660bb3043982dcc2e16094b04e587e2c14160d8b0b8d87ecc84fe0baf3b35828bc3db217b920bf87c241112437f38bf834942c4a3ec10f0f82b2416e20cc92d42972342c75437f8400838642e420ad905c082eec2e821f4106cd83744f69e0d5105648fb02e2ff26011ba5835447d81417f86ed87f6c1b360a5b04cd85b1c3f761fff056c9863c1c321e1f0677858947a0228191bc0509fe17724e7b042d858ecd0fe088906ed87f6c1b360a5b04cd9909ad0ff0a89059898efc199209290b528fb0410021fff06779c2fc138a1e1f05b282494192654d10611837a419827b3eb1dfc7ffcc6e943bfa65f82bb2fb7f1fff2adf98dd415127ebf0664556fe3ffe0c3b0b1d8366c10b60ddb249d822fca97e0bbf2c67859fafd7f0c01057687ffcc97e177106b8859fc177e1eb105a09ed3c2cb60d9b0f2d82eec1b8e54bf045f92dec997f574d3e6885b62a97f0a4d202b592fe3ffe1f0906ed8366ce69e6ecf045f5c2fe2f320b713c7d9853c3e117f3f86008221cd8d61e5b0510821ec2db1673f85a897dba8e7f3581213d5ecfe138a22c11a855acfec23e6ecea59fc330c17fe5d9ea99fc7ffc827e09df05ef858fc14fa653f06599fb7c19bd653f8b99984fc89865e4f27498337c15ca7133236f584feca666c82a09fd70fc8c7e7a3f065b826dc3f6e53df053e8edb28c7f403f0f575e8fe19da3a6d211f830742dfa1efd053e8dfb2847f2efd221f821fab87f1fff0b7f827fc2d6e3ded05d7590fea7be0b36a21fc7ffc907e2efd2bef980fa907f1fff37ef8f344c07f53df04ff500fe3ffe0baf06d794f7adfbf1f7f067f8f3441b5d57df8fbf833fc5bda0daebdefc33b413fa1f34b5efda2b48d1a4a13268954f7e87be63df853e95b3a87bf75df06a285f5c191e439ea6efc7b64fe2d75dfa22f9d57cad1e0a7d30ef85914e2664d93057291b7ce0bd61df84a29fb7a83bf0ab33b0b5fb7edaa644332f198216c134e635f21419c17a8dbf0bb9345691a34b19e5e7906ed82f6c2fb60d9b0bcd8216c1ab60b5b061d82cec188e16270fd39928c18020a8905768384c3c5a176d0bd682eb419920ad1042985ac4fcda29ad217182a34111a0b41062e8596418c1635f86ed820ec1b361e5b0b6382a9caf25755fb62f9157ccabf4c9f16005157e2c8a1e2d18038266c3f360d9b042d87d1c2eda17ad05d682a241c26163b0b9d8269c81660cc9042985ac4b99e17b518038266c1b360ddb04239218ad8bf1733382f87f943e6608b32bcf5117e15fa0db705a78297c2ffe5d9eb82fc32d43c5a749eb02fc97b414d60d6b0b59821cc16e61fb3207755e7e1c265b9f25cf8323cb93d5b9f87098227cb93d4b9fb6cf95a3c1a8a17d721cfc597c16be5d9f853e9bb3adb3f0a890709829848d3e0d450b6285f5c2cbe0b5f05cf829f4149a3cd134789f14c115e0bef0528969ec600e64310bbd51a7ed93e0e12bd4fc2bb41c260bfd0ffe87e4caba21e8730998361af93f0e132e4fd5a3cd93f0853264fdcb8c134d749fb7b7826f4f13e0a7d25d75e27e18020a892b8f838443e220a910b3385d9c3fce0e1705cb8315cc23e5a6eab8fd8c7c15fa0d9706db82d3c14be083f0bff9847c995d631f860082bb4bc3e0a150b8a87c54142e0a370f4787c7c193e0ddf061f824fc823e08df308fde3bc4bd9411f8bfa8c6b43c695e1f853e953bcac3e4eab0f9f5587eb0de0d170b4f87d7c126e16bf065f82a7c1b1e16453405829ac2cd61e6b0b59826cc17660b7306558282c2e561f353f7783004d7de085b0fcd85f6c2f761787052387c24101a46cf05a085e84553a0ad8b5f7c2a241c261f5b0b1d829ec3ef6080705a38331c184e176d0f568b504753a16af2ea9980f419920c6d060a828cce0aa775cbf77c2a2414c230073b358266c17361f9b1d4e85abc1b36179b042d820bc1a761f470bbd8209c2c760a7b3e679f54c2ed954ef85c79ea9c142246f2bc77c29ac1ad616b3043982dcc3f6637a12077c2f44b3ba5f6f84a895a2adedf0a89070995b3ca2de17cd054b832dc149e164f0bcf8277c1bbe1f7f047f833fc15fe176d0fa38331c1b36085b04cd85c1c92de6ecf0f9f525be2fea75232e1d545be18020a89393787c44152216670bb387f9c1c2e0b97062b9bb3cb4df0b170bca85fd46a21726fa7d7835142fae0c8f0b478227c193e165f0f2f82d7c2ebe586f376785a7ab0df17f5047687d1c198e0d9b042d8266c2d8e17073a91945ca9f5f0c010576962bc995e4baf36d785c543e2a67b6a5d7c2bb41c2609c305e187afcd1e617f534675b6bed35e65af0ba782b3ce35d65afacd79c6bcf55e0cbeacd7deabc2d7d69af853493abc1b1d71afaf578355c151e098f3d53991dabd5f46af0faf93abe2fea4cb316088216cf17546afad579cabaf55f4cb33cf356abe153e17f5265995f6ae55f16453657824dcb36e0a61154e9eb3ad95f17f52ebd532be15da0e1305fe87ff4157e17f52d5d562be2faa5f2f057e836dc169e0a5f041f85ffcdd9d5f2f8400833b4e85e0d810534859a43cd2096906b48255c111e1e8f06a78233c199e0bed042785914aa5e0a4d3c97554be8a5e49cf0707514be2ea273babc97c5ccc4c8e0b850b8783554dc5e4d9305dc8383c2ea248bab717c2984600e2ced051a9602c17360e0f0f15948a42f3608a50bcc82ecc3e06177b065c87dcc14a20bd0ba17c200419da6dcf050a824541a2a0c3704c785c7c3fbe163f0f1f85b7caf9e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96d0b538366c108e0a270b9182833f0c317f54830831a414229d810b228283cdcee17b90f99822cc835590618f3b832d4d36e0a612bed6018618020a890f20825042c621e310498834c41a920b49053382d5c14eec7a148d0b56838f430c4d5dd0bee8613ea498eddd0c795c18d21645519085c241bb61fdb06cd8296c2d8e1fbb0f8398a3c14224b7b04fa82bb59b424f6b0bfabc80415adcda1b5538235c877e4b67056b7568690f685a10f2b831a54642f2c0c2d0f0c844fa26e6706f29eaec2e6e0dd725a985e543c5a16fb32e38383323430c4d046682734aff6487b4f508299d65421e56cf50c5c5d654208f7057b879dde542d8c106f289b041876163b0f1d8366c10b60a5b05dd87e6c138e5a7325bdb91042db1f2a18bf2aec836543080117af89f45fc8273d0d150c7ffc142a0c17070b830dc2c6e098f044f8277c17be083f0f1fbc2841bca17e5063489b0419ee163b042d87e6d914209f50be79571cbfb9c8a18faf879357181f0a1d79087d7c46fab8c10f268313419eeef210b229773c9d260bb9299f7bc877f025e4ed790fec84189ad721067b95ccd8981d7218f78859342dbe17f51f9f969ccf09dfb21ab99bf4837643dcc155908ba751282adc0d590fcc85ea829321154e7cc8610020ced0534b950326437f0f04e69521b464317b9046b70c87c5020af5355d7f48618020a89796087bc50a42163106988299c16ae16377140bd50415ea1737365d834db0a4308010676bf704142a0915068a82c74182e098f0680837b5718217d545e0b38842fde4d330522aa50410b609a71600ab8862fea5146e710e3f05ac420a6126999e79bac430c89180185b7c2e9aac213da8bf08418360e1b048d8bfa4136617b304398e4a43d161ff331aa8282416520df906ac88f23f8431fe30529827d4ab667c2704616b087004294210ff187f0c2fea09f5127c650861912081b050d8246c5fd216b305d9821cc10161f7305e587fcd67820b65050482ca4189216c90be882bd4a28d8021960085a9c134e0d9b042d8341c3f3609c7307b63f0619120c93068d8226c2d66087304f98206c1c161fe315a185b7c2e9ac3c1050488be44f918bc184899ff454781b3c186448bfa414121ec913e468f070782c3c185309e79b078309f53bb97f707fd829dc14f208345b3b83adc10534b17035b8308012bfd921ecfe1e2f5f13e8bd50444fefe410b9f7170610020ced0b34879a41ad20bed040e8aabc1b1e0ce505f28b0043dc21ea704d38aa9c2f36085b39e97fb0610020ced5560b7304fe1e0a690b3487a3c555e0be516008303c134e0da7042d8296c3f3609c72d39a6b0696f6a1811aa36ab06119adcc10bc7a2503e583bcc1053482d9c2eae098f0f3bbd504fe1e09cd05c76f3073982dcc184fa95b3b398398c16c60828542c6e0cf75c60827358981d4c1960095a3c134e33c93a91713062c8a0a112df1bb9037183237d364176307a182c0c0cc60c200419da16690f34825a41ad20b577ca074307ea82a0c128a79fc3b418316450f2b7030618020a890576a0d04128216310f18834c416ae1e577aa0834dc139a170906ed82f6c1b36179b0b2385b1c188e09f576a085f8c3fc6173706519dae43f860d0d062a822dcc16a0c5cc1a0f5504fe1eb5417aa08e8b42deded4184fa961235a830c890b4485945db01f54185fa9015b6a8317d54ca07550610020ced72a0c59a43cd2096906b4be5063d1e0bed6f20859db32837f0f04e69c0c352831f9b2d399063b128308013f8795fec90f62f5f046685d344fa209bf7f20c29c4f60e0b80ef20c59144c8d9e4185fa95b3bdc830a1104e69364b9c8309bd053eb5904139a082eeb20fd10414223007049b8345c3ebe16bf065f82a7c3f366fd1042d829acfc8e16b3057a82dcda881924186009f91cb91e085b0bed836ec2f7609c7273d9f96c11120ad930c791cfbe88362f304176d1061072d300ea20c29841b728440f220e860412eda44192f689d4416e58441b39f82f43f083a18104976e1074302082eec20d059d9081984186dc89543d0830d4505af966db90830937216762106126e0bf5321f6c10617ea53dee820cc01c3f363f3f042d8269c580264a33d2e6fe061c2e16370b8f87f7c46fa655f2ee763e063fce0b97058bb5e0617ea6ececbc0c5f55cf03c3810bbb8259c3caed381042d87e6c2f7609c72d3992decc3e6618f0bf29c51ba703163b04d389b0458027146e1c0c31a4142209e70f6b987ccaaad9d81a3279fc3bdb030b910f686b606415a9180e6c0c36e4df8d8d8186edb18043fb5b5818b388a50bab030e130f16835b4175af181042961606ec9e7f0efcc0c5ccc14fa7ea7065a9efdbd303080106508c1f3930308012d8583223e3030b2327276c606115e0daf48c0dc4ecb8d5e1818bfa82afb43036df70576706061c26099306c9a5c041a5e08010bdcb6a0410ca166504b28cab47f7a171b044d82ecc10e60db3070589f44b16dda81e14083134188ae28137e8829ac1ad616b304399670cebf5e281a43d89f4499edc281f380a0a06931e09bd37e8829ac1ad666db0b59821cc10b60b730fd982a1c1b0e27d10be885a4418fe179511a86e2070102d881e4409bf45d103605313e89aa9b91030a6b0f35835ac2d660bb3043982dcc14161fb36b806020610ca166504b28cab47f7a171b044d82ecc10e60db30705b5c064fa27632cb80c5fd5ce031ebf376787b84c0bd87018f78827d4196a9b00ed80de6adf8019b0186dcacc042faa17f527b59316cc4b5b301a59f87afba60379e70b57a280410b6163b0b9d835ec100e0a8706c382d1c134e0867045aa94043f8a08252259878b47685a501854482bb41c260c150f5285a94f1c60853066492a8cc07a3a510b8183144f99e739723469af7c2cea1fd9055885f7418ba1f2325fa8296c124d8e01860082bb42e2a1f1506ef828fcb76e08dee300c366c14b616c70fdd90efbb4030a510668837441a42099130956280694620c00f900d5d3492c5b20196f6b8805240369ab05b978806e356) (ReplayFast.packedGroup 6 0xb43166188325d8061cc318fffbc0c42d2ec030da18c7ffc2f3ef0310fcf790c63ffe0cb7781885adb08631ef10622879341b720bf50f70b1d44dd464bd17cc07c0c7eba2803106348799c2cae1f776018c36e5af018031dbe88205c106e168f064f85d7c11ee687b04cf836e56081b7d186dcb1f443cce16570fbbb5e038fa39bd155e887f4414ce1fd76bc066f461c22166747c06af47dba29e4169e8828dc3e3ed780e9e8e0f44151e0bf525dd94f7c3d3d83d1ebc08355c1b6ec0d12c3d9fc3bdba30857043b8357daf018dd1fa3082b7beba30937068b85bdc157e0d3705c78237c3d7e169f058b82a7c18d20db977688aa7543a247456c60831342c8ad04126c96874615eac8410530859149b2647450626b6303dda32c0104d38216c3f3647456c6083134600e5e4ef368c200419da0a7d7168859a43cd2096906b48255c1a9e08cf05f6820742cee1e4d0f709ff4bc5a30ced5668824743e261fb704f68344c3fee0c4543a86b34719a2a751067b63347a9a252570f2682fdba9a3e4d10f26a9343c9a3c4d15268c595cdd9dc4d18622ac34309a30c4d21ef85e3b71a3b7510f718206c14362a8b0b5982ecc11c241ded868fd50410020c890418830c4a18dc0d18626a210301a30ced050e83874197e17bf053e9495c189a1e4d21ef82fdb6ea30c4d0f26821fca7be1ff6d3a8c7934f665c751b1ef8345b0ea3674d040d88624b31ddb51b0639bf445b520808d5a8c5fd52921cb51a0b3966db16a30df574407cd461bea564ed9a8c32d50322a8516ca885f95daa21fff31998216c2c767eff74287b5463ffe09bd37e8829ac2cd61e6b0b59826cc176609cb0fc58282c1b16171b52c87654619121fff5a28826f42cfa6fd10fde829ac3cd60d6b224d85acc1766087305b9827cc2e16094b04e58282c2e361fb3452882ec413eaaa5105d7909fc1bee27d10bf885f4417a216c905a88fb0354a3766b13e89b5ab14a31fff0f84837dc4fa20bbf0bca85cd41a0e088706cd8796c133616c7043dbd144175e09f53b357d1461772467ada28d542d30a2468d224d8222557224b7b06cd9fcfc1776a790cc28c7ffdd0a3fba106fb6a1463ffe167f79c89542c3ffe805131998216c2c767eff5fc8601463ffedf915fc8f5d841beddf91a24d87c241112ab9106cd82eec1a0ea79106e38796c2cb69b90d3c8c2bb496f61735059a82b643f2a6b7acdc8c7ffcebb20bbed5c8c5b1d16c24b7b3f9f7ce46137a6fd10535859ac3cd616b304d982ecc13961f8b05058362c2e36d590d6c8c59344fa22f5f225d94fec60b9d5918fff9942c3ffea59185df85e542e6a0d0704438366c3cb6099b0b63821ec15b2467b30c783864175e1e1f0b1287b64e2fd819186dc87ffd9d22694eef48c2bb41c2609630f31905eb9d231fff05228787c19defba137e8829ac3cd60d6b0b5982ecc10e609f304a58272c14161fb313e89cc2c15c6a29104fa9322bc523ad4105c068a467a020dc50f128fb043e6217f10b7c87de3d923d4917c08b32462fce17d7044f836e52921d4918647be043292380917c0882a2411921e49047b831a43ec6173370f0826f42c8a449b044495bccfe7e8b610b9a8366c2f2a72b0c048c2a25f02208c906a28597c16bec511049982f943fca0cb370f09bf44137a0a6b0b35879ac1ad616b304d982ecc10e60b730fc58282c1b161fb313e88267c2f2a173506838221c1b361e5b04cd85b1c10f6467b30c782b64115e0bef070c9d9ac2c4a0c431bc0714470c22173370f09bf44137a1e6b06b582ecc10e6172b0fd987cd44fa2099f0f1685e548de6173506f285f941a0e170704439656c1b36085b0f2d87ab4133616c7043d919ec7932b180c308c23f43c8a48cf33798216c198ecc110bf282ee43edab1810f56ab0444fa21eb306d9826cc17660cab0b9587cd413ea2d40d608c27d48055cc11d4088341c3e0e088706cd8296c3cb616c70653821ecef69f811ec0885f94fab5d811f40893aac82b5e8118ff29f56b50230c0145b085cd4166a0d9b042a82eecc3560b40d008c2bb41c261fff057e82ff43ffa17930fc98365c1b6e0b4f052f820fc2ffe1eff06dc9076d47c217f74df0b4f841266fba0cdf0c26f43f7e17952ae885cd4130e179b058374f87c7c21fbec9f0de70c1ad5e3e18f16932bb47c316453d4f87efb07c30b6d040a835b37bc31f4706cd8266cb4e5ede18676a6784142a0b1d0b1b8263c2e3e089f0fef858fd63c2a961067b836e4188aa2a0ccf0f878414d20b57064787a3de3c3d16158f0ff98482b5d1e18b48827d42fa1e1e1e3708351417ce1fd7054787c7dadc250f3040a9c4ec10b61f9b0b838271cbfcdd6e1d37087ddc18d2415ad370c311502c1c6e1860082bb525c217150f8a8285c146e1e37064f830fc127e8c615bb082bdb25c3d8e10f4287994188a0b850fc2a338529c2cce12a87a5e0359c30a110b2b73386142208f6c670c300415121e4105a4b9e0329c3b8e105b38355c159e6a7b0634bf58371c31e6f4bc07638619daff610f8987e5c3f6e0c77056782d7c13da0d1333a6a058414c20db929477fd8766c217e70beb820dc2d1e165f4bb0831a411eeb76186dcbee83aec3c761040065d861b72ab614db0b2d838ec3164d2bfd921ec5ebe27d17f2066d863de209f5201d6ad861422cb61fdd0823db16c3099b0b63905cb66c30db96eb082d9c1aae17570ba7bee857cc1fd61aacd827d49ed5dd61fab0b35843fa20bb7403073587b9828160c6b0fca85fa41f5618530a5584176ed160cab0c20041912b1610fe8820c4186209f544b085fc42caea9618634983ccea45896184f99212417e5b161c030b4586a1e60815389d8216d82c31f9b2d39605873b02fe618bf29c56b7cc30c010544bf1841482164104488324412ce0c690508a99832cc31e2d0bca831d34cc30cb50bfa827d49ed616e705dca498419ca1f33160087a9c2f36177b04139fd4b24c31f170f1691bcc582227ad25bd7f18618020aed04fabe1842e2a1f15057ba318618d247b6fa30c22cc5802)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17e530a3bda23ec93165f49d86d92616be0cff6324a19242fca736ae324c3794e6d58649f9c4858ec3c76085b052d87e6c138e5a7325bdbe1046a8db2498622b492618020aed63c485c543e2a0c9f06ef830fc127e7afb77c4829841b7217336824be1243c8a0a450ff7bc9c5e5128f7170f07e1263ec69d7179388b0042d4e8f7176f08366c137a0d070f1a741264d820c3b06cd8341d3f12f27147b8bb784137a1e34cfc4c5fd4f195ef89c70089b0418760db906cd8341c9df60d35057a826f596a1c789d9c482d7c19fe086f05dca0e24b4e61f9b042d858ede71326c139b56ce276d12f5894d4487dfc2f5e0bb941c4de79dfb130de51360858ec10b61f9b04e392dececf58d89a11c92debeb1395890bf29253ce6d59589ad398266c3f360d9b042d85fec3e8e09a70bfabda25dd1239d91f9f8b044580209f53b23a5dc4148a0db90bdf85cccaf8653e779448307bdd130a89070982f342f9a83e0fb44c2054e275b68985448384c158a16c50b2f825243d2608af05dca43c535130db9654485fd50121ca8986faae203151308cd06df7ca271212167d37e88338c14d6166b0f35825ac1ad616b304d982ecc2f66087304b982dcc13e609cb064587d2c14161e4b0fd9a7c25f1130c89415889f45011217f1604482d943c4ae771062487ee42d9276d974c087b4381130ba56f846022610020c710fd89c2dbbe13593b0bf867c262c4a080106449bf443f7a0ce30535859ac3cd6096b06b585acc13660bb30bd9821cc18e6170b04e587f2c3f161f4b0f4d8282c1b16171b0f2587ecc16cac5090fdc8301457c2089905f887ec41be20b8106248372413d21fc1415887a538a130c891e808271419262819062487b643fa61f29049c6242610020c8937e887ef414d6166b0f35825ac1ad616b304d982ecc2f66087304f98242c13960deb040d8326c3e960cab06358282c2e56171b0f2587ecdb8120c710fd882e041892e20905b2b0024178abbf0f104c2e94124a17f937008324c2ca60de2ee04c200419121fff05048202411820b810b9082c8540120ba504928789419260c490f98827243f7276d905d18238c1b5a0b533cb38290c2f067bdf047a6802679bac00986449bf4414d6166b0f3585acc13660bb304f98272c10361f4b050585c6c16ca3d0104e28324cefa20c48ddf8c324c2c461ea306f17afc62ce20ba315f072fc610b61f9b79f8c300415da17bb0b838271c91f5a3f1840083225010227d10be882f45930216c911609c3cb9be30c01057687ffc1a820b690bb487d9c2eae168f0b278253c3e9e16cf6b78a62c4dfa20b8f0535835ac2d66087305b987ecd55e27aa765788379417ca16450f3b89f443f1e17950f16823b5a3c26ebaeb78e6bc4b78a1f630b99a62c4171efc6145a89ea9d8dc19af1cc5882e3d55e308cd0fc772bc7e9e209330ff2832cc11661f33160085a9d31620d9b05c782eec83561f590508826f43cee82b163707d3c63ec617334c5882e3d89e271f349b8713c62fca0c69389d879dc10b682b10bddbadc58dc1c8f1cb3087c5b11e30bf54c20a9104ad9dd0f185cbb22c321e35a730bf082e6c2f36175b0bbd8209c19a27f52cfb8c28441bedef71fbb8acd435ee31fff6bc0822fb1ee30af56db87ddc615ea59b6dbb8c7ffd316208becbb8dc4ecc945e7718400832243e6208b171488312376e31f6349b876dc62feac8b1046f7adc6137a1f58d5b8c37d5e961cb7184008322410620c310bf874dc63de288b0c9b8f81c414c29c714eb885c7c3e3e98b1571082a7b3ae308010b99a55c41b021e8f4c58ab8841b1dd5718508859db2ae30ced5cb882474127e98b1571085afb72e30ced44b882874187e98b15710832fb12e3c67168d8a59c5ece281710faf836e417ea660ac0b8e62c51ce26fd1053585acc16e60db904faa11031ce3b7617ae87d9c6100216814c588345b2ce3080104c0a62c4126dc6718bea8300415daae21050a85c543e2a0a17051bb49c5e4e382b1050882bdba4e317f576f09f91c137a085b0b83878d3f8e30b7342206f1c62c9a70bb0704671c618020aed06a0829a416d2176905b38355c151e098f0ba782b3d3162173305c7828443cee6a7b41589ea9db1c27e4704de8216c2f761f58f038e01c4131e98b14658601c61002afb106c087a3d316279e706c76bec7c362d1b147d8c36e42e66cdb14ed8a62c4197e0d17049b85afc153ebbb184fab6ec796a26fd10535835ac2d66087305b987ecc4fa28440c9d8c27d58761e3b184deae1042db1c3b1b66d9e6ace356766b49f09bf433b63163f11bea9d443ebdcdb1ead888df419ee67330faf756c731620cbf068b824dc2d7e0a9f0b7bbc0c4137a167d6720a490415ea47455a20ac8042d5dd1b1850aa62c411bde1b18beab0ac34363766b25b3a06c619120dbd0fde9bf4414d6166b0f3585acc13660bb3064d8322c3f160d8b0f6cbf0042f4a0c6534bd85b8ce3fe28190bc18354416a60c2d06246cac6188a858126e39bf444ea209cae158e3804f3cd82b186dcbf2c61bead880de58c36e559620af506fabb243596356cf49008374319637aa7273b7d2c7e6a2385d0535879ac1ad616b305d9821cc16e60a0b0fd993a3b316317d550587a2c613e6571344b0722c61b726b3ec458c2b34a7bdf0b186c285e1414ddd0b186dc82fd4d67de0b18bc296d4b41630801067687ffc3ec61733053ea34c414d216690f34825a41ad20d670bb38255c16ae088f064787a3c149e1e4f06a782d3c119e0ccf05f6a8cc41bca17e50634836e417eae6d0d198f74c42cee0c450f26836e51ac1dd318f78836e43dea84d116e5b79031a630ced0fffad8c419860ac30b618224c3f2e0c570fdb831dc159e093f067f827fd22621ff70634836e417eab8d0c898c31143c9a2d8933a68206c1436091b0b5982ecc10e60ab30fb987fcc17eacd80db18c33b43ffebc3104cb82e5c136e0bb70ba7830fc3efe0bff0f7685fb4162617130b7fb08c417ee0c450f26836e4bb75c2318634836e417ea80d0de18e10c5c862) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8919850885fdbe2330a890fa48259c139ae1e8f08cc2844101da119848b878dc1a7ed818ff0cc2bfd5031be198fffa4ec4142a0e170b1b8227c13be0bdf0f1fb4863ac3316250b38ad6042d561eab04d585acc1366087304f98272c149608cb040482d94d426ebf0e90cdff45dc9192198f21b1ca3c4331fff053485d9c16ae0c8f0f478293c3c9e0b4f066785fd588325a730fcd8216c2c7626c114a39cdab883329475274610663ec6a2a0fc0cf86054021b81984e6be7a3b033f74904e682bdbd033f9e906fb6a0663ffe0ab762f485dfbe0331fff4fb86c066139a0a1170f46406614221e56f00cfdd254651a0198fff822fc11be0abf0f9f834dc3d7ea7e8f7f4c5ccdf741afe98bcbbcfa39fd3c7e9046f82afc3e7e0b8f068b836e54fd3bbe9749471fa61b720bf52b679bb3b77d3cbe9113f93f442e660c456bb072fa6755a173378187cfa618021fff0520859041c2216670ff387a5c172e0c5766f4a77a731620b17046687c5b9bd30db904fab43c4162ee1e905088259c2e66498ee2f4c27dc139aa328fcf4c5b34177db9e9d194b87a43d7d99e98fff87bfc1bfe177f6974822fbe3d31fff042f8797c2ebe8868f0f4c384c3ffed2e9066182e4c10ae0a57043b829dc199e0d5f0f1f82ffc1bfe0db90b9985fd575d20de50634acba4101dbae9c57482f943fca87010407827d505018ae9863f878b4975db2e984fab0603a5d31fff4dd4a93a41a8a0be70ff387f5c111e171f0fcf8317c12be0db9572487d8c2e6672d35958b16a43eeda4e98fffb63a418ae0c775b24827fbb1d30ced0fffbfda4143a0e1d04cb82e5c136e0bb70b2f85bfc1b721f636214a9aa3fed317334fd4836e418020a890fffbada41c221f1105488599c2ece0e170f4baeda42c8abbb104b36eda7cad2085b06c3b23c3d6d31fff6834b0da42d6e1eb70f278217c17be1fff2662acd4386d30c010544b59a43fa216310f18834c416ae16374cb487d8d8dc209bd42b485cdbcad317bb0b838271d4f2185698f1685e541c1a491b0b9a665a792d20c697e588795b92d382b106faaadc43cae08d70b2282c2517520ddb0fed82b5c1b360a5b38d59e6ac2d8e1fbb3b35a06c496f6cda0eb34c200419da88695724a71a43cd2da6905f2a0803b4d3bb710f42b29a42c8a1676e534c7bc4148ab4693c278216c9866163b06638269c582264a30fb6b51a498459c69f234a080417cab469042d9928c19bdb4698fcdbdea3a8d30a8923b08384bc8d308010644af72410620c3128f9aedc43d0a9f490b229e13db6a188698beb8323c113ea328e834c200419121fff054085a0412220d110533af2c42d2d9fa98b5c85ee411ce4fa30607b5ea3ef53170704e3ad4a3af5317cf046b8339c3ffea329266287ffd4652085f59a866ea63ffe0af579d485fd43d6d8ba98b22a14a3e7531f6306dc87ffd475217f50fcf68ea619da1fff4ad4824741a3a1f97062b87edc16be09ff5ad4b10a43fedb5a986349691d8b5195a98fffa16a42fea1e4ee2d4c5915a35185a98400832252e5289a90b40824441a2209975658626a63ffed6a90bfa82f7ba353e071160085a9c3d4e09a705d38366c2f36085b0f2d8376c177609bb0fcd8271c1276740eeb54c7ffd355217f50b7f69aa69aae0bf7063485915c0e2d4c10bdf66aa63ffecaa90bfa85adb95531fff51948217c2e66e8a96dd8837dc12b216454c549542c3ffe0df772549fbfc2c761e3b042d8296c138e354725bda9ca3c9531fff6b94bbdc4f5260a2f7b949b5ac175d98a98fff93313d1531fff55b8a0ac41bee16452a85933143ffe0a2f77949fbfc2c761e3b042d8296c138e9ac0f794c7ffdae52f7296d8082ebbee53734f3edf9c833ae5309bd277f65ca63ffe17f50f4b69ca743020a2ee394c21942cca096519568fef41a36171b044d85acc1766087304b9827cc1b660e0b51f868ca7d2521f3f6c9485fd5dd121f4706638366c10b6099b0b6385c1d6a534b7b79f885cd413ca78870b2a9de8b0a53088906eda36251b01d9298508b932413ede92985448384de8520ac50b62825243d26169f6f1482bd42dea9491667082845c991de2984ac85ccdb85208af05dcb10a411eecce10b22aad459452e8413d4982f3cae7a085b0fad87dec184eda013fa9728a6137a6fd1273d829ac10b616b30fad87dec184e0b733fa9b6804db6ddc29b8d59e6ad2292cce150d885fd59921f4298b99af72415ea17f54214790a63de291496924710a63de2e4c8c214d1d15cf92afc905f287f94196608b30f998b0042d4e09a706cd8216c17761f9b04e3a7f242deef0313e4f8ed0b3f93d84104deb4f235f93f7c90b7b859152991f7c9ca6482914103ef2896c2079f261bca17e5063489b042dee0c3b0b1db61041b36085b04de82eec3f3609c769e4fca24dfa2081f05359863c2d660a617e386f72749921ef17264831150562b6c9040a823942dca0de51360bda241876093b042d8366c3cb609c70fa385e9c174efba105769bf45e5120b3f0535835ac103e16b3043982dcc13e61fb356c885cfdab02de91062e829644e1db6c9fdd082a24dfa2f289059f829ac3cd60d6b040f878b42d660bb304398291412e60b7304f98282c3f66ad9113e885cfd29922c011e7082e9c2f5a1e5b04fa824ec2fa20bd1066482b25930194c9954eaedc3c993914959246932771920de50634b39242dedb8c9b9b585bdcc1e65c6b042d85eec138e0959180387d8de06216455fa487f945802667b71d86fd271f6209f5700067d271e9285814bb8826f597e18f498b2287bdbee930c01054482bb43ffe17150f8a82254193e0ddf0bef82a7411be173362a482bdc18d20a110b22a55249df60d070b8387c1c1b36085b052d830ec2d4e0cc7160887f6c58021f6d3f2d92c8c11119549d2a48c1b576e1a5498659a37438a93fcb10bfaac525dbc209bd056f878d43c5a1707208f8216ded11b1498659ab604f1959149db24a79243efefe4906fab0ec3fc9317f54048af785dd119e49fb24bb9262feaf1e0d724c37959c93) (ReplayFast.packedGroup 5 0x17337eaca996323b3653371ac787663ffea3596b6c87f4414ce0b570f5b85edd9db2d0b1069b73b662faaa6597dd0827d58e51d6d98fffacb6412ae1e8f05278793c169ebad9cc588363d95b209cd49ac859db95b3e1e90b99ba965aae1b2d9857687ffd29b20b9d06cb836dc3dfedcd9685882afbb9b317d570c0bd364139a17f70b99bf563e9b3a0110b99bf5658a3194d98fffbc3641bfe16970b5b85f7d5ee217d50fff85ccdd4b20df7628cb0c63e1b380d9064b832dc1bbe0aff67f485f5544b180d984008322516b20831061885f5c146e08770fb185ccd3162967155ac85fd5c3d20a6154b08595c188acb717458837d525c1ab59862682734ca1d8b59ee60b42c42e66bd59500c64d662e66ea58f1acc5ccdbab1a359854487d242eceafe8feacc3115bab1bd59f52ca9963bab31f63420c82bb41c261fff4c58b396592b20bfd0ffe85edc3dfe0abf74ac969cc13360d9b70c090b6bd2b3f81954acc23343f7dc9598fffa45641a6e08bf0f9fb996322b31fff7f2c87adc2efeea59632c7f9661512ee590ba4a01833cb308cd0b9b7b967d4b2da59632c739663ffe1e370bef828fc11beea596a8c79967d4b2f5d0d32cf1465da31c6598fffb1465c3d2ed19740c7696615fe83190f9f7a9663ffe0c45612c8325c149e0ddf0bbf87dfc15fea259c74c87cfb84b30ced0fffbd1641c3a0997061f82ffc2dfe0cbf5d8cb90a3e8b3d459710c8363ba8b31fff62cc837fc2d2e085f0bef822fc12b2fba137e8829ac2cd61e6b04b5835ac2d6609b305d985ecc10e6097305b9827cc13960c8b0fa58282c3c961fb313e882a243ffebc710b3f9c53dc1620c4d0671a67a4177e5a73724c8266c17361f9b062da4ec41b36179b042d8296c108e1efb0b1d82bedf1120c790f0f829142f324b533b5d82ec415e2168d0bf88332416624a9ce2ccfa6642fce0a17042b8345c87a2ee48f4ccc2bb41c26c1990fce8270c17861ebf40ccae7a4e2365a72e0ccf80650333ce990535835ac44fe16b30439a72649fa1ce99b7e8bbfa31d338a8951947da663ffee1e90626b1a6410be08cd04cf71a6610020c89594c8260410620c310fc497a8c2cae16d70bc2b6d4365331fff514c87e7dc53308cd0f4f68a663ffec4990b4b82f7c1bee0c45664c6726616e609f30fd9ab64399331fff0677bbfa4dfa20d6b3ce19cc2bc9331fff5f0c82ebb893308011360bf624119a174d061d858ec3c760d9b042d8296c177609c754a08d51c96f6a181056c838658e32f0b1578c85a050e31af198b998200419dafb19048a82c54195e16df6b0c85fbb8e331e67768c61c6611cefb19a611bbfa3763308cd0bdf76c663ffe8b19618c87bfc139af818c58cc384c3ffe0993042b821dc1abeed1906ff70c67ba328319864b832dc2f3ea818ee8cc7ffd7032e1e8f68ce5464139ad519788cb87a413befe18ea8cc28554231951984fb82bdca062e1e8e28cda4ed2032e119448cba4655232f018f48cc284419eda919d08c9453d4651))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x89196d8c77ce7de72164f771c7bce71e72098f0567b38e31e730c015d9c825042c6e0bb7063ba38e5a1620d37480cb87a376731fff499c827fc17be17df0fffa62c533d208bf471cbc0632673f539619ca8ce63c7ed138e19cc2bb5a2721f9d066182ffc1b72d0b10f5fae7a51c72e118fa9cc385c172e0c57052bb64e41b721ef15c9ca9964162db93985faa68e3b273913904b3664e63ffe0e11053382d9c2d2e0d97042bb44e61b72ea38c89cc7ffd1c720e170b1b8263c13be0bdf041f878fd5c71ee3986dcb18e35c730db9501c738e61b72a638c71cc36e54c72bbb1057e82e5c176ecfd8d31cc5d3d9be1c6398fff82a5c156e177f057fba8e33473d0f14a1c7a8e744720c97065b8293c13be0ddf0fbf833fda162a258d11cc200538720d8104ab87a3c119ebad8ce1cc33b52872091d049fad0e5316216beda1cc5f54d062b648ca1cc20041912a039064085a041a220a1704cbbc0e41a2e1733752cac0643ccdf039c4788799c3dea0c6969b885c5b40730ced47ec82874136e0c3f67ec82fdd3162b019065f73f6731629358c7ecf6f642fae089f064fb1f65a1620c4560cc71f6611ee98b10b4f82735e3d1dbd9c5ec85f552ce298b1053ea476317b308010644a5764130208310618828dc126ee1d976ec8595c139aace170f47b766188a69ab04f982024189ae1e90530b2dc32bb3c5d9050a85ccd9cb1c5d9c4ecba7643ebee92928a783115d331e9d9e90ca99652432ea58c4ecf87643ebe) (ReplayFast.packedGroup 3 0x1f774edcb56e4dfa285b8cedcc37942fca26c10b1d836e410b6c1617b4c756e614d616b304e5831141b722402c2dcee6e4189a736adcdcf8a64fe1dd9b98fffb62e4189af1b904c7a6bc4129df1b98fffb86e41c2e9de90f4b786e63ffedeb90b1b87add3cb298b1069b77ae63ffe8eb90bef828fc1a7ed138c75cc33b43ffea4b9455c8330c158616c30f61827b413feea3904dc8359414ca1e6532bd8378b15731fff665c85bfc1bfe0bdf0fffab2e4117e173306dc87ffdd4b20df7780cb0c63597317d55bb8732e74672e4b94c58836e5d47293590407792e731623a2cd25cc7ffc107e1eff4c58aa564157dd8b98576a64e5be720b9d0bce82bf42f2e17b7041f85ffd1c7217f706dcb42c4157e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1fd10fc48599c1aae16b706db821dda271d7b9864487ffdb3720d450ba282f9c3fce1fd7054785c7c3e3e179f0fcf8317c14be095f06afa8ee531620a9ed1dcc5f556032) (ReplayFast.packedGroup 0 0x7ffdff720a690bb382d5c111e1e4f05a78333da271ffb9864487ffdaf72))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 102 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 102 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 3 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 102 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b72 : f 72 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 44, 65, 79, 84, 90, 113, 121, 123, 144, 169, 180, 193, 205, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 32 ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h32, h44, h65, h79, h84, h90, h113, h121, h123, h144, h169, h180, h193, h205, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end C5Leaf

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b39 b42 b45 b56 b60 b61 b72 b84 b90 b96 b102 b103
