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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 10939834499) (.fork (leaf 10939850883) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 81000834017453136196747268)) (.fork (leaf 95118293049477) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 9346855575561))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 119307280507017) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044227608610)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))) (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 130303739125925)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 131403384971431))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412501))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 65425170161715) (.fork (leaf 65424633258007) (leaf 34638307581975))) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001528610971) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469))) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926090784102505085681668) (leaf 97926681115941660810297348)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (.fork (leaf 128107132035271) (leaf 128107132035269)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 59928551710733) (leaf 51132727140421)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 52232238784583))) (.fork (leaf 52232238784527) (.fork (leaf 61028197556239) (leaf 61028197523471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 140244250453817950360633488) (.fork (leaf 140244250521373594172883088) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510330785989) (leaf 134705007206611))) (.fork (leaf 121510330785941) (.fork (leaf 134704470319301) (leaf 121510330671253)))))) (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775720983))) (.fork (leaf 65426915254295) (.fork (leaf 103367511405016791359471638) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 122609976631447) (leaf 135804116164759)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882121)) (.fork (leaf 66526426882073) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 139103053717661))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150))) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 141302345490649))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141302345490641) (leaf 141302345474265)) (.fork (leaf 141302345474257) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (leaf 62129856946257) (.fork (leaf 62129856946225) (leaf 62129722695761))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722499121) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 139104664461525)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 65427854778423) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (leaf 66528440393817)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66528306077753))))) (.fork (.fork (.fork (leaf 66528305946681) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8255332459) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599027) (leaf 17114816755)) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4243787))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))) (.fork (leaf 4309327) (.fork (leaf 4342095) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4342103)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4342105)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4473223)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4489661) (.fork (leaf 4555197) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065)))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4538845))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))))) (.fork (.fork (.fork (.fork (leaf 4522463) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4473317) (leaf 4473319)) (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4506093) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036)))) (.fork (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4905444c0a62d8a0cfd0b018bf2610d617d313e4c212c15493bc98ef987fcc3da617d305d585bac67a135c98b098568c10b2156b0f69877ca43930c490ab28984419b536c98f6989b263be608589d64c560c2ec52ac98ad9825ac3ad60cf104d1832c4156216c29c64c202419fa30710b018272440a21faa9ba4c7ecc2ce61ed3041982eac2ad61eeb0b018568c4a930cfd0b0985d8a5293160318288568a42930cb105444f92616360d1a9724c20542f29364985dc879124c9308090562828941512094905894f1266092156b0f698202c2bb20ae91ac44c1262e5a09a30ad1859741a8615d904058302c3da615d31304833ac4e6135898ab5875ac16d61ed30ae982f4c1016160b047587dcc2e161fab0eec8580c2d8a0a250fa285d8c2d720c1304b487ee43ecd3f098bc985d8a5e1316d30ee987b4c17a6156b130482bac7e613d098b9687c0c156e15a31d18855ac62131ed30b69484264d620af09f04c572415492e098ac0822c4151126098b9682eac2ad616031104c7e7413453c098b968bfc42c061f9d05be8a026134617630ab58ffc63da608ea97f8c2eac3f561ed305e9823ac16d6176306a18268a5be309c90eec4d7c62b020ab10fe882a2253e316d30ee987b4c17a60bab0ab582bac2c062af184d18cbc63d2617629178cedc43da608eb0bb185bc43b6617b305e9820cc3f561f6b0b0187a4c13453b7184d985bc256e3167319b8c5d8c10661eea9eb8c5b1419fa31709ab8ca8042e860c189cb8cef442e5929718ec1858c262e3172d0eec8202c18161ed30ae982eac2ad608ab0b018f1c62b462c71860e879b268e3172d060e8260c2ec630718b62833f42c062fb18eec8dec6175627b18f698202a77630bd30fd58cec615fa2ab091d8c33ac2ec53db18b9687ecc18e616730f6982f4c10660bab0ab5832ac3dd637d09358cecc43efa32b09558c2cd41a0532b184d9876cc2f661ed305e9820cc11d61fab0fb58580c7e6309a30ad18350c4e630c130bb14ecc62e5a09b31a2885cb42f663dd10419830743ed615a29498c20243c920949055285b142ec609831e884e8c6100209610fb0856024463172d0b698774c3fa61ed305e9820cc1756156b057585aac6fa315a30f368ef46183a098319e8c580c47a30cfd0bb14f7462e5a09b30ed985ecc3da60bd3041987cac11d61fab0fb5879b42c0615a3067e88b46130617629e68c2f4c19552cd18f968327441a124d18400831842ac215809868cfe443f5520d18b4e82a4a7ea31599061c8dd462cb20c5893a8c7da416893b518419832ca56a31f2d0fcc85d742b313d51865a833845f223391062a4e54617a60b6a94a8c32d47ca131518f95879b242a30c59051c4f946484229211e908994616660cb30f69820cc3e5608eb06358f18268a31e6d1228c7b4c3e5538518b6285d8a50a316031828cd24416d5205186788fe4617a61db297c8c3384196a08d093c8c574c2f153b9191c8876ca572317d30af94ce463a96239185e987cca7b231ed30ab54b6462ad635918f698222a4b230b1b0b6d8312253230b1b0bad4c6463e5a1d5d0aae8794a5d2308551b48c7eac17a61d4a9d48c7b4c17a61f2b0fd58f2463cda0c7d05814d24617a61faa9248c30243f4616db047d8591c114e32110624834b4125215cd0ab28324c3fc53d11843e82c4a5a231fc50ff14d4462ca615649288c594c3fc53911860487e8c2b9a09290ff1855942e4e26118b0d85dea74230b1b0b234a8462b9a1fe29908c591c114e2c0105964b0463e5a0b47049385fb43b461d5d0bd1480461002158117f0c328411a137e18fa28581415f13be184008202410220c110ba84f78610121763047587bac3da608330ad5859cc2cfa2ee1844882a226dc30cab05e982baa75c30c090fd18336c17b6172716304b3862c360c469a70c3004188e32410b0d85b842bc235a09fb0c204c3fc52f618b9685b4c46c229209db0c5cb43f66242111b0c7b4c2d7a1ebd15804d5863e5a0b1d044e85e8a52c316c504ec4c58646820d031f508249419d616eb0ae985f4c18161ff319c04f186468225a09630c31243fc624618fd8820941a51286184008d0041011206185e98774a7f4308010b308ae026f431f550baa49e862cfa0b029dd0c21644c012ba18fa28781411f123a1842c877627b430ce90b4c4b6862c3635a1850d825024b43172d1f5087af455422b410bb14fa862e5a1e03068185af475431d530bb14aa862e5a1ebd1ae048a862e5a17030acb85adc2c9e085f05ff8908452423d210599832cc3da608330f95823ac18d62bc09e90c2004444215810ec88598411a129218b9685b4c3ba61fd30f6982f4c10660bab057585aac57812221840482d8455823ac10544490862e5a1fb30639859cc3da60bd3041982eac19561eeb15e0c8d042ec61d5315a08340c6b831f7d0f364970610121d9f05444a70610121fff0f4f82a227d830c090b94822a4189126c19ba0820227583179104684ab062e220cd09960c2bf41a0522c18ead85d6c2c360b1b0b938591c51832c0106964c306108617ec9060c7cb42e7a093d0bf64dd063ac60a8893a0c20241112176295a0c754c10fa0b0291a0c554c19fa0d0296a0c2bf410a2163492a0c574c2b9539418bf887fc418e221418698825027c830afd04288780c2c6a3a4185d587b4c139532418f968311c2c8e161b058d8286c2a8e175b049d85fb43fe2093d14c085e624f030b610af28315257030b610ac04ce0610b209d891c0c79b42b0216ab041987f4a4b031ed30ab58268a53030c010f9685c642eba09411b40c20843f312681869e85e627503161b058d8286c2eb60941063885fc269030c010bad824ec7e021ff10410856627e030c01068d85d6c128208710bf84ac0617561e029980c2c142c7a1e989e80c2914140a0aa49a80c30242c760d3b0b0d87c6c19b61f5b062485ec42fe12601859c87b62740316c51500c33f417b132018fa2858942d7217b89600c90043f45340194008560248031f53066987f8a50031dd305e9831cc1511) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d5b0b0d821ea686b37d50400490d61002172d040587cac3cda2aa10ade8df5670521dd893eac5cb42d7a1ebd0b014cf562cd21e9891eac2b2c1a56164d0aea4d7563d320bd304f94e75656a217ec94eac20042de21ef11514893525dab1f6b041985eca4dab094d06244eb565d220b02956ac7b4c13661ef0916ac7e6456a21f3d0bf64d3561a6a167c926acd0a42b0138d5869e85fb251ab09cd06244c35618121fa30ee282f1418921fe304ed8326c154d3355840085cb452aa1e010b8087ab4175a342494aac5cb4452a25951fca8c2543d7a15bd0656826b42c0624e505d587eac3da60bd30ed985bc43de21fd115d24fe5610020809060882844192e0a0106808d564684a1f7d14288c1224b2b0801040485cb42d7a309506088284414020d011aac8d0943efa3c48914ac20042e5a0b65048087c042d5a1dad1e7c4c256100226b10b7887bc4742a1fd11aac893943efa2f090ac082a843e423e15170a855ac2b460c131cec4f8564c122e158f698202c4d9215d89d0acaf94682a3c151bd289b22782b35c91de482162682b27e50489821643be61ed30f45855ac3c8a37e585dc8568a4fcb31f91b648e79257cb2b6517728c7e473ca1ed315d2821f471c939e585c5855ac154a15a30b6289cc25dcb172d04898e3943da60a6b0ab58568c17720c1d05c14d3963e4215809272c8a947cf138e5840485cb43f6608eb15d282a242ec608ad04e48f5c256cb0801040485cb470ca37490544822c413920cb105588c1c444ca1ed30b698ae942b0208ad04e08846244cb156b13048268c2b46161312f44e19663f230290bb18e69413062ba51bd2c7b4c171626091fb44ae9610121fb3040587cac15122aa105628b7c2734b15a30ab5875ac16d61ed30ae982f4c3f6615eb0fc589924154922a5840085cb42e021f01169285af43d7a09630b0182eac3f561ed305e9879ac3b660b6b0b788a8a413452d25840085cb43cda26b10f95822ac2de21ed30ae982a843d6216b10f90855ac1816096b1d008c8a2684b08010b968f11416ca2bc51f3c87aa41352178f10428b2145b892bc58400820242e5a0c81147c4b7161002172d1f3c87aa41352178f10428aa142d8a3f451e628568c182617631ff88e762798b156b0eb58d3163da615d304758292c2ec60a7d040a4fd166a8a0b0305d587eac3da60bd3047582dac2ec63a850ad14d516470a1ef10ad98574c14960cb50ff24f9162b46156b0eb587b4c2ba608eb0af582c4c2ec53c45840085cb479f21ea904d48299c2f1e208516428aa142d8a3d850f69826cc3de22385841882fda7b0b0809047585d8c750a15a30eb58b6a42ba609490af582c4c14fa1f0e9d42c560c17ed2a85855282e2c3da6080b14344b21610120a250f24859143de22ff904d948216101229050ad1855ac3ed61ed3041987ecc101617b3054485bc4158a09c90f6c4a416101238050f78826cc3b661ed305e987ecc101608eb0fc582a24158a09d912a482a92700b2af911fc8289417722bf917fcc7b4c101608eb11e88276257f31e8b0f224cfe615261fe291fccc7e42ec616c5067e82a9413b227b105c54c7e6101208eb0f7587b4c10660b8b0b398cee255f316130ac1881e42c613cf98400820242e5a217905408a3e618220a11064b878243cda26b11eb887cac19561ef10f6982f4c1566156b05758568c2ec615830b18485e658f23e79840085cb42b0216d3111887b4c2d7a1ebd05d58580a58f308010b9687d943dbe3db9069a8257a40f30809055985acc3da615d30fd985e2c67730a89056282a927b732cb90ad1855ac16d61ed305e9823ac3e661f8b0fd582c0c1a0623410bb18244c154a16d904684b2e610123ed9141c894e43da609b305d5855ac2de2234104d185d8c3dd608330b3982a24196235398558897a24a7308090fd9823ac15121763056288d042f561fab04358574c17a617d304c5876cc10961ef11b2482a92507308091cec87b4c11d617630b6288d043f56086b05e985f4c3b66084b0f7887924154939d984d9829ac3de2083105c14fb6614260c13058185eac2ba60acb056a8257a45b308090fd5831ac17a608330ed9832cc3de2164906684fd6610022f610ac04dd661002172d0bb287d9415fa085106818b56674820a349aacc5cb4115a0cad055685ab43d5a39a91d98888c42de21ef11ccc820243d6216b11d8c87924673215a30ab5875ac16d61ed30ae982f4c11d615eb0fc58a4c26733172d04c18307446d2302912f48268a7333080104048560418220a110f048f5c459321d831a38858c411d61ed305594b2662b46156b05b587b4c17a608eb0fd585d8c10fa27189b8cc7ae42ff12719857e8580a763308010680822c478d12319848d82a6a7a330a1b068d8586c16360c4704538a30262333ff10bb1484661012172d10f48dda41306091d1d9888bc446d21ef104d187f4478d20ac504e4832c4156225e9067e8580c17561fab0f6982f4c19e6080b04f987a646ae125e98bb185b0c19d615d304b5487a62e5a0c1d043e8568c3ad60b6b0fb58574c17a6083304c587e2c2f661ef10fe8830c43c8a3f69855282b1478d1376984008568c52d21f6b0f608d6a246d3156b05b587b4c17a608eb0fd58e5c252d315a3068e875ac2ba61eaa9734c20cc18d53669840485c24158a0a511ab885d8a44d33b5106354f1a610123db105444d1a618aa369105814e1a62ba60aca9434c2bf413b130698559855ac52e215a297d4c7ffc2c620a4d052282c4a57530cfd15508db842ec53da98f6982eaa5b531f6b1ad4c20cc2f661ef09cd4c2004101216810b6887b4411121737055b884227553080104e085b043de23b9106684b2a62e5a1e1d050e8e2a62b4628a9982882c0a61530c4b040a482a6100208091ea8831541822154b0ea582d2c2ba60bd30be9834cc3e660bb3066887bc42c920cc106484b8a61346095d0ab587b4c13552a298b58888a2645316c304d1488a63d6216c29e14c7cac58531ed304d94d0a618620b829214c5ee4170538298450827625053) (ReplayFast.packedGroup 6 0x1e0518be4f10e1802172704538586c16360c5b0ead8346c12820bb1178e4de0e10020c01040487e8c196a30830608858442cce0be7054b8565c1a2e1fe30f938229c12360b1b0bed8346c12820bb106948594416ce0d1519d882bf45ab130838400830042e5a1fa3041b8a40c2e061f0304418793c3fbe17ff065187f8c7806156a9481c200418021fa3100182af4109e15df05ff89f543fc60bab1e01c229c3da60b1b0b698346c2b021e2104a04800e447a20bd0f028c5f443fa29fd16fe897f42c1e246d0efb4b7f63b3e246d0f57497f63f46287d0ff14a7f62c3e246d0697487f63f4632fd0ff185c9c2c36163b11ba8bdf265fb1f2d0fd1857f4177a17bd0ab687db43fde1619051c8e1f413752f7d8f9687e8c2bfa1fe30b938a1f42c360b6d067682bbc2c760ac70b0c8ecd262fb1f2d0fd1857f4150616830eb6823b4183e22a10bd8856bc2ff21619043d8e1f62c363734943ec2004180217270f938229c194e161b048d82c6c3e360cbb0bed8346c117609410f1082ec42b020d290b69826442ca21ed3052c82ccc17561f51068182c0c16223f750fde8236448da154e905ec30043f46167f05af831fc151e089f0ff18e6743e4e08a7104e8268c12360b1b04f78250c2fb60c7b068d85ec4100a094104d0834a2447b0c010fd185dfc3afe1f5f054f87a3c3fc6246d0f938229c115e091b058d8af762fb60d1b04a08f7761762165106944d77618020b8106a0831fc43b931dd8b0c828e243bb309d1b0e8323c3e7208010b9688d743e06088304cb82adc2e7e0b7f0651832d42ad6176b0f6985f4c2da60b4b0ac08fe84112a085491aec7e8c2cfe1fe30f938229c12360b1b063d8589c2f761eb9182e8b1744faa157f0bf787eac72a2209c962ec20dc3c2e0a3f065a89e742cdd305d8f9685ec42ff21df90b6e8208a4f3b0d05044f82efc733a209d04d1827bc128617b10bfc4e6762ad60b6b0bb587b4c17a617d30b6987cac11d61fab05a58fe845fe93c9d8b6987ccc1696249d8ac08fe845fc20854984ec28f4147d209d8f028330c13452f1d8b98857c26e3b1e43160849c76128e0c9b067d4ac7614521564998ec330c2ee9231d860087cb43ed20a21188e85fb2723b17951dd88752a623b1f2d04aa82d7416a92e1d9eb6830026c3b0a8d0eaf4987658020c090b9382a9c2c360c9b0ead8576c13b60c490548878c42d920c2d0ff84bfb61012156b05b587b4c17a61fb30ef98202c11d61f8b0544821647a0217910bb1833f43bb12eed86048286c1a36161b058d8756c188e16db0ff889134165924ed85ac8236451db0a9d04be4c3b63fe2299119084fdb61802158d0ff885fc41a5a0c210f3885bd412a93d6d85e08208416b1356d860487e8c1a363d19058d87b342db608a719088e8d418913a6d959a8200254db09a30ab587b4c2c16088b055c833e248db0a3d1f284e1b63be6080b1dd04c1b619fa16450bb14feb61012098505a982a924f5b09b106618aeb62de22ed504d148eb610020a610eb0856026b5b280d1b06496b63ab6175b046d8586c16360c9b0aa385c9c2c8e0b2712464aab671ea15809956cb3d47ca122ad8b968d8343d322f75068185a642c3a0c5d0f36482b6198a17629f96c2fec3ff608070b0d82c6c3e3615470b938591c1a4e248c9a96c32c4118a08f89c96c32d42cbd292d8bbe879b2625b0cc10fb8484b6100208091560859242b0216b10fb84a8b615d624b49916c5cb42f3a08189e16c2ccc11661ed30be9823ac109624b50552480b610021581040c8df3613a615d305794ef362a920aa495e6c2924189133cd8b9685b4c3ba61fd30f6982f4c10661ef305d582bac2d561e99125a879b42c3a0b029566c20043e5616ab0f69820cc16661fd3066887c442b0130cd8b698774c3fa61ed305e9820cc17560aeb0b55892d479213d4d8b9682ccc5eea1ed3063e8c542529b15810f4c82b0419a13e4d95c887a625c9b1f2d044d8a13419360b3d0f1e85d1c2fd93c4d8b6987b4c1465344d8fd982a22489b08c906244e1366b220cf89426c286c1a363d190b0d82c6c3c4e08a71a9a8c842571b16d30f698edc2471b160b044582ae411f1358d862487b347469398d8eb882be2531b0801045582aac2d5615d30be9820cc19160d0b0fe98f232451b270d04004f2362b020ab90b58823e2491b1f2d04c682cb41a5a35351f86c78f4167a17ec9b86cead41051270d8b69890d42b012b0d8fd9831cc3da60bd30f798774c2d3208010b9682ba47b421e6d19ea856026c1b172d0bee89ad2741b08090f95832ac3da60bd304d9831cc7be9240d84198e0362d561e6c9406c20cc2d55300d8b9685af43d7a090297fac5cb459ea24b5062a8215416060a1d1e7a4f7d615120ab10b784d7d619721ef692fac57cc616a16f094fac22e4165d31f5865c82b3a43eb0b910ac04fbd6143a085d0f364dbd676c22f610f01889a47a4132f59f2888bd662ea2cf49e7ac7c543cd92cf58b96820f417ba1e6c9c7ac5644151128f5841b8785c7ca21f2e9fbac2bf42c5d2f758599832cc3da608330475831ac65692375860087cb43b520ba90acc495d6129639758f6987eca52eb1f9104684c5d63e560cab0b5587b4c17a608330599831cc3fa63d20913ac553447693c75865c8333a58eb0ab5058d8581a48eb206105754e1d63da60b3306684c1d63da60b32903ac7cb43f4609c30ee187f8c2fda08a7058d82d1a476b0bcd04964f6d63f460a1b068d8586c163616a704538cfe2436b094d0be68bad63d6a15f49b5ac57f4156926b5861e879b2756b15d30eb94aad63f220a88995ac92d4160522b5858d8229a796b17270ff14b2d63b1a098d04bb492d62aa63aa09c5ac7b4c2fd528b5845885602616b17d305d9482d62c320c389f9ac5c542b012f35852982f326e6b163b05638ecd6197a1798959ac5d843cc23e791784856025a6b1ecd0ff14d4d63f4617a305d185c4c626b08530ff1484d618f616270efc85fe4163208229d1ac55343fc52a359ed482c0a646b158d0546828fa786b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ed0f0c89a024ab7161905fc4e56e2bee0bf71ae98fa4c5cb53e5b95758c96a5cb7080b04758954a4cb73da906814e96e3e3a2a5b8eae85fb264b73aeb0587833844a36385b122dccd542bed385b856c82fdc191e35d3048685a3c4f5a259b0ad18268c168617631f4d823ac17722ad492cdc20242ad62da90f69820c468993e9b8bb1823ac19d61ed30ae982e2c3b1609c505524f26e3e5a0cdb056d85b6c2c36091b058d858ec2b760c7b0bdd82d1c2b321eb905b48596417f217ed0fae828e24a370809060487e8c3d920a0906248faac19b609db0afb8586c1936177b05538f7ac2aca1ef70aa282fdc3fc635d30b498323c2ec6090d047585a3c3da60ab11db84f7ae3f461fc50ae287f8c3fee0813065888a2a43d71ed31f75c2ccc11a12eeb8f96824ec168e22d49d75c2234191d2aeb86478223476a522eb85528268c2b2609c49a75c794c3fc524eb90358c5ac5c661f390b9a8e5aa7ed71fa30ead85d6c2c360b1b05ed85c9c11f60d290ab2857344ad715450ff14e5ae61a62dd31a794c5ae2fc235ab050d8346c2c360b1b05038229c58022dd30afe8d7d468d70ab51248491ae1756156b05818304c2b45206b860485a2463562c010b938229c2c360b1b0ead8346c535635ab8600857842dc2094094d5cb74c616531ab9afa8baaa43570bab05814faae158a2f929755ccaac2bee0b3918694eaae114e2aab9d1a8c8426557242b1c558b74c72a61f391d85492ae3ad209409c55c7ce45ba60c011715857842dc20941050d8786c1a36171b0b0d8246c16361f1b0bbd8311c2d4e0c7b045387eec5c152e2b8600824d463962c2b04a08d5b4685624b30b474b0ae3dc221ca9a15c8f2c1811242b8600830243e6227331b25827c43e722acb049a8fb2c6396094111e5c286c1a36161b058d85dec642229cb85648559263971de110e5c32d4161d3ecb8600892cc2d1e356d0af08250255970c010fd18578412820a1b0f0d8346c2c36091b058d85dec188e095b0add87cec114e3d4b0fe28fd8445153d4b860487e8c2aca0ac90ea2825144b15314b85818568c13461e9313984d92e5ba63a4a9325c25143ded3a4b97458e54c3e720c090fd182fdc6ba6228b0ab287d2415921d4504a287fc43ab6175b0b0d82c6c3cb6173b04dd85c9c2c8e258b862c87f8c55e6092d05298c7743ce12e8b8bbd823ec2c360b1b050d85d6c6165228b8ba2857143fee2ef3047c87b4c19160bab0ab58574c1a0609a306758cbc2761717f10ead82d6c2eb6161b048d82c6c1776087b0b9387a9c11f616471705c30243f460bf70f5c8d74c5fe616a505648751455e6092d0ff185a3c10a63db30bfc87fda5fe71fa30ab285d143f8a15c50ff187fdc2a9a2ef30f6982eac2ad60b030ad187ef43d060a929779c222c11d60cf91d79c5d0c2ec52af3860487e8c15921d451679cb4d4125934f3860487e8c40a60bf71ae9886cc2fe21d5b0bad8586c16360cdb05ed82eec10f60a270b938591c18921eb90f6485f14191e2fb30b4782734125a0d290f26826443fc616930bb1823ac3da60b3305d582c0c7bc21f5097d9c55d47b661ff70bfc8c1741286169314044f6ce1986209d0ab587b4c111608eb1056833e243670c01060487cc44e663c1306248336c2db6161b058d8756c1a3623d29259c5d142b8a39e30ffb4c2ce180217f10ff889ccc3c6209409399c21c45fa53b33860087e8c3e1a356d04a0878c43fe230ed0ead88b042a9a161b0f668f2d25c670c0106048b0042e4e08a705538586c16360c9b0ead8346c13b60c490f648d24c101a271297e9c7fdc18e21e050b4787cc410e2241291e9c250445261ff096e9c2a34191d35d38ac18bd4c59a615a294e9c34542f2a094b0ea587b4c17a608eb0fd585d8c11fa0d029169c568c18f22cd38eb58d34e2ba6170a9269c30043b421ea1049c4c34e2bee173514a94fd4e17ee2f5386828560c148a1fb89da9c2cd4161d2b538439859cc2ba60833060587bac4aa73f930bb14e54e116a1f0e94a9c20246d2632c105d585eac3da615d30fd98202c11d6170b05448fe4c2ec61645102982fdc2b061fb89029c341417ed3f93867e8a5825f2717910f6c8202c18161ed30ae9824cc16660bab067587d44160623410bb1829f419213e938f6982eac6581369385628294415fa1ed91bd88340a45270d3106474f24e154a306d04ec4d24e18022c010b938229c2c360b1b0ead8346c662627138bf887fc4176221129989c7c342b1a0a8d13314b44e65820bab0f698202c52270afd0428857624227214106474f84e125220129709c3414188a15a304d182a942b0615930bb14f04e3f6217b10b478904e3fee209d06618b6442df12013860487e8c145208250bf88756c2eb6161b058d85c9c2c8e35e38ff18978e3c9a092c9cf1c82741986384d0ab54878e3a960c549f71c7e743cd92ee38400855ac16d6176b0f6982f4c2fa63c9c9e71c200417561fab063587b4c17a608330b698752c1966249c9bb1c5d8c6dc21e6c9db1c228411a12b6384b4829e266c7172d0b6987f4c3da6083304a582eac2d5617950581828743cd92e638bb18ad0452592663860087e8c12a60cd30ed287e9414ca1e650fa987f346bba1f39169182cfc3cbe173f040b8775c1a3e0b0f0f9f8597c2e1e1fe30b9387c9c114e161b048d82c6c2c7617db068d825043c420bb10694826442ca209a1059785cd415fa3f230aee85e627e4708091fac8ed841a060a89063585c44464708331e91c32cc3ea12d238400830042e5a1fa3059a8a08c3aca0b650bb28343c13be17df0ff1828f43e4e08a71c8e8246c16362bdd04974a08e147a0801060085cb43f4634c3055487aa41352090f0fc78593c3fc61f2704538246c163617db068d8250417620d2904c8859442bee33b1057e82eac4f6215d89a61c20043f4637830500858044c862b430f2787f7c2ffe3c430ff14ad0e72862d4304278577c78852d43911e882f44a870d050b374e50e3f461fe3055e875fc5bfa20bd0f028cbf24c87170305ff85dfc417a) (ReplayFast.packedGroup 6 0x1db90abc833c27c5f1fb30639859cc3da60bd30419855ac12161eeb0ad18268c2d7215831d794a0be2e5a16bd0f5e85fbc3ade33cf1367825e42af23dce99e7c2c942b7229489ee7ce73c3b7215a312e7cc73c16d539cf8678876cc639f0bd30fc58fb3e3e720aa49767cd5b4139a3d189367c268c16d60bd30fd587ce44fa93ccf8f9c8a33a599f1fd105a482d043de138cf9168879b2519f080914878f03c10c6350f0677876bc6e1e1ed30b6987ecc2ae61f2b0bf58a23c3ad60b6b0fb58574c17a608330b8587e2c2f66398f122785ee4154a08310f6282a22489f08090b9682894188a0a8911c788b4c19e21d830ee4879b416fa179291c7c20041862158104588963e49a216f09cc7c20041012172d0ac98264c1a860aa50f36831143b060a891169830c42b0208b10b78824841051288f8b968568c13461d8306a1879b26e1f15ab05d5855ac2b4609a30ec187a4c5c6e16029a87c33142e86258117794a43e4faa17ef0eb782eac2f561ed30ae98b05c2e160c45041885ee2781f08010b968e5dc3da616d3044587cac11d617631ae9876bc3f5e2c170b228e3dc3cda08c304d185be43ad60b6b0fb585ac42ba60bd304198560412e61fab0bd987f443de20b4105a48784c2efa16029c7bc200410120983043e8568c52d23e450eb58b2a419aa09490ae98b6a414963a31046085f9272ef09b3058582e2c2b560bab0ab58568c13463c771ae9891ac1a6a0a6e9e3bc20242ec60ceb057585bac3dd615d305e985f4c10660c0b06458774c12160cab0ff9859cc5a6e0a89175b876bc466e0c4504188c80415492eb79d5b8216450d222b69d5bc7d14456d2ab78ec18230c3cd922b784048b4dc151223371b9b82a942ef20cf10b78820c43f5e24d09b9bc202469ce1e490fd7893443de123379f4d831143b5d2d378b968d4b419de1daf0ec1879b44c121f9d171bcd3541a0536378400820242e5a0aa90f54826a42b520a67042b8243c2f1e1e010f5682eb4502e0a491eeb87c143fee0bf7160b8d74c712d3dd796dd8d75a5baf154d05494d75e17ee0c8f04a687ce47dae264b15ab4fb5e101215f715a98b96c47f20a890f698d39c136615ab05d5855ac2b4609a305dc833c4156225e911a08e32476af08b50b3e4ad5e3e5a1fa31e4b855942ef61f7b047d8586c12360b1b05dd821ec2a8e17270f53824ec3d7225970bb185a4c3fc63e170f698b05c3fee16191bf3877e412861f3104d187dac106617b30b78821842b323a5b0bcc4965e101208eb067587bac3da615d30419855ac1916167304d182a2412863c469e4bc20242b8a23171f8b87fda712f1ed30ab58268c2e863f178bb1833ac3dd615d304198322c2ce63816918bcc45c2b8a1ed30ffb855ac2e8609a2948bc58ec2b3131179a9d8b96c2bed3e1785d5855ac2b4609a30f4187a4c15261fbd0b014f05e2dfa0a38960bc20243f66088b1c0bcd4b4151128178f9c8ef9a602f1fa3047d8229c4ad615649bf3c5eec14f633869df3c919c5b763ae705128db9c3da623670bb187bac3e0a08330ffb82fdc2ce634e69b73c23ac76ce17629d73c959c2ec623670f698cd9c198a35669a73c2024144a0c45177982a243da60cb104d9855ac6fca0cf09db3c8d9c3da6336797798d59a46cf156b04d185d0c6acf1f050ffb4959e101208eb067587bac3da615d3041982c2c191616730f8287fdc17ee352d1633c5ee410620a889233c819c60cd38678ff1820942ac930679ca98e56a40cf3e5b15534fe9e2ec608eb067587bac3da615d30419826cc2ad60c8b0b398568c604e09a294d3c7ecc2ce61ed3041982eac2ad61eeb15788340a554f2dbb1e534ca9e122616131c544f29e10120c0918e3821144f8e09351b9387b4c3f66353b1b134dc9e10120c0905d5855ac1a0609a30f4985d8c19d61eeb0ae9820cc1916096b0b398f09c6c4f15650bbd8586c19b60c490f648e09a784f0809125985b0c6a5a382785448311417ed302784048e7642de20a891a968d4e24f8f1f0f10e387b4c3d16156b0ad1822d456f60861185d8e7643c8931c79f638e01a438f2b3b06474fb1e2d4a2387124882c6c2f760a7b1a2388d1c3da608eb186382fda498f1e39061c833743df930c78404830247a0e0c8f0f2682cb4188e161b066d8981a468f0809058582e2c2ad60aa504d18564c1286176306758574c19160bf70f5c85ee410620a891e23cd4b44ab61ff69a23c7ecc2ce61ed30419855ac3dd609a30bb18250c2e861ff70b0c8ce1e3d720bf891c3c24d417ee0809060487bdc2a8a3d070f69826cc16160b8b05d585ee4154a0d0304188764c2ec60ceb0f758574c10660c8b0b3982a243d92352d0ae4831243fee16f10b0c8218479353d078404830243f461fb3047585d8c2d261fe305538326c13b62607862487b24151208310bdc85c2c2ba6178b0eb58b84a700f0bf706478ffec3da6277a9ffdc7ecc11d617630b498b4ec18020809060487e8c2ef61f7b067d8586c12360c9b066d8241c2e4e0a5b0f838251c18921fe30f64879341512092d04188273445a609b50f41859d418ea0c21059849dee10122a7b06044adee10120c09124882c6c1a36093b0bdd87fec168e323b1edd82fdc6ba60c8f159d87b4c54f70b0b05c5855ac2f720aa504d1820c42e8a15930ab285d8c2ef61eeb0b0d820cc19b61673062488eee3d920a889eddcd6ec5b7735d305fb4d6ee10120bf706228323c56761ed305d5855ac1a0615a304d182ee43d261763067587bac2ba608331564859cc151130bb9ae98323c56761ed304d9855ac6fca1ef0959dc23ac2ec61693149d8b4ee2aca353b8ba2857145de61ff6949dc7e8c2ef60cfb0b0d8326c2e4e09470ff1879341659323b842285a947eb60bf70f5c8d74c18121fa30f7b8551455b61ed3047585d8c2d261fe30b9387c9c154e161b048d8326c188e09db069683124139a16290b47884d47b661ff6956dc202416660b8b05d58234419a20aa5068182c0c17921d931ef04fd6e18021f2d0f7b83384161e2eeb118e82da41282)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40e1862382cb2fec30b430ba1857badec31d4516eb53d8611fa1762bbb0c5cb4c6c21763047582bac3da60bd30ab5832ac7dc609a2b1b0c5cb416fa1e930f369998413454d618405823ac2ec60cfd0b6287762f2c30b690bf6565863e5608eb18f752586100208090b688274410f141618f96857f42fda0cbd0aa38586c158d566186828268accc33d910f955198610121d850b5c569862b060a78b530cf82410114a618b9685ecc656208330fce87dac13455c618b96826cc3b6617b30f6982f4c10661f2b0fd587dac5dde09a2b830c20042e5a24bf27908779c2dae1edf0f8085ab43b5a7ba10f82833baf74378a122d08568c2ad60b6b0f6982f4c19e61f8b054c820643e8a1faf0552831145fd945a1854c87ebc2b066ca10fa292a841346156b0eb582dac3da615d305e9823ac3b561fab0bb1833f4468234d50b0152a862e861f790bb1823ac3da609b305c58b5fad943081912bf82bcc134615d30ba188ec2f1430b390b9c820644afe0af30ad18268c2ba61faf0ba1833ac75914f218b96933042b46156b0eb582dac3ed61ed30ae982f4c106616d30fd9833cc3be6160b0f95823ac2fd61eab0ed587e2c3f5617b33090826b4c78227d4b090d7084a44216b927108a7bcac414e21859c85ce45d7d5621840090d0460fe2ebf1169830c4612a0b210ac054886100208090b6887b4419e15c218b9690b04978208ad062e82fa43e7216030681820049f82158123e085d0419e21d7905528244c69a94fc18fb38d3547a0216791ae951f0610122da90b7887f4442914bc18b96879b4fb8263c1859c85ce44afd7dc1840082a64ed82257f0af48f9e43e8a3095046085d041a3a0cf1043e821643ef217631eb8833f446820bd50bc95db06100208090608828441a021f67040c8f5c43e8a52c19e8085d8ac5830ab9057c50b06100208090b6882744427d4cc18400820243e7248812ba085b443da2173705ab8560c19e209b30bd987b4c10661f2b047587dac63dd574184009f104a68227d53e4087eac164235d4b9a0c27cc3d315341a92087d9c8683764104009550416420aa112fa87a62aa83080130a087b4c3de633010bb08e9b42b0237cd050c58506100216d30679856041432176114aa5d9061002172d0b2e8bc2413d209a30ac085dac2ec23e4ca920c560c467e08e119805f1062dd21ee93e40911042b061d8316ff59106139a358ca220c20041012172d32c0828043c126b8104d187de42e860b79294087b4c13660b8b067882a9460d216131bb15ae062ad61d6b05b587b4c2ba60bd329408262c3f160863066287914154965818400906041346156b0bb587b4c2fa616d30af996202830308010fbc85d0c16f252810f69826cc171616f1055285d842c261581123a85d8aa503172d0f95823ac719d7c8184008325c4faa0bab0fd587b4c17a616d304f9962062b02176119805220684021f67183f82d5c3ade08010b96914042cba1f790ba19cc044d6215e914aa8f9e42e820cf0b980c20042e5a267f04c1830742ec622f1067582c842ba60af3040c514062e5a09a30ab5875ac16d61ed30ae982f4c11d6166b0fc587eacd4020cc50fa285d8c4afe0c13062e8580ad4030aa50b0985d8c5f7e397105c1508062e5a15830ec18e3fc5bfe6001062e859745fe23c0906818268c3ad615d30ed58ed5ac00308010b96879b4115615d3057987fa418320b21115248ffe100234ff04044b7fe2e5a3bef0bb185d0c1346156b0eb582dac3da615d305e987cac3b561fab0f36831745c6e3c089a7fc5b4413a217b89c7fc9f543e0a1fab043585fbc17a617d30ed982dac109609a305bc87de45aff0aa505dc833c24aff08010ab587dac3da60833067985ecc597e0818933fc20042e5a165d0fbc879b43e5608ab0f698574c13660af3103f4c1fe3e0a1dae903fc2064164216f097dfc5cb42e8609a30ab5875ac3da615d306798582c1116166b055c82be42d620819045682e0a5d7f08010ab587dac3da60833067985ecc2fd22cbf859082a842de124bf8400820245c7e1e8104e885cdc627e0b570f8285d5c6a1e3bef13a048cfe3de615f30f6985f4c3e5608eb0bb58c7ba627f35d305ab484fe45a60b569f1fc760c45a52e3f84008202479de0a810408830442c220c970500834043c120b0914f787d9c2e5a1fff1df78ce7c10c6158305228568c2ad61d6b05b585dac3da615d305e985f4c1116164b04e582cac3e5616b30b858292c15960d2b0af587ccc3f560b4b053c8fe7c3c4a2b5f06618230c2d9a225f0f364ad7e2e5a1fff0f7c826c42ae216cd112f879b47cbe17fd0401858d27cbf2fa9069a85cb414061ed5042e821543fc9225f8b96822b410fa29691f228bea43dca0cd5064a830d27f3f279f0581822d45f51279f95cf82ff43ea12b9f8b9a8340a673f17630ba18d43c198a09a30ab5875ac16d6176b0f698574c17a617d304458592c13961f2b0bf585c2c14960acb0695876ac3e661f8b0fd582d2c3df209b10b9689fbc443e08ad168f85cd43ea12d1f8592829e42ae208fd1b0f8280c52d20b35069a85f926c3f172d040182874146a0c55064a4887e2e5a1fff0f3682df45c521793058a877541406167d0b2687f942da927ef8adc8fb3a77df172d047582bac3da60bd30ab5832ac2b462ab704d14a7be3e0a0ce698f7ca23c2ec521ef96708336a7ddf2ccf04004bbbe3d260d4316388580a75df172d06098260c7dc616029e77c5cb43e0a3ccf14178a5bc3b5e1faf055c8582c12160d0b0f6982f4c2fa6156b057582aac2b4609a3046185d0c719d296f84048f8bc50de15b904dc831142b460a890ab587dac3da608330b0585ecc2d720cb106784a1be6b5e37af0ba1833144b9e09a29bd7c33bc2d72160b068587b4c2fa6156b05558a23a6b5f26af0b5c8582c12161ed305e9855ac15d63ac90ad149abe1012352f0f69823ac2ec615830ad1875ac16d615d305e985c2c3f160a79041882a24118a1f391e804acbe121a170d051f48cbe3f4617270ad38d3aa6a5f09b30ab58568c1346) (ReplayFast.packedGroup 6 0x72493c388304ca0e17249868287d9aa493424917ba87d428493172d2a24879b43e561ed3059987d42a893172d050e821f4183a55d114e98328c2b461e050fa8906c4166608fd04c987b4c13961634abc4d72242bbe0b532ae890e242efa0b152e3896dc4c7133fa1042a50e26bb127988bec4c29f42ec55d89a6c496dc47f414d89847e99624ab130d05043759626d7625fb0a2c4c2bac2ec57989bb44823f48312172d1d6a82154b2e24db0a0c4c3454e6e255b1237887814bf617689840085cb4b8e25b7106818315410aa0bab0b8a87b4c2b021f2b0af2879b2b913172d3b8485af43d7a54898f0182eac3f560c6b0f6982f4c106616d30ea5832cc7f420c5504008f38c2d820cd0bb84c5cb4d6620b53367899fc4dc1208eb057587b4c17a60bab0535855ac19560d032884879b4d7620a1d043e830743c0a0ca30f498a74c836151098b96822b49c121f9d39588328adc1356093e04538261a0a2f091fd05582610020b150bbe971c41a06179505d5823043da642b10ba58de82f813172d38048340c17561fab0f6982f4c3e560b6b0f36830744a8615a2b804d0024ffe233631fd05002610fa4f60bff8c5cb43cda1f2b0f69829ac2ad64df0b3f8c5cb4b2e246f12af8879b43e561ed304a582eac14d6156b042a8340c9be34171068a90bc2abe3172d28f8971c41a0608550bd587eac14ba4a70a8f8c5cb410ba1f9d05be821542ec60b4b060985f4c2ed60ca2a378c23ac15d61ed305e98252c17560cab3178df4c41a0542f18431891ac3c0a55b0b678de3c4e6e14cf18b698774c3da60bd305d5943c2f1e33fa105b08774c79c60bd32878ca8b4160560f1857585aacc6217f718aa282a4abee3094b0ea5971c43da60bd30f95823ac3f566310adb8c5b4cece21dd2a5b8c2c543cd97371840085cb416a60b031d6a8d1a417561ed30b6987cac162a1e6d3cb8c57947e6959718b96821f4143a0c1d062a93ac4b8e141718bb19dd843d260d0505c18328aece31ed305e982eac15d64470bd38c32acb4e30bd3057593d8294e315d305e9859ac16d60ca32b309cac2b8e3094b0ea587b4c17a608eb0fd5911c6496a0d02bc38cbfc4802158718f369dd844cb61f2ab838c3074a0e355d10ad1581c610121fff0ea485932bf63172d0bb1891ac3da61f2b2940879b42b46305115a05aec62e5a08eb057587b4c17a60bab0ab5832ac78e20b02a6d8c79b448a2094aaad8c5cb483621e6d0455832ac2ba60bd304b582bac2d864ab0a0d8c5cb410fa0c1d12f48328a9d63094b05a587b4c2fa608eb0bb585d8c3d260ca2a558c9cc4194572b1860982e0aa563177d047e96cc285630801068182eac3da616d304e58560412420a34a258c30043e5a1ff10ead82d6c2eb6161b048d82c6c14361547054d879ec11f609410bf6855944ea21620ad98d01442ec56b3194a89474416a656310b8290cc61a0a1fb6be98c5cb418aa3ef5042a534c610020c55349885b0470ea1f2abc98c79b416fa1762b498c20042e5a0c55042a89e042d821e6d06688217419662e690681558c697a20b612d1887b4ca4615a3184a582eac48d627812008548c62e5a1f2b3818831543a960b4b05e985f4c3f56176b06818268c2b461e930fce94a02e06308010b968b2a42d821e6d066887ccc19660bd304198752c18d60855042e8340ad7a31ed3185452f462e5a2ee31e718568c16060d03060983074eec14dd18b828781410ed55d18ab582dac8ba31ed305e987cac11d61fab29885c7462efa0d02a8e8c30243e5a1fa305469f244c6a21ded054185a0c2b5e0b53206883124ca2217c5058d8591ce9a20d2d3b4885ec43f625351060f5d3461812162904e685fc42efe1d5b1cce8586c413a087b0bfc8307a81a30c01066d85b6c2c360b1b0ead8346c2fe21ff106988fc0412820c1f063894d469d22177eb1a8d9e44baa20c4f3a88575463e5a1fa324a896a44ca220b1b0edd8591c4922629106965254618020c090fd1831245dda0cdb056d85b6c13b6161b048d82c6c19361d5b0623856ec154e17f10ff882cb41a5a0d310f2682504e7221da10f509a1443fc61fc505298934ad0a31f2d0fd182ef42f7a1638b028c20643df140518b96823ac15d61ed305e982eac19563c90b3c8c3024eb220c49066d8586c140e36b4b9c8c30043bee0b531f8082504145e0c712748822baeb235191234899442cb230c090f96857f42b9a1e29180b83164498d519185a99da442f621fb1040787a3c9d23399d104e5da462bfa17f1163a85d6a8d230b1b0b038dad2b5230c0904948804c2f8a1eaea948c78141345629185de85ef4c2217c9184a6824c43fe2175b058d8581c2c8e36b505965e2463c720a3904d08794291230c010f96859d414ea169d278885b243f821e14a788c7e8c3e260a42ab88c24c43fe167118f3682df41a057b1186008316c2c7636810b985cc46496a5311868198c462e5a08fd17315f4463dd21e6cae88c5e643ad21da104a05d44697c22490aa88c31c41799651186008346c2eb617f10ff882ec442817111ac0885d8aa22320c10fcc584461812174d04e6878a43afe1e39068a87abc655a0afd0428822ac4a821e34a508c300417821690a908c302419760abb0b0d8246c19b60b5b0fbd83124563a17f0a208cc5847b52386cac08c29f416056811868d824ec2f321f990f0c892aa8023776106815ff862e5a1f03044187a8c16a628a8abf0c2f4c2fe567e1862c826ec3b8e24c6adf0c246c3c356be18f218768a97c30b1b049d88dd2a7c3172d0ab582dacfbc31ed305e987cac3f5675e185818340c18fa292ca2f0c3234147d79e1853f822342e7d69e184bb92786111a1d76b8f0c21e43d820968b0f0c757c111a165ebf70deb842e595ee1a570858faddc31743065885a8c19e21db9057c51b863e820968bd70c7f743bba1e6cb570d48842f2d4ae1959782234177d52e1840482a94e9c21763066287b142d722c66ba70c560c5ea616a304bc85ae2f1c3163b11ba5638610022da90b788966c186228b4b070c246c3d4d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68790ece87e741a8617ed068185d8c175617ab0f698574c2c16170b0b5c97362e8f309fd1197551e63ffe0a7104bf87d0cd0f15879a83c9a1e63ffe4879ba149c1e61a0a156ea83cdc5642e5960798b96904e43cda1f2b045582aac3da615d30be982c2c1756096b06858340c3d265db939ac9d0a4fb730d050637576e63f4674b90bf88756c2eb6161b058d8336c1776087b05c385c9c2b4e1647309c85b0c2aea17633a148204c1a0a1fe30ed783024a5720bc5062485734f73152b9860487e8c2d126cb93b6c87f8ad9731fa30fb1889d2e9734b39309c85ae42ec67429040983414f6724f39066d85b6c2c360b1b0b1d82d1caa714f398600830243b5e17b1043896162f6730d1b058d948e43b5d4b398ff88756c3eb6161b0f8d8286c2a8e0d3b309c85ae4aa731f2d0bb19d0a4b9b20d050bf6834f42f320b190ed7584e63c0a7e18a09cc5cb43b3a1f9d068182eac2f561ed30ae98582c2e1608c3251c5a8e62ed20940a51cc5ae4e6b27438a91cc7e8c2db608fb0453907643fc56c39860095f64181174398f9687d0c1a86176304099a364adb25039236c85fc2a0730c01060490f64f7b215ef043885ec4128257d98410878c44b222eeabdecc3004c8b20c710b6d82504163663d984108bbaa87b30c090fd18286c1a36161b058d85dec188e16db045387f8c83b215ef0f6687ec4489a092ca0ecc30242f620bc5062487d242ac976d985e28dc62adb31f2d0ff891b663ab61f5b0b0d87c6c14361547069d973642fd942d98f6685a543fe95cd9860087cf43f321799043485da45ea60941068c876bad1b30c010fd185bbc2c7e0a710bf88756c2c36087b04fd8321c2e4e1fe30f6682f143fea08050bd085652e6b30b952d6454d663f4608fb0b238229c2aca25110496535661002172d0fce82974b8e21795046082152d2b31ff124acd91642fe171598fce82974b8e26658a0acc300418120c490f38878c412b65be104a0599663ffe1f1731c4824fab4b31f2d0ead8236c2c360c9b0aa382c9cc8d17c598b9687f4cb6e208330fce8e032a8b317b1358c5916618020c0906389ec62b0b36b1904a05a16618020c090fd19b66412820bb106388312411921f49049685594cf33165305e651e666a22092cbdccc7e8c3afa1e930f298fd842ec55399846d9866419361e3d059382e8adb330c090fd187fc42fe20d310f1883124145216290ab2824b4a3330c9305a6586663e5a1d5b046d8586c19361547059385fb4167a0ba2a34cc5cb411d60aeb0f6982f4c17560cab1f718340a85331f2d050d8226c2c360c9b0f1385d1c7e1a0ba2a24cc249c98d21e3d05d15a2663e8a0bd8a44cc300418121727045382a9c2c360b1b064d8756c1a3609db0ff885fc4f63309410fd89ac663c620c48a58cc30043c4e0d2705938586c3e360c9b050d8551c1a7608db04a09444410421ff0ac8cc8eb42d3169198ad8823144719711986048336c51aa3ae0a08cc2e4414697e1984619d0a2bc337a1906045b8661a620a150eb487fc42c42231905ad5e86614360d1b0b0d82c6c3ab616db0ff885fc412621fb106245b0663c320c710b4a85fc43f421d5b0b0d85a6ab033080105b08215418aa1fd50b6085d4280330801040487ffc2da209d10f848315c3c6e0d370f9b85adc2c020b010b0483424a1521dd728f4987a4180a172d24f49d0a43f3a0d030fd582f4c16d677c8a4f4db0a4515209a2a8f4c2234106d61e9a6748b0042e4e161b0ead94ba42fe247c93a1496ba4f5d355d104d156ba611861f430bab829c4146d52e98bcb85c14e8524a613634573a63e860b4332c4533a62e5a6869068182eac3f560c6b0f6982f4c106609cb059587cac11d61e330ed982dac19661e6d21b49f1a412e209a305828781415c21757375482342c6d30c7104a050da62e5a0a5d3e348350c2ec608130fa187ffc146e16cd0f1a8264410a21557273482c6c2eb617f105388230c2ead4e69860487e8c2db61fdb047d8591c114e1fe30fe287b3448c21565157983122f8d317972c549ab82d8d317053570531a63e5a0b470493991a62fda0ba30b8e8768ab0d3161b0aa35a1a62e5a7ba90fce87a4c3cda1f2b065587b4c17a60bab057582c0c2ec60a7d0beb5eea6eb520b0329d485cb4f4e2292ca9d4c5cb41826177d0f3687cac3da6156b06515d6a62e5a0bab0f6987cac525979a9847e9f622b3531f2d049d82d1c124e54a9106085fb43b860ba2af54dc2a42ead6ea984c882144b5521556ab54c27e42c4a16f8a354c321cf553161b0ead56aa62b8a16191a4082c6c3e761dbb047d830e42aca0c5904a28d4047ea154a98f969444441821e9d0bd1562a6120a0b56b454ce844125948a98b129ab82e1530a0505ab542a62e5a602934949bca4eb927870b794c3414aba27d29060994ca42ec60b7d068185eac2ba6166b05c154ca611d663298f6982eace3a17d298b968328c3f3a0a5d06a1971c41a06179505d58d3142f5569298b96879b43e560cab0f6982f4c12660b3306258252c1756156b05758340cb8520ca30f4985d8c14fa0c91040a87d443faa1794ae14c304c9ec16c298602990a4e8536589043199322c853787119538304c2b461d6b0ae985c2c10f20b56b014c5cb416060bab0f6987caccf921e6cbbe4c568cf5927870b3e4df7248f930d0505ab5ef26fb926589043199324aba215a30ec182d5a87931e4d05495f7262e5a08ad3c3893b24eb930a7d06098568c3ad60b6b0bb58574c17a617d3052587eac16960d03040a821742f294ec9858187eac17a60b6b0ad19eb262b060b56ad64c5cb496921ee705cf82d4cd6925cc9045691322b9936589043199324d9e270710b9659326b0e2172ca264dad245e12787137a48304c2b46176b0be982d2c7f424d3125e85bd262e5a0b030fd582f4c16d609a3052e8fe8475a96b49868285eba96930801040485cb4af120811060885844192e0a0105a994924115a5a49058185eac3f5615d305e98292c15961d4b05b59c9242e5a787104d18568c14260a5d04ea8b922b493) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17270eed82aec3e0e1ec70f53823ec2c8e0d3b0ab285d14d4aa1f250682855bc814a09350f0283414a2aa0baf0bb78814c3ade1faf2f2a545563f46154d0ff182f143b5d5e558b6482d5ce6b24a65060087cb42f8222d5063756956152a17f4b52ac20042e5a1fff2c2a85aa43d5209a90ad48299c10ae0c0f0ec785e3c149e1ead1275561569f2a6d650fff9be52e0ab1f2d0fd1857f411b20b5904498a3b2df2b5ce50ab753e56814a09350f9c820042e5a7d9505b287d943bce16d7050f87b7c17be6814becac5cb48d2a1f0306418758c132e0ab706319ff842b461fbd0ab5875ac16d61ed30ae982f4c2da6098b0f9987f3c87ca1e4521b251a56b52a6494bd4ad8bc416055a958acf9f254a6b2171f29f08568cddca0baebe4ac7e8c2a9a1fe30fe282964982a174eb24ac20041012172d318a87af4137a0c970b9b89f5417560c6b0f69820cc2da61fb304e5832cc3d7e0a890fc887d44146a08d10f889c592c62b172d0fd1994542a9a1fe30b4999624115a4664b28ac5cb42d92092d29ac82c442e9a081314d39a294115a2ca932c48f85c3da6174b04e598854142e1755040485f5c151208fd0fc8858d2c42b1fff063e82c0c2f5615d311ea5305618121f2d0afe85534199249e5147682d62d02b095f280a825343abd5015840485b24a6b20b1104098a69c15125be50fde82a4c3d0673e50ad156f9616061ed51c3485eaae7cb0b6b05e987ccc924943e584008300493ca16c9058882a4412821e210ac0833442e821f4111695279618121fa30aa6833243fc608d90fe282962ddcb172d0f9687a0c3b060a93044f87ef412ea0b03166882eac2fda1ed30ece8c542f9cb6b652838573963ffe1eff0aff834dc3d3e0adf0f9c87ffce6ca156b05b587b4c17a61f2b0fd582c0c1a067765063e85afaeecb1fa30fff9a29455420813168882abad6cb15830ec19a292e6cb15a304d18760ce389436585b582f4c3f160aa4b6b2c24d4814a75658fff822d42d7d6565860487ffc3c6208c90498945943f7d71658b9085602a2cb0c8f043f829fc3abe173525328227cccca1f392d32599963e724665a00c9c714f5d15a658b378760ca0e14a658b9687c943c0a0d0505d782d5c3ece1daf1f8082c6c11f61f870b2394d642aca0813365c8571414de5ba50aba830bce38a08510456831f44bd23bc9042c8c1c2f74b5ac9051f56e96101252b1068182eac3da61fb3047585fac15124fc50bb1536961a0659c52ad2cc464175565a5860087e8c3fe21d5b05ad85d6c2c36091b058d8286c2d36173b05c385c9c3bb608fb0b23829642aca1fc5041c85f643fc6154d365c85b24152209410b4a831c43f4174a5b61c85cc2a94b1f3d1c6a592963f46164704538a844125968a5bc389d0a2914b0c010438876842c720c24a052c7e8c3ab6175b11608586c163616530b938aaaa8e4b0c093a9282c6ca6b208c904a687fc416b608db048d8326c104e0b2735f05d4962eb60c27049387fc4918a1da2ac92c7b34125969258544924963f221f50b892c3024ac4a0b1b0bad85fc4145216290ab289c74125956258604823ec2c8e15650494824b2d44b0c091c889a0941636175b328885fc4145215650fbd833ec12360c9b0f438251c169a092cb412c7e8c11f608a71c335409618124c692d2c82c6c3fe208c929ac53f163d8a65c4bbe2c5c9c898a1f26b3e2c30243c4e092705938586c16360c9b050d8336c170e1647046d87fc42fe208c92ae2d9164476965c5856685e4a8b8b0c010ed0879c2b38b0d030bc98e2d4175571c58f9687e8c3ffe0943064291a64cc8a16ed04f68778c152e09ff3862984e43fdd6ac5860485fc43ab6161b066d8241c190e0c490f5a8273417e974c584e682fd43b6a092ca262c586c12360c470bc388ed2918b09310f215c3169c8a51453fa285a94c2897f45860485cb4bc8a1f9d0b2e87d0c1a061d7f05d5829c43da617f10fd98202c3ab6175b0b0d82c6c19b608fb0ab285d143b8a15c5062487abc14920bd90bc889702a28b1da530a2d79143e8652850ebf57916e8526e45868282dba9c8b1f0d0ebf97de416dd6645aa02876943f4a760539225a9163fe24e850bf85c91618121fa3382285e343f1a52f9309c877bcd08a1f430f3f829c4f08b17f1235482fd2d08b74292422c341412dd7045860087cb43ffe5b8505d487ea4171e2c010f93984e41236080f063d82fe2b70b7485334282b4c3ea62c010b9387c9c114e0aa70b0d8246c16360c9b0ead831ec2c4e0d1b0bdd8276c3fe217f1322c93a14c27276850fa1857ba9d0b4c8506045da16e8520d05388259a163ffe613905f7921e4d50b1fff0fa1825fca50b0a713142c5fc43ab6161b05dd821ec6e314c85aa2c8fc02e90b172d0f11984e4de0a1f9d0fa18340cbe0a158d0f86858fc1a2e4d591e7157c163ffe66f8b782c5cb43ffe1e6d3a1487cac11560d050f698574c1756096b068187a4c2d8615750ab787d4c58021f2704538246c16360c7b0b138346c2f7671058ed7830043d721d4f1bf38c1741a32261d04a05d8163e5a1fa30fff85a0c3bfe6139060f908143e1a177f2fbc87dba840b40050fa185dfc14e217f11e1a85fe2a80b1f2d0fd187ffcfdf2168304f18565c3bfe61f92ffc90016e8520d050fb757fe610120c090b9687e742cba0d0305d587b4c3f66080b309c87d0c183e177f053885fc43ab6161b066d821ec2ff217450ee285714189215af052482f6414a20a88b0fcc5634e6b21f3ebf7cdf3e4a5f27af90fff9a1e43e8666f984bf82c343f7d7af98ac687c34e6b2163f2fbc831baa5f31fff0fbf87c3481f17cf9860487e8c3ffe6f7905c685e343efe092d0b2382c6c2eb617f1309c877bc14e240f98f3f825bcbef30d052e745bde618021f2d2abc82ea43f524b79309c8203ab6f30a8904628f40296f34d790538975e43d1d63798ff185c9c2c3678e0aebcd73a4daf30d050bfb535e62fe23c350ffc555e62e5a1f2d0fff981e4f8b2613905f7951e42fe21d5b0fad8586c3e360a1b0aa3834ecb0f2) (ReplayFast.packedGroup 6 0x16550fcc5d7b618021f2d0fd1857f412860c530ff18204c2a9a092d0ba687dd415ea7aed0f1885b243f820ab50aaa9bc3454b57aedaa9687cb489da089f043f829fcd05a1f2d04b68308c2b8a1f2f059c953b615fa4da4b276d6e94117d44ed849892242f1db1f2d0fd187ffc3dfe15ff0f8b834dc3b1e1e9f056f915b4127e1fbf04989adb418a61fe30ea6960b2d6db1fff31b687f14e81a0aaeb1b6c30043e5a1fa30ff1940b43a9a16c92c2685f0473a9456d85ca99eb492da630d2816525b63f460d410f18979b43fea16530ee6579b610021f2d0fff82a542fda1fed3fd685a4c3f8a0bc5055782fbc16721e050f06828ac3c561ed3041985b4c3f6608eb114687dac2b0229c10bb18230c3bd20aa30ac19a462ff5b1fa30ff18773417ea1eb50ea696132cf5b1fa30fff8250c18a61fe3040996ab43c6261ad0f5a85afcf35a0a950611834d4b74a15c5059c82abaf35b1dcd0efa566b6180217c115a8856642bf20c22b0d6c7cb43a9a584d050a85fb4152a622cbb56c5c9c9132161b06389eab63ab617f0ad56c30043e5a15fd3d9685fc43ab60b5b0bad87d6c2c36091b058d87c6c14360907064382e1c3e0e16070403825042d2a1dcd0efa87ad412621d4d2c2685fb43aba16b50eaa5ecb618020c7105388250414361e1b0b0d8246c2c760b7b0b1383094d91a0c22aa96c5534845a492d0bf882d6cc1c2612ca496c300418e21ef5393a584b618021f2d0ead82d6c3eb6161b048d87c6c143616fb0403825042d2a6f0d0bf682454c45b1d5d0aaa508b63e5a09310ff882d6c3eb6091b0f8d87c1c3d4e0d3b2c16d6134d05b17ed0eae85b742f31502d860087e8c3ffe518d0bf88756c16b6175b0fad8586c12360b1b0f8d8286c2d36179b0ebd8321c170e17270eed87c1c3d4e16070b23834ec100e09410ff18204cb19a62cd0aa69d134125a0b950b4a85d34cbea09310f0685b241456162b058887b4c17a609cb047597332c59b1fff0aff82b7cce995ccda052824d4d11a674d0eb18265c156e1f39361a563362e5a1fff0b5e87af43dfe40a53a26824d4172a0a030fd582f4c2c561e0cb3a6c20042e5a1fff32a687aa4135215a906078763ce89a0b950f9c8783440a60a2b0f698c45aca9b172d0f9687ffcb49a1e9f0aa690294e89a093505ca85a54de1a17ed0b8f876743e721e0d05158ea442c555a4d8f9687ffc909a744d0fdf824c43a9a584d0bf6826543b9a1ff4ba26c57f4156a40a4b226c58e4184a1eb926bc5613659a20c4304ba521363ffe0b950b4a997d43fea1d4d0f06828ac2c561ed305e9823ac3f56176322c687ffc2b8a438d055782ce4eb19438d8f969bc342fda1551044c87e82eb1b1fff05579d5944681458dacc683092f31b0c150bf6566363e5a1dcd37869b2342fd9518d8600830243f461fff06388250491320a1b068d978643fc6161b058d8756c15f60bfb062385a9c3fe208c9264687efad91b0919134053236125a32110b7a91c34d5e9448d8b9687c0c11060aa2b446c20042e5a17650fb28287c3dbe0bdf27b0820d2de1b1f2d1668855542e3a0b1d37b051c36d61a2cd12d86c7cf42aa96b0d8f9685fb4122a0d3d0aaa58c363f460c5326865f4361802177b1d40823ea9a1b0c010fd1950342fe21d5b0bad8586c16360a1b04838321c11f6164704a0855943f8a165305fa87fd43d6a169535068253412596a0d8fff87bfc2bfe1f17069b8763c3d3e0adf0557824fce81b0b3914a85503618020c090fff831c412820a1b2f0c8586cefea1d5b062385bd43fe208c9049687efaefeb0c010fd1997d42c361d5b0bbd85fc42aca0c710b29825043c36171b2f0c8246c3e360a8705838bad2cbeb0c01050d8241c190e09410f5a831c42fe951f58aa382d1c2e8e161b058d8326c3ab616db044d9a562cdeb30cd0b9651bd618020941258c998d2d5eb0c010afe82ad4140e1e070b0d87c6c14360b870f2382504aa22092cb27ac2c6c7e0144f5840088eb42b020c690f4c523d6c9aa70f5b91a9f9d43c621ff10ead82d6c2eb608db0b0d8246c16360c9b05c38551c2e4e1ea7047d8581c2c8e0b270ab290294aaea43350f61905d2aaeb1f2d0fd187f8c2a9a497528ba85fb292eb17831ab082a4aa2eb6cb90ae1905d6a73236b4bf3ac7e8cf16a66750fb190cd43d864724b33ad5ad4b4ea57b4bd3ac7e446e195a75a03a8553484e94a758fa696712e4eb094104968b38414354275a23a831c469c2093d3f5a824b43e36084705e6511d6180209412c3ac286c1136161b064d858ec3c4e4a34a03ac7e8c8faa1fe3049885c9cef6b7aa90ff855ed618021fa30bf88756c2eb608db0b0d82c6c19360a1b04838321c170e17270b2382c9c12821fe30aa6824b4179a15c330da8768c3f061eb4b0dac570c132a17f4bf5ac30042e360d3b04a085c642f3156b58f9685fb4bbaa15470ea382d1c2e8e154d0b0d8246c16360c9b0ead8311c2f0e16db044d87fc4ab8a17f0bc5ac7cb412da43352eea85e0c2a9a7f3533e28768afe6b48351ab082a4c7b6a16a70f538269c2c36091b058d8336c144e0b5b3522960d43fe14335860487e8c3ec6502506298214c2aca08fb067d82c6c1936175b04a387fc41192092cb09ac24ec168e6434bf1ac5594bc6b177b047d8586c163615472a1a598d61436089b0b0d8326c2c764a358ba392b52e46b1fff2f6a988d612621fbea11ad17142f317c358b7982a2cc0a16c35840487ccc18e66924aa1ac24ecc86b0927256a510d63ba65a712db8560d62fe264590b11520d618021e2705938586c19360a1b05138236c128217f10638821c42c4547d58f9687e8c3fc65dd50b938229c12da161b058d87f1c6e395dd5860087e8c3fc617270f938229c2c36091b058d8756c2c4e0d1b1f80931a42fe263690b1157b563fe26ed58ead87d6c11b6161b0f8d8326c2a8e0d3b059392b563e5a20c12a5482e8c2f3216dd0bf6573563da60bd30f95823ac3f5625a0b26ac7ffccaca1ff10ead82d6c2eb61f5b0b0d8246c16361f1b050d85cec2a8e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d22bb91d448c114a1fa333619fb0c3fc664a52f1185a4c2b9a084d0f1082ec48f860d290b978264415fa3f22b291c7e8c2f8a65911eee85594125a0c932f115448e8f0608450b529c50cec455e238600825041a626422bb11c2d4cd4465a233252855143d9d5a23a8cc87e8ad4470c010fd199b0cfd861fe3325285a4c2b9a084d28118f77412826423850a879d414861f2d04b685c74e0471d950aaa5408eab8647c30b9793d0c15fa08510bd88fc8c1a521e2104a851f0e3e5a51c3053e82c0c175617ab0f698574c2bd60b130f4194a043cea1d9d3cc65570e9d8649c30bb1823ac3da60b8b05525270e14fa2fc905815470e2ec608eb319490142fd871fa30f898324c2ce94ec38b9782bf45f920d02b361c30043e5a1fa3069887ae412820bb129a182d143ec608130f898324c60ba092d063a85d34cb220c150bf687674c1865b432ba1832fac1874f43202885d8c198a16c5051753d0e3dde1f450b9755d0eb6861eef0b978330ca9d95b43a02885d8cfec252b12ce254d0e180215fd0aa28c05c7ed664a50ae6859442b4209a10fda855543bf2319105119d1e2e2870c01040485614170a0a9f0b8f82d4ca7c2089f0ba78c05cd88615cd06988250417620d2904c8859447eea162f17d88340ad887154537c1830043e5a1e750f418290c1546096d0b8e8250c1986155504778765417426284b7c1c7cb4142a1e55060a99e0efd6a17eca3c1c30243f466a250ab29c494125220130be28224c14b21ecf36c1c3004e0aa17590be085a42cb0753e1104e5160ee0aa2e1d0b485660e18121689052482d4cf90551838f9682c74153a1f98bf41c7fc416b6175b048d82c6c3bb61647157985b22f5073fa114ba56a0e2e5a44f52c8c88eb413d21e990534879b2f9070c090fd19d00c3e920ac904a2875143fe21d5b05ad85d6c3eb608db0b0d8246c16361f1b064d8241c2a8e17270eed85bec3e0e08270b23834ec164e1fe33f0187e8ca2062af30496826d410a653992fee87b3aca0716bd04de8f9042d5d59038f2b8753c1a0a7103aae89cd92a2071fff0ee75840e145645d10b155f80e3ffe760315798773a9c07789106005d80e136a4c030f675980e1a0a7364a301c5cdc3bae5a0385ab83414f7914a03840085cb42d521ea904d4856a410ae178f18695300e95aa44ecba01d23d4e1ea47dd340196af2f0070bbf0606828fad007717d041b821fc3c2e44fd0b4785d7c153e0b7f0f9c85cd4181243fd046487fc43ab6175b0b0d82c6c2e4e08fb22be50ff618121f2d0fd1857f4b9fa667d0ab285dec3ef608fb067d8586c12360b1b064d8796c19b6173b04dd82e1c15761ec70bad8251cd48a1ff10bf8824b43ce2174905e68294c3ec624d336de573f63f4617273be28586c2ef60c4723cc513f6191e089f0eaf829fc3e7217350604995f4b6fa08c90ff88756c2eb6161b058d85c9c11f675bd0ab256df6a6b20b1b0bad87fc43c623f010b37827bc140a0cc33cbe8560caba20aa2b2bec204cf2f9457db33e85592f2fb08bf327687d0c16865b30b8bec24c4129a1ff10ead85d6c2c360b1b05c38591cd9725358b33ec3024eb7a1ff10f188232412621749041b821fcd0fa1e170fd1961f43f8a1fe3040982efc13de0cc33276561f6bf7a0bbeb43ec7e8c7e020bc5058d87f8c3f0e1647365c57ef613de0cc32bde8204cc9d957bd8f9687e8c2bfa1fe30b29824b4188e0a470b0d8246c2e760abb0f639b6f614b224ed0f675d6f618121fa30ead82d6c2eb6161b048d82c6c2e760b87055d87b1c2c8e6cb90ff194d643f8a0cc904a682964e0aa1ecead5ec300418121f2d0fff87bfc2bfe1f17069b8763c3d3e0adf04bf83034127e1fbf049887fc43ab60b5b0bad8586c12360b1b050d85cec177609070aa385c9c15360abb0f8387b1c104e1ea7047d826d42aca17450b5f834d4927a0941050a829d43cea0cc90ea6858843d3a0a42a49ec7ce410121f2d0fd187ffca87a0bc50438857143fc60aaf040987534b09a3b610bf682a243b3a08990f5c901449af2176304a1833f4199a4da4aa1ec30243f461fff05f78330cefba1f630fe282964bfba0cc9382a8773abfbb0a750b3a83054148577dd8fd187f8c10265ba4a3eec30043ffe157528fa9dab4ea3a0c71053891974dcba156530ee857fc3b1e1e9f056f9a77412825e190fdf5a7763ffe1f39246e834d42d7d61dd8fd1993743c621ff105ad85d6c12360b1b0eed87c1c2c8e744d216e85534129a1fe306299097285bb0c010b64824b43f821ef5047a829d484b964dd8fd198c34a05a1fe30aa6924b291bb1fa30fff878c43fe21d5b05ad87d6c2c36091b0f8d875ec144e1ddb0f8387a9c1a76080732ae82abc184a1693062997a74172a1e0d0515973542c55655d8fd187ffc3f8a1fe320ae93c74b35a16c90ea687efa82bb1fff0fdf986b4c6d96e5d847d9f43416361e310bad87fc28cbb0a070b038586c16360a1b066d85d6cc8b21ff0a12ececcc973a1fa30afe87f8ca05a154d0f1887fc416b6175b0fad8246c16361f1b0eed87b1c104e1ea70b238201c2d92092d054885bd4de1a157d0b2182a4a973b1fa30fb187f14c61a1e310ff88756c2eb61f5b0b0d82c6c3e36083b04838321ca6b20d3b10da82a542caa0c990bcc5fa766eb2092eaf4ec30243f464f1d0fb187f14c61a1e310ff88756c16b6175b0b0d8246c1636173b055d87b1c14b26a0d205294d64126a0cc904a69c154113e087f053f87cbc16720c8f0eaf8a3d4159d6f1d8ac182c4a9e3b1fff2816878c43fe20b5b0bad87d6c12360b1b0f8d8776c3e0e1ea70b03834ece89a636d0fdf5d4762bfa17f10ead82d6c2eb61f5b0b0d8246c16361f1b0bcd85cec13760bbb0ebd8241c190e0b8705138776c2df61f07041387a9c11f616070b23834ec100e15650ba29e3b4814a09353af696074803a0ab4ac0ec7e8c3ec6165329ac82fd4129a1eb4a00ec30043e5a1fa30ff1940b42a9a1d810f18879442d921fc1054885f0418b24ded3786855542fda175d0aae991329bdb) (ReplayFast.packedGroup 6 0xa1b04fd8241c190e1547051387c1c3e8e0827069d8201ca6c609b52f115092e2e5a1fff057e821443e8a0d0305d587b4c1016088b344c82be42cba0cc30ba187834cb11404b8fd18d4042f6217f10ead82d6c3eb6161b048d87c6c14360bbb043d8241c190e1547051387c1c3e8e080729b1826d4cd867ec335b187f8af317172d2485831b414da1f0306418265c155a0b530b9a829fc3e726b0b040083024891a156b0eb582dac2ed61ed30ae982f4c2fa616d30fb985c2c3e661fab0af98340c3afa0afd04d792c2c3f9e450b0bb795c2c163616db06249728c108a770bb8f087ee2ae171f2d049d82d1c5dd66c8d3cb05ac2e1a0a176ea585c207c6a0215c50b0c8566469020b1b0f9d876ec11f60a391ba8855928a1708012c8c88eb42dd2294ca485dffcc49220b1b068d8596c2ab6175b0efd87fec3fe217f12d059d02a8c1708c305f482572b4170c010604834c4ca220941062482e8419b609550b0d87ed481c1740bb20585cc2a817161b11975902e18021d8106108c47412aa1d950fd8829c4c8b221ef1fb65ffce18020c09049a9404c3fe217f10f98937cc3f620c71062485b6ce7e70b1b068d9b0e4128143f38bb185d0c15455df38fd182d3459e54df3a89995ecc9ae642f329089cbcc18020c090fd195dcc14520bb135129c4942aca08930bbd87dec2c36091b050d8566c12824a11041083362e5e70c090bd885714439142f38b528300418125f732bb9858a417627d730b0d8286c19b6094104108bbac163608fb04c38591cdb315f73860485ec42c323c9b062455dce18020c0906248336c15b6161b048d8316c12b617310ec0879c2fae71687062390e8adae70a7d0589535ce18020d313d3982ec4986609410fda8286c3c36089b0b0d8246c1936163b05fd857ec2e8e1f2d364685fb43b2a5b0cbd39c300418120c49066d82b6c2db61edb04ed8586c12360b1b0f8d8326c2c76177b06238256c2b761787068d8fc0411760aa704a0917143d4277b31fa885592ef6765b30fd155ece18121fa33cd9938ccb9460c49066d82b6c13b6161b048d8326c2ef60c470bc382a9c2aca65b38fe29c04c6bc579b3860487cb43f4615fd3459858a414520c292e599f24c125a0c4705238586c1236173b04dd8771c3cf60c59061c82d143c720cdd0fb187bf2b9671f2d0fd1857f42aca6a250bbd87d8c2c36173b33f05a2ce18020c090afe8312419b60adb0f6d8586c12361f1b0b1d85dec2d0e0c470fcd8256c2b760b7b0bc382f1c11760c593c99855942b8a1fc50f3887a84914a6c8d0f7e5e4ce3f4616a52d119380c5e6a092ca899c7ce4a94650e3324985a94c8666b92a719c7e8cd4666511261982c6c1926097b05a25a8ce18120c49066d82b6c2c36091b0b3d8311c2f0e4992a619c30242c5268a93288590ce1812154525a9834c4eba64033062499444163664a4a019c30043e5a0cdb0b6d87b6c2c360b1b0f8d82fec2e0e1fc7068d8341c168e094104da82e84df061555063a85c74148575d38600830243f4617cd0fda9734c18920cdb056d85b6c13b6161b048d82c6c19360bfb05e38589c3b4e0d1b1f8082a9c12821fe305d099d4c2aaa1e5318c88288ab9a70c010f9685ec41762651104a082c6c14361e1b0be382e9c602e161b048d82fec2c4e67530f298288c15ba31910aaa59d4e3e5a15fd04fe8c64411ba1554a5a9c300418121f2d0afe9e94cb44616870f438261c2b0e161b048d82c6c3e360cdb0b9d827ec2ff6165b05cd87aec2b8e0c49052c85cc494220bb1041083084bf257a538600830243e5a15fd2bc9858a4176264a5049682c6c188e0a47068d877ec3ff6161b048d825042e760abb0f6382f0410420c21052c97e4e3eb2097d04b682c74e045579386048312419b6161b062d9d292d7270c090fd19064c18920cdb056d8586c1236167b0b438311c2f0e49932d11824b4179a1f6305a25264e3f460b450fb187934476941938604858a417627a93328882c6c12f616472349c978c16897a9386009f24c125a0c470b238586c16360a1b27895f24e3f460c932d1182d143b0e0c9b0abd5924e18020c0929089dc4c2aca177b047d8586c16360a1b066d8312417624f13b1ec82502ee270c090fd185d1414520c49066d82b6c3db609db0b0d8246c3e360c9b04cd8316c188e16c70bc3822ec154e0a593809824b4109a458305e785d3ce94a1e4d0ff18c3542d260b532c819a84cb42651c30b675684e148a1d4eb509da04ca3860a7d058182eac2f561ed30ae98582c111615eb05898228c2b060d233160876bad0274ec30682829bae02767990fd15404e18121fa30ead82d6c2eb61f5b0b0d8246c16361f1b050d85e6c19b60bdb0b9d826ec1776087b04fd8241c190e15470ee38289c2e4e15a70acd82aec3cf61f070f4387d1c3d8e0827047d8591c1a760807062487b24a6c609b50f9c9f38cd44a1565389285f1411260a5936c19e38af9c708450b529a38cb446092d3252996442a8a78e38ab39838cf74568e3b2919528cfec650e385339838e181e0b5325015fd8e10127ba306448325c142e0b5333618559cfd86301735b1d92942d26084d23e154d8e18021f2d0fd187ec4139a092d30319728c3c9a20130ff19c464c4c63ddd04a0834c4142a66630bf6912c44ea21e913d3185c743f3156638be198a12ccc73191054a85552f4c71f2d0bf6912c43ed21d590f9e85672c4c70c010f968296412a21d81216c85a542d220bc30efa85fb42b6a15550f8e82c743eb20b44b031c7e8c3d6a6ac52d1182d343bea15650fb182a548f471dc506115ee8e136a1f392d519f68ce74717c532c88559487475a2304965f68e3f460a592a519468cd44a156538928771411266d8305e79448c3c0a0b4ea8d1c5cb42d4a5a23049685d342b9a1eb9182e9940ca2460d050f02876bab54765232a519728c2d4a4ca30acf9c50cf9470d0505d75728ed44a1e4d38925328e108a16a532515528e16a67e9cb251c20242e5a77230b5e87af43d7e16af0f018ed8410a20c6b0544820cc1122)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a705538586c16360c9b0ead8276c3fe2757b0eaf5cdee10021ef93e1a85644164208d0aebdc58ec3c4e0b47256a5d5ee181265110498831228af70cb31ea6820cc16fa0c6b06815c5ee1002591911d68ed8c14317e7bb76a99eec2fe16e7b8b9687ecc18e61ed305e982eac19566710ad3dc7e443c696a7b866282be294f70b1b068d8d6aaa4f7175b0ffd97b6a84f70c090fd185b6c2c8e08a706248e8d41259647b8b9685d0c198a0af9044587b4c1756156b05818307415457fbb95a0829142f5634d33bddc5cb4a77617b8b3ddc30242f6225912cd456eee3e7263bab5ddc33cc11160819047c54eee123a0878b1ddc7cb49d76179723ed9baec3cca2c01200c85c9c114e1fed0b828586c1636163b05a385fb456a208691f1f82d5add7778bb295d53aee15326abb04a98b004ed5a0a3723e49a6aad57778bb315d82294a577543b200c58aeea87640190b92892d411d61ed305ab85dcc1616096911ff5e2ee2e5a08ad054c85cd416a65a3b2d018775c2fae3d4d063e82c0c17561fab0f6982f4c19e6088b0f19876ccf8d2097105709f8eca8765983302d9bb543fe217f1041b9376c1a620943237a821c42eae56a9057c87d1410317e3b84688264410a21557045c96aa4bd51663b857e8214417b17a3b86709df6ab47708612eed87eac17a61db30ea5823c42f2e17e10eeb831543dca17d6aa1dc32e43cad643b860087cb41a36093b0ffd82d1c2fda311d069e875543d2a1edd04a082884173177db8bcb823c4f7b647db84529fd6af7b709b30ed982ecc3da60bd30be987cac3f560b4b3d4a5776e16060c7d0beb5376e18020c0929cc9126485320b1b0bf887fc42db671db8498834c4c3b70c4905d882502fdb71e9504a057b6e9eb61ff10bf8824c4b41556db860487e8c2db6164704538c8441a5a1e4d04a69ed6ac5b74f5b0604896b47e5a675b0ff885fc4163616db0b238c8441a5a68db8464858a4189170db854a85a542fda161504a05fd6e496a08eb16149ab829eb70c010f70877841281675b85a38249c96b57b5b950883122b6b716e90ac05ad6e15861e6ca5adc7cb49ab644990bd18755416aa0add0b4e85fb29ab73f0d0f965d56e10021e610bb0856028ab71ddd0fee93744b4b61d5f0b968323c10fe1e6d0f95822ac2d561ed30ae9820cc13660c8b0fe99296ab4b71d77050682efa94b7080104048785c98b61ed104e885d5c915208f8a62dc75dc13de0bbf04d88963a88b70c010f9682c641a32485bb51c85fb2e0b708330fe989342c0b7642b0b9a97e6aff373e13060457e6e16a663ab20cd9ee6c181e0d1f30cd82a7af73708010b969666c2d521ea904d4856a414ce08570bc78293c3d5a0b0f0b478303449d61f251cb55666e9dd6719b0f9c9ba6ae337165f060685d7ac3370c0d27755066ebc326eeb310d85d6add370c0106049406c9cd60c49066d82b6c2db609db0b0d8246c16360c9b0ead85dec140e0c4704ad856ec16f61787068d82a9c3fe217f13775834c487d653eb1f80825048b8a1ea1268d830fc2c7e0c6f0b778330ccc3615650fd19a8ccaba21545055187f8c2b06169328e15346e181a0d17051b879bc197e661b248d938cc2ac9491b8fd1857f4cc3615650aa287f8c156a0d2d12368294c127208aeb30dddecc184a70130b49824b4a386084d05229706ac4370b1b0b038dad449215c1baa0d9b06e16060d03053e94ac2a8370bab0bd587b4c2ba608eb0af585d8c14fa6f1ca80dc30241a0a1e052ef583124ca220b1b2e5185a94b3d630170637876bc181a17b12b31879baa7d7173f060682dfa87d70d3f0606855fabbd70cdb0b6d8586c16361d5b0ff8834c47e021daeacf5d9444b9460b1b04bd8591cbdd609cf060682b3abdd709cd23495bbae72820c00a775da1acd8d644eaab75c20042e5a0b650bb28287c3dbe165f0bca971c412961d4b05a587b4c17a617d3047587eac2ed6314aa275c20042e5a726b29b582d942eca0a1f0f6f85e5412960b4b0f6985f4c139608eb0bb58568c13461faf0ac19a23413261762a9b5de9ac2b3e1f390600830242e3e4e6b06248336c2db6161b058d8756c1a361ff10bf8834c412823f010638823bccb060a9ea735c57f4ca220b1b0b038d1aa8cd770130ab25e9ae3e72446aad35c5fbc413a157ea535d96441259726b868f834fc2cbe1dd7063787ce4e2056c6b8f9283414175e7db90fd7911ae100273590b009180ad0d7172d063687c0c11060997055b85cfc19460b6b0bb582f4c2fa61f330fd582d2cb7571f391771960641a0573ab8bb794eaeee160800b1d5c20dc14fe632b064787ce4cb554dab8f6483122eb570d21059087be2cb57089f38d59e00c3abe7ba4b4d5d73a4f5d149ab853e9a292e35776ad30d5546ae3fda17ecb0d5c300418126b2b0b0d8756c2d0e0c470bf887ec414e20c71062485b6c16360d1b04a0835043abe08010b96821fc147e1e1704f7859bc117e5df3040995744a5624435068185604175617150f6987cac135608eb230585d8c3cda17430ec182a8ad6570c09066d82f6ca2560c48b195c7c941a0a1e05102982ebc3f5e0c093e1582c6c2db61fdb0624944acf0064b490637544ae18021f2d0fd8827342fe26ac50ead8586c13f6090706438289c3d6a1df5056e988ac2b421594b115c34a448c247a2be15c5d6c2fe2542b3c01829c43b5d542ba5a49f6e2c8570801040482e54f31616810f4087b4413a208890b9b82adc16a647c90b9a820dc18020c090fd187ce42fae53e130819932c16360d1b0bad994443fe217f10624834c419b60adb04ed82d5c7e0209410b0d8246c193617570638876843d42177b0623856ec2f0e0aa72125828dc2aae0cc33bd995ecc12720aa30ab2855143afa15830ff18340c2d2655a4b265c30243f461d9b042d85b6c3fb61f3b0b5d876ec12f608fb04c38591c2f8e08a705d383124b94608450b529012c2eae424b0aab996447bba092d064987f8c2d26714b0bf887ec416ae0a37066182a8c2b0651c2b8a5c756c16b61f5b0b0d8246c3e36) (ReplayFast.packedGroup 6 0x165f06708d8742ced7a57b34b8233cf8ae080d312b9495e172a61e0b12bc597c147a6e16be2bd915c2cbe7e97051e9ca5c4aea1f94b22bc3004101271970f6982ccc199608d1066887e4410a20891049782a2410e615d30ae59ae5c16360d1b30cb95c2ad72f0c090fd185b6c11f608a73ccb85d8c10260a7d0ff182b543f8a084d234b85592f32f16930431957ec2e9a688cb8cbc7eccfd2e7296b0cbc278417c20940bf4bc34143f5d5e97846c87ef412054e978fc88234460ea7386b34bd779c10114697b2528251418915a978581933ecfb114a97b40389242e52f080922f398a5e10120b330b99822cc3da615d30be98272c11d60acb0425892d49e2e0a89044885b543a920c4d055285d8c1726688ca78bc20243f227387061a829f43f920ad5068982a92962f0ca9172698b6aa62f175b3ce358c5e10a20afd051a5f45e100208090468833443e22089115565945e3d3208010b96833448a165a8338bd82b04115a1568a08bc20042e5a16a91b1b5b85e1002172d2e0b82d942eca0a1f062a8252c3da608eb125a87ce4f82d6217853e8284c15a97c17ba338eb52b82f08010b9687ffca8ce0aa90b5487aa4135215a90f338215c14ae0c0f05078243c131e1d8f0fc78593c3d5a0bad1afa87ce4d4ce776705699a79cc7ce090505fb58f9e2bfa15b706549629abbcf08eb0f7587b4c10660b330b399179e19a208d12cf3c2244556969e7ab73856dc19521d8d228382c6c2db608fb04c38591c98ce6546ab73c57f4191e0c8d24738fb04818e0b470493883042f46410705d18210c3f06168f04a1881d43fee09b10b7895aa46b2209b2a473c336c2db609db0b0d82c6c19361e2705a382a9cb08d776785a99b59c2b4a3ec1065482b6c2db615b7048d82c6c2e0a245b3eb3c31ec2f764166b6b3df19c3b4a2c010f938229c12360b1b063d85eec40a624eb0adb8916c82cf0bf70f5c8d74c7f4e350f0ffb858646fce1df904a187cc457596a6786028319414ca0a8505a983214d8cd7c679029893acd8cf36370adb5319ed18e0c8eba33de6a4b8e154678fff9419c1a6e1e9f37a35619e62120baab433c756c13b679c6b833c5d34abf55067840482a64e44e09850ec287d5c121216630f9c91e9acf4f0cb90ba751e9eb34e0c7d0f7298e9c7f420b53151a85b4ac74f0801062a8252c3a961ed305e985b4c3e6665a78668823443e2221f4acd3dca9c19c251a704529189aa34f080139238252c3a960b4b0f6982f4c2fa616d30f9982ecc5f220cd10b7887c4469c972a78b969129c7f4216d30fe987b4c10660bab0b55879b416a671d0a253df28c16a64726ac53c76348a0e0b1b0b6d823ec2c0e09870b239951c11360c9b0ba388304156a284ca393c5cb4924e0c55042a82794a7c209a30ad1829743cda1f2b0f6982acc2ee60b0b0535828c412d22428ac93cd6acf38e089ea493c5cb412961d4b05a587b4c17a617d30f9587eac2ed61e6d11048340a8c4f172d39238252cfbc21d4aa513c8ad458017227840082024de8e0ad10b6887b4413a21fa7062b8235c3dae1e370f9b85adc2c020b012013825c4c04f1f393d1d5009e2f2e0ca906429d91c6b560a1b068d8586c16360a0704538b0042bfa0837054697d1ac78f15f50faf50f1e180278070f965771e18fa49aab6e3c57f4a306097cbae3c57f418721e39048c87bf2f38f0a8d33835671e2de27ec70f785271e18020c090bf887fc4db326506bf63c20041012083106188b822ed8f0c090b6d87cec3b7608fb04c387e1c2c8e17c73a639731c858f0c493e63c5f14cb215cc7860485a24128a466aba63c7e8cabf6092d0fb187f14b80e0b4cb463c346c456a5146b863c200410121eb11af85031e16367f478b0397d1e156a56dab7a3c20043e726c471fd094d1c908e4e47062a8215413ca7347865085602a68f24b5047587b4c1666094b0668821543e222010aaa3c2b041a3965478600830246b564a472cc185fc4db3261daa8a3c286c1136161b064d8789c2e8e5846a723d321c11a17647addd9591e151a0836b323d10d410fa4cf0bd23c200418aa7971042a5291e3b1a6ed4b923c20042e5a0c55042a87b9413ca4786b623d33c414fa1dd3337a96dc417a60b7d22c45611e191a20c13a835211e2e5a094b0ea5971c43da60bd30f95823ac3f5677878581831f414fa7930a3c3c5c54970d7b878b1a96e1e159a1762b5c3d660cc0b54b87858a88e02e70f09cb047585d8c159a08fd0b1a5761edb320940b6c3d929418914d8784008202419020a8104088304419121f3928435261e3c9a7f70b8c3c222c19161ed30ae982eac11560ceb298853a1eb3065f9abb43c2f4c3f566c1ab343c7cb4c8761f3d04ce82d52d50f0b33065987b4c10661f2b0475831aca6215c87853e915ec2ec54c87859987ccc19662f750f6982f4c10661f2b0ea5831acc5e150878fa882ccc19661ed3041987cac11d60c6b398855c1e8e0e0866b383dd5ec3fe14707acc1990aaf60f1ed30475892d2d60f0b330f99832cc3da60bd3041987cac13e60c6b11565341ed00e0c48ba83c2e8caa0f59070bd15941e126261daa283c346c6b566134ac83c7cb43f4608430fc185fb43d861fe2a083c7cb4168e092705d185e8c2b8630c0ab03c20241756086b0f6985f4c3f6609cb042582a24154a1fc905e4830d2b80f09450ab25b01e10121fb30ab982a24c80f0cb104145101e88b61798bc03c78641232485ab403ceaac3f45480784dc82ae2e00f67fb30035401eed5a2c00b003c5d0ca5220aa32ce293f14d5f64efb0adc82a92cff745fb0552820242e5a1743055193f1415120c45055c82e0cc8f62ef304569d7ee2d620818aafdd09ec2f8a3016a2fdc5cb4eab616993e88820042d3233d52dad587ee3f666e7b0f69831f443556efb847e929d29df7080104049a9ec19f20aa10ee4875d43b616afb840082ae4d4f60cf90550876c285f70cdb0b6d8586c16365d7aa67dc20041012172d0bb287d942dae08fd068182eac3da61fb304e582a24159a0834afbdcb0042e4e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b10bf88f0d43bf179af8f82821dab35f4aaf0abb5a6befd5e0d3520279933c3f6e08850ed75fabe3dde08850abb5babe16aa1d55235782884133a4db6a357c3004d95e1d990bd082502955f59cf069a94f84175652910ad187b4cb25d6caf8f96962bc16aa1d550ecc858543dba17ecac57d52943e5968af8400824842e421e34a857c200411820b410aea5fcbe1a360b1b254b892443f8a342aab97d5b6c16360d1b293d5ecbe120a176ead97c30242aca2af30624827341a51632f8eb58574c3ee6170b39d55b4be15f20aa1040c5d4be2c4a1e05058282764686a0c18ac97c230c2e865280a497c346ce25f093b05a3904bac25f08310f78504be2f3243c70fcc578be2b8a20b4b717c5c143b6d4e2f86828239aec5f1f370b5b8b002cc5f0c010bf89a914b45f1da1064c5a8be10aa7a4725b85c8be12861ef8a917c251416b1622fab2385e5a845f0a8d064f5f0bee85e172d0fe98bc244819742f8b9685b4c3fa61ed3041982eac2ad616ab04d18568c75de0c1d14f85ff3e9b9e1576afe7c2a34113d6fcf85a989f54175617ab0fd587b4c2ba60bd30b69879ac2cd61db305b58e8c4134629d50ad15b73eb0ce1e02a6e7c7cd4a0cd75cf8b0c8571417f165cf845e82a14174579cf8bd087552b39f0d35360d5a73e1a6a69aaa4e7cab543e5571cf8f9a9b85aa39f0b350b8a82152839f70c70b785fb3e899e4b770ad18a23c2b0617632cb082bac3dd61ed305e9820cc13661dd30b399671a859f172d0636829b4132e0ab722469133c15ed64cfb5b28568a899f156b0fb587b4c106616d30bd996382a19f08090ab5875ac16d61f6b0f698574c17a608330fd98582c111615eb0fc585eccca9e1763066285d0c154a0c450544832c419e2554fa40382be2ca9f08090ac18291414fa0b13062696de2e29f15fd045c91c1c3b4a1f53160085c9c3e4e08a706538586c12360b1b0f8d858ec2b760bc7068d82d1cc89e2eeb045d9b2343dfa43c710a85513e2fc20c66b227c3214ae15444f860487e8c2db616471f6082e342f1a162cb027c3214cb1d404f8b96855ac16d61ed305e987cac11d61fab3bc38340af71f0c010f9682d54e1b61d54b9c7cbd844ca23b6112689323afb1f24d104685763e3da616d312685363e19520c850bf85563eaba2209cb2c7dc5dc8e0d458f8f95823acc621598f85a982c14f01d498f8f5f9c63e16a66d0f31879323c961e5e8f84008214415fa1f5105a09b03c2e420b2125078576410b21df30bf987b4c17a60bab06559fb841a054c8f84048234475821d910544983dc55827ee11fac5223e18021f2d05fd8201c180e161b0f8d8326c143615470fad82cec128217f10ed0952942f314b0f91d687f4c6b5a2f60b187c2ccc4ca27d0f8f6987cacfdc16d0f86399e43c76c1750f8fd18783c2b1e094f31bc5e43e79a27ee0ac87c2b4c157e4e0f0af382b5c123e179f052f829dc19526ef6a707c76fc2aee1fd704478585c2abe09bf065497bda941f0c0b05058574c10661f4b0be585d5482316c0f840085604789a0ae0aa07d8c44b6e1640f8fc882e4450c1780f840085cb483ee66f70668823449bee1f9105c8983dc6c1a73f70bbe98c443cda33cd0fd58560417a609f319ea5cfde10020d032db887eac2b020bd305609cd029bef08eb067582bac3da615d305e985dcc3de60af30ee9832ac6c1a6516a0fbc2cccf60e6b06af7bc5a14b9ed6ef78447855dc2d0a1f1f2e7b59bde11a208091d6087644c1ee360d15868fd6455820a88a17bc5f8411727e34ae7bc5f84caee4cf7a283978d485f64a472c3a82c6c2fe21ff104c387e1c2c8e6858b07bc200410120cab0b5582f4c10660c730fe982a2455821580bdbbc2a24192209c9189652dde3e560cab0b5587b4c17a6083304d9831cc3fa659c6babbc7ffc19721dceb2bbc32e42d9d45778400969dc2e59597784af9fb82d2ef0cb904fb525de14ca71778f328b0042e4e08a70b0d82c6c17f67b36a73bc7b34139a4d06ab3bc7e8c2f460ba30fc18c4d2b4ef0b650bb287d9412021f010ed6986da84ef1fa3046985d4c3fc56c779a7287dc298ef0bab0fd587b4c17a608eb05b590fcab0ef0809274b92edc99f608fd068182eac10d60c6b0f6985f4c106609cb0425832cc106a0cd105c98ef32976f1763047587b4c16660bab06688f78416056db784429a9129b6f7edb0bf65d6de141a175eaadbc2f4c103565b7b94b99a5c3f661ed3059982eac19a208912d4b586defd6e46b6a0dbd865c18017eb7a55b822e4125d6eb78fd98a69c3da6246aab5bc5c142c1a20a8a35bd6cdc12bd7ab7860485b6cdb0d6ab7b15b8257a956f63170428887ac139562b7be5b96cda856f08590aec5f2de197208ceae5bc28f4d96f47072743532de139615cb0f698574c17560ceb399b562de18121fff0ba685b34125a1ec9136a502de159a688cbf9bc5c14147a56eab79bc7e8c2c8e08a71af155cde3ff67b36b39bc2a9463f23850bd9bd9a1c5dd55b37bd2b82184ecae6336b99bc340cf3520b02b19bc788c16a67e5705ca82a64f06e0ccb056585b2c3da615d305e987ecc2c1609cb0475858cc2f161d6b047987c2cc62e0ae1049785c14119e1fa32b85825a4163608fb04539e65c2ec608130ff187f142aca1faf0422969842ee252e0bc1bc233cbeae1ed3051982ccc17560ae129eb92f5c10e616730ae9820cc2b961eeb318b824bcae160b1b35cb52f5e101279d7054454f5e11221f510428824bcae160b1b0b6d87cec3b7616470be39655af3af0c090f6487e44c5ae092f2b8595d5c16360bcb0b6d823ec2fa60c4905b9825142aca17450fe285714abf60cef0ba69901ac5af0afd318b82b14120615cb0ee582f2c2f960a7d0ae982f4c2fa60833067585bcc18360a0b0bb18d9a4cb895f578fd98272cc62e092f2babc20241812570b058d85b6c3e761dbb047d8591c2f8e5957054487b243f220c49061a825142e9a15650fe2957eab2af0c09052482244189216d50be28213494d57e578b2f83384147a4e870b3b5d95ea4ae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb105029deec15f26b5b054f6cc06101208890642b4803c6030801040485cb4e39e85010b6887b4413a208890b0082c04190a78bb2fb88315410aa0b150f369af443e558501cf0082d4c2e5a61df530087b4c3e56723f0ea582d2c17a617d30fd585dac16060d030bbe879b4183a7ca30ad1678071c0261df264397dc50c018e01925a823ac15d61ed305e98774d4c030b3304a5a180618aa74ff042a6e806cf4e4706ed00c32e4179d9a01b36fba806cf5e0ad9065c992fc2a9df201b36f9b11c4759d2018400a30041011e2018682830bb44030c09050d8bbb47a32161b0b149eab33803172d0b5e87af42e6e5488c600c5b443da209d133df750061172172eca00c2d4cac61e4018b9687c0c11060c830ab18758c156e1e4f0fef82ab418c61f3929ff83014114a173535ff8328d8003156b0eb582dac3da615d305e985b4c3f661dab0f9987eacfa2e27a0b5ffc2184defe4c9f365b54ffeabfe086106429027c7f427f7f0b9f537fe15fa0ac50eec557fe190a4f7f307f96bfc2da61dd30f6982f4c1666094b0ad582eac18e60cd1046882154f5fe1fd50b3e8780af5ff59e7040456bfe89fe0bd30f858752c18aa080124f782004138215c1063c85dbae9ff080106689d07c11a144ff840087ccc18e608d105c885604f50651eeb07fc5cfc2fc27f7f8f119327c8e0d6f7fa64f933da9eff08b50adf5ddfe2e5a447f06029a5fc3e061d63055b955fc15ed737f8b698774c571a1ed305e9832c413660c73309789b02aaff176f05a98568c859e5d8f0ab55a5fe3e7217350b96999fc2d7a1ebd0b9b823dc3c0676bf05d58c424eebd667fb93f87d5c18ee5a7fba2f82e2cbb1e695eb93fd71fcf8fe0b533e7287edaf8ff5a3f35af571fe100208090b6887b442f2e47db30cf511fe10020809222f824d4947e08613ddf85b443da209d104448315c3dae1737055b99efe2c020b012ddd5eefeed7e59bf0fcf831dc3e7224d10b6987f4c3da6083305d585aac2e3e0b53275f596fe2c5e3f75042887762b37f172d355f87c0c11060af7126885b4c3da6156b05a98328a9d7f75e10b965dafe2e5a16bd0f5e823dc3e726dcf12685aafe3e725a3f0edb879dcb1be23ad1fd0825dc2aee64bf0bdb90cc49e7d64bf84008202415fa3b611328821443ea208910f8882a24d81e0ac50590910429e7f0ad9045c82d4c18126c1b05d5821ac3da617d30ac58212cb35e08770ae2944fc154a0bb72b8582c6c2db608fb180b855942d26094526d582712a27f08450ab2823ec16365e3fab8582edadc7f0809055282314198a0a890bb183134dae55a3fac6f89342d47f75ab0400528fe3e72523eb91fda8bc2e59523f840082024d07e16d10f68822242e6e0ab70bcb91f6c11e21db33b4385f5ad07f5bdf2cef8758c15ee6fdf0b6987b4cf65e726eb7efc56fcf0de4f5f059987b4c3f667b2f3e8f56f7e2e5a16bd0f5e82d8c11ee1e0305d5831ac3da608330b6987ecc1966775f3e8b8241414dd59dfb66f8229499be090505d795b7ac3bf16d30fe987b4c1066094b05d585aacf52956df853799b7ed88e7cdf0f6982ccc17567d170581859ccc3f60a7d19b85f37e3f6608eb35375b37ebebe4cdf863b9637c2aee669727af892d494dd58df8b698774c3fa65b710f6982f4c10660bab307857d7ed2be595eb7afc34a418914f5fb2d382002eebf1fab063582f4c10661db306599397ad6bf0809393787b4c3f6608eb125a9957c18d622d9041982a2419662974b2afd163c1a05455f8aa3834ec825d595fba2f9597ad2bf0b8b0fc58212c3da60bd30be985b4c3b6608b3272fc5bc4873e1ef0ab2fc5cb4e4de1ed30b69823ac496a55d128b78568c2de21ef121cf8bdd4183a0c1334525d17e101215851fd65917e836e570aa22fdeebc9b3e080904c2856143eae0c770f9c82d4c2e0a0aa505c587e2c10961ed305e985f4c2da61db30459893444b1e1ef10b9a90e7e10020cd104688330469c94d9f840082024fd3e16d10f6885cdc156e179723ed87ce4c33d519f865a9809ac33f170528b7833c2fd3f749f0b8282bdc11ee1e77320f98fbc8d3f6a9f3d4fc2c6c1a365a1eb54fc23ec2c8e3211069698a7e18121fa3254b892442ca629caa64fc32e43f9d749f8b969747c3e0608830ab182ab418c60af70f9c9bc7c49a2409f8b6987b4c2ad61ea2b78fc5cd4e4de1ed30b6987eccffc21ea30eb582dac2ba60bd30ed587cccfa2e167cbe8fd671c2edd5d1f8b969f07c2d7a1ebd0aef823dc3e726a1f248f9787c1a7d491f865a8780c3f563ce305e98eaa443c55e1f843f82d4c66aa56db0b5782c6c11727f2f2d0fd06dcae6d6a1f926885b4c3da60bab0f5f822d43c057c1fa1f7879dc3e720b532a0f5d07e2d827346aa0fd407c883d641fbfe7825da883f7c2f0abb9607e116a5dc7375b8bdd4fa2d501f84309f0bc7f4209770abb822d4809e09a30ebb973a4adb60b77058d8bb3c3ff60b472c579ee3ac7df0cb905db50fbed3de1f3921d7577be18020d1b049d87fec168e668704a0962bcf39e0b98b4f7c7ce4e3dd49efa8e785602e3df7eef2fb7547be10120a890b9a8ab02fddf0801040482d4ca2de7ecf0f7885bc419821fd13fb787b4c3f661f2b05448272416a217330f99822cc196615d305e985f4c1066098b05b58212c18d615a304d19a98475de1e44bfb7c5cd4e4dd5f6f85a9981bc10027c2f0ac0945bc3de216f1045885ac4fd9e5d6f0f6982ccc1566566f0b18575be10121fb30ac582a243c92566f0f99822cc17a617d305b58212c45d5516f84d985ecc94c21ed3041987dac2b465c612940559be100208090b2487f4469ca0b50b537df45c94df5c8717ba5c9be100208090599826cc19a208d10f7885bc42c920cc10f908272450c1786f84d9876cc3da60bd30fd987cccfa2d606f8b9a821444ca208d0afd7c30043e5a0ce50572825543cbd67af865c822e42a9d7baf862b8583c109e1e4f0edb87ce4dc5e7daea1d7c2d4cbb5d7daf85a99b6babb5f7c2f12685b6be2fee7c2f12689fb3aab5f) (ReplayFast.packedGroup 6 0xc010604858642b8a30170ab285f0c128a0c490b3896cbc100a1651043d825042c361d69148b603861532e1610b9ab6585eec287610642825c4e2eeba00fbb0eb5850ec2097106429813d0782da014d0061d861812b361058d85b6c2c8e08a7160095b6c1a5a4e772d2d6cd8618021f2d068d87fec168e58af3dc78755416aa5a5b060a828549b6dad618b968558c156e0aad063191234993e156b0f6985b4d72c2f9619268b000372c3604f057b765862e3e15bf0f5f85f5ccaeeb1613027855db62c36a872c6f893451701e161849aa94858cc267a77b3087afc2fae15bf045caae04b47e718f0b977d987b4024c9f2a1da5987ef82e661d8c089345d401c661ddd0b418534c20b630b9ba418334c308010404a8e841436089b0b0d8326c2c761747783085b443da209d104449013ce30e59cf2c5782eac2f561ed30ae9877cc10161f2b0b85a1c842f3208e94c3082bf410a242b6cc30c555c2c3217572b548348db941f061e7d0ac187ef82dda0e830c7afd9a419061e7d089f5417560c6b0f69820cc2da60cb327af89345db4276bee7d0fdf04809e59cf05d585eac3da615d30ef98202c2e16872168506ee86156e448d0adf855ac16d61ed305e985b4c3e664f5f1268bb68415eda3a1e69094f85ef82cda10fabb76875b429b81063b7b686190a6b86d6d0c93451f01cda18400820242e5a59cf265b82eac2f56086b0f698574c2fa60cf30ef98202c2b160b2b0f9585c2c10968721685085b443da209d10580aca84141a0a37041ba6a8415fa8321042885d5de9420859058d93585d90216db0b238218c183258b70f2e878d33543155779508348d8542afc105ab7ca87a5420aa2d950d1c1c2f2dd2a18506828dc106edca16150c5d5de94215c5058db9283b943172d263b8230c3cda7fbb05ab63286880e1f98fa50c24ec168e2eeb2c579101bc9430c090b6d823ec2c8e08a70ab28abcc108a0c49055287b24139a09c50b499bcdba143ab811268992fc8e0e17b705db95c2c163608fb5690821dc2b8a1565180b82114128a15450fdb85a4ca836c72184269eadb0e4308010404832143e0add210f688274416020b570baba0c855f820d23046192584144a6bbac190c2bf410a21f4511d07748757025a3f3cd7ab48760421fb6e690c5f5c2e3eab812c6f893442aee0c854e406948614ca1e65160085c9c114e0ca705538586c16361f1b064d8756c2c760d1b05a38276d4842da217b10a18842faeab812c6f962bc49a2412f24c785cbbec43448d05b5962bc17a6412f0fd58cb04135d8621fbe09013dd441ba21c66087fc3b4431f2d6e1085d3bd44308010404bb084e30e1ed104e88bbacb15e412f0bcc8555c11d2445b15d085d5bb8432eeb2c57b7d03d843ab811268992fd68425e3f0bdb6d086db6e79c704f7ac0842cdda4218b96856f44faa0bab2c5787b4c825e1799040585abc11d22912f810c8eb4fa2db0218fff9840cb39e1e0d05d58330c3da60aa304758560c2ec60cc5377d6bf061546158345e063f06475a4f5efbe0c5b4c3fa61ed3041982eac2d564ebee3e0c2994a00d87c185328b0042e4e08a705538586c16360c9b343362f06111608eb353d89d03a78317352c6f88eb4b31da3c1868d9289d440183c1c6e0bb7043ab6161b0b93b5703db8308372b979289cf38d8dc184ed8326c154ed5c1960095cbc106de5c1f3208254c14ca1e65160082b4c3ea60cd30b9387c9c114e0aa70b0d8246c16360c9b0ead858ec17f60c3b05438346c168e09db0b9ab3b035d83619f0bcb73b062e5af4c10f818220c2ac61d63055b8793c3fbe0aad06318328c2ad60b6b0bb587b4c17a617d30b6987ccc3f560b4b0f9c96ead8002173f04308934415ee9cc1ac5787fc4825e17994660ca604cc5df4c1840082025de8216d10f688274411120c570f6b85cdc2c020b012ddd87ce4c33e35ab0bcb7c3062e0a56b759a0a980459520d03058187b4c924e1f2b3e9877d063ad20b6933c17bd062e5a93410b5e87af4109e15df050182eac3f561ed305e985b4c16d61f394e00834fd668208f727ad9dab4d48a5a6ad9a0c5c1449a2775ec9a0c7ce5ba82160f0b0f9649c18ee17052d3f77507ea82ab80cea0c5c14f85e726f3baf87b4ccabdf5418430b65042abe5a3f11ba855dced5a6a450f779563c197dd941b7a39b11c809e24d111d69d43cc97efe4160a082edc12ee570b0bdb70507ac82660306377f90618021f2d057285b94bf5e082d2ac48268cd39e094331e375906e29e6603061779906eefe0971720085cd55882a441062b8583c109e1f39762082184111e6f47362388eb4c97e1df7045c82d4c809e66030bfb7710697c26a9ece20d637c7f41ec41d8c08223b5883161f0aef87ce42abe558905a994f84c99e086ed220c5cb5008216bd0f5e85cdc3e721e0305d5831ac3da608330b69832cc3d7e4f5f043083215b4029c80c020c7ce51902ac815b40b6e033f031f2b156687b4c17223eeac7c0f1e043da60b3305d5823449d7e0b91156671e062da61f2b27af889a49d7ddb81d5c0a6e061a3e17e17e406ae072b026a8745c0c20042e5a08d105c887e44c1eef5810f6982eac1a0663110bbe87bac3cda08333323859cde301f581840085b4c3f66f180cac0c20043aa624b5221a823ac3dd61ed3041982ccc2ce608d105c887e45e30351ef0ac06c606d88e66df125a823ac3dd61ed3041982ccc2ce67d16ef40c7ecc2ce661fb0f69820cc17561eeb38886da0610c20a997e40832151502ba814340d263da801fa8185909b03b75036b872c87830fb3503177305858ad8b55031f730b858ad8b150364bf33d7a7203650308010404822443a921f51285782484d81dfc81864285d3c19729c81a67b9ae1bd9030afd0aec6b2063bae17e1598063206172a08017180821842cc20b615980856042da609d30ee987f4c3da615d305e9820cc16160bab06058322c15d616ab0642820241812172d2a07826142b0a1d8505c2996fc11726b872cc19bb5485f67e7b062487fc42fe208ef05d785f443e62))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed305c582eac120608d5053e90464ce6e17cb0512820cc1416663af998c20243f661df30405a25441511a331845c832e57a62fd31bc87831cb7a63154f051e9fb84c61e4c8f0f95822ac19561ed30ae982f4c17560c0b0bf982bac1012085938c7b84c4158a16c5054485d8c11220a7d0fa885b641205e1318428a84c610021f51130087c45f501be31842882bf49ac20a7d04816b8c618120b290f9483123ec630c090fff82d4c147a7ee10fee824fc3e5608ab065585aac3da615d305e9820cc16661773058582e2c18160c730bf982bac3fa6ebd105579323c3b9e0859065cbbf442fe21ff17418aff44158a1f4514e082fbc149217b106249b0e4c9ea16daf418c200411d20b210bcc856042c760d4105a08586c3ea29d910bc8829245381bfd193008f24c2f2229c0f7e8c756c3eb6161b0f8d8286c2a8e0d3b0fff85e65194208e905f7855bc3e8a3d0115d48ce03d7a308b9249782c6c2db683d10ff88756c3eb6161b0f8d8286c8abd83d1860485f4533a20c490f6485f14538208010fff855bd69a20c4505f782a94198a17632d308560c12d21f414468667463ffe6234f4e8d47d5c3a2163b069d8586c3e360a1b0fad92563c3a3fcd10f96687463ffeded1311a830254da20c48ef68c7ffc19b616db0b0d82c6c3ab6644f049fb73443f7e839104bf69b4618021f2d0fffa73443f620bb104bf87efc1a6209414ec88226c2c360c9b0b1d85d1db9a2093f2c57bf346d91a79610fcc77346181a9400ce68c7ffc2fe21d5b0b0da36451722093eda68c58642f6255af7df085fc349a30c0106039223c19360821059d87e6331a3ab812c6f88eb351a31f9155c87234653025a2ec468c311455822b62d868ffe451721d0d18fffb3d4411be0adf05ef828f416a6af5138cda97852ca21d5ed7a8dfa5cadd5cf51f9a8b1d450ea21e370b9b82add72a20a3d147a71d479aa21f2ec3a8c5cb462eacb510bd685af43d7a0a3d1b7a72d46655ac351053f7cd463ffe1eff0aff834dc65ea0aaed1a8ee544106dc3518fffb7544655ae55156a8775463ffeb5511f28ab54772a215fee6a8c7ffc155e0caf5ca86d54611fe0aff1f28832bbcaa308ff057f88bd4195d85518b96826f42ea9b951cca8b6546147ad390cca8fc5443d0a08d70507a214312a3085926ff7c547b8a2865143e0828f56ca20c8535c3b39452ca2ee511afaa6945cb81ee518b96829b5d4a1ce518b96821b52ca2aa50db28c5a154ca1d6518b69913fb2ca38391652885d6b4ca348e7652894c5b0ca3ba517d28e01445801ba519ad5b29441a359a51d9c8bc943d4a353eb69286a94687d6d250e528c2c6c2bfa7f46f928e4945a0a20cbee928c28f5cb819251851e9419de7228c50e128c79342f9a68250b52834a3b8a30abd0f9b87e3c3b3e17ff58286314747c22cf50f95832ac2d561ed305e9820cc16660c730fe9b2143b0a315d30be98302c3fe623a0e428cfe84fa2d885185cf8317d60a30a3d45c874146147a0c0d72e0781463f4687c10ff1a014694f608a6ffc8f9e4459e9bf91a163824b3bf23163b049d834ec2c360b1b0f8d85c9c2c8e0d272b3b824b3cf231f2b0b5587b4c10660b330fe98fe8411a27a8355c8c2e44c1edcb918430915db17239c4155c07ce46181a0a36d9c8c3034153dd391864b8265c9b0de391868faae0347230cc561c8d953c2ec58391af0c9bbabfb23169505e66f646809eb02125576764618020c09050d8336cc3b58d918600830243ffe0a1b066d8551cb15e412f069d87c6c3eb617f10ff89c76c3f7da991ace7834d4a7c2f7c105d585eac3f56086b6f409aa1ce30e61030f698574c17a617d30f59855cc19e6160b0ac587cac3cd608eb0bf58262c15961eab0b35827cc1096dc915248831957922080d7148b0a44190a1776f148c7ffc190a1f76e148e8784190aa3e104bb6f246955e69aeee48c5995e9228c916a48a8f852fc18c91845c832bbe9231fff045c82abba923e5c150f0a8f8453e9a4918fff82a95ba22f7117d88a42443eee17b70bbb8fb042db6a3e1058d978fc12ed9091860487ffc19520b290f9487dfc155e0c4951f085b6c127e1dcf058d9913bee23080d32679771c654ea3e147c0b4f0565021e44fd88c30243f4689110bc687e342eee1e7f5e8894ac42ec670070ef7829c4f08a09432dd28311412ddbd118522825bbba230801040485cb4d39eafe10bb1829f42c8a1613068982a24154608cd0fa182dd410521e6d0628856043bca55470aea6244610120c090fffa5045efc20aaf04bf9dab4a3eaac1105f78571414e217f10ead8586c19b60bdb043da8844a5621763650885e4cb74a174d05248552418920d2904c887d439423172d0f968250cd50a08050f3687c64a355a2118fd18218c102616130ff182a8c2f866a850b616b0463ffe4aaf5a0882e543c19b4118fffa8f84127d94118fff87ddc2f6e0b7772e0a878412eeebe10ebbbc045102252b14df062046148a1fb6f808c7cb410ee15c50b0cb928416360d1b049d9c4bc2b321f1d20b087f0c6fcdafe185a19bbeb9fc30d3b0f8d87d6befc3e5c150f0a9784d96d97e1991a9a783cfc31fff049f87efc1a1a097efdf0c756c2c360bbb0f5c66f86e00e1762f5f0e97852bc2160d063b82bdc11ee6a872c6f8fe851701a3e1d8c09b11c7f4183e197a985d8bfbc31f2b0455832ac3da615d305e982e2c19160aeb1e808ebcc15f195e1d2f0858342f2da5e1e3e0a1f04f00585e18ba194b03f3c30c090b6d87cec3b7608fb04c38591c2f8e73a306246c7863ee208790658831144d81a1e185cabcb8383c30bab063587b4c106616d30659a3f03ddc3232306356bb86144a73aae770fdf055b418ee18400a9b841011b6e1840082024126aab815370c5b443da217d70fb88c344b39ddae1b62388eb56301eae1862d8756c3fe26d990b987cb863c461f39407074b8614ca2c017170c8ad4ae15a2e184a18277385c31f2d0f418310c154617ed04a182a542bea17b50aaa633863e5a0b470463962bc2fda0c1505b48567389c3) (ReplayFast.packedGroup 6 0xedc9f970b97035b930c9105a8737263e724e5ec6e4e57243fe249c774e89db1b2b931d5b74c487d6b4b9309b1198e7172743c2e5c0c2e4c346de941f9c985a9828f4c3be71cf78607a726100208a119167272610027b7704047c72610a20afd0f1a8272c2b961ed30ae982ccc13a67d8edf64c32e41172154f536482ccc19661ed30419877cc18d608595f1879b27be821f2cd364c334411a208910f889903b759308090428937fc5dc21f50d564c32e4105dcac9d964876fb15937c2f1268a750365938cc96964f0b24fdc2e2c9b62389344cdbdc2c98f95832ac2d561ed305e9820cc16660c730fe9b6323199309250b9282294496a3c2d057587bac17a608330ee9859cdb19324d13e8b6632610160c0b0f698574c166609d3126893d7ba19309710b9a82a643b7e1f6f0f9ca314416a68f490682b5d2415b2f64973a463d262bba0d0573a4b5d262b5e9749b187afcc3ce93bb490be2bed257b220c1efda4c5864ab5dbb498604af644183e16193ae78d20410f60b1b0b0d85b6c3ab6167f2b888312386930c090fd1830fc2e5e590f3227a32c4b2ee0b1b0f95832ac3b36085b0b6d87f6c3e7616bb0edd825ec11f609870fc38591c2f8e08a705d387b4c17a68c710599831cdc76230170ab2a7ac43ec60945052983125f3c23ddd38a59271bec930c01060487cb43f46a4b163c48339415ca1fe7066f8777c107e0d2f06678555417f617fb0ffd8201c180e161b048d82c6c3e360c9b0f2d8336c13761727055d823ec3eb60b3b16009363c3fe217990fcc8586410deff890ab285d143f8a17c50bec909ec3fc60c4922e285d34102617490aba823643f7aae88ffc4c3024108a16a504a2855142cb2301706249eadc2d260c290426878e43afaf988e3c4c300418121fa35e448784412220d11042487a5c172e1e890bb38759cc89e0b1b0b5d876ec11f61f870b238271c114e2c0158c4821142d4a30170f1c8239c2d261d7d0529824b4109af989c74485d8c14fa541b04817a6262c361f1b0aa3834edc3a1f1898be887fc363131565382a823642e8a5359049687ef41026174d38098239c2aeaae89fb4485d8d1d13790f05757da261012172d047e8240c1756086b063587b4c2fa608330b6987ecc2c9609cb0bf58212c19667d170bc982a94d15e0b9d062283254b4f60a88de44c30243f468d0905c685e3419fe16ff0ac482b8c195e15cf249782c6c10b61dbb0b2385f1c125a1da53f7087cac11560cab4fc087b4c2ba60bd3059982e2c175609eb0ff5831cc15d6dd094658a0c2418021f2d0afe825043c326c190bcc824e43cfe163b0ebe87bf42c360903046e85a6c14fa1fa10bb1821c416861f4d04b7877bd47221792c184c75a562e20d310bdf7742613221e510fa8878843e226c0ec684c200410120c0952f887abc2b5e154f5a04a7024fdc21f2b0655a7e043da60bd30599879cc18e6ca09052cbe82416361d9b0b6d85aec138e0c490f6482a2411221f5104909b03c1a8217410b48a1824108a1545639082d230c13705538927e82618020d1b0bad824ec5dd65d1126c7728262e761f3b045d8586c16361f1b0ead85dec2d0e0c47068d87b6c938eeae0ce04cb0050f8217270b0d8756cf6221ff0da04c30242d120a4904a2b80245802c7c10b9387c9c114e161b048d82c6c3ab6163b04ad8346de942423526c77802610020c013f7087cac195616ab0f6982f4c10660bab05759b0d43fa60b110f88856043c42dbf141f882964cb4a73f30f9d76fc618020cbb055d87aec2c36091b0f8d8286c19b60b5b0fbd8291c2b0e5d86c1f8c300416b208d90eb487ef412820903050d823f42c3617630b1d85b1c10266dc6d2f8c200410120c097058a93c42f9e082f2497bf4c41636085b0b6d87cec3b76097b0b2385f1c114e0c5916009fb843e5608ab065582aac2d569f810f698574c17a617d3041982e2c13d60c8b05758342c3fa6acf10b448292415126c350f88856043c420b21069087944bc5e0b4f046287be411f2174361c882ae359e30c090fd183125f3c27cc72e51824b419260b44d278c202418121f2d0afea0ac416361d9b042d85b6c3fb61f3b0b5d876ec12f608fb04c387e1c2c8e09c70be38229c174ea1b17e98a45c43b4a1f531600823b4fdc21f2b0455832ac2d561ed30ae982f4c10660b8b04f58322c15d61fd33e8b87bf51ae20c490f6482a2411221f5104c8824e42c320c1f0fb78311547220aa4c6b8c20041812168905249b0d43e2215810fb78788416420d210f28824e42c320c1f51c887be4ca9e3af2d8b8c7e659fc21ff0c8b8c20041812dfb146389fb843e560cab0b5587b4c17a6083305c5827ac15d61fd34138855942b8a17c50bec831242f320a490b1d834ecd86a161b0f8d87c4414361f5b0ac09363c3fe21e21322c9056304e3084504a285964154a1f6f0fcca8e446a020c1ec638c300418121fa37f98b41c4602e15650fb18251412b216593d5b83124e7466e190fcc85f342c763ddd16d0741c6181216a50fe285f14abf60c4932d2ba744e025dfb1860487e8d2b624cf771d88c05c2aca9eb10fb18251414a616fd3d5b83124e7463ddd38a587fc4938e8391526887ed43c361555048d857ec3b29e3b18404830243f461fc50be287f8cabf60c490aa69c04c1492e9d105449fa0c3f22aab0cad8c30243e5a1fa30afe875b411da08e3067187bf412fa7ee14f58bf2c4195617c505e98312414926c34d0d8c7cb43f461dbd05de85ef5fa62cab0cf58c300418121e39051c855949c06099104d08251418521e290fa885fc4125a0b110ead9688cdc322da0d558c2c443ea1cab1840483025f9621f5104c887e443c720a890be28af330563681106007f2c610120b11044882364151216a50f649380b19630a1b044d8586c1936163b0ba3b8743496315fd059782cfc3c7e1e5f060b87cfc925e0b1b0b038229c58020ab5354f742c645eaa0b17058df43c1665a0b1b6879323d7e625e8eff98dc5dc8d3dbf3184008214415fa1f510468822443e226c0f059085c85e662)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e4d052163e662eb6093b0bf887fc42fa209310437af6448cc20aef0b0c9cbcc2b320845043485ee397330cd31600828b42e4e161b0b8387f1c14860c74e1cceae0410c2a5990edb855dcb1beedc97900b9984c97e0c651f6082edc2f6e8b690b6d696661952edc90447bc8052cc264bf04fb877dc190a23750b1d824ec1a76161b058d87c6c19b61727047d87d6c580217f10ff885fdd7b22080f0ae290764602db699860083024148216410ae8877443b120b890bd38295c136ee4990406bca651533173558b07ca663f2e0ca90642b5ba417e21d5b0fad8586c3e361547069db4f042fc258af0b9a87f5de93366df04abb8744c97e1d56f24ce5ba43f2e0ca96b74bc1a3f133166560f46e2661002172d0fff8759416ca17650fb28779c2fce16d704eb8343c3c3e08df056f8277c2fbe09010f8085ab43b5aab1906328599419523ec10b3b85b6c16360d1b4d8c85cd4119e645f2a5166c662cbe160d5dd46ac673a32165f1c96aeea42c1a080d0b3baf464190acb912743822e5a1a1bd198532b1f254bc19d19d0f4820350a3216773e5bb1ea3ea3349873d5b6d4661812092d06238586c19b60bdb37af6146612e20a0d0baf8757d13d2092f68f4820241812093504af996dc996e08cf0430823842ee20b71065cb4b84b66e1ea505d287c1419de1faf6cf4acfa416060d030fde875f411fa17630475833ac15d61eeb0f698574c17a6083305998332c1256156b0645859cdd032174d04e6830d413221d510fc885b54151260710524a6a0418921e83056d85b6c12360b1b0adda338412320938f40cc30243f468fe90426825343c9a16d51ef087b24118a0c4939bd82b6c13b60943048d8326c3b4e0aa71a7563fa6125a0c4705238591c2c36091b058d8321c2a8e17270f5387fecb15e93e90f41b0b841546094311976cfa61756397576f464fa63f460b03068187ef43afa8ce1054988cbc17861fe2f6f4c2eac2f561fab0435931dc3da615d305e985f4c1a4608eb0af58212d47227c34ecf4c29f4148a5be5058182244ac0d89e9856cb47a4126a7e9ce8f4cbb3c836e8760f0f4c5cd4956da1e9be5ba9ba383d3dfa96f748d7d5c552ae68ef74ebba5ed52f6e918fa6bba61002172d0554b9aa3edd3e5c10ac698fbbadd30cb904ab65ba7159208b50feb69ba7e0d20971657485e9c14ae09d73e1789344b03e1fd6e574c20042e5afe690eb282d942eca1f650b368779c1a1e09010f8085ab43b5abba905cabcda5f1d20cef292b87c15a5520b1b04538b00509d3d169234f7e3a701d2095f0404822d414fa5be5375b8ca9c16060891043582a242fa608c513e4703a6126a469ec074c20242ec608eb0f7587b4c106609b30bb9855ac2ce615a353b485bc473b22148d3b4c218411c2095f045a8233c12d27061355b8b005c5c27e9cc5b4c2c6cae15f369843198785d2d2174306628268c2ad60b6b0fb590d943da60bd3041987ecc11d61fab0bd9be5a411c2095f045a9433c4682257f15367e5a610122da90b78879244291e9698677a45a43e0a81690430bfcc5a2d30935235b645a614ca2c01045382c6da55181698b9a961dbfcd3fc694f34bd2a4102d9e69d73482aa58cd1ae698400945bcf85ee5c112c789345ed522b2f5654858fb8cd308010b9685aa43d5215a90f5682eb46c6e0b0f0ed28299458020ce10f938229c48b6091b058d9f59bf8d308010b96aa1a5bf52e5c1055485aa4121e363705328b0043dee08a7065382c6c3e360d1b05a3906dd30d358af7434f9b245dd5a8698446b7ea4191ee2a8f834efea4155216670b2b8343c3b6ef6a972e0856342e1dbfa9cfd4b7ea62e6ad390cfd4e6ea5b7521d6504eb859dd7752158d63d475ea6580287c104538f9249eb5c7a9864285f84bef6b4a8ddd4ce4b4add5dba9e9d4b0ea3375308010b9685aa43d5209a90ad48295df551d3a9fb54a8ea52fc2e5c0d1d4c32143f2dc3a98600830243e5a81a90b20857443ba20bd1052b87e5ded520bd70ac682fc43ab60b5b0b0d8246c190e15470f8385cd5dd5209a30ad1830dc12865ce90f41879d4182a16372d2a85fb30353d6a972e0adaa5ed52323504bb7baa62e6a55d0d754c20241412159156e47daa6196a9400db54c2e553551d6a9840085cb5cd5316a90f54826a42b52faa9848787ab5195215b6cd54f97042b1a69e0d554c5715a5520b1b04538b004602dd2a9868d906dde941e2a98400b9704a2de7c2f12c7822342e1a24d105dfab2a63d627eef0ac0632a6190a24eafa54c32d5a721b4a98bf085634d70d94a98aee828f43bbaf8a90ac682b3bf153bf290bf08d6ac3bae08170b2f85cfc1a7e0d1f068d9fb8416361f2b354f87b4c126a0b3349146fca7ee5209350fe7a3ca3de530851057ebbb8412058f298467aaca3ee530c01354fa8f041636175b051d824ec168e492f26c787fc42f328ca164686aca7ca521f3905e79fb843e5608ab065587b4c2ba60bd3051982ccc15e60c0b0bf9b34a42e9e8d28e694ed8a410018d298aa7821643cae0afd3a97a82c3ca530c09056c924bc1636085b0b6d87cec3b76097b0b2385f1c159eacf10b4482f3c10027ee10f95832ac2d561ed305e9820cc14660b33063987f4c3e72e6295b14c28041a020ae11df0798a63e72ba290ba785b3c3caec788dd14c78142e9e16cf0f2b9f45c169edd092d547c8a615b27db97b24b0d23245308610f9ca50a344531fa30ff1a70a43d9a1fc56e14d502c188d9c298fd18204c14fa1fe3058982134b249b429967a8914416659429d46882343c853e6c90fe7690a64a820834e214c934416e2156106308274cf4ea2860f414d68fd3f91a8298f9c8be43905316d304e98774c3da615d305e9826cc16160c8b06398e63563c1bfc98f428317d57019fc98eebb8e43df931dd7065aa8d439f930cb55ca863f266b560d1b176782c6c114e2c012b6d9e00b8f93172d0bf38275c143e1edf0b568e4b5f4a2cb90e5e4c279c2d2e0c1759e4c32d51721d3c9845c85864bc5e09bb0add8586c1236163b0ea3962bc2f31) (ReplayFast.packedGroup 6 0xcff8c402c2004149209450ab285d142b8a1fc5040f957ec2e9a85f90f69833cc11166d2f160b73fe618020c090f96be784189217c532c885594602ed0b90b7e824e4465e1651056e82504142a1554c5fcc302533f2091961fc831242f8a3c17180b70fe618020a4904a2b5be42aca09410ba2857143f8a1e21040f957ec2e9a85f90f69833cc10322c16c2fcc2ccc2ad6a6c9621485a8b33f30c01060487cb5cdf2168904a28559581721fc5260a957edadf209417ec8878642f32163b059d8586c1936154706039bc342fd9d6f98eb482a44a45de6f9860083025f3c20c490bb787b242f8a65910ab28c05c125a0845527c823a42c321e19040f825041a828cf953648934418c216d3143087b4c10629a80c67cc2ccc2e661ed30ae98b05c1062aa80d27cc300418121f2d0fd185e6414720c390b1d878ec16761f930614859442c36091b064d8250413f60c870aa382a6c3e8e0c07050a875a42fda15550eca9d31417ea159d05da875642c41c7798b96825c4d70e8d790aee856b416a6163d66bcafca316f3172d46bc87eb410da084f0aef82ffc3c466b8705a9b52e42bba163d069fa4d659af396b92497635e63e5a1fa35cbc857b43bda0a830b418565c2d6e164f5a5c6e5e618021f2d73dc8790415521da90bd48599c18ae0d0f05c085e042eda0aed0f9ca5ee4172ab7b96e2088dd4126a088f0b1d878ec1a760b3b0b0d8246c3e360c9b066d827ec157616fb0fad8349c180e1ff10bf885f45b8f208bd32e785e8d78f209150aaa827d43b29bc79843ab7e43b8f3080104048302416a6f7b90fee9fb843e560cab055585aac3da60bd30be9820cc16661773058582e2c13d60c7305758342c3fa69f8104fb85fdc1a0ab2b90ac0825a41242c2b90fa882a2416221ec9291783123ef736d79432c6dee62c7a9559044765ee70972170ef3dcc30043e5a85b90eb28339415ca0be70f6b8243c3e72f3b9425c8797be7730b950aaf822d5ab72fdb90f1182d4cab128658fedcc57742aaa0c07064d82cec2f321619057782d4c3c0af648eadce55646c1a1f2b0655abae42d5585b98f119ae1c2bbaa9b97f5c824d5ee51a9b9840082605a9720b0f249782c6c2db608fb04c38591de5721ef6ff5ce7ae4b96eeeb90b2f67ae7b972eeb9854cbeae35d731ed305e9820cc16660c730fe9bc0832d730b1b0b6d823ec130e1647795c7eae6925e0b1b0b6d823ec130e1647795ca2ae616a694a8f95ce32c51b91b2b9840087c443e821741361ab0ae6188a0aa50bdca8e448cc1dcb9d5ac82a65a9721dd70f9c82d4de45294a8da5cc5f7da191d4b985cab7ce329731f395868792e6151ab950d25cc5814120a1daec25cc7ce55171f8b98fd187f8cabf608130ba68fc2351730cb55868722e6120a59c6c45cc5cb4179e1fcf0f36742e618121fa30ea28324d7f21c0b9860494d64d04a4c15062477ce61002172d0fff8788c16a60a3d729c82aa42d521ea904d4856a414ce1e67042b8295c181e0a0f04878263c3b1e178f0fc78293c2c9e1ead6e9c831942cca0ca90f9c832d535b1dd39c69c856dc2e0a160d0f9cb79631a7309710f9c82cd591b220534654794e62e5a1fff631c85c0c3e0608830eb18265c3b2e0ab70f5b8793c3fbe0aff0affbf8e415ee0ca90f9c832d5e1b1fe398b82858347a12448d0ab582dac3ed61ed305e9820cc2da61f330bd9832d59b91c6398b9687ffd98720c970b4b85cdc116e084f0aef823fc17fe0cad04d68298c12c61eff4e1c823dc2e0a160d0f9c9bf3b38730ca90f9c832d59eb1cc39f41cae0e588729439058ba7f6328731fff501c87c5d3fb1c4398fff85a7d40721e9edc1cc7ffc3c6ea039069b7a0e612e217050b0687ce4196a0ce155ac9ef6cd5c2f9c8d01ce9765dfb20ca9043385e5c18ee9fd98f9cacf23dfb3c7d90af382b5c3c1e091f052f829dc845e0c9f0f9cb3f238fb31f394dec8219c2f2e0c7759e466f67e7b2d3d9056885e9c19aeb3c8f9ecc7f843f4ecbc8e9eced765e95283d90f6b8587d679183d9f6ec8583c196a5fcf5ca88227bdbb3b3c9062b87cdd5eb2622f72e06d7662b2e16b7042facf23cbb3cb9905af697663bae081704bb82cfc17ae170f0f2f87cfc163e0c17068f832a43e72b6d918fab7b64fb72dba90406832151f926b86ef6cc24d53f92086106429ae1cfb72080d6dd46db66580208a7058d8346cfb72dba904068d6ad4bc1bad986548563412599ad9840085cb4147a9cd90b5487aa4135215a9042b85e3c149e1ead05d6856dc2c1a0ce13bb3673662e5ae4d906368558c156e0aad063182bdc2e0acb58f26cf1365d6b21676e26cee3653802160d047b6e36731b2160d746c6636751b2e8d98bcba2e4351b317057fac72366101a995106477c367f6b20ca30ab582dac5dc61ed305e982d85aca1ff59fb5482004101216d10f689467b5eb3080d77e473d662e5a1fad0436834fc10fe0a3d4e00820342c1a9951047b7ed66101a160d053fae54415edeb598b069fcdb56b3d951040b72d66891a156b1884be58366b324d13e8b87afb26b394a95a5478d6786b2619ed1accf0a4fdc1c359bf708f0a419e1fd59842caeb237ab3172d067e8e8041206179d040e879b31ab3168d0fdf7d566b47eab80daacc7ffc2d7dd559845ab8b232ab308b56d70795661172412ed2acc283449a2258f24e7959bc7419d959d7548560332b3173516a07a5662e6a98d0d4acdc16c2d55c9598f16825942c59f1598bf085e5b62b317e1053b745663e728a98c8acc2004141a516f3e178963c49a2aca8df2cc5cd4931dde59fc4ca9ba33cb30b1b772cc346c836dae598b0b822d4cdbef20106428239cc97ebd910bb3b4f2415cd8659860087cb42e6ac399067282b942dca0bed05b6879dc1952155f336fbc8042fc20ccf065c8321568b2095505fd87fec2c360b1b0b938b004d53db45986049673cc97e0bab0bd5834bc3da615d30b0585c2c16becb9947cc82c6c2db680590498821bc1892bd913fcdad34415dd80598ff882d6c12361f070413829d43cea)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0d20e787bc39ecb0aa90b338315c2c1e0d0f04278793da9720b530b87bed962fc2bb658edbace14111d9b65860087cb5d2ca0aa90ed485ea42cce0c570b078343c109e1e4f6a5c82d4c2e1e1f39054c88dd5b882163b0f1d834ec126a088f0b0d8246c3e360cdb055d87d6d670adc7978c4876dbd2cb08010b96bf294130216a90f54826a42b520a67042b8303c121e178f0527878042e021ead05d6b52e416a60b0f6cd2857742c7a1f0f7f98824d43e72da650b82a4993b4cb15b754dc857dc52260851040587b4c14660b3372e264997c74a15f7249782c6c2db608fb0453b21943da608eb0f7b87e8df74ae2a50f858204c14fa0bd30ff1877ac3f8a156505fb82114128a1583639082c4b90cb0809060482c2c3deefba5067587bac2ba608330645859cd1f4a15c50be287fdc1892352d141463e9610120c090ab282fdc108a09450bdc83124106223bafdd2f6e947ea61762edd2c5a4c11faaaa9180b87fdc2e8a1743067cbe2e4ab6e0a8af1d2c202452260afd04288202c18160a0b0f698574c10660b3305d5821cc19d617cb0fa88240c112208d5053e82a24b70e9958ecd2c7ce5054a09710b82b2ba4141aff310f87824d4996ec1a51689857db834b9aa50f6982ccc18960ccb05d587f941a060b03399b833ac3dd61ef70ae9820cc3c961673064a95d5c2faa08d50fa866a9611d61ef72b8582c6ce66e17ab0ae985c2c7ea6e2a58bb18c45c2d263016c152dae1c2b6dfca5d592a6c943e720b534052b8295a9720d3f040b8775c2e7e0d1f7252c5cd5494bf5593f7087cac2d561ed3041982ccc3fa624d14a14722962e6a88a5b9c798c3cda1e4c8f54ac9fb83c14b0bdf1c96bad642cbd80a5cf928e4b42cee5cb70b2f67c97a9720d3f040b8775c2e7e0d1f04bba80e42bba163d455cbdca4126a7db97914b42c4165d9b258eb2b52e43cbdab2585cab2915398a8d250eb282f9c3dae161f0aef87f7c1a5e155f059c822d416a6d5b95692d8c3cda1ec9c4c692c20243e720b53649285614170a0a1f0acf87e7c18ee6b873f70822ac2ba60c0b32df724961012172d6b1285af42b7a0c970b9b85abdfe621ebf049a8c03417560851779487b4c11221fb30405937fc1511d6258400a2894150209972b839fb842c7a1f2b0f698285c14660b33045ab34a3144b08010b96ab09416ca17650fb285b5c17be09010f8085ab43b5a095f045a96cdb584b08014442a8f14156e09af057b93dfcd70e8ab90aee856fdf4120b1b057e821442db61f3b0b5d829651f8a1ed3051982ccc17561f5153648240c3e22dbc5046a82b8410e6172112a0904631f8b1df30405bccc410b2ec810eec8292411d21f450bcc8d404103ddbc5840483024162208910544bccc43d921ed3062482eac128a5e96d1e2c20041532ff31049aa97142c020b010aabaca84c61e08513f7087cac3da60a3372e2c2b8411a1a5c5cce285cbc2f6e6b870aeeb88051a1199c5b1879b43c931ec9c5a647992fde38b08090eee87f74fdc21f2b0455832ac3da615d305e9827ac15e60c0b0bf9821657e62162506929d4bc3e46a13115d4877f42f220b13062682a23b58b1721051a66b163be60bf30bf987fcc3da615d305e985f4c17560c0b065585bac1206bd593ec46f31610e6d85105396731612e20801040482d4c2e0ac4c505408204418220c9704cbb4613898b1f396462875943dae161f0aef87f7d670a155ee462c20042e5a9a4577a282d942eca1f650b6b87b7c17be09010f8085ab43b5a84e8f7a2c5cb5110ac5c90eee87f75568a15bd0b9b85abc3d7e08b51806831ac106698c96682832cd7591ab458b96be5143e060c83055b826bc2b7e08b5042882bf53192cd054aa282ccc2e661ed30ae9877cc3ee6170b042cabb843bb19545d364aeb2449a208592bf08774bf28b08013f7087cac11560cab0b5587b4c2ba60bd3041982ccc13660bab0f258572c18e61fd3632282c042aae17d73570822d4141a0c95042898c5c15fa1f51046a8240b8c8bb385126885cbdfe620935264766916143e159f0fcfa7113948b0ad97a2285b9c143e161f0acf87e7c16a6fc450f9ca7113f88b0c7735c385775dd719c458b82b1724e8be7ee1122882e2be88b08010404aee143d0216d10f68827443e121ed70b9b82adc1602c77905a985e5d110a170562e4857743bba7ee1249787cac11561f39058d87b4c2ba6e35905c582bcc19161d8b050682c8c10320837051b95aa42eae15c572506ee17c70a1d6505f38577c3fbe155f05a9a4e15670b1f3969c2c22d5a5919385c5bc879dbc70b172d6cc285eb43f5a16bd0f5e8325c16a61f3946c2a2de411ed8d85ff98824d43d7e0903668282eac18d61ed3041985b4c1966b358ecc2c20041012c7795c82a0615130b0a81040883045a30b1f3948c2e8614116a0a16d0c2f4e45c1621f50c0c2ec2142cee0b530f9ca2215fe6209350abb90cc5db9215dd3f70924bc3e5608ab065582aac16361ed30ae982f4c2fa616db047d82ccc16160b8b04f5875cc18e60aeb0685a7e04176e8c85044887d443f6e0b91595c9b03b190b080104048302415126c350f6487e443e220c493607825141a4215650ba287f14e0ce0828c442c2c142c7aedc8d842c7ce42e6a08010b96abc1416ca17650fb2824043e0216ad0ed691adb5e0bf9052b8582c6c2db61fdb047d8591c114eb2c9683085c142bba7ee1465887cac195616ab0f6982f4c106609330599826cc18e61fd352ac89344197e0cd10468b272589c2212d0f77734163f660c730f6982f4c16661dd31268a9b234a0b08090fd98aad4d80df905d96485b3b720b172d063687c0c11060c8304cb82ab42b5a0af705a985c158b9215dd0b1ebfcc4925e15bf049a82c6c2db61fdb0f9d85aec3b7608fb0fc38591c138e17c704538269c3e721fcf0600830243e5a8cb145fca2015f3c20c490be2996442aca092d0b2c8556412b21f990b1d878ec1676161b048d8326c2a8e0a9b0fa38301d900a17ed060a855542b3a08750b10825042b420ba16128720161232) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2b58b96b4cd43e06088306418317c15fe0aad0ad6826bc1172ccb505a9b22d3996b086120db8346c3e720b1b0b6d8229c7d822c015d4a856fc3e0a08b50bb78207d8e6aa6c8e45af94d58b9215bf0aee822d43e72f3350f8285dbc103ec7355364893442ac20c610b698274c405a1ed30ae9855ac191616a305b895aa38e6b0b330b9987b4c2ba60cf3044587dcc2e16fbd5051294eabe66bba952513924bba66b172d73eaa68d5326a16bd0f5e87ce416a61ebf045a8240d5a6b0bab063587b4c106616d30fd9832cdb191e53586328fb042db60b1b068d82d1cb15e712ecc9ae24d416a6c934d49ad61a4b15dc935d9c282afb126b1f3905a9a78d418ca16651f6085b6c16360b472c57924bd670a172ecf1af17252c6ab3854dea85cbc3dde08b90f82ac2132c6b0a650f328b00537aa08a759c282c6d0b921eeecd1ac2185646a8a35045c85abb146b0b5359c2b5003646b41b7050d8346c2c360b1b0bbd8311c2db608a7441a824d43e72e4350f5fa9b241966083305a9831ac6019e435e21aa10d47d81c435fc1aa10d7beca0abefc1acb005752a1f0505a9ace143dde9bd555c0620d72faa8fd51e8c8bb3c64222c010b9a98a7d832a1f050f9c821fc16a65a5b333fa6f5413dd8fd5860487e8c171a178d64ac65f5612ca444ef3eac2e7c3e721f1f43eac22d56591fbd5857c9d7ec19f1dbd5844685efb37abd8d50b1e9fb8416461f2b0455832ac155616ab0f698574c17a617d30419824cc166609b305c582bcc19160c73068587f4d83aa080959c289345a3aa1f7158ea82a94118a8195054482ae42c9256a974e482d4363ab0a2550ea74756100216b10658bc60343ab554f0fb8707563e8a080104049fb843fba0b230f95822ac19560aab0b5587b4c2ba60bd30be9820cc1866177305c58312c18160c8b0ff5831cc2fe60aeb068587f4c154ab4d5055c833e46fc215e905b8832c43ae215810544855243cd21dc159c282f9369ab08091e80831142ec62ba90544821642f2617c90eec76356100208093f7087f743e5608ab065582aac2d561ed30ae982f4c2fa6083304d9879cc17160a6b0ab5827ac191615cb0b95831cc11960aeb068587f4d46aa16b106588560415128b550552ac5542c8ae654c5aac2894198a17791f7785d8c142616a2d1aac200410121fff0b78833c42e821581059082485e2aa0a250662823142ec60a89041882524157256a906618248c2d9a0b13371f87ff43bfa85510b1a7c556531ab15584049fb843e5608ab065587b4c2ba60bd304d982e2c2ad60c8b063982bac154a3d01062285d8cddc20a88f32ac5d8c170617430b516195613620cc31bf06e95616360d1b4d2ac30043e5a093b0ffd82d1cdd5df255858dac95610b616db0b5d876ed9561a255c62a8fb0384ab08010404a332449a20cd10468b27242c922ac1363b6315612ee1e7752ca90beba8ab1fff04b38595c3c1e158f05c78313c129e0b536a5c85c3da0aa90550642aed93e0abd4b90b87b4156111a0a8ec82ae7e5412a61e65066987d4da972170f7db29d43b3f2b1e2305a9a3e54d2eeed14c7cac32a576c9f795865aaa0a56852d390cbcaf0b25b729e795b1f7aea534f2b16974a5c71e5618020a550b4abe6542b39db95865ca22e3372b08a5125ab6c54cd2dcb95840085cb416ca17650fb287b7c12021f010b56876b4c56dfd958aa78214415fabec9444a992fc3bb29ac5042c7d6579e2ab181334b892d5a161e595cf2c8229b4b2b3ec14f2c85b6b0b2b17e10fbb7e6563ed20940dccac7ffd6792093ecccac2c6c114e4276d4cac7ffda972093ec4cac30243e4e0aa7048d8326c2fb609db37af70656889e56dac0cac2004101208310618b65641511ee958b4292c5b5d2b172d049ab1a55b12a16bd0f5e82d4c2c7ac1e10b0171a563d7e163d74ac7ea579052737edd4ac788dda29da95850d8346c113642990b0d82c6c19361e27045385d1caa0de29584048214415fa291304058302c14161ed30ae9820cc16660bab0439833ac2f9624b50fa88240c11220a7d046a9ee1c1511d895845ab56e3312b0801040485b443da21f70c44ac200410160a0b0f69820cc14660b3305d585f2d462a1f51048182d0411aadac5057073c5615fa0851325fb6c55358abf31042c82ccc19661ed30419831ad7c61db15849285c94496a3c2d067585bac2ba617d3060587fcc10b2a130d18ac334411a23ac10f88822443b222860ce8ac25c5c971ed15cdb2821859eca89150b7387d5c181e0a1f0b0f8567c3f3e0b536a5c8347c3e72469f049a85c7d3ecab060c48ac20042e5a0b534a0a826042d521ea904d4856a414ce0857048785e3c149ed4b9058787ce48d3e09350f87b18542e0aa6158bf0856db8c2b1fa3334b87bdc836e0a1b068db8e942c360b1b0afb85dec114edba50bb18204c14fa1fe30fe285594108a09453d5b82fdc109a2f530ac187c2c16260bd30ef5650562e5af1e5063687c0c11060c830ab18265c156e1fdf0556856b43cc6d4b90b9f87ce5dbca469f0400824d42b7e17e120db82bdc14360d1b6682a63242c360b1b53648311c2db60b330b9987ccc3da615d305e985b4c3be6164b059587dcc2e161db305b5bbd9414fe58b74ef2826bde3920c95042c85a8452259de5856cb3793dbcb17050bf082bdb9bcb0c090551858f42fc241b7057b8286c1a36161b058d85dec2db689e5062485f142aca084539d562797100a1fcef8f2c5cb51dca1fad064b85cdc2bbed4b9069f87ce48d3e0935180687afc18d63b51536463b9785ca9b254972bcb950dca165f0f9c832d5fec986e5ea5ca2b94fdc21f2b0f6982ccc3e7217354a1462b97a2b2a5d8f972c20041502d4b9040b64b9610021e816a5c8775b85cb1f3966728759417ce1ed70aaface142fc21e76e672c20041012a4e50540820441822c0e950c26939610020809787287a042da21ed178ac91a7c2e0a1f7151acadb83e1cb469f049abfd9557027ee10f9587b4d01cb0b334a147fd962e5a16ad22bb77d9763029f65cfc09fb83decb) (ReplayFast.packedGroup 6 0x16c8d3e6c336c15b609db0b0d8246c19360cbb062385a9c2b761da70553b87343f6608730639859cc3da615d305e9820cc2ee60b0b05c58332c2ad609eb0ae58242c3dd609694ce682894198a85cd8bb19d384c42e9c293adb667363f463d01344685d8c2e9a1693049687f8c3c9a1d5ef0e6c300410121f2d0fd198a5ce52e90cd0ecc823a412321e190bf6825042c2a15550eca855d5859a1f5105888224419b20b590544879f43fb208c5065887f8d1a9a1ecd0ae98794c1916722ee166c20243ffe1f910ea882a24188a083164668574c2f1615cb0b9582a94198a16cd041a877f43daa0ccb0f6587b4c2fa608eb05f5a8e43919b0acb554087b543d061fbd63ca64336180208090f9687e8c13320b690eb485fb412821e953586bcd3413221f91049c830e415121d7d0b7e87964188a08310ff190f243c9a1e830496aaa042e9aa428f9a6c20243ea2089105448231419628d4d0ae982bcc191615cb040c828d43df21d7d51706353615960ceb7ca6b5536186a0a350ba6877f4125a084d056a7e53613961dcb0f6982f4c17160a8b42f09cdeb129b0afd042898c5c3e8a15cb0be5af3142ba60833314b82fcc1416fd58cf26e39347d8216db4b2687b6b1c9b5b3716008229c194e964d858d87c6c119e0b4774346193619520c854d268799597299a4dcdb28b0042e4e1f27045382a9c2c36091b058d8326c3ab6163b061d8346c168e09db4e60671363ffeb84d0b9b82e7c3dfe0b530f5fa7ed5289bda01047b832a4190a9b656bd4821fb709b0801040487ffdf31a16d10f688274411ae0d3705a9950ed271a17970b82b8d654f1a0c650f8282d5d8b9217573f7085c8c3e56fde10f698289416164960d3c6e2e347d8216db0f6d82c6c3e360b471775962bdcd921e56c5c6f17242bba1ddd799abe513271b097106548321536ca762f0b9387c9c114e0ca705538586c12360b1b0f8d8326c3ab6163b061d8346c168e09db7e7a7e6363ffed88d04cf82d4d6ab2a98d8fffb6255670a1f7706429d5dce0f21fff0ee7aba355c6216db0f6d82c6c3e360b474c346ba363ffe968d5b46a5d24155db68dc6c8a8744ef69968d8aeebd8c3cd1b0c01060487ffc3fc20911068887e243f4e17e7044b85a5d5d2a0b530b0bace15beca0c670654832149c5edc8d5e46e14355cb1dc8d865c8759b391b09250b9282294496a3c2d047582bac3dd61ed305e9820cc126609b30ee9859cd84a9d88d860487e8de21a0b8d0bc685f8c3c7ee90d5b86a3f54188e16470b0d82c6c143615470ffda7c36b15e9a5505aa82194bbde1615321d6dc36126a0abf6c4ab70342eee0ca906429211416a6ab0d5c86b2c35bec9ab0d865c8573b961b850d2ce7992fc175617ab0657aa6443da615d30ae7828942c161f730b85bd4355a1b1ff10eadaa4d52b91f50d840085f4412debd9123309deec8dc217b8c286c57759e2ac788dc86c2b4c8a0e3a115d6c7a436157ed8950bf0a0dd42eedf10d860487e8d181a17850fc2826242dc60b1f6f06834d43e3dde0d854c82d4d381a1e2f045cb703414eeb159064287c7d941abfc9354387d3cae160b1b042d876ec2f8edd093ae3728362bba7ee1249787cac16361ed3042d876ec2f8e0b333ae3b74253f01dc0d8b82adbd3381b6d0f3187b01d5938a1f1ec606c2d4d66ea0935467aa6fd4180a16250582abfd42e0a0d050f02b20350d02ad2533d77203686620ca9768a8b0042e4e08a705538586c16360c9b0ead8346c13b64f5b3522876bb5feb0ad343fa825c41952ba9504d285e949c1e42f7065cbf6530feb83750542b9e542ccaa254cdfaef7d42cca0ca91f6085b6c16360d1b054cadbd4836e1577729ab7d959e2a17b6defae5bd41532b6f55afa832142fc2ba955198b17236beb15776fb2821858b927ee10f95822ac19560aab0f698574c17a617d3058582e2c13d60c8b063982bac1a16cf1533d785edd030a79af0fdb9953d4722b2b90bb19b03c2e866a3edb7ac25c580eaeab4cb7ac29943cca2c010b9387c9c114e0ca705538586c12360b1b0f8d8326c3ab6163b061d8346c168e09db7e7aa0bd612e2c374fe7ad62bc836ee5590bcc87e65cd92ba2105db633d6fb72ef75507a829943cca0ad3066987d4c5802172704538586c1636163b068d82d1d21ea0977501cb8144613990f5f41485775b6e9a0f5ffba825dc190aa374ffbae8dd43e0a16ef4deaba0a3deeb0c650b32832a47d820977066d85b6dd052161b058d857742c760d1b05a3b6dd737aa7ee10b7787cad19421ed30430a039366ebfd7504b8b0dd5670a0c3ed1bacc7d57529c375854ca0dd780ea86b4febafb5d418ca0ca947da825dbdaeba575061fbd5d42fc21576fabac55dc190aff31045caf9642e5da575854c8788ddceaa03904bb832142bba7ee10f95832ac2d561ed305e9820cc16660c730fe9822d4fa2e086178e28c7d5e66a0b2ef73ac22d50cea0c050432829952cea08616fb2659d7b4eac5c960ca8577574a98675d7da91a7d34ea67aeed3ac32143aed9a75a34f9b43cc61ea31578e2ba803e4eb0c01060487cb43ffe0ce50b728247c19be16df05b68797c16a6a0750f3b832a42fc20c85683a97ebc17f61ffb04038586c16361f1b066d85c9c2c8e32110fad8b0041a5a4d8f346d87fc3a0ebe0751e3aaea53c0eb0ad372ec681d7a70a155ee03aeded416a6c8a55fdae7ed43d7ddfb58632a3ed33f6b08b5569a8c0335f6b2c0172ca9c5db1f6b16653d4fa5f536f6b172d0f818220c19061563062f82bfc155a15ad0631a2ed5536a15bf045aa5e53176b0c050f8285dbc103e15bf05a987d14116ab5b5126885b4c13a61ed30ae9855ac191616a305b882be36b6bfa95518a9e1bc166617330f698574c3f66088b0b85ac784731ac8b8d4dac2d4d9d6a3ec15d4a8b0042b7e08a70653822d42e0acb59058d87c6c2bba0d1b05a3906dd8d69ceb58b6d87b6c16361f1b068d82d1c836e58af635af90a45dd586b58b82baad3f56b16651f6085b6d3cb242faf55aecad42bbe1fdf0aaf87ce50fa9))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ff0f1fb7976131ad88ccf2eeb97538baf85cd72ec26348bc1ce5dd32e8305c167e1f3f0f1fb623578baa038d32ef5565a4baea5d067f85bfdb4bb17770ac6b6233d4bb97e1552ee2175b8ba0cf70654a717568b9d25d8604821243d2e0b9706338563538ba919cde2ec203558b9dc5dc1cea717610c2b180f62ec7a343f7dac5d8b828268c565e5ce92f706d1763e5a1fa37c2e876f4177a17bd482e82cfbf0bbd88d41ce87cfbb0bb1fff04ff877fc3efe919d049f621763ffe099f0bcf8297d8839905dec4a822d5494a0cf70642b7e74197217ceefcec5f3d1bda1eaf7dce85774d50ede813722ac9541636879d0ff7af64416dd879d8b0c8d203f73b9b9d75ce878143fdd9b9dd9ce85f3bd73b82b10ae28586416361dbb051c6ce77eb2a1eaf4684a0ac4d50ede81792a60e763e5a1fa30fffa46742e060a830b418578c2b2e0b970b5b826dc2c9e085f0bef82ffc3bfe1f3905a9aa6741952c99d0b7b6a677133a1dbee4cec5cd59591899dd9c285bdc190aaac96864646763ffebbed634e87a142dce09e7066b8303c143e1e9f0acf87e7c3e72dfb50f1182d4ccf4e9c457ab6831db8d3b172d0fffab27418da0a6d04cb8765c156e1eb7062f857fc3e720a997e0e82c6c114e2c014e4ebba55793b0af75bdaa1ad3393bdc0d6d7682bdb593b172d0fffac2743f5a086d064b85a5c2e6e08b705cf87bfc3d7e1f390f1182d4d913a8885784e7227619529fb5047b7c277b81a944cd84ec2d4dd03a1f390600830243ffeab1d0fc087f8412220d110fc487e9c3cce17e7044bb9c74190ae4a5063379c761532eb1d0633832a42c2e08b52717af235bec9eb1dd9c28585b563b1fff5c0ebf4741a6e0b370ec78267c15be1fff0b5f822d55319fd1d860083025fc3a0ad10ae88774414ae09d70febb94741952d3850fcb79477670a08b56c4a87e5c12ae0c850ef8b17b43ab61f5b0eab8586c3e366d0f31878551c1a764c8f78e2962bde931fe1d840085cb5883adfb5690e87aa43c46b61d0532bfcc36c3bba950602a9874190a15b6d30ec25c43e0afc1d43b082c6c822e16db0b238229c642256db0696af0748ab5d21dce0ebfcc414cafc1d058d95b6c3abdfc1d868db8073783b0c09322087e8b383b08010404acdd42da21ed124bbaea54180a96750642a1d85c6b1c41d846b8283c3c3ed88cdc0ec200410120c8144c27a0761a72166504d282a64197215672a1d87bdd8039e01d8ffd82d1d3e19c01d84678255d3fda1d676c46ad5633fdb08b559c28255c3aceb7ed773aaa6336fdb0c090fd187ffc3f0a15e704cf826242dc6de0cddf6c300418121fff049aa17b415a215d10bd38295c19ae09d7059b822dc3d6e1fd70f9cb6255ebda1d570428a37b5391a9b94c6f6e22955a49f5ed845c8255dcbda0ca952f6797b78bdaa5edd25287e5b8bdb0c855686617b63c461f39040487ffd9dda1e850ac282e142dce09e70fab8303c143e1e9f05a985c7ccf4eaeed063ba69153192e53532df6bbb61952f56ce776c5cb43ffeeaed0636829b4132e1d97055b8317c2bfedaed417a82bdbb5db0ca9264fbd5b3d5db08010b9687ffd6ada16a90f54826a42b520a670f338215c141e1d8f0bc782d4c3e1ee2950afb822e5ca6af56d0adb85c1417ee080946b6bb4543e0a1ff76db6b5db4118a0cc57bb68574c2f1680ed047587bac3da608330585859cc58cd80ed8bb18560c5ea60b0b0f8587b4c17a61fb30ef59b8fbeedb170b0675a0f83aedb0aa505c585e2c3da615d3160b8bbcc2e16c92cedb6c2024144a0c450522b75b419160a8b0ae982f4c10e60ceb040d82a242ec608fd0ba193f13badb08091a96833e41512174315b8635b7a5c21ef6fab6c32153499b56d840082025cd1ab96d05408204418220c9750c26e5b61002172d0fffa713416ca17650fb2823942dae1e1f056f87b7c12021f010b56876b416a6095f054ca19342cee17053e5bae2642bba9e4d0632829943d4a0ba50f8287ebc19de894d049782024119eb3ad058d8591c114e09a75fd682894118a0cc562968574c2f161d6b743682a24149208910418ba8b411d61ed30f398332d35020b490f6a87a0c109a1d5f0fdebd463d0db1fb30639859cc3da60bd3041985dcc16160ccb04f58242c3dd6096942e66feb7215a0c450522b1eb43f6608730b3987b4c2ba6083305c58572c3dd699cce3d6c2024c52e0a89065887e44e70e8d4d0f698574c199615cb6aa66ceb610120d1b0f4d824ec3df61dfb0ffd8221c168e08c706638309d4f9af52d485683114148afead0bb1823ac19d60aeb0f7587b4c2ba60bd3041982ccc13660af30645859cc10320a891a96832c4e6f609b90591833c3fd5b0809047e85d0ded5a0a89065893f14ab6e7c34fb56c7ecc10e60c730b3987b4c2ba60bd3041982ccc17160bab0ab582bcc191615cb3e1a87bac1206fbd53446828d43e621fbd0adc85d34132216a305b88757c19a20b114a56824b5339a094d44ca652b618021f2d06238291c2c36091b04dd82aec19b2099905b4875a4127217ed04a0823743f4190ad840482a94785a0b8b0bc587e2c3da615d305e987ecc111609cb047582b2ce52ed32d0431823f4816e17433446828d415127c350ba6826443aa20a490f9885b54109ab518e996c20258a5a17630504832c43f22737b0409a9414146ad54d04a185d343afadc28fa96c2894118a0cc562968574c2b96892ce296c202410e61f730b85833ac151209690bb1b24b610625a60c496c7ffc2b66178b041585cac2f561d6b4f16830d42d9a09b105068cc733c5b080904c8b48b4e52e0a890ea8820c5d45a08eb0f6985dcc16169a8104b485c8c2f721e7906787a8b74722176305f5829f42fa61ecb0f6a748b63f461fb30639859cc3da60bd3041985dcc16160ccb04f58242c3dd609690bb18204c14fa74e1310b969843daa0ad504818757c141a17d10588821343afa5fdd0bafabf34188e0a470b0d8246c2e4e1ddb0ff1a88a42d921ecd067aad4635f9b0c094e14824b42e4e09cd0b0d831242bb6) (ReplayFast.packedGroup 6 0x1f39425c82cfdc3bac7dcee01fb00c2b1eedfcf601e300c1a1e1e4f52fe6300e1802b8030b208275c116e1eb766fea12e417aeb8dd41ce6e00e3ffe90030aff82b7c2dbe1fff6a5cb6174127ecdfd466e6400feffac0035001c5f7da7f9c0038f96b4ff42bda170305ff87ce509721f3f7c2eb37f57db9f7fd8bf385a5c3b2e0b976dfe87ce412e2bbfd615e8305b77fb0cb564fe76ff727fa0c66cdfec7ffc3fc217a70b3387c5c152e159769fec7ce513f993fd8fffb37f42fce09d706878237c15be09df0befab7f3dbfb1f395cfe6b7f63e72e4fce6fec7ce43ffea5fd725282af42d2e08b762fe697f6109ed454e2fec577c17fea8fd0f7f6e7f63ffe1717049b87dfc2dfe89fce4fee9e5535f989fdff7e82c5c3c6e098f046f8337c11fe0aff425cb12f3fdfb0801677e8260410ae090f0527a81f39dfb172d4d7e831b4132e0ab70fefb1bf5a972173ee37ec2e54f3c2839d054c85f8579399afd840082025c9fa08810540830443dce0be7064bbd1f42bbaccfd040ba73f4150a94dd0f0b673f616a6acbd7a6e8219b99fb0b957bca8219c166a0ca94e8a8785bc9fb172d687e87eb42e6e15df547e823dda972f4dd069f6a3f612e2d4b9069fb26f4131ac374e87eebdf411ae1e1f048fafdf509721705669e6fdf614eed4b9058f8563510b9af7debbe82e5525cad4b9051ea31f3aefb08010404b0df43d0216d10f6887b5c3baef47d45be85e5c2b1af15941ce62df62e0a7d0f04d9833c4101a839d0430a625386fb9d7d0eb28797df1ba0b53455e675f7f8fad57d0b2fbc4352fc20b530b82bb4f3aafbc57d6f2eb0af595baacbce2bec20042e5a0b650bb287d9411ca09010f8085ab43b5ade7d04a98b004114e0b1b615e8346c2e0a41b7629ea4673bcfbe13d41ce82185b8fa0b530b1e906dd63ba095f050d8346c2e0a08b50b0d82c6c2e0e0c470fe385b6c114e3ec130db87a94174a1f05067787ebdc3d2092f7a96afeb3f8fbf47d563e8597bb8fb17350542bead4c36dac7d85a9a46f585798c7dbf4ba26f3e8fb1fff78deb21f415a217a7052b82cdc196ed87d425c82f5bb0fb0b95615ea2a642e6a9c8ce43ec7ffd1f7a085704878263c3b1e1f8f503ef52e4161e9fbd04c685635937a15b6cfdee0e743c460b53565ea98531f7b1f2d0fffaeef43dda0a970f9b827fdf77a84b9059f7eef6172aaebcdddec7ffd077a1dff0f8b834dc2dbeb99505ca8788c3ffe0b53565e87ddd33ba9ddcc1def36f4162e1e37066f85bfd41ba0b95625e736f6100208096cde85b443da21ed705a9b52e525caad5d0406856355d81d9bdefd4a12e416a6e1bd746e726f616a6acbcc4dec2d4d8379f1bd8604821243ccee0dcc8dec5c158379e1bd8f11ab2f58579c1bd8f11b0b743ffed4b9455ea3af413feaebdc16e826fb9d7b088d063f63af63ffee6bd05eb824fc3c7ea2bcf35ec7ffd757a0b370fbfab2f50579babd8604aaaf42f12b698f55ec2234186daabdd65ea72f505798abd8fff8575c2dbe1ddf0f2fab2f50bb9a2bdd65ea9763857b99dd5aee60af63ffe99dd41cead77539b99cbd8b7fbb7743c7dacbd8fff85c15097a0b1704c78337c3efe08ff0b7fb12f7027a1e3ec25ec5cb5317a086d064bafed3317b08010b9687ffda67a16a90f54856a414ce0a0f04878763c2c9e0b0f799e82fdc75d6839d20db87c3c1a3608b5599e82c6c117216db04538fb04580289150f8287fdccd2edb6d6bb683315eeda279140767ccf610c2d4dcd99ee2b742bedd33d8fffa0cf43e2e1fff59c285afb067b08010404bb4f410220c1148c27b4f79a7ab3850edf734f731bac13d0f9585aac565e1ed30419b70f4bdc1c53d8fffa84f5827a1f2b0b5587b4c10660b3304d987f4d247a170d59c2a9564197de13d8fffa84f6c3c20adee09edfb8521b9813dedeab6233fc7b1fff41ce820359c7a099f04468327b9c7b08010404ae8f43d0216d10f68822248fb6179705ab82415c6b1ba3d8fffaa8f43d3eea3d84468227b547b1fff4a1e87c5c15be1f770b82ab0f3247b90dd3f70b9f843e5616ab0f69820cdb87b0b3304d987f4d4ab1ac3d8fff855bd21ba7ee10b559c16c96ed943d84008fb05ca6a088d0b868336c2db61edb0b0d82c6c3e36163b05a3b4aa45dd658af736485e6411d297dd525cb7f741502e7dcefeec2d4c1002172d53ee85d9411ca092f0bafb3b7419dd97dd8433ad773cfbb156753eed156d21b9c7dd8fd187ffdc7ba9ddd0ef182f8c152e1f370ecf827fc1952158d04df82d4d68b9e3dd8fd187ffc3dc615970b5b8217d6bba1dfeceeee3775dbbb0b170f1b85a7dd9b98ddd8fffbf3750739b5ddfcee856350bbaa1dd41ce8237d5db985dd8eb2b7b73f3bb17770f3b92785073999ddaa27ae3757dbae1dd58eeb477519b9b1dd8bf0859dba3bbdedd4bf0b6233c3bb17e1067b68776181208490633856350739bedd8bf085bdbbdbb1fe70aeb820fd79b9aedd8b7fbb3739dbb1f4504d8a97243f96082b061587b4c2ba6083304d982e2c3c16168b067882a94900e8654e56ec300d39198add840085cb43d5209a905a985cd5c74a1f0ee16ec788d713182dd845ab5573f9bb158d762e6f377e4ea158d0f3b67377d8ba1f76f66ec7ffc126eda5d0fbf633763ffe8594fa6ec56342fc2839cea6ecebad073994dd8b46a4674836e0d1b4ccab6a53f1bbd8dd6f2e6e3762fc21f96ec6ec2635e4e998ddf93ab6233d1bb1fff049f8797c167e1e3f05eb87cfddeb990dd85a9a2a63c1bb1e9743ae683775eba1e5f059f878fc2e1e08170f9cbbd77eebaf10cd7aec7ce4196ad39145c87dd774eba2b2f2f7082d4c2e0a9158d3aecb2d416a6a038c3aec30043ffe0841062087f843f4e09e7044b85a5c3b2ea35d69aef52e4182e088d048b68d763e72173553ca8305d073a17e1063382d4d62c1ad5dc1ce8218416a6f1590b82a3b83aabb0c0905a99013dd2ba1789065b82f5daab21f970ac6b7173d2bb1fa3672eb85743bc61e97059f82635aab2aa5cf0aee0574182ed559692e605773cba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16db0f9c82c6ddcb2fe3cff81c7cac3da60b8b0b8287ce47f59af03d38182035073a17e10b8f87ce4116acee1063b69c0fd47ae5c0e381c7ffdb406080d75818343de0aa0b8ef581c7ffde60617e769ae8225be6071fff61818275c166eeabd6a5c82f5b86071fff4e8185b7c3bbe083f69fe6740e2e5a1fff5301a640c2e061f0304418320c155a15ff44fe85ce4194a0b250f9298cbc2d4599038fffbb80c3dfe1dff056f87ffd3c06093f6f0182d4c3e721fff565e87ddd19ba9ddcef01c7ffd1ab19e0385caaa653dc07a0037301b52e43e7289fd0f9f85bdc131ac9bcf301f52e46469a6038fff8277c13fed4b9675e82cfbb4071f2d4dfeb700c3dda09ed055e87a5c196e09df0bffb37f419ee) (ReplayFast.packedGroup 2 0x1fff554182aa43cce0a5706078763c3f1e164f69fe6aa0e10121fff414182b4411121fa7062b834dc3e6e16b769fe60a0e10121fff638187a142b0a16e704f38335c2c1e0a1f0b0f85a7c3d3e159f0ecf87e7c10bed8836a5c8347bb1070b957a6e831dd61060b537f819fb855e05b0838632859947d82))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 102 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 102 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 102 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b72 : f 72 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b102 : f 102 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 44, 65, 79, 84, 90, 113, 121, 123, 144, 169, 180, 193, 204, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 32 ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 204 ||| 2 ^ 206).testBit k = false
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
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h32, h44, h65, h79, h84, h90, h113, h121, h123, h144, h169, h180, h193, h204, h206]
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
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b39 b42 b45 b56 b60 b61 b72 b84 b90 b96 b102 b103
