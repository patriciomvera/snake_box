import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
        Bool.false_eq_true,ite_false] <;> omega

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
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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
  rw [hg]; split <;> simp

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  simpa only [List.countP_eq_length_filter] using
    (List.filter_sublist (l := badCols)).sublist.length_le.trans (by
      have := List.take_sublist (i + 1) badCols
      exact (this.filter _).length_le)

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

theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    rw [h2] at tk; contradiction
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
  · apply right; apply posOk; rw [ext_hole p w i hi]; simp [hw]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : !w.contains (badCols.getD 0 0) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by simp [prefCount, badCols, h0]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount; cases h : !w.contains (badCols.getD 0 0) <;> simp [badCols, h]
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806))))) (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136398098442))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 25840603750407) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 82208726765350394861289480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)))) (.fork (.fork (leaf 97316511015053) (leaf 97316511015049)) (.fork (leaf 88520417976457) (.fork (leaf 97316510998665) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47830836371463) (.fork (leaf 100615985488007) (leaf 118208171532423))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717087114120544390) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 12550660251)))) (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 106113677910161) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 55528894275589)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527))) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))))) (.fork (.fork (.fork (.fork (leaf 31338833174565) (leaf 57727112241189)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941))) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 59926403915789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 61027123585067)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 61026049777679))) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403519221927) (leaf 131403519221903)))) (.fork (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 130572843752768134553338000)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834789) (leaf 33538661834773)) (.fork (leaf 29140480991253) (.fork (leaf 33538661720085) (leaf 64325524299813))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702322573461))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 30239992635415) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 106115288719541) (leaf 136902151184567)) (.fork (leaf 136902151184565) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 8657575997) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125907571875973) (leaf 125907840311429)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 59928820162629) (.fork (leaf 59929625501773) (leaf 100344827939109294114947140))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 112713566560397)))) (.fork (.fork (leaf 121509793849485) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 61028197556295) (leaf 61029271330891)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991)))))) (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 122609439662223)) (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434573))))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843434513)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 101553310987325458780586000) (.fork (leaf 114912858317001) (leaf 123709085573325))) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 114912858284177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 51132995625029)) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 1761367))) (.fork (leaf 65426781003847) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 122609976533143)))) (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (.fork (leaf 136904298930391) (leaf 136903762043081)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726917660)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664121374))))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699514015) (leaf 123710025212121))) (.fork (leaf 123710025212113) (.fork (leaf 141302345490649) (leaf 141302345474265)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 70926084202605) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 70926084202577)) (.fork (leaf 70926084186217) (.fork (leaf 62129722695761) (leaf 70926084186193)))) (.fork (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69826975162455) (leaf 69826975031351)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905775554777)) (.fork (leaf 136905775456473) (.fork (leaf 136905641238745) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 141304358969537) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4260103) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4342097)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4325725) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4211047)))) (.fork (.fork (leaf 4276583) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4309357) (leaf 4211055)))))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4292975)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424073))) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461)))))) (.fork (.fork (.fork (.fork (leaf 4489613) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4522397) (.fork (leaf 4538781) (leaf 4407711)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031))) (.fork (leaf 4555183) (.fork (leaf 4424113) (leaf 4489649)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4440499)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4506059) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4407767) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4407783) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4489709) (.fork (leaf 4506093) (leaf 4407791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4473333)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 4522495)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 9663963152)))))) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))) (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 1794067) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 100067101294636)))))) (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 123157516910646)))))) (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 112163608428616) (.fork (leaf 14698479688) (leaf 123158724870216)))))) (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe60ef44b301d541dfc079e07a7a1ea81eb58142121e8fff3072a235c123c0ea603bf01e411e4c0796c0a1090f464f23ffcc1528a4e0527814a00a52075c075d83c3c1e7e0fa703ea01f681f6c87dc07dd03ef81f7e60c807d7213f097740a47272301dd1166e0b6f92af0572027e016f00cf457e24523982d50aa2103b437d237dd0dca06e814e021d240c7c529b07cba16e285cd82cc88481dd29c4c9bb54362a1b2119ee0680034401a301ab60cff9c57606a45b7182950ea981961ffe609d43b003b3d0ed40eda02de17f4476343ffcc1228f1603c8a3c9c1e5c05bc078d21824bb86cdf904fd0edeafe783ffcc1168fcf47eb03f6f02843ffcc0e260864318181407fd43ffcc1000ff7076703f3809f97dcac0b460512ff3181d1bfa285d5464f21ff8175e05da0329013f2f71413f0be8c85bc1fcd0fff030601fa41ffc07fc6fe8816f03f8d815cc0cc87e907ff6046b031a1e881eb77f36c0c08f160797604687ff981701ff40fcec08d6059476d604f83f66050b028218c3027c3ffc0872075203aa03b390ed2076c027e5f4687ff981190ec00f1603d101f941f9c87e903f65ffeafe6228f80aa45fcd301323c9c121e84fc2ee1a3038376a86c54363236390d9085250293033dc19f4067e034001e151e0e868c034c0356c0d52069006db033fc99da151baa090488700d224bc0ed40ed62c99a13f00a4a0526075ba1d69a7386ed6193e8fff2ffc9803d0c180cbe065f81ff11dee89fa2a4bd355affeb802dbec489fa0ef305d6464fb7ff90c680635032f01ff81df489fa2a4b948a59c380b2eb68304fcbdd90fff07fb81de913f57fd21ffe5fcf2ff983fdc09f85be1bb875fea4306013f0bb869bb54292814980fa2d39c0f935fe62ff3a3f6efe857f96febc1f86fe841759193e85722bf12c9b50dc286e2074317f410c68063503ff128fc09f9770ebfa607f007f3013f2f4f57f4509f97d4e09f97aae09f97cf20ff204fcbec504fcbf6d04fc02eaa32791ffe5fb62fe097f090c18076a0793dfabafe05dc383fcdf6287ff97ef5bf741e461ffe5fb943fe219eafdac3ffcbf6a867abf390f56a86f5f88459717dcc0baa8c9e47ff97e1cbec45fa443b503eec0fd407fe05d7817680ca45ee21fef04016ee1a18b0bf3c8415076ddf6487ff97e681ff60fcfbed905d6464fb7d19179e0634031a8197852908e86437101b84bf120fe66bf7ac9b41df48b36b683059a96915f8643065f7282eb37d88bee88bcf076d83cbc0ffc29486ee1a3a190dc406e12fae83be9beea85721936d7e283048fe6afb8a3c9c97a1770e1ffe5f6807fb83f3cbb86860907ff83f7d148f605a0802df46420a964cd0c120a47be930fff03b303c7c1fde8ff6be8d0fff2faba1d841e2e0fcf47eddf15afaaa1ffa9d657d41bd5685d545d78176af62c3ffcbe8e0a472fa497bb01fee58161fbf076a2c0b0ec68793d3acaf9e21d941e3c07a603f281f980ff007fa2ee1a1826e54410010baadf2844b3812d0096c0ea7077d81e840f5207ac270703d19148e5bbd6deb014981e748f37585d04d282eaa3279be2a8bbb0318818c818cc0656076b81e540fc00fda285da15c80cf405bc2bf134e20bc93595a0800890f6f762102808740876075d03afc0ed05dc3430481d89bdee067a02de15f89376a86c5467b81a200d18046003a8212c888ac8525029303ad90eb285b897170b2e0316019e80b78570d4ddaa1b1519ee06882f24822feb2b41755193cdec145dd01e481f7607ea05d7817680ca45ec503f8219e80b7857e26f698291cbc920ef6459f14ea118de05b80fafb3a6692cc2cb8148e067a02de15f89bc920ef6459b14e851fd4cb49437281ce096b34892bd86845e95fd0ef6459bcb76af5d23c380faa07d62ee1a1824b7b83ebebd5485722f5697aad080085d5455702abc0808080f02ec82edc0c1377de080088170304ddc382002243dbd3c8817023602368bb869bb54362a33dc0d1805b8120f5e9c42ab58e5af2d21814bd2807e22ad922db8376a8a473ddd588a420021755155c0aaf02ac015640808080f02ec82edc0cf405bc2bf13797908bc5e1d2f4021544148f6ef666788a3e0292814981f3487c46f3aa1684969286e503a25e0e87e3acf3d121e854505470546d0c542500036ca1b7108c488c6467b81a00110c068c06b701a480920b11d457fa1290169e241a0eecd65902591710e97a410010baaddc3455702abc0ab0055902020203c0bb20bb703f1219e80b7857e26f2401dd909651092121e845e2f0e978110cec0545054702a3c2a36dae9128016ef50db286da47bb211890aa00551054b0149819ee0cfa022801f110d18069806cd01b481a1c04d4426aa131812ec5e2207e3ac964115e84a467050afb02d08d3f4185c4de709f10b2e059b0291c1f8edbbd65a6a15440a4a052603728afec1f3487c443a20a92808ea05b8047d8243959cc868c4637833dc192e8d7e58730a472ddea1544bbfc0fc756493374857d816849692abfb1a3b81b940e48d5fa0fc4ddf003bb2291cb91c951b684f86d9822f02cdc121e85754358a1ac91acc86b454bda33dc19f4067e034001a181a3c0d2e03500367c0db20684034b035380d140d5e06d3834dc2a36046244632317dbb940fc74cbe95ae4621e0886030a0c87e59942bec121e8a471a7b01121091232fc6601040147ff974b4ba5c5dad420b0235c0ea40efe03c8a3b79bb680f1a459b958d65a7415c8b7765dae4547958d50b334d22148f74d2080085d547ff9766d12ce04b4025b03a9c1df60f3e03d081e981e9e87aa07ad138381e8cdb0e1dbf05d6464fa3ffcbb0a85e502f3032f8197e0769079301ff11deedd8c2cd6a2dbc3f8c15c8b77605bc2a4b94eb10b320a479eff0fff2ebb03fec1d9c079007e783fbc0ef4dbe3427516c90a4ea85722d9622a3ea28d75ad0eca0f1e03f303fd80ef2dd6c45b7166b50ae572a2a7795762121edd6142470291c9eb8868c467b81b642a3605b8b52705d6464fb74ccba825d4e42b91753d0c680635032f03be9166e198e24cd137f81fdccb47451f4e9782dcd9ad82eb2327db99e5a8c6d45a2f3c0c680635032f03be9b7760fee42d0db6c82002243d08740876258721d41166e0a47045fa1a2119ee06d90a8d816e2d5dc2db8ba60876cb44b5cd042b95ac5822f5d288200a1221104e092f03aada818200a12211ffe5cc7433a02a3c2a3686d946db233dc0cfc06980358833ec1b1c5cf3420b0235c092a049603a903bf80f2287940797812c8ba148b6e02de10f96d45d73f41e34aa1c24840717009a884d54783ab7280f0a8f066a21013fac2547170a7f284d4426aa3c19165c059a2a21013f87f881e3ab9e2ce0e95fb0fff2e7201ff01ff60ece03c803d3c1f9e0fef07efb739516dd6a3ea503605a096430e62e6ba3ae81d7e076503b481db02500076242de15f890b716a5e0bacdcd242f303c98b0801fc6b99a5ccf42de5a8bac1c23f6ed4643c381e3c079603c6216f00b71140608008fff2e5e2205811ae0f1e03c8372f8b9641e320ae42a0797815cba477f5b26864fa3ffcb9628cbe03d501ff1b95207f145a3dca687ff9729d0eca07a603f303fbd1fec5ca842b94e46ad470fdeae528291ee4943ffc165c4b0e2e4b17274a4ea85a22ddb87f485a382d18b93285b9b58b07ee670b0bec6c75c3ffc1e9ece0e05a38f46ad92a3bec1e7c07aab9055bf42dfb9722512cc0754b7710fff2e4123ae81e7c07d507dba1f86e38c3ffcb8ee0ffb076703d3c1f9c0fcf293ab6b590ae40b6eb65704b22e38215581d7e07a107ed97006d6b5716d0ed80f5a03f616b590cf40b6e26ffb71980b723f9a64da86e1437103a1852908525029303e991f2cb5b7236954f282003715d0812040ab64b040042eab7011155c0aaf02ac01564177c0404040781764176e067a2e23a2db80b78f46eb86e07e26bf13605964da8525029304a411f3487c442dc0171811f6047505afae6b8483c15c8b826859a07e3b0f6d68ee2e9f1c332a0ac0dca0e664733a1d100dc40dc706fd039ec0b7205764358a359d19ee0cfe068f01a38090cb11d023c94299152e054e04ff100dc241abe1702263e21950582b9d0d628d6754bda33dc19fc0d1e034717020623b42e213fc204543d9230fe5dfd70009c3259ad42dcdbf88200217550ae45bf844b3812d0096c30c0b77b5bb9b5190400440b0205ed92c3ffc165c4b0e2df7a16803c856fb512cd6ee20b400fff07fd83d3c1f9c0fcf293ab6b590ae45620b6550fff2ded87be87ff814980a4a0f8f66840f9f83ead88aaddb215100a8a053a2d91dbd58292dbbd8200217551ffe535542ab02ab8155e0f1603d101f941f9c87e903f603e690a4a5bbd03f12b3240aea8d6654bda19f809dc068a08c5057202de5816857d82cdaccd42dbad6b41e8aa1bcbec6c1b56d75b76287aa03f496d7ada7410010baa8fff2dd1a259812ce04b4025b01d541dfc0f3e03d081e98b6223d3e080085d56da016df0b6fc8aae0557815600808080f03f12b324978a05754358a1ac91acca97b467b833e80cfc0c4e061f81a181a3c06a0036c81a100d140d5e25df8c43c975488c6481b01121148ecc02a86e1178b51705d6464fa3ffc0ae45b6a431a018d41976065e079781fb01ff6db5e25e3120f01fdc867a02de57ca87ff96d7d0aac0f1603d101f540fca0fce42de16ba4b5ed6ccab64c8c57ac6b5b202d91817591ffe5b4d42f302f381dac079403f481ff122f007f142de160e0148f4d56080085d56da016ca5155c0aaf03f616d080fc4acc913e4857582b95b3babe50fee8200a1221104e092f03b0593387ff96ca50aac0f1603d101f941f9c85bc2d748291cb02c852507cd32449131c4252148e5292b02d0b6eb02d5b2645479487ab1ac291c0b716b5a16dd651e080085d547ffdb1c8200217551ffe5b0a44b30259c096804b603aa83bf81e7c07a103d303d3d0f540f5a270703d190cf405bc05238c30297dc10010baa8fff2d70a1558155c0aaf03b003c580f4407d503f283f390fd207ec2d7b22cdc32f405754cabce0883f122cf80cf405bc2bf136ba4148e531c429283e69131c4a22648a04d485478546db02c86d94292833dc1f34869884dd5ad745478546d40ca06d946db233dc0cfc069806c754658523d4bf87ff96aed0ae45ac12d66a235c0f22cdf92d610ede82002243d1ffe5ac54236023680f20cdf99c2152756cd6b2c3d166f661e08008fff020401d481d9c876cb33104004487a3ffcb526843a043b01d480ea80eba075f81d941d9c876903b601d89961c867a02de02cb8afc4da97459b03b1d117ecb4d434521b940cfc0d1b02432243908ea075942930d4c011f63ada0ea084b2297a32e59c424f7f8a86e59472cfd5a80ad4223ffcb1143fbea9c757621ffe0fdf47e301fc41fbc0f1a07f359a0aca38e240b3f569e21dad64ce193e8fff2d1b169e1197e07fc477ba12cad16c3ffcb4860ffb03c883edc1f9e077a693ab68b587ca054c02a8905790df286fa46e381b941bdc0e2f037201ce064da57ed45bb83ffc88c836dc266b8abf80f7c8f9f4fafa1a31b4a88cf7068f5a2c8200217590d188d1a4347233dc19f40cfe15a921a581a6c084e02010135598f204c04f0eaa23ad1db0f9409645a2d43c401f58afcc85bc1f5f0ede077d03bb8b35a8572b1150fff078f81f981fde87f907fb01de5b35ac3e5b1155a2bb455416254390b5bb4490fff03bd23b781df40ef7b36505bcb35b0fff21f29687d0f2859ce0ff904004200b6809b3968416079783c69168e067a02de0af990a4a23d01b6e1335c88c80f0650a981e050a7c389b02aaa299c08188f07447d011d454389e1e120f0fff07fd81e441f9e0fdf5d0f01ef909fd67e20d90902388c7128307ff8bb34691a59f2223207b5824423ffcb3b4b26d557f105ac0dc286e447cfa1b880dca053e071b01be850c4855543360296c0a6c0a67024c23e3d128e0475b3610fff1b6e0abf83ebec16b07cfa1a390a7c0cfe148b234d814cea876b39687e603fcd88cace487bbacddc1759193e8bcf031a018d419740fe6433d016f057ccd7ef42928c9b5a708326ab36485d6464fa3078183e06101b6e07d7d3c3d5fc2b35a85bc939756e025cc92e7d50e566601f8c07f107d783f781e8e07622cd0227e81dde84b224e5a1682cc3556c9b30c8b2e25dca2d180fdcce1617d8d8d6a6fc966289622077003a812c480ef2482c2cc31272d09f8549705238fe8e6e3427e8166e4b0e24c4cb2e82002243d193c8b6e2cac21d700f0c07dc048b8246c0caa0fae66fc81dd113f40b37240e22bec4fb427dd0cc5a1ac50d648d6646b3a33dc19f4067e067f033d81afc0d8706d7835e80d840d9b034501a389754ce9845478148433fc040c423a0a5baca6c13f0b28c078c03f801d88b28e0eef425902d6c0cf40a4773e3040042eaa317d118c883614ca4de28523c675aca021da0b282845e059bc928a1f28ef682002243d9bf259392c9aa21d8a77e1d420800890f42360236a70841001148ee73e0802848847ff81050082a0439043d024b81d4c0ebb0767a1da81db40edb2c8d22db8b236857226fc81d4513f40b3713ef8546e3d9c16f0763413f0b2088b2e2c8aa2cdec78c1001121e8ec66bc22291ca7068525029303add0eb4ce25248414e786b6e151b2a78abfea688563c00ec8d8f2076335f890b4258f4033d14eb00ea28a4729c1b288c0aa04e641fd10758825914eb03a8d2cc095fa1d4615f64e1617d89635916dec2a6b1c6876103c503c5c1fac0fdb07e3216f2a71d635911ae0ea6078703c781e4c079603c6216f00cf4538f03b7212caa51c10050910d86e2c582237811be0494024a812580f280f2f024903c69978c0ede425902d1c0b780a47272a928701e0cca2503c0a19e8a77023d02c5c01170648cbdc20a7c055545371558d0dc40e2e03a30a40051d41759193e867a2c4d23078183e0610065f032fc1dac07f142de12f181dee84b205a39626cb00084fe07bfa291e72ac291ec3ac1221b11a892f076d83b190b7857e2452394e0d0a4a0526075bb53c83ad562251fec0fde42de55d8ac3c15f98aa24d7ef47f3326681df4b26d4370a291c0dc40e8614a4214940a4c0fa66a790f9685b7160150965602e64da86e443729395494380f7f50a9b005833a01514151c0a8f0a8da94000db286da46db233dc19f4067e034a81a600da40d2f06c7161210f280f2f078d216f093340ede425915b249caa4908026aa135154380f0643c2b5108620e0f07429f127d43c0d61001d8c583845b712cf49b7c84b202d03d1b8244216f0b070892f076b03b6cafc4b102a70757e62bf4549787ff81ff01ff60ecf03c801e440f500fcf07f7960550ce80a8f0a8da1b651b6c8cf7033f01a600d620d8e2c0c215c8b034b89064840a87016dc2dcaa5ab57ed45b7389087ff94fe47efd4e0ebf1549d5b01a8a47294914e0d16dc439e2231ce6dabf922dbac03560150b78067a052381681d0ec291ec0152f180b7830a91ddf439e0f774e6d833d040790dca0a470372128981efea8e82bfa81f450a7cd66a0a24367302dc2b95a93aa15cabf6c291ea42d5761afc43f9a1ffe07fc07fd83fbcaf823f7e0ff20ff6abb10fff07dba1f780fc35ae20bac8c9f47ff95f050c600634031a819780ed80edb03cb03cbc1eb40fbf03f601ff81ff6d7c444fd1525c167c4e1c07f7219e8979c0a4725a6a1b940e884a3f97a90efa45a3812ca58643ffcacae57ba452703aec1e1e4daa1f6d05d5464f23ffcaf088bbb02ef018c40c640c66032b03b5c1db40795079701f801ff484fc2bd3a12cab23c19e8a7100a4703be216e0939686052bc8a15400a4a0526081021f490f9486e5047d811d40e48057a4242215a091ea1a324cfe349c42bd22bd90dca0568055d01cd0219e8ba745bf0171887cc16a61ffe577e43b503c9c1f764daa1fef0fff2b86a19d0151e05480a8da1b651b6c8cf7033f01a300d300cfb06c715dad1d74075e03c415ae07dbc10010baad7136b9695d08aec68967025a04d2aba815d44376a575c02002243d9e995d6608724b0e670ed6a78200a1221a8ea887a18811579c693888d6ae31076093ed040042eaa1544096457484557015640ec14c42693886e52a4ca10e41d4c54650ea308d703a903bf81e2c573b42591519476f46ed4a50223d00e2e0b2741e0c84d5426a2a8700f0ad4420783a14f850341e06154c05502b8a95c8511ae0752078b06ed438b80f066a28813f876f55c7d0ec127c60802848864fb210e410f4087b07535664837281d459c394ea60eaa0efe93e30fff076703b3c0f20079107a7d66cab52013f0080284886b7ba10e410f4087b049703a980eaa07602b7da28f80a4a0526075bb5b843ad4291cabce046829aa875187ff95ad4ade2079003c883d3eb36c10050910d6ba446b812541dfc0f16020715b500f1cd6dd451f014940a4c07854783a11d40b7008fb26034a43833d0291c693886e5039a03a3ca6a80ede42592824857d95b4109644e1c1dbd067a052395b210a4a052603c2b5470783d4e829dc4d2714cfe55e7037281cd0174ed386076f211a963de8591266b0e215712815e6ad7136aa165f387a1e1c0f3e03ead5d8820023ffc0812040a03a903ae81d9cce1d0763b27dd09645656452382cdab2843b1d166c49ecacad0fff027d02a98154e05502b4d210e40ea40eba24fb0ece8200a12211ffe5676446b81250092a0efe078b01e45081c049205238d271abce267f037281bc00e680e8f05d3b5a0d97934eb21dbc84fe04ff03c190f02cbc7457d81858113e54bf4467a18140b2215ea1ffe565d2b3821d541e7c49f61e9f0fff2b3583b3c1f6e0fceac39040142443597d10f4087b049701d806a520764670e01d45abce233eabb087d593e30fff075303c3893ee1e42168e0751acad0b3eac810edf03bb01d400edc077c077b55d882002243dac92846c046d012380f2b3b8eac8c8ed729c4077c82002243dabb0843a043b09b203a843ffc1fee0ffa076701e401e9e0fb607e702cfc0ef489faac470545054702a3c2a36a500036ca1b691b6c86dc467b833e80cfc0680068381a301a1c0cfb0349548d87ff9387016741fd21ffe0a3e027e148a550743ffc148e5601433a0546d0db28db6467b819f80d300cfb06c706ed49b5cce1c03bd34a041ffe349c6af11579c0dca06fa20af071700f7c84fe50270fff26d7338700ef48fff2afb214940a4c0f9f47c7b342293fd5788abce55ee2af7a155082bca81e69394d979b3b0fff04ff013f80f6a87be430b1301aa5fc1bc51bcc86e2037281d1a93f41b850dc88dcf437101b940dd00e46074303a3c0e7334eaab648fde6adf02cf8a93a8e66439a21cd50dc406e506e701b841cdc072406f39571c98d63f9e9c3807794259019e86938aa4a02a802359947811aaab728b4702d081de59c383f9ea93a8e66437101b8464da07794523d22a82442327daa248a56052b82968124c0cb707d7b5581165c558d03ecb31ad148e090f6ab694e0d0a4a052603e623e1da73c4c334ddaa30380d8a86c64364233dc19f40680034601a601ab606a9067fd505857d82cd80eea84b20523955a164da843406e32371c0e0a070c2ab6955e5376ad3654292814980f98d39c1f0f536542a8014940a4c07cc47c3b4fd40f74845c027aa27bd188c267e2a36862c29b2b24200a4a1f320cf45563437101b84aac327ba0e600e66aa2706e5aa2b554b433a01514151c0a8f0a8da94000db28db6467b819f80d300cfb06c706ed4939a0775425902d1c62005383aa33067a0523948a40eea84b205a395489a740552a29c18d2710dca071c02aaa27f809fc07b143dd2185894389bb5430401b151b1c8cf7033f034981ab60d6e0369036e80d200db6a7770525029301f311f0ed39c0dda939b52256a872a930d3834292814980f988f8769cf011d4980d53c66938cdf3437282bec0e64073402e285d4aa4b95435167c2a00670e483caa7f8291caa0ecbce2734b301a6e343bbd096539a699da0906447b011f00920a9fd99e10a4729c4136a9a9ce067a29c1a14940a4c4c06221203b9d1dccd39e023a81001121ece252262ad6dc0d328d36467d033f81a9d30860aa80551025914e22995410050bac8fff02ad02ad80fac07e607e7a207c104c0fc66a4b8291ca9440eee5696812c8a954867a2a6403ddd09fc50214292814981f36d21d0f8b54b02811227f81ecc86162a5fa18140af0b1090e490c9e62109250829e83e5b462d21a610d328c3f067b833e80cb086c5069f014c66edc14940a4c0f9b43e2b4e70376b4fd60fc8c3db437281c900af08605033d016e2290411789c38483c22f8b17b2a4cc1221193e8b7a05bdcbcd82aa35a1a63587d9833a02a3c2a3686d946db233dc0cfc0698067d8363aa4655102a2741759193ed475460f0307c0c201bb50e2e0b274543804d5426a23dfd0fa287c9425d01318a884053e07b7227ec14ce10c609cd05d6464fb518d0c6a0c6e0dda87170593a2a1c026a21f051f4cadca02630e7c95fc8a522376a1c5ca8a31bb52a2187170593a2a1c026aa13515b9454422a281514442a60eef477703b9d1dccd387540f3530a95e4b2c82590854285c41001121ec9c7259e8d384118c846265adb4eac0912049a9c2305b97121040065d085d582002243d98bc4b3d04632118996b6849a081ab4788200a17591ffe096f025c012e40eac0eff03d003d380f508f5703d701048a83c8b6e2a100291c0b780f4766fc8e2408d9a1dc20c1205bc1e8f090f69fda6ed5181c06c54363236390d908cf7067d019f80d00068c034c01a980d520690067f94ff0a7da8a3e0292814981e76879c66768241911ec047c02482a7f414bc04d2428a050885974ffaa9fba2cba7fdc1351593b395aa7da85519c4d053a04c712508202404d442a4a1a610a5ca35a0cf453e7427d027e8a17084b20ee10c9f69e1a2bec969286e503a2139b90a980aa602590257c207687704bf701be10df28df7452394eb10b320f3b43710371c0dd0534827fa839980e180749079b213d58a6c04f64330216480b852f360f4ace1c03b8212ca73742cdc9754cbbc961d0b3796cb062e6768a14c4937414940a4c07854783b4e70376a49f3648401a692a36067e06d3ce6d8523d22982002b1fc487cd56c3b24291ca7428526240821b949692514b1fd552080f910cff53ce2fb183482b4ad65641b150d8c8d8e4364233dc19f4067e034001a300d3006a90348033fe74dc1001121ece1c423602368080c048c9dc10a47a4e7103ba1710f160793ce1c962606e18200a12211ffe5365443d021ec125c075503b003b3d0cf40b3e02dc139a03ddc1bb5157f0e8781d6e875869aa81d45096404fe0234a1bc51bcc86e2037281d1a94dc327d1ffe5353433a019e80cf00cee07a783edc1f9c06604747a1b940dc8326d03bd33870979d3dfe09108c9f696ab4c0ca65e8a57029601f54124e534729150775a90f4f7d9936a10d0096406e146e32a7250dc40dc7031f038d81bdc070507178c01109fc07ba699901f310a74098e1087a876832281918133c5716a5e80b3e298e01dd8a63e903b5ad0a37dd0dca06e803a494a6c1dceaa2502dc0a8a157f4a8940b702a288d6d040042eab48a9155c0559298813881166c46b947e3a1b9457f7424a2076b5a146fba1b940dd0073814e0320410e924e740637816e097521f12080085d544b3812d0096c0f3e297a03b7d09a48698434ca33dc19f406a806a752f385a3d2d6859f14b84a0ced2ea03d222cd8a0561e1644fd879aa5a4aafec0dca29c06408218f88b900f3a447da9ad881dad6851bee86e5037401ce05380c81043a4831bc9ce8b3a20964ad7e1ffe0f4f07db83f38a56e854505470546d4a0006d946db233dc0cfc0698067d836381ffe52ba0dda8c9b409aa84d44e2e01de991f0ce1c25e8cf7d87ff94aaca5663e7e0b140fff2958b4ab90dc89710a1930fff07cfb4aac64da077a670e4f7f87ff81b850dc88dcf694d2a7250dc406e50374018149a100e86074781ce41f1ece740c9d0738a1970fff037221b941d1e348d286483e7d0b70abfa121e8fff0292814981f3e8f8f648413894595844c5469b233f811f6068e0483349f508e4a65a0a4a052693e712839b61348d69390c9e47ff814981f1ec4c548090196118feb2ea1ffe4de61fbf05d5464f348a90c62063206330319c0bb00651065382cf80cf4514b03fb331dd969286e50372037ac0e4807381525149340b7036dc25c7317911a348d1b467b833e80cfc06840358035e80d84068a1a5151b782cc816e09bda36dc25c721a3119ee06a806bf0361ca4688551081db204153808df7437401d24a4482a3203e521f4911f643ce5add5140a89b1272d9020a9c0431611cc18b900a8703e92a21620153872913c9b1c697b3a5ea4424e9742ccd1418293120419ce8a7026a50859927bfa18b222f5483119ee068c034c1131511f61bb5448321b191b1c86c8467d019f80d0006a90348033fe676c33d80d8a1bb522fb4e988200a243d0baa8c9e47ff8306c0c1c0f2707ab01fa8175e0652032a1452c1fd4cc7765a4a1b940dc80deb06f781c180e48072e072f81ce0549451b542a8840ed0b70481054e0237dd18de063e037401d24546407d0447d811d46db804864346234691a368cf7067d019f80d500d7e06c381a101a9c06b006bd01b080d1435ba1ad6146dd0b3251bf4244829d80b82051945ad32e951574041821e885788200a3ffc171e49b042d9221380ad04b7d105f298a493105629a7e9462c1efcd1a502dc1272d711045e46731a6d9d19ee098e026882a381a8c28889c093866473321b8808ea074602dc1272d121cc2a9031601a310d1c8cf7067f01a801a8c06a8069b14641a294898e9771481054e02a8c80c7c4fe00fa104ea02c50e1996b600e664733a16900dc40dc7023a92e1c1bfe0dfa02dc1272d121c868c468da33dc0cfc0686068f01a28a2ba862c28af93f1d121e8488454b01494a286d16524d821241109c049902414bc482442251c14ec049862959244c3db41005107c11e2080284884463211896944087e022801ed913f6511b454b014946a4e082f423c0213892262a24115f0b369d330525152501f401f3cb4c925f1a546e7a0414940fa04f7d9eff0a87053b144a8121e850942390239c0920908068960d1f82eaa32791776063103190319c0a4c052503e5344903e9433e80d5327e60d4c8d4e467b833e80d500689943b05b8047d9237c971cc3ce651501a3114ec1956207105d5464f342e1177605de0318818c818cc0c67076b81e54a178077c672581fc9a1c88b2e235ca2cd8463a267f037281fd91bd6073803a2120415380aa525c332291c549445c80733216e00fa486e21b6e13a618e6087460346234690d1c8a87273a033dc19f40cfe03e5234780d500d4e069b133b4284d43300fec85a123de2afec0dca481054e02291c8b9005b803e92db709d30c5e4447d8346d19ee43ce433f01aa00a740a7603454a1d8523ce99a4082a8c94e041759193e86e146e7aa7250dc406e803228321c1d0c073902f4aa7bc3304c3e00fe48b6f87b508fb879d040042eab419ca0448556055702abc0ab00559075f01e240f440fa703f401010101e05d905db813f0a1360776587c01f890c120a47a1390cf70358816e42bb416e9cfdc1178a0d20fc76843a16848f78abfb03728291c0b70481054e0231bc70ccace64733211d40dc407c443a34e7483f12b3240c1205754358a1ac91acc86b454bda33dc19f4067e034001a181a3c0d2e036c81a100d2c0d4e0345035781b4e0d370a8d81189118c8c5f597e0291d97842bec166ccaf2080085d544b30259c096804b6075383bec0f3c07a103d49386561f00edf44fd140f40f488b3e23de21b949020a9c04523831bc0c7c04d2434c21a650d348cf7067d019f81a3c06a8036c835381b760d5e0a8d93a681e74b53059d105a123de2afec0dca0a4724082a70109a4c5c8034c234d91e748cf7067f0a19911f6068e04730906859b0291c09a48698434d233dc0cfc0d1e0345310f827e010050bacce4527ffa1568156c0ebf03c501fa8a0168b2e23de21b940e48500e459b816681ddcc0280fc90fc642bc21816713538990c0a500423de21b940e480578962105a0077722cec0fc8ce1232694fdb43aa01df81ead39ba9bf920ba0c120f47641f22d1c9c361dc2131c210f27f58135192104e25221081a6119ee069c943506050ddaa326d0d8a8d8f431f033dc19fc069806ad81a94131c053a05172134993a215269cce4ef5459711ef10dca06e406f581c900e704fca27e721d8961f01d429ce0b0f803b703bda73742cd80b324e7155feb20415380aa4a0637818f89e0404004200a32791ffe0a4727c921e480ca80fea62e40e1996a7c35b003e8239991cce88fb02dc01b881b8e04865b6e01d181bf4068c468d2346d9ce846e8467b833e80cfc07c8420c010801afc0d870342035380d1404750206215e16b58056825e192ea82002243d0baacf5a27be93dfd08d808da02370201c09144f5c468d233e80b702ce643580b0d917ac158a97a8ce28376b04004487a17550a8a0a8e03160546d4a0006d9436d236d919ee0cfa033f0341c0d1806980687033ec1b1c04d4426ab3d708c220906441b8103108500996045fa2efd093404bc974b040067a6090f82002243d9e94862c0a8da1b651b6c8cf7033f01a300d300cfb06c70717108d808da120d4f47078d9301a66bc1001121ec5c827a02236c0f08853a43cf4e26420021005121e8c9e431406ed50d8a86c646c721b2119ee0cfa033f01a000d0206880693034180d420690069d036d819fe4f16445f01148114e040c42482106008e2082f442f015e11574083b4268825dc135c2805248a8658820021005117ecf0a0417a21380818887f02200b4d1135c0a8709e30400420c02b1c0818857844c7823e80ad010b20800890f421d021d81d8ec5c8052383ad9117e88fb02dc01a2922bc121a0800890f6739139c59dd2843a043b01da0961c87504230a9e6c34441001121eced24236023680f240406024601db9148e26c70483211890d188d1b467b819f80d0c06c5036c8369c376a4e18939d0a479d8b090f464f215250a780a7a24f4212410cb0844502e0012790b502c1a9cd28ef6676093a647f54168457f647bc43729204153808c6f031f117200fa088fb02dc0e22036ce85450547016e08bc8b6dc024330f3919ee0d1a468da1a391a3c0d460354033e80cfc0cfe02802a1d91a9c068a069b133b491f0285a99dacd929392a1da0b7139da0b712e3a121ece1b13638231908c4b4e21a770546c9d069bb54362a363919ee067e068381a300d204b5b481a81269a4141001121eb56c2511927350d308699469b233dc19f40cfe034201a3a6f04db708bb12e3a0bacc5d2193f30f803b101e300fe00a479cd30c5e462fa30980c28b646980d389a151ed9ca0ae44e4d25904e4ba72a4dd4a72f86d9d0da4c2a71b4f054504efa1a810d428cf7067d01a300cf80d1f5ff94e4e09ab4a264a8da1b651b6c8cf7033f01a6222bd283e5dbc2cdc9c9205b90304c9cb83b401d410c1205ba9bf3090f464f2293c0a50075c03c303cfc0fa807dc271c03eb916de4bba939730f803ba33899376a86c54364233dc0d00068803460356c19fe0a4702a4a18b00b71207a148e05b8972905b893970d5b46af233dc0cfc0cf689c905d542ecb49e99340c9e857dcc77859b134ed96366ed69c1c3d1a0d18af6f9797069264f4a1a000db8546e13f52c7696b822be120e9a569bf1040042eaa259c1d4e0efb0304ce058487a2319206c7b9609f9380e08eb3806148e05ba7a43090e5a418508a5860efaa58e82cec7f7537e80b401dc2963a5fbe08bd056e0800890f4236023688f7c1dba0f1007a003eb01f650b4205bc98d70d5b46af233dc0cfc0cf6068dcb8e830e0c5b87ff937700ef48b3796630c2e42f61a30a5ada122409344b5c9361045e95fb0c9e42a4a29e80cb08615062d28a1c836432796b4e4942062fa3179205a061e26e4a40bc0cc84a01253d0c9e432c32411509536f19b8484b225e34dbe87ff83f7d0b344b239b710eef42dd39f387ff936d41fbecdb7257e877a859b82dbe48d412c80800cdb145b7b7c7a5ea0eefa6d6136a81ffe4d360fe94d5126d4327dd0aa92f861ffe4d9142a8015449a76077a66cb936750de286e207374a388235223599ae4ca3c437d260e1525439190e4886e2037281be01bcd35ca9ab00c9e47ff92f180ef4cd6c473721ce10dc406e5037881be89ae484fe04ff01ef90f6ac42124a10185818b48c3f1f2da53d00d32c9db432c233e80a620d3e091922868200a122108d488d6445b811689b3ca9288b8e8e46439221c950dc406e506e701d181bcc07451a46819391936aa3202dc0ae7808d488d6445ba9e787ff81550693886e5037d10578978c1dea0dc286e446e7a1b880dca06e8072303a181d1e073926a2a154669d43ffc93ee4d3a4293014941f1e8f9f447d811d40b71290e166d266a0bacaa4a1a468a93d4e4d34b8691a0a4726982154409f9349e09f84cab99c907464747a1b880dca0e46037201ce1a374291c1ffe4ce44293014941f1e8f9f66840b2b09a38c9082a3704004487ad6dc898a869a469b223ec0cfc0cfe06af01a38120c88e7023901031092084c9053b09e8d0a0a1526376a8c0e0362a1b191b1c86c8467b833e80cfc0680034601a601ab606a90348036d819fe151b26768241908f808f614fe8411909a48a5e028a854982002243d11ce047202062124109922638428304d2a51b8d2710dca0de6037d01c70980c0fff2669131200ef4b88203df216e1d0f4305853de857a54f8074582002243d0baa8fff02a282a382a36a500036ca1b691b6c8db7467b833e80cfc0cfe068381a300d30069e0687033ec1b1c0d3b0e2e0b2740f7c89af026a213551f3ec9dd07c7a4ef40ef4cbd125963184418af32060800890f42eaa3ffc0aa805511a4e21b940df4415e03bd2291c980c4bd125ea21514151c151b6596294000db286da46db236dd18ae0cf7067d019f819fc0d07034601a600d3c0d0e067d836381a7604d4426aa71708c2209af0483220dc08188996021402efd117ea2863db5048842550481a63892f8d1d740f0e03ea813f2635c3cf80f4c067a25f032d250aa2d5f209108c9f452392f8d149c0a56052b814b014b40fbb03f00249c0cf531760c58d386981c4c06260b930fd54948e6e439c21b880dca0e36261d130cc0aaacc4803bab311d09fc09fe0362b2d2d7cba1ec6979d2f521ffe0775427f027f8969687b162118a36dabbcd6650e4886e5038e130e50b70e2429866055542c512f500b703e670eeb04004487a14980a4a0f8743e6211d46b6e2cac2262a1a650d348d36467d019f819fc0d4e06af01a38120c847c047b010310920897a052f01525144e14220dc28dcf437101ba01c8c0739152502bd9158ed55e0aa20aa602590d2710eea86e5070d13015544a6ed697a24bd442a282a382a36a500036ca1b691b6cb4c92484033dc19f4067e07c3a1f310d1806980687033ec1b1c1c5c026a213550f7484c6025d1184409ea8906445d011c02ff69365143d067a25f0215465c4c1221193eb57b45bd017511ccc8734437101b940dc20e6e0392346e82dc0e878711119a20b33271e376a8a47544b0599966705d142aa05d083462a56868dc2cb8166d2e9a50481e3a166d20ee0b32cb026ade1262121e84890228cb97a1f2876e864f21ac52726359a330c91670d1106091f5d4ba81ddf053a13bf06d9436d236d919ee0cfa033f01a601a5e0d8e026aa135138324b7c132f09fa22bb047559cd078c07d749c89aad878e82002103108900428117f04bc04bbaa91834c21a6919ee067e03560357941cc33d9507a19f2089022fe0964287264db06c54364233dc0d00068c067f81001090cad35121d0475047d89079a4e21b95ad0c10050910b471056d8d5c9648cb00f43230216812ac1202084015e2080085d5442b826580aea8bde177f4b2945238182409d44b1f4369236991b4e86d5467b833e80cfc0680069701a580d340d176afb0a470304816e48fc845e44577a33dc24c40cf69263084f120d040065a9090f83a321d250dc406e80733037dc2076e19a09208448425201064483416e63d9c12210df52cfe0f740f7b1ad0b55887f7212210cf40c9a474321d110dc406e5037c01cd06b4240fe0a8a0a8e05478546d4a000db6436e219f80d000cfb93250a476a33310d121f0609259602dbc9234c84893150675033b02a3e4ae41755193c85dc060d0306c333c3dfa1ffe0ff707fd4b1d8304cb0e82eaad58864f52669330c86c546c721b2119ee067e034001a200d200cff622b415b1def415b0eeb06091f8d415b1df50768076baf9682eb2327d0c600634031a818d818dc0f5a03f601784178e065a257e03f990c1205b987cb0488654db2b8d1c8c8724437101b940dec06f8072f037980e684aec253621261154e9f0e08028488424892a7110be40244467a2a9c094217520910867a256321244959e4ad3454b8154009fc4ad7437103a194a441bd80e080e2e1c938480880f21b941bde0e5f95390401440d129e0958e101e437281b901c7f29560aa0a5220910cab944ab0255c174e8734439aa1b941b9c074406f3811a90aa0326a08028488424c21be10df286fa43710371c0dca0dde037881cc01ccc0dee037202e9d0ba8caa0440d010c810be402442bca233d13fd2a52080284814417a2d9e51f4d5c8240d29b509f40aa7054b81540148e4a9195270585113f294854370e86a546a1c951b9c074552914a79422492a090c0a4a3f42bd21d110dca0de6039a0d6e4467ca5211d0c8744437101b941c5c0734051d0d9cd7b84a52108028e864743a1d110dc40dc7037281b841c7c07342525882f833d4a5a8244239191c8e872443710371c0dca06f80398837980e6804984235223597448895a044b017142e8c40790dca0e5f03a21292187e41005105eca4e0235223590860044c53b90de746e701cd40ba88b8605679289851f128fc0b7004fc1ab93884824221a3119ee06c58aa10605192f0579456385c58200a2bd90af488466ae72a4a8b8f05d64370a373d539286e20374039180e722a4a057b215e9158c06020bd30a5e023902419690614266b4f278642a6c99a58f74a060bab053a04c7015250a60052e45f349f99361061622188c5f864f226380a74054965088196150908c3f08e60c5a8809014c5299410010baa85fa05fb826585304297b02baa20e8206433d95304a40b467b817e8849417550d30869a467b819f80d8a0da709780bbf8264811f14d6c19e8167d27c614ce11106a612c9d150e07c2a35cacdf00dca0724039c44c194e0a1b940dc927429322327a121e8c9e4543814f014f4049059330658862fa40b4184c061454250400554985d5834c21a6919ee067e034e01a800d8a06d906d3910713d54141028041c90520f1372210422be09a8c8f809ab067a229048f38543c874a4cd483ca4d612604080085d562e801189114c04541a59926c119ee06d2062f2a545187606da436e22efd19f4068017e5034380d25266e08008cf603430347a4cdc10010cec151b54fa917400db286da436e233dc19f406800344034380d2404624453011508d9610325f62483b4a8da1b650db88cf7034001a200d24c4561a3c8692564b033dc0d0006d2036e29358290497a85479255c2a3686d946db233dc0cfc0cfb92f90688468ba33dc0d0006d5903f06880358c95e8200217556a702fe557be925790d6286b246b321ad152f68cf7067d019f80d000d2e036281a581b4e0d37062fb2581175c0bdb04d3a10a04cbc17554d62a75615dec90215dd0c9e53638d5e40cb0b4e269dd04004487a245c90388fae457d8b55892744940467b833d891fec931434d234dd0cfc0680034501ad0118c883615df0d5b620f8d5e868381a200d3006b104632a73022448d1c92628cf6467b81a600d6204d54577212f24074100191fe840c434d234dd0cfc0680034501ad13e9c1755193c8c1a060d81e481dec8c5b46d3a1b550cfc068006b30345c53322bbe22e42fb853638d38869dc546e0a6445f625d6357a113d241a131c04d4434c21a6919ee067e034e01a801abc09ae6b5506d956550db685c3014d84a3436d90cfcb562080088c66374846282002135509a8c8f84345219f81accb536080088c65ab70462867b835f82d8c1001193cc876451f0154091ac8cae03ca81df113f40525029301f490f94b869246f8d64908188d364a2246c5867b233ed41948cf7033f023d80d18069020af9038827e12295165c46b9437281c480e30090f64629232d123cf7fa91920774911348c7429347d6a1cf0e242333c1755193c8c1b0307032bc0f240f5605d7817681dec8b3607f52e1991ccc8736437101ba0873c0746071d84bc10a8a43930292814981efc87d043e42e1a4420841a31b6087b682eaa327991368c1a060d81e481dec8c5b4369247f2412c1001121e8c9e6445a14a00a5207860292814981f2e8f865adb8e1a40818847c0264a7a39eff122140a4a05260773b0598773521ec909e45e4641d833dc19ec06c5036c92094210519a2909e45e4467b833d8904b207e90248b2e90d9090f464f2152514ec0a770248219610b80a87e90d089fa03be03bda41641001121ec860423602368123c079203caac4b864f32164909a8cae03be2291c8e84a7b20baa8c9e460d0306c1dec8c5b4369233dc19ec0a47904b151b48fcc5e4a416a2a3c90828b3e059dc81c867b233fd19ee0680035881b480d90a7ae9058c7b3241dc83c87a3a16843d2c2cf8cc6432795f624830467b81a200da43115462fa1a49592c061423bd0d1e036cc5e7859f0f47a41402cf816760eef5c338778859d82cf89039206a1b4e86d5433f01a001a360d17903d357118bd04866400090e87d72c3903ec5179119ee0cf6068f01b642a3645e722f407eea2e29202a3e241ce00e88b0de0baa8bbf584022fdc849c243d193c8a4f029481e180fa807dc07df01dd113f51ff2080088c642312106495951f541f5c8b371c3381f6157f63558437281d10148e2d5623eeb1f9015de8aee493111f9c0baaa9b945f702afc5dfc1920219885ea603506b146b3a1ad119ee0cfe0340033d9f43c17590c9c8c9b5577a19140bd2863c23e88f8682442291c8f9a86e58d710475048721a3122cf17da0e70074415250193918de2aef5a9803e1908eb0f3e8f7a879203ca81db913f40a477bfd0b3760250a478f43071c039a0433d174e8488464fac4b1223a8ce6503f04004487a2cdc5fca917817be8b11433c288c64244840d409343e120483a213c081888af5506067c82eaa32798e44863103190319818ce065607ed01760176c0651065381df113f4040061cf11d080fecabfb1a3b8d5610dca0deb039201d108ecc07f2459b9179119ee0cf6068f0367c8ee6040c6362b1da81a348d1b462da33e80cfc0d9b03450d2886174243d24c4117c48d422bbd09480d664248219f94add1b15537a0d1b48ab115d95250a70157fa864e639d215148e98859914158d4f870cc8e664733a1b881b8e074606fd0a8c88dd087d2420c10f4042080a76024329615f32c10018bc88c5e467b833d81b3e4732020631b15537a456e166c45e4467b833d81a3c45d8188aa7b9987f4afec6ab0aa4a0372837ac0e8829c06398064e8931011d16734a0ac6a7c386647332399d0dc40dc703a3037e8546446e843e92106042090f3a0baa8c9e636623068183607ea05d7817681dec89fa237781fc1873c12f0462da15148d728b36037283fa9463a23d0133f8d2711bd60712038c01ce00e8829c054158d4f870ccaa4a0327239991cce86e206e381d181bf42a32237421f41083021041b501068c1efc87b644fdb6c1859b8316d1b4ea7eb433f049893f6420d97f5c1005091085d6464fa20bd15bc085a02bc22b180bd28bff0321016590b288660561e02e5c160e0668063b8126108f0251a1a3c8690467b819f80d30b29a166ebee209f91aee121e8490443f840d5117e8599115f04004487a2439090c884f02150de3509a8849a2331869aa33a83bba35b412210df407345a7f38901d0f010010baa87726350ad2ac70d246a70243283280d1c840c467f034d950d410015560842a1bc6a135108e4787e08008ee65be3017558d228cf6433e2832919ee0cfa047d01a540d300d2f026ab186826a410010baac4630206223e8090c8d1a43472de1819f40cfe10a981dc50d2c0d3606b38299c09aa84d4564e8130110ae0ee745ef014f80aec055551e80eefa1cf0e2408cce35791a71117916ad82ee81a8c833dc69dc0cf622f39181a330c1664166c46061d0f4661833f01a2845fc1001121e85d5464f318a90d188d1a468da1a3919ee0cfa033f033f819ec0686069701b141b3e0684034b0366c0d140d5e069b0b27409aa84d46308918e10804041a0923025dc132e88bf42fd022bd18b4894e0617219902a4c10010baa8c9e5bc30103109808996021402f6c117e8c5a42242188519bc93d2080085d54487212198c308cf6433e233dc19f40695034c034bc09aa84d4441b810a8420837a6747b0400587f21a690cfc068a2305811d22a2c1001121e842a020621068618422fe0800890f424d011c4256422fe0800890f5a55915388bec090e4243211c811ce378d02062420119ec84a40252833dd279c1a310d1c8cf7067f033d9adc41005103e082603f22d5610dca06ee0392010da2e6cb1157fb43279622aaf7f32f504004487a1a200d1808c6423122439090c849a020c8213c094842020d188d1b467b819f81a3c068a622b063c063bad3782cc8115422de118a080285d642ad02ad80af23f1a65a4e19a15ecc4c80af5040142eb220b812dc096f025c012e40efc0f3f07ab03d6c103c041203b8227e8148e453422ca22a5c0a9c389022d5ae8788a9c0f3644fd879983ce29e818b420f365a9c2e1ed166c047003d2ad6f050f413a84adeb4e2459b114a80f4a8f3b45cb822ec70ccc1a34733211e4858ce2408ac445865a558e8788aa00f36479da14f80aaa8e3643710385c52a85fee0f38c56b429c915f81e6cb87b4238114d450f4243d0a80053e02a08972d1e76b12c424c8b2b00dca22f9424821c54099208f60ae12832808e044637103048842aaa4abc4f408e374ae1212441b8e0dea11df054a22a201e716956454e03cca14d8223a86e5038c115401e768a37423c812194194068e48ac2a1c96560d6de0b1c25d809aa92b152df81a6111ce0cf71bc3033d97fe4de342064327d0a6a0a6703ccad389166c07a55c332d3f41ccc86e203a3019817c6c8c4709ed31dc0e2b0436437721b946ab007a5459b0bec46ad826c7622b42a969090b3603d2ae1996ab08e66437281b880e2a071803a31d638200a175908bc43e52280a25bc0970077e079f83d581eb60f4745a38291c09f838902286213f81e6cb8b871c945074292814981e76c1660f393a1e079b314090a7c2afe1e77045c716f090f627d224780f2407950523813f1eff410050bacc40e227522ad8156e07d403f50b4b4148e04fc1c48113b0716513ae09fc3a1e1eef44b3451f0154089748b47221244e2836281a6964eca705520e06e5037201c908996040142442327d657aa98445cb82e580cc08b87024c21be10dc40dde03788235908d4a9246b2b04015f0a3104dc03c10050bac856e57d304d4426aa13240994a7f6080285d65c42aa9280adc0ade16178af687d701fc009f80525029301f3982cc1f1a148e04fc222ab11581f5c07f0222f81ef109fc3890020024a0c61643108422e01b940e0c0718223b9118c891e8698469b233dc19fc0d1e034701219121c847921ec81f3911ec047c1516211c42064100509a8ac9d026301f390a7c43d95c52a216c0dc4082f437c037fc1c2e0746074d8e709089404f860bd211a5188e2d0e148fc1f48487a33d919f6a0ca467b819f808f2068c034c0356c0d2043d9026a21f390a2a090e447b01525126ca8b26dbcde9a0d8a8cf7034601a6187f4e8792a3686d946db233dc0cfc0698067d83638e2e42d1d5afd114188a4c4361f5d3890621b07f0a21a213f813fc444b61cf12f0a22322cb8888e3a1e887132811f5d090f464f310e5149e052a048b8246c194c065503dca1ec18842139a6b214437221b07bca21aa2d1d940cd5e07b3cc3e01f5c07f088612c795b9b048849418a611172e0b9609dd8e5ad5a5404985d0f0a79858ae1ef26164c9b60d74c41f1aed06d246d3a33dc0cfc0cf66b4705d5464f218580c280c2604d701961177e84c8500b0b8602c28225822a035740af305d5464f218c40c640c6607ed01fc9168e310c451f0154009f9100611f616c20a4a052603e921f2987a007c061f9ac9b5252085c6047d816c108ea12e81afd1020548701b94174e85d4439201ce00b8c0b7e1c42a11d40ad00b5654ff8b5e82eaa32790ae443cb4318818c818cc0cae076b81e561ed42d19aac4291dd19411700a7c1e1d1c52aa6e50dc40c87168a120d842f082f829d43cc9a4a850982432c304517c2639115c1755193c8fff21bc2183018340c1b0307032bc0ed0076a03c903c9c1eac0fbb03f501fe00ffc0baf02ed019480ca80ff74259013f08732204707bf2291c0800867a21d18316d0da48da7467b819f819ec0d1b06b32de08597016687a360fea5effbdf683692369d19ee067e067b3892827510de50a8a0a8e054790dfa1c7414940fa0898e026a2800c4efd0e190b30059a07f52dcd513fc07b65b8ab6e1862da1b491b4e8cf7033f080c50d340d6653990b2e062da1b4919ee1b4740630a4723f10fff20ad81ff01ff60ece076781e400f2207a807db03edc1f9e0fef027e10ba509fc09fe2172a1ef90f6a8afb21b022a3c7ce0546e7ce2854402a310a6c0a40052221a4a1b650db48db6467b833e80cfc0698034f01b480d420d8e2177a309c09782286483f0c5aa17e10c40864a433721a1a263e09341755134e8698467b81a800d8a0d97083602efd18b489df611612bf8200225dc09a0040c619521b1937248cfa035090cac18b4856c82670c4f589305d5483602efd18b48ada8283040042eaa1b491b4e8cf7033f01a800d8a069a083602efd099009a742792277d12ee09b702062c20008ac40fb248105d545d70309c09780abf093c30bf91b4c8da74970a33e80cfc0d3e034d08a19134e89d604c7c0bf9ef23045c62d433d90cf88cff467b833e80d000698036481b480d4206c82177a2afdef24175520d80bbf462d213205892269e84e642a22172228fa0b5c3ffe14ec3ffc148e38901c338bee10fe88b2e216a0da6183e8ba1e07ff81ef908b841b420d007b5820021005121e8fff02a6105790df086f9437d237d90dc40dc70372837380de2070c037201c20743c07be422e011a11134089603daa1360105e84f5442701330098c0f9f426a2b2b0834688f6034c234d909208cf7067f033d80d1ca1de1ab68d5e467b819f819ec0d1e068daffc87ff82a6c153c054a214e0e19c3fa4291e14cc16605f9105660b3c3eb502442327d1ffe38901b4c21bc50dc406f807070e8780f7cc279022e106800cc087b55ce1214d414de04c607c7a126109a8897604a3834d94b7e0cfe082321a3a0afc3ffc0f7c845c06238d669834013621ffe386703fa309b4828e1efa131c1352148e04004200a17591ffe045c02cf108b50a980a9e0233105790df086f9437d237d91beeb89003710371c0dca0dce037401c240e180738038401d24846484d8611e813a50974083f026aa4ac5730886984427010b819ee04f8467b03118081885e94473813087c7c1759193e8fff030c818600cc085e94623813e113342afe1f3f0401427aa10b8730884186f77416b84570ad753010fff1c48106800f6ac1b420e18100509108c9f47ff908091c2e870c470d2386d0dc40dc70372837380de20e36038883a380e3007020234ad234083c044c02aaae6110930885b0217012b917340660557f014d41f3e8502146f040160f6907d008d2841e1cc2210b8738004f542aaa1361691a870846e707488378a379d0dc40dce03a3038e8691a1556080285d6464fb075008d286f1437921b881b8e0e0e073701d1873848728026c010b813deb98446230311c084005e94330230bc19ac162608028c9f47ff821f8083c39844217013d509f084d6026c2311c788e070847c7a37380a6ae87e080286f8437ca37d90dc40dc706e701bc40e1807080234a1360083c04f5421739848487a3ffc0a72053e07cfab2b0834688f60248214c00a928d5b46af233dc0cfc0cf6034d2dda9065012193c3cb76a08028488464fa226808d286f143792379d0dc40dc706e701be01bfe0704070b81d181d360dfa070381c280e500e96071d105e90a940a9a02a0015040930866042e20186419ae89465cd5813a5108e050e098b0488464fad2340aaa85360537012610cc08b9a0623812b919ce84f8540b028d949cc3ffc0a4a052607cfa3e3d595835b71a558b2751a6c8cfe03472ffc8239090e8244212c012bc1262096405a082ad4038457721631b3cd050c828a3def1cf981f901e3607d907f583f9c0fb00764027e1051909fc0f7a4523bf4a8523b68b83a90e7cc3c742bec148f008a0baa8c9e430a826dc13be86a14351233e80cfc06c6036d01b30177ea9800cb10c3f030f041b1406286c6467b833e80d620d0602bb3044508fc045608590c9e6091230fc0c3d047e81da8ad71e9dc0bfa0412f4ec157e0c27208b8afb50c7040490cb106ca46cb233e80cfc0699069fc0458487a3ffc157e126e4836280c50c2a06c646c7233dc19f4067e06dd035fc0d8806d8034802e3c0c82049045af22dfe025c10010d400d7e06c381b141b2e203142792b5190bf8884f063f0b0d50b4b01b6080085d560639035c0aec86b1435921ad152f68cf7067d01a0025c20cf6036c81b281a6e040c5ef2025dc177e84c8134f040042eaa2afc0ac00bbf42062132019ec867c467b833e80d3006d203508269d5892316a080086c54364233dc0d0006b1067f8667c2bb41001121e8c9e6053a2afc184e0c5a495ca1b491b4c8cf7067d033d81a3c06d903650103157da8444020c818e00920865845c74078820021755193c8bbf4362a1b191b1c86c84dc9233dc19f4067e034002b980d0206bc036081b480dac0dbf0348036d819fe0c5a4206218540cb0863a2044211d8088820ee121e8fff024821704171c40390b53061e0937241b17a7606c5467b81a600d3c09a744eb25b88200231690da48da7467b819f819ec0d6602062679d0ac1012a08008c9e47ff901610c2a0658436ca1b691b6c8cf7067d019f80d300d7f0362033ec171e040c42d92263c5154269e193c8c5a43692369925c28cf7067d035f81b0e06d906dd8b0d50cb085a60ccd404325c306d9467b81a600d3c09a744eb2286864f231690da48da6467b833e80db20dbe0915219610b5c337e6cf6bf8e6ab0b5b01a9f0e1990dca0e664733a37bc1c7e074403710371c0e8c0e9b073dbf098200a1759156c0ab77c210401442f91468487aff450872091f03a901d501d740ebf03b281da40ed804fc2006af49d173e0b9e054d02a7c19de06791f50bfd39aac2d1dc6b6006e506f7838fc0e88067a1c332d4f81ccc8e67439aa1b881b8e0dce070701d181d360dfa0385039ec1bce040142442ff887c08bdf80757a136477b688c7042d022dc105e84984210020f8107e0b861f0a825197d0ad22a08028488454b815380aa009fe1007af85c7c6a3e21444b01130105e8498447f120d85538fa9c803410050910bfa01fb7a235c092a0496078781e501e5e040e0208819e9fe141e051134fe8a7f62889a03c0a27dc7bba3fae1aada1b940ddc086e1c0d8fecc1e0c845c1fc5846a9f380546dc724fe947f5484fa027f03c197ce0151b7f49355b437281bb810dc3f8b11ad04fc7bbb381b71c904fc7cef045c1fc584698200a1221082a087a043d810f8125c092f075303aec1dac0edb040d81040716a3f85427d013f80eb0be700a8db9cb8378a379d0dc40dce03a301cd54124327d08d286f143792379d0dc40dc706e701c801cac0746071f01ca00e6a387542eb2a091172c0b2742caa180016ec15c609f8040142442327d7e768b7a05bd816f81e3c0f4e03ed01f980ff20cb6032e019e8174c8e664733a1cd50dc40dc706e701b841cac0e7f0394039ec1bce3f481f56afd281ef6845c0593a11a510bc4b3e7ce0151b743d05d64312813f813fc3f400587216210be830da08028625044b0119070f420be121e8c9e5f3c229380a500529029501e181e7e07d407dd03efc12363ed242c5019e87bba3e681c332b17c6a7c355847332399d0e6a8736437281b881b8e0dce0374037bc0e300e3f03970397c0e82074403a303a6c1bf40728073d83a581bce0e3b1f6e8fc21152e09fe1f0bbe35864faf7e00f7285a41f1287d747ddc854a1f7b219647db03d8155f321318190e051c464d2143150a41005193ead1203302483522ee885b044b39848200a327d0aaabe840417a217810b4046954fc021f81134066043d82f85c0b8419741e238f8682a8014947bf00f9750f387b982eb21724190c05b5464da17f94dccfae5154e0a9702a70154013fc040142442f7747cd038665aac2d6c01ccc8e67439aa1b940dc40dc706e701d101bf40e7b06f38f85df404f8107d4e10061eeea824824421d190e9292d7437101ba00de20df76ffd0e66439aa1b881b9c06e106f3be8883a321d250dc406e80378837ddefbc100509108c9f433021d191d1c874943710371c0dd006fc0380037dc7d1c3984422d0216c716a84ae23ab0401424422258107c38b544a3100b9eef84018347034dd87f42a6df0bc1005112c083e090110dd9f10a22580898082f4906a126111fc08ff57cd3dfe728b05d542cc0bf205f960aee56ab2f979f3221b651b6c8cf7033f01a600d620d8e1c3891819aa28488827f0e8783dd4787826a4546c7c9011815ef6819f81b4e3e57467b81a6009a884d5483e01321e9dc10010baa8c9e467b0365c0818898f1ef3215b0157e0bbf4836031690bf88615516705d542b0025dc09aa8698434ca1a691a6e8cf7067d019f80d0006c503650369c0d683de40cc385769d0f0f368200a327d119c04651f128d2190b840b86161e01981241a91b5042d8a6e5190c0c870905040142eb21080542c2b3a080284884467a22dc08b404984417a2e18128c84246915108608aa10cc829b04e5846b24b69c03c10017c1e17567106f82a0b302fc81cd48bf2c5f302bba0910b5b01a9f01261116e0b97164f0e66439aa1b881b9c0de774513df870cd04004487a11b011b4046e02452c36822e3afb8926848882442caf56d30a98445c301bc5172e44a65f2c859a1d8f04004362a1b2119ee0680034c033fc8bf441f10ad849be193c8c2715f6a31690c70472a08d4a83511ad090f464f2f49d149c05280294814a80eb80786078781e781e7e0fa703ea01f680fb80fba07df03efc12360fae45bb016287b7884fe13d121ee53eba3d8142640263c7a76127b7b0b04015c3381f617ae8bb4303dca7d7443ce0f9742928f605098c04c804c78f61519ee0695034c01ac409aa84ba14fe8f4ec1f0c87b0444d0299c23b80469445b8116873088418041f01080098090bf5beb817a8157e0c96063b819246d3e8576430e015a07b1086e2071b0155574444b220bac8e6e073b39038200233d808188474121d04d4434c234dd19ee0680034301a801afc0d87035a049c911f43603090b040154628b1d06d3086f14379237991bce86e206e381b941b9c06e1037601bd80df0070407070385c0e200e2e038d01c801cac0e6e074d81ba81bf4070a038c838f80e500e9603a2038e874fa3abd03dca13643eba3d470417ae5010a4a21e71f2f084e1e9ba33dc0d3004d5426a212e8099029fd07c32f4ec6d441ec2080085d544bb812f0813410010bac8cf6034301a80081888ae0939211d024d4898e0483a17a81f2e8479099d85e98200217557a368967075383bec121eb0e64958a1a611a6c88e635e105d5464f2f3f10bb80bba0306030681836060e03b401e481e4e0fbb03f501fe0175e05da032901fc10b143d0310238da2d15f6dcd609d43cfd42cd047e10a8a37156d41388818b704004487ae8ed0814043a043b021dc0ea40754075d03afc0eca0769076b81db0100c040517cb21d890b340ec75e21a2a5c0a9c0550027f027f84f528eaf5007af11c0eb2bc6f1e5f8135509a884ba026302dd878943cbd446702439090c8470023c8f315170c0946437e237ed0dc406e5071701c54a8fc4835264086e203728389c0e30547e0d30bc6d0d33040142442f2b91ccc87354371037380dc206f806f38233d112c044c0417af1ec24c41005193ebc8c437c21be50df48df743710371c0dca06e8037881bd01c0c0e2703a50395c0dc807490467a2258089808ef0417a4d7908643b9205d322e580cc099744667030bc0988144608028488464faf1a1173605c205c30126178e286e203788233d112c3c7b0417af1e82bd61b9211fc4d7a0802882f46e32371c0e420e5703a70ee49236a15c6241a8479090d068c468d233dc19f428d2469f014c55f5412210bac8c9f45d322e58172e1fb0424c21130119e86f1437921b881b8e06ec073701d181bf40e96033024c71267206610238017a551a4933b467b811e40d18241e08ca08b7022d27a08297025d809aa985809c3040142442e95475c8bb430757a2dd877e088b7022d0231c7308883e02100f0811ccc8e6743710371c0df00dfa039401261170c0946429b014d00b128a5b075721d650c2209c744bb048e869f4122178288b9b058f82c391c9e872a4371037380df00746037f297482442327d174c85c205c301261218686f946fba1b941b8e06e806f781c600e9c074902408198177e83bfe026a2800ddfcc1318131c0eb642928321c28f4277909e0853a030e0536c75b414e414fe0eb644c720058200a122177b63bc143a323a390e9286e206e381ba00de20e5706fb811a5112c044c1cc22126110bc0b971dc90ba68200a12211ccc87354371037380df00e5606f3811a5112c044c1cc22126110bc085b05cb81659241a861c029c829f851da8eb6435022638849c1221193ebbb4437101be076aa8b9b02e102e180cc08498433601509dc1c1005193e86f1037a0389c08d2889602260226811de398447572217810b63b90437ca371c1cae3b9205d322e580cc086611469233dc0d3004d5426a212e812ec098e03acaa1e80a6aa80e17360584164f0488464faed5509308b9b02e101610164e86604396215081b9c0702095d040142eaa17590dc206f6038201c401c5c0720072b039b81d36120d48da8216c0bd2857104cf020bd090485ea02cb222580a4a0c87030e011a50a38a92e42812296c14ce0eae5daea33dc0d4006c5146984f0864f21a600d3c04d5426a2afa8099028b20cb10488464fa2e99172c0b970330212610cc2044c1469211a519ee06f243460371c1bf4131c4238090e822e0ebec767e86e276090401424421bc41c9e074a0234a22580898089a1cc222178085c3b29474721d210e928dc706e701ba00e18070806fbb7fb824421759193ebb0f05d322e58172e0660424c21be50df48df646e381b941b9c070c039c01c2009b009ee427aa2c78188c054a02f4a46a9bf9c327d173605c202c201981164e854106238396909f086e80e1d06f807070385c0e400e56073701d181d363af675e707355bfc23738112c0de708d30488464fa2e6db9f41221174c8b97024c2113008d286f246f32371c0dca0dfa071f01ca01d2c074474e328c5163a0da610de286f246f32379d0dc40dc70372837380dc206ec037b01be00e080e0e070b81c401c5c071a0390039581cdc0e9b0375037e80e140719071f01ca01d2c0744071d0eaf474fa0eaf426c82dd9d58c1005091088b7022d0da580930882f45c30e404128c842408eb0ba6824421759193eba9605d322e58172e0660424c2198414de044c04a32a34973560470067b817a50d1804854200a11e411f60eb6429284cec728020be0802848842eb2327d173605c205c3019810930854208da8486d0bd285ea1d40820bd11fc0eb6429d02638212649aa0802881a1ca0a149424141221193e845c1d38a2e6c0b840b860330212610a8411b508c7121b8200a12210bac8c9f45d322e58172e0660424c229bc089809465cd5817a5188c3a5f02c4a109056741759193e8cce030c81360735a89ef45ff03018152c19320baa854505470546d0c520c57036ca1b6919ee0cfa034601a540d30069e069781a84138e04f104872121909aa84d4423a823ec09808bae132f05d5464f2e875177606310319031980f2a07f242002db707454040c447d015b00b62aac51afd047402b02ce6823522359112c044c0200aa46824441bc41c9e0e666f9b07480cc1380f71c904004487a327916ec3a01440b811b011b4046e0245012300f188907562421a311a34859802cd033dc19f40d7e06c3835e8586a8ae602d5248a9198c2d5e080085d55cf8a2ab8155e07e24487a15d90d628d67467b833f81a3c068e5221059a6153053e0a39040142442327d73a239cd45bd02dec0b7c0f1f07a701f981fbc8ba65b6e07bb873620e664733a662d0dc40dc702cd01b840e500fe75ce4221380ad8082f42bb2225815742c3a08008faf5b6e0d9c9ce54e719728a1fc670eee6de739084026f7704005c0d840c9c5c0e6dc6ce437bb73730e0e070bb5bb871b238e90dc40dce07070385c1bcee1461fcc0fc6736704fe04ff0d9c86f767f2e734eb9021e350d67467f01a38fafc40a8346438381c2ea83e23540c2f0b13059817e437379cd2ae4087a3c100108028488464fae5cc6d1636721b6e01031109c396c1cb5ae3900f78845c029f0e60d7308841e0234a1bc51bce86e206e701be00e4c0e5603a3038e80e6a0afa146e8e5d82aac4b98200c1221193ea8c5163a011a9522c86f1437101be00e4c0e56057d0a3740cc08a6f066b127d82002e4086ce436dc02062213872d48525157f07ce9cb40e3903de4117055fc07ce429f0e5815180b7f8444b38fe8200ae56d71fc88961c31882f9b4c2b1d0516c28da5c6001bc50de48de7437281b881b8e0dce06f781c880e700e0e070b839581d360dfa0394038e9ca24d9c9be44e41509028b97234104d90200a1759193e881a044b0e449724c05555c82ae404090288b705cb82e990b8406604643846d40bd2856508c30460c084c8538450b8267828e41005091085d6464fa29f814fe0498424081981170c131c4477010900a0412264667030bc0bd286451502064c824421208720a854a1c8481261525c8b9702e10ba6824421244170c16ed150d05555c80920d830205e99c65b7c8824422e18127e4c7208028c9f4234a1bc50de48de743710371c1b9c06e1037c01d180e500e3a039a8155571ce842008bb81981188e0c8705cb28758200a20bd10b6e13a121e85d548c0a7d740cfc069006af0369c090c890e447b8bfd509208cf6467fa24d819ee068002a4a1a600d9004d4426aa132013b4a2ae2a3686d946db21b7119ee067e034001a3019f61166434935bd8370a1b910dc406e503788a36811ac889a3f9737c6080104f5486238a5855384019602211a608b82afe07cda14940a7c04885c52a1b880df00e56146e82c9d5a28410e091086f1071b0399808d2855542ea22e9d094229e6208723d0157f01e150a7c055545338e1a4783c39b92d5e2b3e1a36069a61fd151b436ca36d919ee067e034601a6019f6c3fa1b4e867e068d9f5f82de2beb8292abe6822610fd827f2857848721a310d1c8cf7067f033d9bdec7d7448741655164e85700c4937791b6f21508330217080b10b810161d040042eaa491809aa84d445dfa20e817ee15da11ce097a2563059a61c5048842ea2a0ada9fc1221193e86e1437221b880dca06f1037d0383c1d1e046957c00113009b004985652a2e5c188ea48608d284f5444d04d882442e0f0174c8b97024c2113008d286f1437921b881b8e0e0e073701d181bd40dfa071f03a59c16c1221170c0b9b024c24835264084ae437101b940e0086f1038c0371c08d28e8e265f048842eb2327d174c8b9705cb012610cc0844c098e229bc08f08c77099c845480bd28ace026c37e782eaa11d00ac0090e4347233f83ddc0d3606b3815d915aeabc2185e2b3a0800890f4fae81219121c88f7041b811c5a5a412210ba8925d473321cd50dc40dce037c0379c08d488d6422c11d5826c012610a8013d608028e665bf921b8810b641e6185e161a09108e66439aa1b881b9c06f806f3811a50898049842a0120d84cd81130170c04694378a1bc91bce86e206e3837381c2e0728039a827b927828b1e174d04884370a1b910dc406e503788393c1ccc06fa024c21130170c13c14234a2c7c5d3410016f768402023a024390d18868e467b833f819ec06c515a9234d964ec10016f4c1f5f4346234690d1c8cf7067d033f819ec06c5034b034d81ace040c426aa135154380857026022afc2bb41001121eb78604872121911cc21041bc68ad4908189080467b833fd094a069806ad81b480d000549426aa1b20137c0531025e0b64462d41001121e842a023d01351092099560d31040042eaa1a310d1c8cf7067f033d80d8a0d3602062135509a884bc552104004487a1755193c8402023a01580121c92750346234691a36868e467b833e80cfc0cfe0343034780d3806a0036281a080d080d3e06ab835e81abc0d6702bb2dd14135c374705dfadd340920888f029e020ed0a9285ee04bf829990cca2d6a121e848904570a34916fe063816b505d542fc92d982eaa2b5c38008bbf42980111012fc4022170c05c2024c219810a8011b508c7120d82cc02b5857741755193c8c1a060d818381eac07fe05d7817680ca40654027e0da550ce8054505470db090b30090f5b80adc5440629181467b819f80d180698068781a88090c907c090084f182002243d1ffe0402023a015805560090e43462346919ee0cfa0343049a91af406c206d7022b90c74048934570400464fa3df908b836e203db2226808d286f143792379d0dc40dc706e701c401c5c07460385038e86d828402023a0aac0256287c8425d0149814ce05554274a150541b4db780800b6db1b6e040c823a025dc958cab1467b41001121e8fff0201023e80ad820ca024321a311a34868e467b833e819fc0d7e06c3836bc0d080d3e069b0271d5bb4088e4320812249754d71062dcdab511f40486468d21a3919f40cfe034b034d809aa84d442602131809920a0703e8214080a4a053e1480051c82002aac008188cf6433e2832919ee0cfa1082094ed1a5e265e11340a6709cb2ac54063040142280116809e2882f43512106095d4235908d4845a516d04004487a31690da48da7467b819f819ec0d1e068db6669b44a166980743fa80f4a0fee027e019e86cc886f8437d21b880dca06f103720d9e06cba11aa15dc8b1602b529a68200ad8556cba084e1980846985bb104082002243d2a3686d946db21b7119ee067e034001a3019f6069204872d718243410056c3884fc1b1da10786cae04695b0aa7bb811f40486422e071887bd4327d0de28de74371037380e4c0e5603a3038e815f436154f770abf811f40f9e5065012190a4a068e4e31033f81ef48d36022e014f8543828dd1b108555864fad8810de286e20393039580e8c0afa1b0aa7bb855fc08fa07cf28328090c852503472718819fc0f7a469b011700a7c2a1c146e8a45950323e3a0910846a446b21124805c10056c2886e50372020bd109c04fc157f2b538378037981c1e0e1a038e0d7cd09b409f7026c0d80011ac846a444fa126437661c00022e0f7a82b60b0d5169c15da080292e64200a2168085c0469444fa126437661c6b07bd213d50a7cd71e0f6884fc1aeb21b850dcc86e206e70376c0de80e2707130c2ad0802848844372213810b42ab00234a3e3952300897029301555093088ef14eda29f818ee49f2080284884417a213855600f8e548c014980aaaa924442d011a5112e0498453f0abf87cf411d011cc47ee0da48da7467b819f819ec0d1e068daff697fa84869aaf0715826c04f5829d2c7582c88ba7869b2a1c82eaa33d919fe8cf7034001a600d90a52e1beea82b437401d24803414b812ec285a0a74098e13fe27c283692369d19ee067e036281a68e2e41221193e86fa039a040ed16f40b7b0ba1045c4fa50401457b215e9158ea6ce0b22089f44230579826a213255054bdb01ffe2d4b56e681b150d8c8d8e462f233dc19f4067e031001b040d8806b605c78170415eeb5de684cd1c25404b1920dcad2726a9eabfb5495116f697b1b920a7a0546c58f2b52e08d48430105f05c8542706c5036ca95185cba7d5820d010a0206434790d208692467b819f80d0006980369036380db8d58618348e222a360c5e5aae8c5f8372b55882eaa9acd2dfc1cd01d1e100650490e8f6a8d040142eb215e915ec8ade02b702b18593e20be6936b477080321d191d1e86e20372839180e70cf5a200ccb7a0dc286e4437101b941ccc06fa207f103d174f0e56472ba1b881b8e0e660747282488b781189121e903602290d2cc376a108d696d05d6439c01d105380aa4a0322875d03274b4eda4e49b1da5ec10050bac881a0563812080af0856e02f4a267c0c3004f842c80163823922c3e080085d55a7109b1c697a08c642312d3b808a808a61a5986ed46a088c3b14a8a2efd48160da74206219f80d34491a08008c5e54c10369d0818867e020d12a7870ba1c310dc40dc7073301be41d1cb97e121e8c9e462f2317d137604e004df8a1582a4c1b650db48db6467b833e80cfc0695034c034bc19f60d8e0ddab1039a6aa546d0db28db6436e233dc0cfc06800344033ec0d2408c65a60846297740231908c4b4cf0dda8b1e56cbc36390d90867e034001a4019fed3060db28db6467b819f80d300cfb06c706ed550e41001121e84420220276682312243d206c04521a5986ed438d01293481a849092df849082002243d1b1c86c8433f01a000d200cff58fb06c546c721b2119ee067e034001a300d200cff5ff908c642312110808809daa0800b4940bab072457fb05a115fd8cb7968ee06e5039233d69a41890e855702abc0ab0055902020203c176eccf2193e86780677066082c4ad2191c9e92c0200d05d44853858982970549940b8d1a820026ed55dd006c543642118919ee06800346033fc2564241a0dc89290437281be81d1e2c3c219f34180bad058a1a368a9299eb4ccf168aa052603e2211d468348fff052f014b868b68c2e4367236790cfc0cfe06bd836180b8216b218be997a06d32231919f4068408910c9e4292814981f3487c4423a8d1200cb0b434436ca23d819ee068c120d0a771a1d8317d6880054956482357911ec63fe0a5c0a0f0617213555030366e1b4e86d4433f033f80d340d5f19e484d58487a32790cb086d9436e233dc0d000688036901a48118c8c5f424821108853432790ca0058a1a01a181467acb33c429301f110c720475052f8d04c0b702d5e15b605c802bc216d5158cb26a0d788d7a435f233dc19f406800343034781a8c0689068d01ab81a9e28cc0231242dc457c3279549433d6599e214980f888a5f031c811d467d48cc702d621af11af486be467b833e80d000d1e06a30367c0d5c0da606a78a331923c243d18be997a19ed21b491b4e86d44463224e819ee067e067f034781a360d5f085b8490831c819990b58b2650dbd040142eb22bd90af48ac605638b0e02f4c3f1d6666b25e051f016286790cdd2141e1526121e8c9e4293014940f888f9a59c2233dc0d0c0d1e0354035f81b3e06d919d681961671a86d4436aa33f80d000d5f068b8404908c4b10f04a708af8487a32790ca00a7718d20ce54674404624457a253c0948ce06121e868a468b219f819fc0d1b06af8152514bc0490447b024190a0ab2ee193c862619ab019b808c4ad194344a22194d4c32790cb08614031721885621e853a068b24a5080941a3011f60475120d0c7f05b32337d0d80867e0dc10488437224a410dca0b97037d0c7bd53ae12620b140526029281f111f34b353062fa31790c283363467b81a300d302854426aa283811f6241a121e8c9e4343034781afc325058d2019b814ee3356168ca122414bcb242121e88af42522c678487a1b491b4e86d4436aa33dc0cfc0cfe034001a181a3c0d1b034d0357c1a2e04d542312c43c115e84a404a702419141c15266666b332059d8cb790dca06ee0200a10e1103421be65783f1e15f605a115fd8cb790dca0744198d0cc892a3686d95525016e05380864e467b831bd968ccc5d0c0a05b814e0219390c7c0c6f196d32d195250a70165c8193a549405b814e0219390c7c0c6f0487a32791ffe058a1968a33dc1a3c0d7e06c382d790b6284a605c7a12410cdc129d18bd041e105f08af4276013b813b69ff2121e8c9e48e70115064e884904299019880c2a049a18650cba426a4243d09a884d544ed826fc115e848908910549426aa265d144c0509098105d64290829181f3487c443229d74837d01cd01d1e2e5e219f0cf706bf016c516bc88fb02e303e69174e909954650fff034401a300d7806c1046322439090c85a954c3811d411f605c143e223e690cc2063c307f3128422a8a0e035c416814cacc9f164fe32b24a8da1b6519ee0d6e194021680624cc9e6121eb280422f027f8408a87b2430b0ca1018bea9ea4369236991b4e86d4443f0111419ee0cfa033f033f81a3c0d6f06b30357c0920ad38429e02df80b4010cf437281b90651eb26d02ba87e285238c9d80a9292910298813700ba8a8d2439aa11401b9cb1da0c1207e245a3b10c933fb10a992d077685b70c9dc0b781f8a64d80776587c81f890b72060961c50609093ba620864f218244c4086b154bda33dc187ca11656ba100608bc325a45b7016f193243179535e317e0b80199a0cfc35ee0fc4857446b3219f80d14293f35ab0616044382319250e1606148ec94a121e86d9436e233dc0d0006880349312b991f8c8743f1432790cb0b1a4036ca1b6919ee0cfa036901b400c42317a15b605c805d3a39990dc40726072b29348487a18244c4086b14359235990d68a97b467b833e80cfc06800343034781a5c0d9f036c81a581ade068a06af0369c1a6e151b02312231932fa310f02c50c528110c08af4310a2539866c243d193c857218c481628167c31ee0a8d8c75d0ca00661030a0c7bd0dca320b0248222180b805d56193c88f718fd011890d108689468b233dc19f40cfe06bf0361c1ade0d5f18eca2bfd0ccaa216121e894f18eca35f90d808cf7033f0356c1adc06d20368b14a8b528c9f8487a1b650db48cf7067d01a201a1c0d7f0231265f4621e08af42520253c0f648f7644fd8c7650dca07340964b12c94e0218f85b34243d193cb1a418df819610db286da467b833e80d10068c06ab0356c1a1c04624463265f4115e894e0252022180a928906423a8a6683360243d0910b1b002482251c636c86e5037d2d3c94e0218f811ee0b8e05b3285e06bf4243d110c08c64344a1a2919f4067e06b78346c0b00893702dc090e8487a3279621e86884344a34591a2e8cf7067d033f80d00069c036c835bc1abe06d5032c230fc14f4062e42a4a473051a488a70248222181276160209108c9e468f2347d0d2086914349233dc19f4067e067f01a000d1006980353035581ab60d6e0369034381a5e0d7f036801a901a7606dc02312231932fa151b022802218135c058a059f0c5280cb0866c18a9a2a5c0a9c23d54816a181462ac86e5037d01cd059780ba75618132083a20193918dec4ce625886e5039c0a928628404d45637240b411f6265e193c8650030a02bfd0c5c86650310a13b82a4c243d193c865843360c4b10dca074414e0219390c7c0c6f1899822bd0948094f16cd0a7a1406a26380a9284d114440b39c5334b2f088ec1189118c84542139045503100b1b933f8bd2d56be09fe15fea1ec90dca2d3845bf10cf8487a14980a4a07c447cd22439090c8472243904004487a1189118c8441044327668487a40d82138231a4cfe2b5f15fea1b940df4c04209aab0ea0e0c8c3dd0a9cc3dc26ac1494593a3ade0a4a2c9d0f9904d4587784d594a423be953761d12168ebd2e168ebbae080085d544632a88854382c64420d02eb826041001090c890e4215020dc206417550c2c04bc13588c5b82002b1842eac1e781f4ec2a6080085d55863a2ab8155e055907d382bbd0d628cf706bf01b642a3604fc064f24ba552f68614032c219b819b42d7a619404d456718997829001488132ec2b2080085d55854a259c0968c2e2094822be22aa1a320a4c0525079ba3ce909f809a7434c2a1b034cc13f0134e8d37434001ad015762bbe0dc286e4437101b941ccc06fa5a8304c0134f046a445ba7bd827e0243d614a891e58ad040058370c05c602c309b17d88be9815de8aee455f1a7e82002243d0baa8c9e4294014a80caa307c0577a2bb9157c3080467b81b4818be8c5e54b9a17e40d8c86c8467d01a000d4206d0067f81885246c1032080085d5467b01b157f6c17550d628d66435a233dc0cfc068003628369c1a6e0bbf462f217e8148e1352080085d5433a82a3c60a02d5605dfac1610d628d67435a233dc19fc0680067b01a381a6e04d4426aa265808188837121d040042eaa2bbd15dc8abe056d02fdc4b0c1032080085d545d7030980abc30290577a1ac50d648d66435a233dc19f4067e0340033d81a5c0d7e03628367c1b5e068406b78369c1a6e0c5b426a2b26409aa92460e0c81904132e84bc17f52188508540857058b85b2820022bbd0d628d66467b819f819ec0d9f03450369c118c8462462da1104537a10320baa8ad714fcaa1e82af127a82eaabedd0d62a8fd1acd09fa589112c00de307345a8305c80b6d0abb0577a1ac51ace8cf7067f033d81a3c068e5fed30001edd0488464fa295814ae15561c2c2ca5429b0225c4e7c1219121c84004487a11c811ce47ee5fe4121a0800890f447d11e182002243d121c88e60da391fb85dfa2b68206410a42064243d184c10224857a24e82234bdf42314b130717410010baa852017e58bef119ee0698036903179239c0c3b05dfa1b190d908cfa0340034bc19fe0aef457722b5808188997041d09a797e02a7d50c24a6420d628d6654bda33dc0cfc06c5036c8369d4a8c100115de8aee42b093d182eaa1ae00d8a2f72177f2e995f5f040042eaa2bbd15dc855e055f2f9994c8218517d6417555d1c2d56177f0c9e467daa8355304867e061d29a782eaa32790d628d6654bda33dc0cfc06c5036c8369c18be8c26030a2970856b015a8813415a85dfc1001121e8fff02040102408140439021d021d810ee043c048f81d480ea80eba075f81d941d9c876903b60201809f8bdb61134bdce0c282c730cb1068843452345d32f48cf7033f01a000d8a0d66036aa991822e0469861d815a858dc16e15f3433dc0db2546e148ebdaa184e04bc507f05d5579c219d02a3686d946db233dc0cfc0688034c01ac41adc0d8e08570135109aa8750425d012c85e940bbf426402fdc09940eaf475b213f80a4a05a017a58b7e43b1416f1775c175509780bdb05ef025ec1d5ca7a902c081d651d8e8a67029302d1811342ec745b7016f015de1d8a5d3607625774042b80ea084b209400bc8958f20eae53d4816f00cf42eb5062fa369d0cfc069a026aa25ec0eb285265dd705d5464f2bb640cf42f0b434c21a695daa0cf7033f03ab90d8a06d906d3816f0177ead4b062fa317918740eaf432c2bb3576fc10050baa84d4426aa13180b782eeb454b014980a4a0759475b225d8131c04ca075723abd177e86c5467b81b4818bc861c022e013e11c2e870c43710371c0de20dc615aea87095af899fc57fc407a0d10868a468ba33dc0cfc0680036281a680daa9ae208b806140763a2268504893ce08d327a9427f03abd3724b52e0baa8698434d233dc0cfc06c506d38b6785dfc10051d1ea8f64372810d40868492621ea8b8602ea239991cce8735439b21b881b8e0dce0374038380e140de7071d8139508d2a9ed0aab05d5430902f6c184c04d54763a1a610d3485a1067b819f851a4068a0757a42b813f6075042590226808b80469433d0379d22a08dce05c3114c9747a2dbc0baaae93062fa49e11b4e8bde256105d545ed02f6c24142bbe5ca4ba0e0baaae8a42fc817e88814175518bca97b06d3a2bb90cfc0bf722a305d55738ab9e018bca97b06d3a19f80d3404d445fb816e8577417550bf205fa026a234dd0d0006b45bf305d545dfa1b151b1e8cf7067f01a300d2a0698035301ac41b3406d203528135109aa8c5f572e84c082ea2b0f05d3c2dbc15deae59055d8c2e864f219900cc404750284a241d0a2814060baa8c9e5724ab88c18be8c5e56cf018540cdc9f860800890f42eaa32795c308408048f83b5c080a2e23062fa31795b3c0615093702efd0d8a86c646c72363d19ee0cfa033f033f80d300d2f0354836d80d4a04d4426aa1961132e8976066d033780a0008fb145f05d543692369d19ee067e036281a681acc0bbf426a22fdd6fcc1755193cadc816eb218c818cc0cae05db0329c5bd204d4426aa25dc5bee040056fc031795bfc040c467b233ed19ee067e034601a4016de533e0800885716f6a33dc0d620b6f15dd2df408010400430b0317d0da48cf7067b035f80818842a042b8b66835a81ae01b3e0af75abf0698469ba33dc0d000cf6035a02dbc15de8560543d0aee4577a2439090c841c042b040c82002135109aa84c936d105d556e68317d18bc85b916ab02efd52e685fa220305d543692b6048b4414940a4c1f0a0800890f464f2236811b6046e048f01e54080c2daa4362a1b191b1c9b92067b833e80cfc06980369034bc0d520db6026a2317d18bcad9e030a8265d20648cda589b05d545dfab6790da48da7467b819f81afc069a026a22fd817ee2d9a0baa8c9e462fa31790c2a05fa061d185682eaa2efd5b020c5f462f21854121e85d5464f22efd187405fa026a21a610d348cf7033f01b641abc06584527814a02a4c10010da48da7467b819f819ec069a026a21355132c6da2080085d54362a1b190d908cf7067d01a000d300d6e06cd01b480d7206d0067f8135109aa8c5f462f217e85abe040c44bb8b56c617410010850085704c7a8788200220e8083416020d341246230304004362a1b2119ee0680034c01ac419fe04d445772a730f1f4175520d80bbf462f213214ec4175520d80bbf462f22b5c898c12210b400ba745cb02e5c597812620dca07340747a824830b0aff82f4a1908330423e95134243d0d8a8d8e467b819f81ab6069025450eee45a38fc688dc1bb5965e21b940dc80712038c01c900e700744168f8b41457fa3bbe080285d642ad02ad81ddc93d21f8d090f468f01a50092088f609532d0e02aaa1221193e8a6f025112cb864fa38d91c7686e2037401d180e6c066045c385d48200a1759193ea93314838b3210cc08b870537817511ccc8e67439aa1b881b8e0dce06fd03a581bce09465503011a926d6970f02f4a217c099c050203228a3b879ba11d428542d5d121ca8251af5090f464f215d50d6286b246b321ad152f68cf7067d019f80d000cda068f01aa01aae068a06af034dc0920846242a4a135509480a6642822c4d93010776864fa4eec520e066045c3829bc0ba8855547332a3a00dc4071a150d2821193f0c7f589b0698434d234d919ee067e067f035180d500d5e03470b1350a92890642828500868f21a4119ee067e034c033ec1b1cb276091086fa070d012610a8008b613df0dcf49b685e982eaa13515932a5260c8817a6080084d449232be7868f2b17919ee0c2650450887030b29ea8487a15251ab686ae46afa33dc19f40cfe068f0366c1a2c06d404632124118be888602210c2e84538114809209035081907b444fd8f7a86138317d0978a1ee1bce233e131c14660b40a2521a2ea3b24340030e80daa317a1a3c8d1f467b833e80da40d7f062f2327919b4066e16cd0400426a29f784cbc259c0968269a1676a0ae0baa8d1e4348233dc0cfc06d206c72953829f055582002243d102c081702360236808dc048a02dc2c3a853b8a2f83710e86859f0b1203c6426dc4efc241d588a8a8f585b068c468da1a3919ee067e067f01b141b4e0d6753d7048855f80c9f8523ac36831f05b1856f882f9525064e9605ac2c864f23ffc0b628b5f466d8b8f84ab849882f4a1590417cb034a8dc1755090a868c468d2346d0d1c8cf7067d019f819fc06c5036c835e80d840d9b06d70369c1a6c0bbf4a8d8135109aa85fa062d231795364288102d522d590afc28e90c7506d94920a87f82eaab01d17bc29ae09ab048542eaa34690d1c8cfa067f035e81a6c123716af06e5039c01d1152941221193e8e6e439c21b880dca0e66037d03a3c219e8ba745c30170821b8126209780c2717bf2a4a0af50615138f05e942b229b38264840c82eaa327954922ba543060306c195e076803b503c9c1eac07ea03ff02ebc0ca4065403e823bd911f604004243283280d188d1a468da1a3919ee0cfa033f033f81a8c06a8036c835e81b5c0da7069b0359c25e09072426a213550a8a0b2e04c701324408e0f7e5558010310f908500031d011d0107405260517a2d5d16b485ae05bf015d80ba887f055afa90e95cf0ae8055fc0785075bab95821c81d495cacabbc40cc2afe0773a13f83ddc07b84e310517ce35c243d0baaaaeb55778ad710ea80ebf03b481db0122c091a03a823ad911f6048643462346d0d1c8cf7033f033f81a3c06c506cf81b641b4e0d360a8d8135109aa898e026503abd177e85ea04bd82f6c09780759462fa31691d5c852605970299c56be2a2c42cd016601d8e8621542e219b0170c5c3e0802a31d021a2b0e957f01f441f4c0f3b0773a3e6c3ddc2b3c447d0ab1408008cf6069701b640818951b023a0243925628d1a468da1a393eba0cfa033f033f81af40d9b06d70369c1a6c2b1d09a9040042eaa12194194068c468d2346d0d1c9f5d067b833e80cfc0cfe069701b641af40d9b06d70369c1a6c0d670a8d8135109aaab1d02062265856388bbf4293025ec3e1411d1586c1001080285d544270265810ae0bbf45ed82f7818be8576059701f39463a0435105f040042eaa100812f41246041d025dc132e85fa062d231795328063a061722bf85ad410010baa88fb024321a310d1c8cf7067f033d80d8a0d36026a2132409947056248c2efe0800890f42eaaab9864f41001121e85d5464f2ab510a50052903ae03e5d11f60486434621a3919ee0cfe067b01aa00d8a0d360517aa6ad0c8004c9382b2a7c03e883e981e760ee7475b03e6c3ddc2aaa447d023dc556007c242930ab0d19ee068c3ebf04004487a33d81a3c06d902062124108ec090e468da1a393eba067e067f01ee11b4e0d6715478aa243e74100108ea090e4958a1a3112f44622080085d54243283280d188d1b434727d7419ee067e067f01ee10db20da7069b0359c09a884d5554781f395512852603e1225e812f6040c44cb0bbf8d9321668165c0f9e54838a4394124327d168e29c154838a4380dca298445cb017510e84074414a32333c330410010baa88fb024321a311a36868e467b819f819fc0cf6036281b641b4e0d36026a21355099204ca04c702efd248c097b05ed812f008188eae43aa03afc0ed2076c03a821d651d5e8a670a8d8317d165c052614180a4c54f7aa4320bacaa4a14e0219390af48af6430102fac2f4c75e82eb41001121e846c023701e4850fe87844346234690d1c8cf7067d033f80d8a0d7a069b01755256284d4426502efd0bdc0bde16af05d6464fa1914190e05e9463b06608487a3eb80f18076209210ef6076f9bb5823a040c82dc1eee84a3849882f505e982002135109928e760c28199a4fae10021f1e85d5550521351132c04d544bd8bbf85f5817c83274a4f02eb42b6c2dac32790cb0926e508304d813dd0b3f0ef523df0bab0cfa1a1d0b6f0fc504004206225e826ac2dbc3c6431d8210c335e17fc28ee18ee144653aa84c9475b05a01ddf0d7e467b86bc82002175512f6097a204d1bac19ff0c9f4673019c82cb4327919f6a982433f030f94d3c3738392c31d8182c193a09e8136616761fda5322317e18be8581493b0da6822d136b864fa1be11bee86e20374039980e920ba742ea22e58888c2b3c2bcc327d0e380e8f50bd112b09a90b87059f10cf8200213510a4408c644d3a11890834276a422104c0820022bbd107413560bac86e146e7a1b880dd00e86039c875e864dc2d1c81041d105372860a193708a60229062185a381b9480f417590e70074402f4a326d0be2326a15bc20be193c8cc703310b56861f29aa8f0f0485828d2151028c4148428b4185032c433e81ade16061b6c1962080085d554bd8a60818bc8aef457721b4915ac0cf7020621b140ac22efe0800a7eb441b08c6853b0490946285d4864f21988198e2d6a52e6317a19ec8cfb467b819f80da4251418bf08c654c3868c02244243d1274049a16b505a014628ba7867b2a5fc67dc31f82fe433dc0cfc06d206db29758358a359919ee067e036c8369c2a36317a263812620baa8aef4cdf8aee85dfa30e832c41100118c86884345233dc0cfc06c506b3010010baa8aef4577240ac106c0bbf4463217e41a2e928518bd068a206b0cf7033f01b140db20da714a88c5e845d84f585dfa30e862f41755193c8c3e061d81961205e2efe09a8a8d702650bbf82eb2a4f864fc1759193e864e464d22fec0c6a0671191f0886118d0634031a8c9a864d2326d0be231ee193e864203380267c27c4a48032c42be8593c1221127ca2e2193ea8f6087f291682442327d0de28de74371037380df00746071d0a17824c4100508d4a7be249512fa174d061418bf0c9f46f3a44391b9c0cd6229906e1037c100a83da2299c7c74a0c00aaa9aff471d211641b9ca306121c94ca090d0e66480a28e894740a0d10ba886f14813a8e283a321d250dc406e80378839981bee406e193e853e0643a85f867b819f80d8a0da7062fa3179184c95ce0e8c8e8f43a4a1b880dca06e8037881b901beea04e0800890f443b021dc278c25d8617439990e6a86e206e701be01bcea04e09108c9f45c38335850601262172c0c470b2b058a0b390de6140ea113046b425ec26ac33dc0d3809ae509104c8177f0c9e435001b640cb08c3f053d04f18487a15250a74053c02808124108e414260e6aa8c046e7011681bce11aa1ccc87354371037381bce046a446b222dc9b5c12805008235a080288960226136c863f065882eaa1b651b6c8cf7033f01b481b1c1b0018b505d5464f219610db286da46db236dd19ee0cfa033f033f80da406a1036c036381a7606414cc302fd80bf009df483e8c5a824421d191d1e8749437101b940dd006f10372037dc08d4a8022017090f464f214a4280c243d1ffe0b8f4254054987ff82bf82e0c1001121e846c046d048489580da7875b214903acc2c68310ca1b4206423ec28cc327d0e8c0e9b505927b442e51290880f2483941a41b88906c11c4487433dc19f4286646a70297808e41422121e8d1e0354098e02484327d0e380e8f141185558330215082aac1221228a049842a0044e53e7ca110200c253819bc9fe6121e8c9e43440356c0da4046244632152518bc8c5f44a703378853432790d4006d9500d06d90cb1046a446b21164967c1b6524ce317a18be92b709c50cf7067d0356c1ab40a7b0a930cf703440462830c8660822d12cf8200a11a94f7c0459105f0540045b015554f9611aa19ce19820df08df7437101ba01ccc074950490cfa1a351399193f0a6e0cc106d218bf0e8f098390cf82510555837286fa8244237980df44f4214ce15560a6a198219f41a6619f4353a08028431042f84f88200a122108d488d6422c822d89b3c32791a3e8692467d01a000d4206dc032c230fc841c379d25c41752080285a002352235908b40449105f0c9e42a4a9e944efc243d193c8615032c21b650db88cf7034001a780d2404904221014c0270c3598577c10010da48da7436aa33dc0cfc0680067b035981a2e9f520cb0909b177f27d90db3042808c50da7433f03598cf3c1b1519ee06b133cf040c42b60aee845d84ae8206242c8577411a913de90c40de30ba742aaa1cd90dd038ee1c748dce1bcf06b146b3233dc0cfc06d906d390aa84ab8ba78487a34784f4e88a70921044a11ad04884370a1b910dc406e5037881be811ac889709310488464fa1b91252086e502e481be81d1e10cf4983849888360c5a83a8227f875741a700d404a2a187e05320cb1210f0a2d077444ff07b08fd808ae508bc09fa4f351baa376b1167376b05d5464f29d05177605de03190319c195c0ed703ca83d6c0fa4852113c422cdc166c07f2519187f693bf83dbd4dd889fb03e0214e8131c21e448aaa54493af01fc90800860911a389d94118c8462422109da919ee0698026a213240818a5b7433e223d814ec0cfa03548a2f82002243d19ec0d1e0cbf040c820021a210d148cf7033f033d80d347f360800840142de08c8c4cfe231d03fb220bd110e0616020c07f25118c8b7e03442345d45a68cf7034002ae819ec06a8036a82bd908188605023e0317d0a8a28be4e0a078403e803ce81d6c0f9707cd03cec4e120a471392a5df81f3ca32303e7218240b7419e1494e81108118c86884345233dc0cfc06c5036c81a6935ec10051ebea6ec44fd81ee122e607ce42de08c8c463a0f9e4417a10604e228cf7034409511206c08c644c7a5158200233d80d8a040c4dda811482302915608c50b37059b01f3946463e7a121e8c9e429089b4d0a50052903ae01e180f3c0f3f07d381f704de88b37059b03eb946461f624dd407b05376227ec0f72898e12a2233dd322c100549ce12220800a6dc046321100110e215f03ec2843c0a2ca323023e03eb9081886094b0d06884345233dc0cfc06c5034d06ed4468e215f09a904004487a9ac04cea84090205010e810ec075403b409af008c2868843452345d19ee067e034001b140db2069a036a8546d35c42cdc166c076251918ec782eaa6ed409aa997a462f2135117b605fa177f04004487a1755102c08170236023680efc07920403824190d188d1a468da1a3919ee0cfa033f033f80d8a06d9034b01a281abc0da7069b0546c4d1e268b0dda8135518be8bdb09810b37059b01e3146463c6e193c88c6444383c6d4646078c4cc30317d09c0061502a4a29dc32c439190e488725437101b941b9c0e6e03a301cd00e8a75fe080085d5531b2259812ce04b4025a812d80f5226490487a12214c940798426921a610d348d36467b819f819fc0d1e035401b640d140d5e0347098e02a3608c64248222180932049c024d01e91093085494487214e816dc079a44fd9145932204d2859b82cd81e8ca3230f4906a843cb090f434c21a6519ee0cfa068f01aa01a7c26380248211080a60401e11ec0a760a2d040042eaa9525150e0545029d029dc14ec25b35300a2ab8155e07a203f40987d19ee068803588944c32fa8afb11af218242bac243d09108c9e468f01a700db2049044d78196109320442030a81261138e86f8437d237dd1a7c86e2037281ba019f40e66074301ce00e9206890ebf82319166e1f8a4bb025fd10bb0857d0be4243d091085d5464f230680c1c0f5612ef233dc1a3c0490424c81108093089c7437c21be91bee8d3e437101b940dd00cfa073303a180e7007490344875fc118c8b370fe1069e03690271d36ce8887059ba5338487a1755193c84180220025dc4b9684990248234794b7e8cf7060d142a8200a1221093086f8437d21b880dca06f4071381b90105e88ef2b850d1e4348233dc0cfc069806c706ed426ac185427141001081890804f748cf692a7095bc0802890f4244295d44ae48b37059b0166448aa25024417a10600982258512c4a11f04b188cf7068f01b1409209bb5024c8135109308d36437c21be919fc06e2037281a381c4e071204832281808e0287a0d30253b430404d48200210314890109319ed04004487a14540992040c4840233d90cf88cf7067d01a200d180d0e0483222bc093422fe4ada851549250c3b177f256642648132921c4100549f2175a080085d5455701e8847aa860902dd11a892a2233dc19ec0d1e03628957d0f44924a121e9bb5026a21a691a6c867e067f01a280d1c08c6424821001121e9035024d0103108f8241a0802848847ab03df949d01eda49b6898e1293094e04132040042eaa1a200d3008c642692135108340bd7034a81a600980134a166e0b361299894c90f448d7a1eac945e41308cf7034c013510c501bb543632363919f4067e0350834e881441368466487a207ab092c5421e0977026921a610d348cf7033f034780d280d464a2307f051918fea8443108086db151b859b82cd91af41b641abc05000a8d81525121e8c9e4298014c409208658447b0229c145e8cdb09530f67519187b483442345919ee0cfe036c8357c2a36152612dc04b8040f03cd949601e6649d8243e121e8d0703440356c117e8549424e0448824e012680a9291b7120d09fb02aaa4abc1c6c86e2037081be00e20082f424c22818098208ee143d040142eb2929512dc04b803d103d58103c0f36525801e6549628977022009305376a86c546c7233dc0cfc0688034f034e8118c89af062b09c682eaa13550d308699467b833e80d3806c5069f026bc138c90074613814c0177e84ca45f3215f429d048844fd81555255e0e374ae12371c1bd4070a0477a24f8272c10054738248d1167a92484934082f420c085391efc89fb0f6d04884372291550dca0609037d08be509321262080085d5455702abc45a48f56080085d542648132847ee23fc123fa2ab8155e040402ec88d790c120b37477b04004200a243d0baa8c9e521c22cdc0b322448122a820bd0830040c467b219f119f68cff467b833e80cfc0680034401a601aac0d5b0369034380da00db60364013552a360bbf42a4a2f6c18b486214328029990912049c045788bf8370a1b911b9e86e2037281ba01c6c0e66074303a3c0e7205554ebfa40d8200210050c0a1bb54362a1b2119ee06800346033fc081884180417a878116dc08fb090d04004487a9095376a86c546c721b2119ee067e034001a200d180690067f8231908188419043f8487048341001080284885205810310830082f4370a1b911b9e86e2037281ba01c6c0e66074301be81d1e073902aaa75fc0930849911d981ef113f63d9e0baa8cf6467da33fd19ee067e034001a600da40db60364013552a360bbf45ed8c5f87f528c8c0fe08609059ba3ad859b08f1847aa23ee11f7a3df90f6ca3d20fe11bb547cb04004362a1b2119ee06800344033fc118c84410819040042eaa8ec8118c84410206233d919f68cff467b819f80d0006d206db01b202a3644b61eec87b243f1227ec0aaa8e36438e238ed0dc406e50374039b80e8c0744039b1d7f8200217550c1223ad11db22ab8155e040402ec815d50d6486b4467d01a000d2c0d37254923b20463222180b7467860baa86884cbd233dc184c45d2080085d5464f22ee818340c1b062da1b491b4e86d5467b819f80d000cf6034d0345c208410320baa8c9e426d08cc90992237c459b01858110e08c643442345d19ee0680067b01b54470e1e32430488d711836316e0800840142eaa16f0463a082f420c07f2508188b7e055717558200a12214688235c11af0857d083009770417a1b850dc88dcf437101b940dd00e66074301be81d1e07390ebf812610fdc849905c30433d16dc1eee0df7a6ed492841f8946463f1e080085d5430482cdc468e215f455702abc0aea86b146b3233dc0cfc06d90345035781b4e151b04632317d09c0152612ee04400c6c84d5820021755193c8bba060d0306c1fd4a32303f821824166e0c5b43692369d19ee067e067b01a68db4c1755193ca30f45dd030681836060e118b03fa9464607f0430482cdc09a8912b18b704014244216f0463a082f516f9fc982eb2373d43c086e8060b018280e7217a608008b3604438660d118c89770ffe06888200a122145da082f4370a1b911b9e86e2037281ba01ccc0e86037d03a3c0e721d7f024c2126445f286091179a2cd8f194243d09a8a0c9434c223d819ee87ce0fc407ee45c30433d16dc1f17433d04004244217550830214e455702abc45a407e242de07f2516fc22d307e3a2e18093086f8437d237dd0dc406e50374039981d0c073803a49d7f859b1757830482cdc220215d60802890f424421555255e0e36437101b840df007100417a1261140c08ee024c82879097404d2434c233dc1a3c121c412b0401424428a200aaa92af071b238dd0e388e3a471da1b881b8e06e506e701ba00dc206f80388039b80e8c0dfa03a20379c0e6c0498427e08a30105e9aff0503075fc11dc0ef603be01dd026c80eef44a3228790c120b86026081de10ee285ba3ef5048843b825709127c235a09f48a1613ae04bc09c521d80523810050910a066113081e100fa007d2079d03e5c1f340f3b0773a20bd09fc06e143722373d0f7086e2037281ba01ccc0e86037d03a3c0e721d7f024c287c90f9c849905b701824376671ae121ea03010f78890d0efc07a207ab03d6c0ee084fe04ff03cd90f32853a04c70853912ee04d2434c21a6919ee067e068f01b64412a8d5e0a8d823d80a928530092104014244220bd0dc286e446e7a1b880dca06e8073303a180df40e8f039c875fc0930a1d4024c888a9409287f2429d026380c1221b943c905d550f922db8444086090304030380fc407f00dd98bbf910e281150a74098e433d040050eaa881c09a8a19e434c21a651a6c8a87029d033dc19f40cfe10238854d0d380d3e0347025dc135e124309c305d544c701328408e215344bb813550d308699469b233dc19f40cfe034e01b141a7c068e04d782efd184e49161a3c1242193e92904ab310cf8487a32790a50052907d381f701f7c1cc244c70843c11f6145a0baa8c9e43190319c51741b850dc89290437101b941d0c0e8f09cc10cf8200a2078083086d64060874a403686090f1921c310238812442a6a15f10a722a1c14ee0a7610e3213f8438a3bbe0f78860910bb04d482eaa32790a74098e10dc218c818ce07f245172182421261aa24002a14e430487f09084084a0148e206610d5a3c6d4036860910c8a16f03c6486a540603cea433a8fd707cd23f1d408a853a04c7086450b7807e24304823ed064c86180fa007d20773a3e7909fc09fe03dc23d7d4320219145b71f1690949fc98244218140c1207ce42de02b1c3f928af645c3044a47234852c408e204910a9a857c429c8a87053b829d842ec04d44ddaa1b1511f60cf70346212a82002243d193c8698434ca34d919ee0cfa067f033d81a3c069c036c834f80d1c040c4248226bc0cb0847c030a824190934271e080085d542648132808188cf6467fa33dc0d000698036406ed5001485400ee289fb0ee504fe04ff0f5e8200280ec376a7ffa0baa8c9e429d026384270203b1000a1820376a906c0307023ec13be86a14351233e80cfc0d4703552093820021755193c86320633828b90d5086a9467b833e80d18067c0206211f00b70121a170c7592121e8c9e4294014a40a54075c03c301e781f4e07dc07df0246c1f2e9cc2429002638421e0516423e010010818867c467d034380d4249ca0d5086a9467b833e80d3006c60dda84d48ff987f2516fc05b841fd0400423e023d8081890804f760cf6852388198411a20da0773a1dd81dec077c03b703b7c3e2e200103b9227ec0ee2a0e11075a132408f883260800840c467b2832919ee08f606930420111cc053040950400506e213240a2a20ca081904d4447d9ad78200213f813fc20c710228811c409207b843cd01e083e2e08fb10650103109921ad709a9142619ed04d449242095820021755193ca0b445dd817780c640c6703ca81f490a74098e051721aa10d528cf7067d01a300cf87fd60800890f5054a2058102e046c046d01e484036848549211bb5905201f401e740f9a0f8c0f5f8200217554060053a04c708249155c055803d921858412e8cf7047da095834c0810c26a435180d5005000a2d2001430403038406288fb284d090f464f2293c0a500529029501e180f3c0fa703ee03ef812360f9743ba2730913fc098e03d82185840e29bb54363233e81a1c06a10354849c9259c145a230284d4433f01a611a7e06a2067b8138924cc86c5025e106c902e200f864f233d919f68cf7033f0356c0da40db60a8d9d5382002243d0812040a043b021dc0ed00ed703a823ad9376a84fe036323abd19f4098e029d01a844ef4111424f41df109fc1f021dec84fe1efd0776427f0f76834c0356c1adc04d242c122bfd09bc062c0a93040043632363d0d908cfa067f01a000d5206a5067f9ff88e36840082002243d0baa8967025a012d4096c080e076fa134909fc069843cd233dc0a740686035001aa013bc92724252051682002243d11b408db03c221db909fc078244c7014e809a891590a2d04004487a21d810ee0750475b213f81d5e898e029d01351202091cf0d311d1509ab040044c7014e809a88698467b833d81a8c06a802062140008f8145a090c847c08190b6e02de07ee8148e1fed4fe70fae8ff187f910f5207ac076fa3d1913fc059a0cae87988fea1fdc83f403f5c0eec87e244ff0166832ba1eca3fa48768076b81d410ec489fe02cd0657475741e310b346e263f9c0eef427f027f8fe5c1668fab41031099213520fe407f03e3504884867a17510dca0e664733a1c480dc40dc7050301be01bf41364024c223b84a3416f00c120a4703f901fc01f5c076203f103d180f187c5e08028488428907568093086f8437ca1be91bec8df743710371c0dca0dce037401bc40e120e1e0713838d81c9e0730073301ce81cf40e8603a5037b80e0a0e2f03908395c0e80074e037201ce00e100e4e03a48155509f41d630417a10603afe1eb302ea22e9916dc0b76024087c4c3e4a86093ef3059a32bb0a470fab216683eb21f6a0fada7db03edc1f6543bb27d5c7e3c1dd13eae1f620ea09f571d8f05d6464fa13f83c3a1d760ef11f6143ca81db913fc749a08009f3b048722398df7c1a3122ce718a0ee49f571ef50edf43d2227f8ebc41001121e85d54dd4a1228122c09170fa507d1912ce04d544731e1f820021755155c1f4115df1f40427f03bd80ef819e744731445820027cd50f8088e6048721a310d1c8cf7067f033d81a6c45fa3e5008e6048721a311a36868e467b819f819fc06c5036c8369c1ace6c9a1efc9b18447d129383f901fc01f5c076203f103d180f180eef427f027f8148e07bc47b3a7c593ddc6ed63ddc1c620a2f9c0082eb2327d08bc1eea03f901fc01f5c076203f103d180f180a470f7706ed43df28b360e21a1fb911cc0b9604872198138c4133903de278742f4c7bd40f7892934e31124782eb2327d13f61e1d0f19017a526781fba0d8a9bb3467b82398973c2cdcf73c33dc0884614e0c127b9222ac1a6a08841242193e8625052387b2c13fe84da026087b64121c84702fe9049a0891040042eaa34690d1c8cfa067f01a581a6c0d67026a2135515de84b405ef04c08200217550bac84ea0f0e817a50c7809870288a11c0121c9161434621a3919ee0cfe0697034d81ace04d44577212d008500bf7132f0c9f45bf07a343bc4845e0f4a819810b841e2c47f501fd81f8e07a403ec03c6c0fdc8ec704fd816e8166e060903da267850a600442047302319093c8689467d0d2782eb2321c3d1e8b7605cd81204ed4c2e9d3b78326e193e8625057d82be80b8a86590330831dc0cd21e3d422f013f813fc1e65064d21939219886460322818140bd41e1c03120165108a01e6703f901fc01f5c076203f103d180f180f6743de249b8148e06162c19059a05239e5682eb22dd809021e5e03262147917fc267a080285d64322819280bd289870288a10902fb41001121e85d548662261c0b721ba94288a1228122c0470048721a310d1c8cf7067f033d81a6c0d67026a22bbd15dc84b405570215c206478b113f61e340777a3bd80ef8077403b8a1668cafc2cd83c5207f203f803eb80fc40f460bbf0f67864fa31dc0cd27852193e86090f06a2dd8173605c5463b819a43c289e1c3c31090e4a220d368322917982eb215c50c8a05fe0c990b2644f38b278200277d42eac10050c4a04d904ffa130409d084210a230401464fa2e9d27309dbc0330231dc0cd20c9a4866219180c8a098702b88144508e004210efca27ec09b213a2080085d542dc877c912ce04b50cc18798852384585121c8450068d2346d0d1c8594467d019f819fc061c034b0369c1a6c175418b71d8a464f2327d0c121db405d3a171827309dbc03302198418ee05c2064d243311fd407f607e381e900fb00f1b076381de10c7c05ea0523813f813fc0f7a43da253d02302926e0a8d819610cfc0a7a03700cdf82eb2321c0b920c9a4240818f00a3c8bfe0bd305d6464fa2db816ec0b9b0240876940ef085c203302321c19ce851e4300827984cf4327909fc09fe0ec583de91fd407f607e381e900fb00f1b076381ed10b8a8a470330853d02302951b032c219f814f40d5e02a4a14c0376670023ae6327e193e87ee4777a170809fc06604a66a321c16ec0b9b02409d7082eb216f00ba88ba749cc21828182c17a6112c1d6d119f0b960df805e9831e05e982e101981190e0ce7428f218884cf41005193e8ba645cb02c7c0cc08b0e499c8109098741708a66c10050bac8c9f44b7025bc09720a1f428e231dcb1a4126432e684fc05b7016f016ec1d5037a90549462d214c48e54716d166e059a0d7c01824148e1d104275074503a82077603be01dd00edc075039351aff44ff074e9170c07f607e383b1ce95c1001121e85d54e95074b43a568aae055781e241f4e05764358a6bc06b3c10053a501fda3a4c72fa08028ec74e7d81130e4cc1001121e85d54236023680f2407804242a1a310d1c8cf7067f01b141a6c04d4426aa132009782efe0ea8077e03d103d6ce5f410050bac9d0544b7812e40ee087a5479b25fed09fc044c254704014e6501dc90ef08b860e7d820bd089c1ce244fd99a082eb2327d0dc28dc643722373d382886e206e381b940dd0064a073301d281bdc0e2f074781ce4174c848105cb014790cc08bfe099c85e982eb223b8128c86fc46fd237ed0dfc86e206e381b941b9c0e0e070b839b81cce0dd6038a81ca81cfc04d8098c04c380bd28c462eb104014d7fa27f809fc0f7a45c30113037fc72661e7e077443dca13f8d7fc1005121e8c9e464fa13a839348a4f029503cfc0ee887d84d7fa2e1808981bfe04ff020bd0f608418047705bcc23028946433f01bf11bfc8685069f81b880dd0088e04e3a1d181d3406110cba066085239c818417a23b8128c86fc46fd237ed0dfc86e206e381b941b9c0e6e03a303a6c0de40e6706eb01c540e540e7e0467a2e9926300592262d04004200a175537661c6b47ab02ebc0bb40ef648fc23fa90a8a0b86022606ff837de882f43462106019ee0cf6097c840c8487a718825408d1e4348233dc0cfc0698067d9c5c834621a3919ee0cfe067b034d8383213520baa8f4703f901fc01f5c076203f103d180f180a470dd986ed438860eef4d7fa595113fc04fe05f703d9d0f788bbf4df6212f093dc1001121e85d5459b06fbd0d188d1a468da1a3919ee0cfa033f033f819ec0d1e0697035f80d08068a069b0124109a884d5447b870643846040c422882658117e8bbf425e044882002243d0baa8402020d0265d117e8bf705fb0253c2d9410010baa84c8083e04bb05dfc1759193e86e143722373d0dc406e50374039981d0c074a074781ce4174c8b960330231dc2672064c432285e98df624904df7c327d0dc286e4437101b940de20e6603a503a3c119e8ba6458f82e582dd893390cc104864487223dca164243d0baa8c9e468f01b641b7c04904a8d823dc0a780486468da19f81abc0da702a4a14c40cb08b8e061f8337d18b48c7e06138bbf8487a175535d81ba907a381fc80fe00fae03b101f881e8c078c0777a6bfd13fc04fe07b3a1ef1148e1bb30dda85951211a14f405f701241177e88f7061381219234442aa0baa8c0e2edf090f4362a363919ee067e034601a4095041a000d902efe0d001b220800890f4d7c06e2436fe840a048f81d500ed00ed703a826bfd13fc04fe075723abd0c121b920cc5a1ac51acc8cf7033f11ac864f21b151b1c8cf7033f01b481b6c102d095d90aa82002243d102e046c046d01e480f2a0609052386650242c6d8d08008f3f07d381f701f7c07744d7fa27f809fc07b043dca1824148e19e74358a1ad119ee0680067b034dc20f804d544bb840c82eaa327918340c1b0c5d04004487a1755193c9b4545dd818c818cc0f5b03be26bfd09fc07c043048291c368e1181433f01a40092088f7024321a3119ee0cf606bf010310ad816c608e80560288d04004487a175536728aae0557815d10d628d67467b833f8148e6bba121e85d5464f26c7c09208d1e434821a4919ee067e034001ac40da40d8e036e06c99183606540304907282eaa66182a360aef45772317d17b4661e11ee1b180d8d233dc0d186a660d8a06d9362305d5464f230681836060905238468c62dc66182a3605d54523812191a36868e433f033f81b4e0d3606b38317d09a884d5457722fdc17b62efe0aaa8e36471d21b881b9c136b06f388d682002243d0baa8967025a03a9c1df6079e35c30cf7067f034780d1c4a82080085d54d6a86afd12ce04b4075383bec0f3c0f464487a6b6c09208d1e467b81a60148e134a11ee060904d3a291c1a6c9444090d04004487a1755155c0aaf02ac83af80f120fa703f1215d10d628d66467b819f81a3c0d7e03450124108c488f704a78b5f8487a6a601e8e0fae03b101e3035488cf7067b03478092088f70d57a1a290cfc0d1b35330400446321189206c045103de210310880044107b3a67a03f7410010d10068c046326a68353288fa084021064148e243a11ee0a47090d04004487a1755193c9a5f4318818c818cc0cae076b81e540ca21a7d434421a2919ee067e067b034781afc0d1b0248223dc120e85b1423a015b020641001121e915d44632699519ee06bc0360868c034d8040c4840219f10948094f067d035fc2d8423e80ad8045102d8a40e11afe8cfa1a3f090f468f035f8092084a404a785b082002243d33e61a544236023680f2409074ccca1a3122ce661a34508c0f0303068a8330c86c5436321b2119ee0cfa034001a200d7806c1036b035fc0d8806d8067f81001121e8c9e47ff867a912360ca6032a818e80c82115d4463268c0081888fa02b602298975410011ffe0441041b010640b822d6a193c8caf33d519b202002243d0baa8c9e47ff867a912360ca6032a8679d0d6286b246b32359d19ee0cfa033f033f819ec0d7e06c3836bc1af406c206d701a281b4e068e04632457533fc040c4220820d8083205c1048722d69151e063a42f60c5f82eaa3ffc11f4056c045301219171e0a8f02d9231790bf019060ed010ae434421a2919ee067e036283598330c662e0c1219b233c309fb334304004577a2bb93316856002b6102582002674919ee0688035884575118c8aef4577210a4106c040c467fa1a000d90662e121e85d5467b034780d8a06d902482546c337a868a468ba65e90cfc068006b301b5415de8aee462f22f680bf22efe0800890f48aea231908a204a40206220d808320aef48d2890782eaa327918340c1b062da1b491b4e86d5467b819f80d000cf606b30345c15de8aee42b010b485c3061c02aac158020641824211a1091062da4a10834c1001121e846c046d0241d0d18868e467b833f80d8a0d67331711724ca91986859d87ee82eaa2bbd15dc8abf056b8bbf82eaa303c0c0c2efe0c2c088704632271930ae1a2608a212420eec8fc7444388c683442345d19ee0680036c81b54ba8431dc66bc5fa5165c04fc0200a175931a68556055b015700bd00ebf03c501e840fa807ea07ed017880bc819490cac0f668304816e8157614e34577a546d23f21ac60b4065560d628cf71a3d0eee4bbf02cec3f241b151b1c86c8467b819f80d0006880348033fc834c327d0c4a19334643864e40aaa8e36438e21b880dca0746039e01d100cc08c770c6a064e84ff027ec1ddc8f7748b982cf87e341221321e8b86025082e1c0b9c191b0312815551c6c8e37438e21b881b8e06e5072f01c281cf6074402da8186819349669450d04e984fd8644019368e86437101bd80e080e2e072f026780b6a597e0c0a635e31fc8e8643a221b880dca06f60382038b80e38073402aaa174913f6099e028f21720240c45784834326919368c7703028327d0c4a0a470c6b815551c6c8e37438e238ed0dc40dc7037281ba00dec0e2e03a3037e80e78073603302305d0ba48b4702e483bb909021669428f2286c098c0946426a221f80d349156118d09fe077722cf8bce42cf860bc1221193e86250c1b86249170c04a105c3812800b9c18980c1f85d3d0dca0e0f070b0387c0e38073e074783a780aaa861a03302339d314605d64c57017a51cdc86e2073b83a18193686250c52a2d1c60bc175922920600064da3a190dc40e5b072f05fc8b2f41894188e27fe080285d644fd81364301604e842f4a13040e72882f43740dcf8200a175912de04b90ae125ff0713c10050bac8c9f4c41225b812de04b90bf721b940e680e8f02e925fed0dc40e270bf98a1f8200a327d30da8e864743a1d110dc40dc7037281b840e8c0dfa038a01cd0105e85d2447705fd44a3410051c6c980f1c6f0c9f459f0619c19348c9b463b985d82eb218940c8a183f42f4a31dc1cdc864e4371039dc60bc61490dca07340747844802e941a6519f434fa09a8865848fc8698834408c682eb2327d1bde071803970397c0e7005a402f4a2ff80bfc051e4240a16d50b92066043a321b881ccc5fc20bac8c9f4643819140cc085e94747a1b9439c417590bc00bc6031e060bc19348c870b9498268200a3a191d0e86e206e381b840e28082f4477175b8200a1759193e864e484302f98302c082f4477014451c4e8715437101b940e8c0e97254d0c9f4370a1b910dc406e503a503a3c95341b881b8e06e106fd17f88200a1221193e862505c301284170e05ce033021868229204e8464da130420f43a1a0dc40e2e0ae3a191828e420bd11dc089b128d04220288a31dc890417380b4816d60b90174a16761e961bde0718051ba14710c8c12060802848842eb2573c080285d64b8305db50aac055a055b02adc1d7e078a03d081f500fd40fda02f1017901ddc89fa0be5a2cd8166e07e447e322e180af293be219f17bf07b325df80fc88b860867a17510dca0e6743a20371c2f2a4f362f66874443a2a1b941b9c071c0392815550af209fb07e3245cc7bbc327d2f12178c437101bd80e080e2e03a305e540cc08c87064da5e710af28724437281c700e68055545d3a27ec0b92099e2cbf0625060ba45c80e788f774372827ec887c189418ee0b8703272433d0dca0724039e015e460bc38d80aaa89fb2edd0c9f4302818241936864e47e32321c18ee0578433024b00723417550c2c0887046321a211a2e8cf7034001b140db206d50a8d818b918be8bef03040bbf88b90f778200a12212e728c870ba622e18094204a00bad218f0193495ab4743a1b881b8e06e1038a020bd130e14462e9e86e52d29099a09f30616044384a2058341858184c04c0052384d58a8d8c5f82eb21ce02d4617a60bac90cf42ea21b941ccc8def038c01ce00e8806e2064d2326d1d36063c02f4a2ff82292851e42e48481864fa5c702e5210cf42ea25c3d0dca0e664733a18f00e8806e206e3842180e8c0e96254d05d6464fa2e1c0cc087464747a1b880dca0e27074301ce00bd2863c2bf1048842eb2327d0bc006450b87a2e1809420b870250019812d4686e51d1f0c9f4867a17510dca0e66486621b8818ee07460cc10401464fa56642b4415be0ae2219142d5c10cf42ea21b941ccc86e4086621b88105e8c7703a30198111dc044904a3237e91b8e0e6705cb0ba68200a327d0c4a16c7437281b900e2a07380417a23b808920946437e237e90dfc8dfe43710371c1b9c06e803a303a6c0de40e670395039f81d3406604467a23590ba88ba6463b8335d0b2409fe098b0c378200a327d0c4a0dfb038e01ca40e7c0e8f074b8433d0aaa866042de027f818ee0cd7461ba1130278289464477020bd159c86e14371071e82442327d170c04a105c3812802d2616a3437283a3c2d281982080285d64372037580e300e3f03a204331105e8c9b45ff018280a388566050d0426839a12c98200a327d0b780b7605cd859790dc406e9038f03a180acc167e0213020bd1b8c86e446e381b940e9c0e8f08ae066082eb2327d2cde0660474723a3d1b8e06e506f7038bc2cd28481050d0147917fc19322ccc064c450d059a50dca0e9e22b90def038c0120451d4175917fc1149474f21b941bde07180240851e82eb2327d0dec0e2e03a303a6c0902051e433021804673c10050bac8c9f4aea216f016ec0f470b19a1b880dc206f60382038b81cdc074609b5820bd090205e944770261c0c780511438aa4abd0dca04fe06fd82678128c851e45c38321c33041005091085d6464fa1bc40df80e27071b039981d0c074a02aaa27f809fc0f6743de2291c2bd205e942f5018f02bf00ba64b008144511dc093e0417a233d0dc88450037283a3c172c066043308335d24dc06110b05253d0a8dc327926028c5a426401b4919ee06a0036c8403c32c410050bac8c9f44c382f9817d4082f43262335caf6c1005091085d6464fa2e1c0940051144c382f98105e864c43722321c0dca0e8f0cc10401464fa39bd0e70873946e381b940dd00dee0382838bc1d1e0dcf024082678105e851e447701124190e1307128d04014244217592b4415c444b7812e416b615c743710389c1ccc10212b8506f607170120451bc17592b7c17a6080285d644b7012e450f410050bac863c0ad5a1b880dc2136b0417a23b8130e0511438a21c591b8e0dce07438375c0c9c85f2084d048842eb2389c1ccc0e8602ea2193909400be60a230c9f473721ce10dc406e5073303a3c219e9566174f040142eb2327d1ffe055602ad02ad8156e05e8075f81e280f4207d403eb03f3d0fd40fd607ed03f6c103e082602f1017900cf414e1427d02a5c0a9c09fe027f03d991eee8a470aae83f190b78057947232391d0e4886e206e381b940df0074606ef837980e6810cf45d3a5595170e448209108c9f424c225680b9808cf43302170844fc15c80c1214f40a8d816e4193c8c9f4a7181f912a3a153144a3822dc172e0b27472b2395d0e5886e206e3837380de206f407030389c1ccc0e8e074f8233d11de04c405d3a2e9910fc051145bf017080c92066043360339d0cb0861c0298946c8244212610df086f949d321b881b8e0b76037a038181c4e0dee0382838bc11de04c40240826780a2286490a3d048842489519864f219d4836c3279193e94e303f221130170c10fd49e0a2dd81c9e8728439521b881b8e0dce037b01c101c5c074603790399c0e98048104cf0233d174c851e4228017180c7c06490643819810cc20cd7432c21844a76c1b651b6c8cf7033f01a602302897709ab0a7a061f8475124629429066fa1370136c1432467b8dbe82cd018589f7c4f481f8c84fc02dc81824148e536a190e339e193c94c9433a819d80cb086d9436e233dc0d00068c0349024392996121a09109128193f090f447311cb824424f7427dc84500a51214f8297404984983238e927768dce05b70379c2708235a193e8625037c21be51bee86e206e381ba01c6c0e770743037b81c5e074902aaa14d40cc08c870a51812041474850c060b864c85bb13b282442327d0c4a0f774a12012610df086f946fba1b881b8e06e806ef01bc40de80e27071b0393c1ccc0e7a06f7038bc1cae074003a701d2411ac887e0a2f2296c0a940a67029a83d99113e8660461b019b0190e0b9602c32339d174e8b7e030e02db816ec0481028f2131828d8853c02a4a4a942794243d193c93ca032c2185418b486d246d3a33dc0cfc0d1e068d8124111cc243a121e862502aaa14e414fe12c843120198418ee0b2642e3016e428521443426d0447d0b34108d0248246c911f41293455f011c415de91a5121d0cfe0d1d090f464f23d99113e85c202c32184411de0511425d050c919ee0d1e036c812410cb085302463068c034f013910a6004864487223e808e842020d3c139211ee04a9434a233dc0d18121a121e8c9e424c814d0280e08d642260225c0fc88f66430b0166818be908d03692369d0da88490467b819f819fc053c036c81a681abe0549429881961253e4752193e86f143792379d0dc40dc706e701d180e500e96071d01cd40aaa8a7f033022e1c18ee05d449e08335d16dc07e4430881668157649e209108625023521bc51bce86e206e701be01cac0e7f071d012610a680555429f029fc0c48165209108a7e045b811a90de286e206ff839580e8c138d44ab8b2782de13c0856b040c824c222d823544b886f3c18940e500e7b26dd090f436ca1b7119ee0680069301a48092088e6093d044c161d102042bca1b94392413f8260c11aa1c6c8e3a471da1b881b9c06e8037c0379c0e6c406e193e86f846fba1b880dd00e36073301d240aaa8ba7429a81724330418940df08df7437101ba01ccc0e77074301d24174e85d4460b9398830b0c5f88a58ba7864fa193919368ccf03388660867b819f80db20da7032c2185462fc327d08d484ae46f3a17301b9c0660471d014d42aac21f8112e044c07b321f9113ee061602cd02aec18be86d246d32369d19ee0cfa033f01ad41ade0d6602c0a2b9d0ad215f2186c161a0dd01ce6260020be08028488437081be0105e8449093106e21c4f040146e301c50105e842202108a1e824421759152e054e04ff048350dc40dde073301d28113e93204372837680e300738099d817a5268a8e8e43a4a371c0dd0070006fb931d82442327d265e0498437ca371c1cae133705d324ce4890413380ae0219e18f40c2f19af0401464fa2e6c0b0805c202caa2c9d2644198208028c9f45cb82e99095c858402e101c090cc08dce039601655164e86700433051e824421be80e02112e09310c9f44a322e9914de4482130e0565084d05d6464fa17a5261c8b9b02e101981191c339e08028ba6458f82c390b10842508aa051185c386608244222d80a7c0498429a0555895b05d5824421b850dc886e2037281bc4806c1708330410010baa8c9e435001b14177e906c0307048cc278c1755193c8c1a060d8c5a8923040c833f069a85c785b288988c5f867b81a30487420bd0dc286e206ed886e86e7073587ff8369d0daa867e0340035981aee4b62170c454217ee48020aec1672080287464747a1b880dca06f1037202359112c20be0800842a0427901082ea2426433042e585d3c1221193e8a7e053f812610cc08df74374074983710746864f21a700db209ae430a8658833f1181827223169205234fa24dc0bbf462d2499c362c213c20644940487419f8953c389d0e2886e206e381be00e8c0e37081d920b834d04d5866b866088e78d5b826004d5891588d68248214f02a4c472c243426d826ac48302a4c243d1b4e86d5433f01a001a360d17048721268463433f86afc100121221032167c1f8a0dc286e4437101b941ccc0e8f206909ae20210ade0af308c646b7a33e8344c1a0036ac461036ac3ffc0b400b3f1fbf0fff03b122d1c7674410c5d342818288433dc91c41668184c0aef48980c5f867d0d6f82cc0473922602bbe13bc89df431008ae88800576864f230fc20d8909b0cb106a00362841b0278c33dc3694243d193c8528029509df820021070106c090e48ad08c68200a433d0dca06e40417a225811ac86f146f3a1b881b9c0746039a90cd8347233f81a6c135608d488d6445b91d5822d082f8372082f867b8698847d0486825f04d58200227190832243a0d8a8cf70d1905d545dfa41b015b40c5a48980576867d01a6426ac1a6026ac17b826ac10010852085713bd042813bf09d70a930a7a061f831690da88cfe06af8549837106f187ff835e80d8405c10b550488446b21bc50de486e206e381be00e50049845c30589847b04908200a1221241a86e203788235908d48896045b811680930882f437d21b943724481c2444276826a440182aac1ad10d000d3709ab06f806ff81261172e08b7095d0b86128d04a4115d090f42782277d129c22ba19ee33da0818847a09210cf70db3090f42eaa327918340c1b030701da00f240f7e462d21b491b4e8cf7033f034780d400d1b02432243911cc0490425281290278c103111ee047109210658434006dc8378a1bc90dc40dc7070701c2885c42c7c5874113024c429e8187e0c5a4278a1b4919ee1a820c40059818bd09ba135d08f709210c3f0cb10488464fa393d0e5086e206e381be01bfe07460733840ec200c0ba645c301708093090810cc1067e1b1d0d1b433f0d5e82eb242590c44457e090c868c468da33dc0cfc06c5036c8369c841417590be84686166e04864577a1a3919fc359e090c915e1b4f0beb19af05d642aaa4669188c0596460384f88200a1759193e85e948c70198122ee8a6e02b281360105e843109eb040146238165919ce843202da0571867b833d82064261c130c14e20d00345e0c300986139d0400467d81a6820f8103216fe127a166e115d48ab8aef84cd051e859b9172864fa17080cd416260d8a2efe0c1210570832841a50d108d17467b81a000d8a06d9036a908285dfa33dc362c100119f60d1b0206223e8242c457522b4243a0c04339e0cfc346e166e118a0c44339e08c491561a3711550d310cfe1a6d0d66433f068a867b86a8864fa189484bc186466bc1a6826a4379d221c8dce02e101cd42ea417510b8444820bac8bfb05fd0ce7842d846a864fa1be11bee86e20374038d81ccc074902aaa1751174e85c221cd048844ad843950aaa85c2071da17510dd01cda15dc8da7433f0d6685cb84ae85dfa309862fc1a690cfc369e204e1262093086f846fba1b880dd00e6603a482e9d172c19820fc8889a1ecd0488464fa1be80e38073407478433d09308ba744ad817300aaa8cd60cc106e5038e055582442327d0de28de74371037380df00746039a812610cc085cc174f0aee426a21ad10d0034de0a821982080285d642ad02adc0fc88b8602ea2429c58741221193e90dd02ea22e9d0b8410e5024c21be11bee86e20374038d80e9205554673066082442327d0b98095b0330215550e8c86e21c6d10db091105cc0cc10e66439aa1cd90dc40dce037401be01bce0e3b024c211a5095815560e680e8f080305d482eb21ce00e8805e9464d22fec327413d90e1286e21c2f048846f301be8201611a60a228e27438aa1b880dca0e0e070b01364272c243d0a9284a5120d04004206210a423141b881bfe12ba0abc16060800890f421d021d823043279205a106d18bf107b0e51090f464f219610db286dc467b81a001b340692061722218248436390cfc36da0e8c86e21ccd0cce186d0b9603110596836ca33dc0d3013520baa8c9e467b24224832c1755193c8d1e482ba33dc18340c1b202705d642f802f9c327429e84efc40b483c4150825741001200a243e13ac269e136e26ba131e13521b8e399e0dc406e1105f05d5464f241c91836106c4817865882eaa327918b68c5e460d019d832c41755193c8c1b208f0400482d0103108a4118a0baa8c9e467b233ed19fe8cf7033f01a000da40db60364104c8487a40d4206c12420baa8c9e468f21a410d248cf7033f01a000da40d8e036e040b40cb086760817831790c3c2efe121e8fff07db049085cb849884632106826ac17205d3c2e9d0ba88b9705c3049882442257c09621262121e9033193d08a708c5087f118d1006174f0cae0921090f464f2247832c419d80c24317e0cea0c3f18bd056115df0cf71afd0cfa1b4d09ae13bf06e20df10bbf420621b210d0033fe184c2bfe094017521d1e100606f301be80e6808d6423521221174e85d444ad0128424c41b88370c1b4862dc297c147e152613ec277a14f40c3f09e506fa0235222dc24c4126108b020be184e139213ee13862002327e08188490467da19f8348433bc0cf21982

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20729 24824 == pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20729 24824 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [23, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 0 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124)) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 25, 32, 41, 65, 85, 87, 90, 113, 120, 152, 168, 193, 207, 212, 249] := by
    by_contra hno
    have : (pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b12 b16 b20 b32 b42 b43 b45 b56 b60 b76 b84 b96 b103 b106 b124
