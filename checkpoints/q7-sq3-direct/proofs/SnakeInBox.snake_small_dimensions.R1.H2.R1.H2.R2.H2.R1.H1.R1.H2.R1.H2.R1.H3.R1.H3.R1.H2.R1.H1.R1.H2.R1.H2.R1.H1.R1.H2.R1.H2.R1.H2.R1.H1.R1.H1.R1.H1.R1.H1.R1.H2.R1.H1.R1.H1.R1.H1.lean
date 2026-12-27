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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 10939850883)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (leaf 1138699))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293049477) (leaf 112710479093893)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 96217938911367) (leaf 120295719821861886777966726)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 44531361898505) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077)))) (.fork (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782210711) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 48929945346057) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 12550660251) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 95119098552453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 103915460059301) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466)))))) (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412501)))) (.fork (.fork (leaf 64325524299813) (leaf 64325524299797)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322663) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719529) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))))) (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 97926681115943860034904130)))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 99135754527527676485877828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59928551710789) (.fork (leaf 59928551710733) (leaf 51132727140421)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 114912724033677) (leaf 130306155323533)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 52232238784583)))) (.fork (.fork (leaf 52232238784527) (leaf 61028197523471)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 123709085556937) (leaf 140848787191137255437123730))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 121510330671253)) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 135804653068499)) (.fork (leaf 122609976631447) (.fork (leaf 135804116164759) (leaf 122609976533143)))) (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 1826911)))) (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212113) (.fork (leaf 141302345490649) (leaf 141302345474265)))) (.fork (.fork (leaf 141302345474257) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 108203214782563847118569510)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 68727060930637) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 139104127393965) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (leaf 149311710749391465442230478)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257)))))) (.fork (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129722695761) (.fork (leaf 62129722499121) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (leaf 136905641205973)) (.fork (leaf 139104664461525) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 65427854778423) (leaf 113039213249465437307715638)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440295513)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (leaf 250))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8523833451) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4342043))) (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4358455) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4342095) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4342103) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4342105) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4325753))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4407751) (leaf 4456903))) (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))))) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4407791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4522485) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (leaf 1138755))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 116558433779736)))) (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 11543085091)) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 14228414548)))))) (.fork (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 116559775957036)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422)))) (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 117661971955796) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))))) (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff93bfd09640e6e03ab01e201e4e879603ccce458244a3ffc9dea88bf048f839980eaa0ed643b681dc2722c12251ffe4ecd428a828b80e7c0e7f075f81e281f1c0f8f07cf03e7d0fa207d203ea01f549dc4468c0f950abe260303bbd9db84ed5117eced0829e829f820d88dc6427681b40868332de0d648cd6034e0144409da60129d9c85916b674ca3787f0fff2746a16449d8e878c23d6079487ff93b0d0e864bdc1d2f0fff275ea3b181daecd3c2346076587ff93ae11f7c87e203f2ce4582dca3ffc9d244ea8430c81868186c0c3702de01ff19c5684ec029a814c814ce37a90c7b0fff274c83fd80ffa07de07ff93a680fd08cce027683ffc9a56077d6603cc61855f4776a73113a4c8d1804ed2715b35903c051a30b45c3ffc0fc00ff76346135283f5416e99c984e7d42e702e780bf40e9e076f01f801ffc4e38077f213b48d0a07ea66244c6da73da3c9a71dd39e10f18079a9c7304016737210501d8c076e03b8938e08d0a076566024bc387ff939900ff807de07df03ffc8d184bcc43f4338e2603d395c9cc28fc79c8b05ba6722a2e7c0c3207fe027691a141faecbce671c4c4383a181d380ea207522726a13b411ee4e4e2699074682bf4e2ca722073487ff8110c0e640736074b21d340ea004ed9c570fff271c21d0c1d8c078c03ee01f790fc00fc79c7504ed9c6304ed9c0504ed9c6504ed271911bb90bf4074e03b74df9879747d987ff81d280ed40fee43fd4e2ba3c2ce14a71121d240ed2079203ee01f741fde07f92342cd22820033871081a0754078b81e626d7416e59c2885c403f2138588d183f5a157c2305926d04004244b380908120816022281d080e984e0703a2a33389a564c061ccf47880733a2bdc096247651d1d05b966fc217080ed807e126fc81df98d184c060fd3468c9ac94ded475f01f200f924df1634281446660c1de18d180f9642ce4bc7a6f422af88e68468c42f94dc48200212259ba8840c0230011840ec4076466e1b376c1d4c859c21cd4bc382888d5940cf8048042c892f0d08651da69ba2854206674d39a6e43372c1f5e4a4b5e5121446665d30949a64cc249a574dc347d7a33389abf34ca6653358e1ffe4d6226daa22fc0e640756076ba3b789b7246850ecb0abe269930bbd0af929c61ffe4da643aa03c5c0f240f2743cb11a300f1acda942ce1359077352f0d199c4d2b8eab05ba47ff936510b9c074d03b683fdd9b3a46850fd50abe20619365d0b380efe46674d5fa201233389abf31461ffe4d8703fe83a581dac0fbe23bd22af81ffe0cce269581df598a331869b00874903b481f740ff44bf9455f4d228200212259ad08460023083af80ec407700637833388d18473466b502bf89786843221a503a990a2247696345a15f61d2416440b38f0a6833a468506671357a6014333a695c333a6aec1229125e0e6e97f505119abb4d2b9a650c6f2608016e90c868fff2346134e49a9285fe05ff83b781fee87ea66a5ace590d9886cd2061b6d0a607a16607efc3ffc9a88076503f423f3e699c3ffc9a7e0ed707f7134ae698c12299a76892e860105981d9d4d2b2696cd3187ff83b1c1f7c87e203ec334ae62ad34ae2ebd314662dc3ffc98a24bc3662dcc0b83fd131807e7c3ffc0a224d2143a481e480fba0fee47f781fe899703f3e0b728fff268ba170c0e9807e103ff03fd90fd2cc6e94274d156611878d87ff933440ffa0e9603e803ef80fd084d42177a8bf50d648d6646b3a1ad10d6a8cd60336019b819bc0670033a019d80cf8069c0344834bc0d040d27066f845f009148fff238f03f997946c68342c8818e4979887ee59cb3324d0d9886ce46cfa1b458dc806cd06cf01b400da4071006fb837180df4488f027883e1d0a24099e195a2dd6d08dc047a058b023f9093284665ca94ccb473f01d080ea007455178493b82dd2190d99828b9f030e018781faeccc025e72d88d9cb5300d997286b2435aa7f2019ac0670264e22fc917ecbfba4544a6287ff92f0d0b224cb143e8216603e6410010912cca642060118008c2091f18af03a991d6c8a1e8adb0fff265123e7d0b303e5e1ffe4c91074b01f780efa851199330676033e0337e26d43ffc0f72cbfb517ea1ad561ced0ce1ffe4c3e0f5d040048363237c0b300b2e0370a37191b8e86cd036801b480ddc071c20a5071556f6840c2026d2130c98e2c687263d2205a63843338080085b96637a15100a8c07a947db330d47bf4399e62dc1ce062192fee0b303f7a1ffe4c682630a3fdd0b39303e0c868fff032601d400ee007d5262d87fda62ea1d240ed20f9e98150fff26074bc3a62a2167098aa4c4725e1a1f7261fc150a62141df00ef423029787372526021310c98904c4b26254c0782210779a6210f28a5314110877f41229125e073442ce4bc38221078083a203b1c0fcb30360ff5302a1ffe46e442a101d0c1d8c07c803ee01f791f8f3096148c08e6206b235591aae86ac466b019b00ce0067c034e01a480d300480429b2c8563f5c8bfe49dc309e538c3ffc09640e6e03ab01e241e2e07920793a1e580f320afe2608ace591b3e86d006e3041b038a4d6ce38a52e4a18df0a8a8187100a0b392f3e92ee859c0ef54bcf0efb0fff03b512f447f743ffe3be4167008852f0e08843a9e92ef298a1ffe07e843ec01fa81f9e076507ebcbf2866742ef874f4be7a5f881f600fd40fcf03c701d1409da4bee949704ed02bf0f369e6ed2fa53f9022fc4667014461bac5aac199d181e08028fff02090209808860e66073f83a5d0e9c075125ecb1a300e8c85981d1f04ed02be11e140e8ccbc3422101cd1199cf1920ef8859c94c50b360fdd4a6265e18fd787ff83fdc0ffa0fee25d287e887ff81f411f4e0fae9611064347ff92e950c32064e03a801d480ee0077203cc81f541f8e07fe03fea13b4199c0afe25d7214f409624ba60f014ba8429f029fc80e0078042be40a083f8a2d1deba415f2060c3ffc95d84b92428a81cf81cfe0ebf03c403e381f3e87d103ea013b492740c6f06670cb4c8d4c4ad11ddf0fff25c6a1d440ee249360ff905b947ff92dfd0b8405c303a601d380ed8076e07d303fd909da0c6f2508cab2866712bf009da0401424523ffc96d684430447811281ccc0e6e03a183a5d96dc8a2623770734a5a9a1b400e1b1e261ffe4b0525b083b581dae0f2703e801f781ffe28cc8acd0401424532cd5117e08c60463811940eac0ec625a6031bc876285ec25a80ece86ef038380e3913ca168e0a9e02c1ad89056752d250962469f1d4f46a002be91da81d4e875845130121995d006dd46dfa1d690d9a06d21ab18d59c1c6c0ddf1acdb1b006f690b66080085b96584124e8963889672596a14fa01051db9142e4b2905130ee6847b81448962cbc8703680cc311b8c071903960441962920b6f658ab10ca589b00810a7c4b1643680c5243ecc367e57bc12294370190e0800848964ef2118008c233e223b72285c92f88a261e43c56d875f01e240f91298a0800848947ff81028102c0444022281cc88d3c3a5a13ac09de039c0c5f00f032bd61c1c071c94ad0f3e03ac01ce41ffe4a62146603ffc94c407d08acd0fff02bd12b9d15fc3b5e144d294218de04ed07ff92b8915fc3e7e0b728fff256a217100b8a0e9f03a883b7c0fac07fc656b1284477fc12c4712d2b461ffe4ad0457f0f2785134ac582002122594e84ac8440b01110088a074c8d350fff255aa2bf83ef51c0d200c8e56472ba1cb10e5c86cd06cf01b401b4e06dd037701bb01b3e071c03723c0b87ff92ab115fc3fda7558077e4258828988e06c1951fbd0fff2554a2bf876b43ffc94c407d0066712a2c8dda077d426a028989518342a07ff81df59526bfdf46e32371d0da006d2038e071556f6929ca1ffe4a7523bdac95c0f44ca771ad687ae87ffa8cc87ff91da88d40077d45130d0a851980fff03d1329ed7fbe8dc646e3a1b400da4071c83590fff253a929dc80da1eba7966bf6f582705ec7fb90fff057f0e97a06107a28298029980a6816a94bdf81b151b1c86c8466b019b80ce00674033e019b40d071f8a94968fcf652682bf891768e2f438ca1b340da006cc071b038386f6847e74567214f0708e8aa662f70488436eb236206c4110893261df209148643650ba1468146c0494064b83e59947a857a057b1125187328442932704d40667128740f5084ee250881de187320a2622b5328a48216b25703cf2bce90da00daf06f781c84805acafe0bd822fd5bce21ac90da00cd606d7837bc0e420676195fb00b5db6cd58c6ace494421cc91b0815fd1266199c49de42bd02bfa508423dc9289249611ef264e517049f324fd214f814fe066903340333c200c8e56439621b340da006ee06cf81c7093f80ef66303af93cc2dd04350bd9279693ee0ef645134994a4ca214480f80c8a7821b053d053f012c420d88ef64370a3719821a86cd0368017b00ddc0d9f038e1229c45fa87c043592f18519ac04328e3f4992447b9264c0a2246a024db215000a700a76029e841b1916e86e1437221b400d9a0da7038e038bc1cbc072e2177a16e945fac8a703f321ac90d6a87c0466b019c00cec067c066f913681f9cc0d5225e8174509a4787285de848a517eb229c0fcc86b246b3a1ad50f808b47066b019b80ce00512033a019d80cf80682066f9136822f80fce64ca2401921ce872e45af0369c0af806e4045f211790932849a8193172a8edd4944924d498e429e812c492723bda6b660ef659e08d6390da00dde038e0135038020c6f2303a289892fc8a7f08032de66371d1be10af9000e92f0c0d063ba217b23f4c289877bc1005091485ba47ff82a38151e054803e481f741f7c85ca03ec2333892a2077a425881108144c49541bee21c151c1c8e0f436681b400da406e1072b01c64220c8dbf080302dbd6d3eb134091149520b60c76e8334c5d8a34f82bf8928c43db42f601f69158e8b4707072f8810da122de0cd240da698f4936249e23fbc927e857d8dc30afe224030f7a45dd24dc15fd0f1e0a7a0a7e1c50c8b787d346e483eb01fe492624930453f35b3829eb5b3a473a37191b8e86d003690367c0e3833961bda1043ce2ac1444080285ba6478a2a38151e07c903ee81f840fc837d7247da10c809da0cce24829243d144e051207bfb1c9c914e477887870c6f23ae31c9c200c8e5663bc10f6d0d9a05ec03828ac7883621b850d9a0705247e11c9c8ef043db42f60ac7857f34c7a01c241b10dc284ed036681c146fb8856542bd017b22b4d23990fac07f903d8213b891c0b39646cfa1b401b8c106c6b6748b6246b922b11fde0f5e42770e79d0a7a106c46e321b401b3e071c1bda379b938837b4a46a229f87948d6ce672c86cc46cfa1b340da00dfe071781cb015fc48b7245d84dcd3f3e11064803015f07136c7740289013b41fbc0cce187d0e7c9914e1f060914864342cf02cfa1f041501b91c12290c86851a051b03e9809280c9703d4213b88f0804ed245482bfa240415f6047416603f6d212117cc22fd431c81ac91acc8d67435a21ad519ac066c0337033780ce00674033b019f00d380689069781a081a4e0cdf243e012258d40117c2440023f991020536452391dcc092289df049b09b6d819622de0a5d21f608008471046fbb439b9308fe8523010010912a2fd45ef818e40d648d6646b3a1ad10d6a8cd60336019b819bc06700338834380d380d3f068f834bc1b2e06820346836381a4e0cdf029b3214413be0501487d2132008fc08df023e810390922849d025e020fd8d402a5e09129017028e019252604049144db832fd129e139208008489517ea2f7c0d648d6646b3a1ad10d6a8cd60336019b819bc0670033e01a100d3806bd036001b241a5e06a9035881a081a9c0d8e06938337c903a8471046f810390922c823029b320040a3d1fba0a5c052404ff080750c928ca60c7b04004244a3ffc09048480420c01039109c04262401214b80a480a470324a1245119e049c04ef89b6d0c5c063802d681959734e0612060f0fbdc2bc45d9d0912a2fd4359235991ace8cd60336019b80cf8069c0360034bc0d040d8e029b2405c0a380649517d84918324a311818ae18f611cc062e21f506d006cf810050b748dde070701c71be2410010912c08008be022f908bcc0c9449b041a19e1c10050b748fff020a812d812dc0e6f075703c581e4c0794479783cd88f6ac68c117ea1e390d6486b5466b019c00cec0cdf23d50e55c8f52853d029f028981dce917c078fa2a78168e05b861e2b75da3d60a3d818de0cce234601e39863ec5681cabc3b1a34601e390b303c7e8f2e8664053f819a40cd00ccf0803239598d1806cd03c721bb86ac089af4221017b01dcec6a087630c6f066711a300f1cc79119f1c764853f012c46e468ee7436811a801bbc476b876343341d1f057e208630449e6d41d3a344cce5910fc06ce46cf036b81bdc0720022cb2bf8221077da3bbc56687ff903d43f4415ea3b6c15e9db343ffc8d181fa26e46c526080084894467811a08946124618df1d9215fc46890fb105ec135f057d8d2f04004244a118008c223fa11ef1a228e068432238e11d711f1c0f8f2346108e83e541001199c4754420683c5c8d18423a0f1b04421dcd05b963a7217100fc8468c211d0fd682dcb1d210b8407e12346108e83f4d1cc48d8a4734239b91d011f5e84ed02bf3419a34611ce145fa86b2466b019d809da057c822143768baf0400440b11a303a2c10010818468c0ec90abe0200a16e984748542054702a3c0e8407622392b1a8008841dea15fc43db5c4fa17b00da00e0e158f067682210b261ba184838200a16e9082a04b2025b025b80e6c075503c501e301e5c079a2346033380f1c84420773ade548d40395721c6ae27d0bd806d006ef09afa38021e308d191a620800c6fa420683c5c8d1839e70f1b46c32362813b4199c46d9636e11a300fd2074503b203f580f94057c22b4a8bf50d6486b5466b019c00cec0cdf08be411082be46e182f6104384db4db356ace35631acdb0f9117ec3f182fb045721f5f46d54bec01de566723ebe8d1807e903a281d901fac07ca077b3181d0bd80be6209cb04910af428b8208b100987ab415088d181f62157d1a866b36b9b44244a17b417be22fd4359235991ace8cd60336019b80d920689068f81a34136e401f452f014c46f4a8c761ff1a4c09183c0455032b21684248c144481a0b8ec517ea457034e500e1cf3c13b40afb023609da469a42bd015f624dcf3698048117672aeee728ace974343592359d0d6a8cd60337019c00cec0682066fbc5c855f4682833e2c8ea1a4413b5f9ac1669f7941434143c1eca09da057e7e6b0a1e656d040042dca3ffc18de0cce02f9119610964096604b3812d0096a0735073701d500eac078803c483c5c0f240f2743ca81e580f30079902df119890a7a0a7e0258813b40afd16ce8cba0ee6428882c9c09db0d6211ee04ed057b9164034ed04f60b728fff231b218640c340c36032403a7c0ea20edf03b881e680fc807f903fe319101dfe84b10276815fa2c741444164e1236165ca1b010d8486c4466b019b80ce0066a0677833fc0afd03660b728fff230f21d300e9c076c03b703cb80fc20fef03ff02ddc16fc0646064703fd98c42077e428882c9c09daddba096204ed02bf4580a3081184c8c2c461943a4c60187ff9181c1d2d18061ffe0f9e23038f9f87ff81da48c0e3b5a11ee05110593813b40afc087722b88c57445e9033e8baec60042588399c1d4c0eef0276c0f5a2fb21d000ec00f1603e483eb80ef0b78503e6213b6083413b48be20e67075303bbe07ad17b08bd488bf039903afe07ac110c1ccd03e28bb6413c22f2a1d881f1f03d68bc0878a02bf0ddd07de43e5e81ea875503b6916046f0cf0fe0ea0077003eac0f5a18b87da83b201d141dec87ea03b281e380fb00fd707cb01d180f9404b10276916ec2e5445c2145c106350b220a262082b26c82bd1042508640a2619362a2e00b230636200c872c43680367c5170418d42c887005e4f410010b7285f222d1a259812ce04b4025a81d500f2a079802df017001dcc8b27043bb2ff82dcb16690b880c8f076f816f00c8a0eff4288c570a2cc315c83bcd165575248b270efd45934593c592a2c883a99e6ec14462c3416447de03c7a8aec0c77436021b0934548cd60337010e1f705055d08008489423001185c6141646084416e50b8405c303f4a3f790be43a9242c882c9c7de01dfa0b220b2703f82fbc877fc2c9d99bcfbc43a2cb2e50d80923078cd38c1517ea4ad824042bfa24a4e681db3415f6045c15f5e4d415a48980450a62a6a29f88ab60fff1998a1b401b8c3fdf8a170fff02f608bf50d648d6646b3a33580cd8066e034e0347c0d04068d06c744d28244a3ffc8a2c85ec05f308bf517be06b246b3a1ad56c900cd60337019c00cec067c068701a500d38068206c70337c8a50846e02be114a80f5cbf9003bea45f011fc88be422f224d808ac41be6b36917c6b5b0fff048781df522f807ee454f02b390e0a870843668369c0d980e3603781145c0f5c857c6b3704ee6f31342a22862b1606c90048862752ded00d9a3f3f037744f287ff90bbc3bec3ffc1fccc4e71a1503ffc8a00b3314368037187fbf13fa1ffe44fd21ba877d9b240243d0910c4ea436681bb80e0a44f2438ea369c1b4d13b20b74b7b405672159909b48a9f6f6b0fff137587ee871b10da16f68fcfe0bd822fd4359235991ace8cd60336019b80d380d1f034101a341b1d1356164c117c0faf2dd216fe45d061ffe342907ff81fb9153c0ace4382a1c210d9a0da70366038d80de004da5bcc0f184098607ae47c3a2918136efe8e09da0fff225cbca582dd2190d0c680c676f410fff028903e1d0f72c2ef517ea1ac91ace86b5466b019b80ce0067c034a01a700d040cdf08be0d0cd0c7444a202be344ca0ad040e880ba1474148e106f4467823f913ec27be892a440f473f03af80f9004ed89290789881f44802207a12290930092703bc212c418de0cce21e1a17b0144c364802442cf687e7e4368456721b34153c8d4e0914c40f424c014541f4c07d62228a19900a7c0a7f033490f0d45fa85ec0359235991ace86b5466b019b00cdc0670033b0347c0d04068d066f845f00f988a9e056721c150e1086cd06d381b301c6c06f01bcc0f18409b487a843df2130c6b368a460308903da218033388786a2fd42f60359d0d6a866e03380353819be0acf08be01f31168e0a9e19ec22b390a7a0a7e0382a38390e10b6a6436681b401b4e0b570366038d80de037980993c0c682fc0289c798833d9436801c6488328a7e027702dbd818c8b57220d245f119ae866d4336019b80d520d4e0567815f082b415f1a80510290e0a8e0f438421b340da40da7071b01ca40de0adee881a8a7e6d5f440b1aae36a0853fb6af8200b0da1159c85664366815400ddc3561082d05ba4321a3ffc0bf405fe05ff83278193e074d03b681e580fa407e007ff03fdd09da36e021f103bf987d843e5433242ef82f603f7d153c22ea456721c311b3c1c1a87c63f7e61ce1ad6168ef532144c3e571fbf05b642a005b58717a1b340d98ce5a0b72c3cc42a1017181d8c078c07c701f201f7e0fc621e330d280ef284ed0288c2a2a1e1a12c80eac0789078b90d14867eda82112c057c117d43b1428a81cf81d7e078a07c790ed5678485401b91a1b401b3e0e0e038e39fea1d903bbd0962da820a230d02080285ba61d222a38151e074203b103b1c0f9207e103f210c6086ec1dea871a8a170533814440a1c0a1f21cc10e5187323c2a81e904421d4d04420ef1040142452209c092d03ce871c873603aa81e686f2a84b186bf0f6781e905b961bfa323c1d3e0edf03b881e680fac05bc03228b2e5868084320276bc52a1b3239f81d7c0760078b03e9886e884b103bc213b6177d0dc4200413b486d4436c86d30b261bfd0de103ebc917c827f08f702be3700822110bbc3bc41b301c6cce8209da435d439b01d541d5c0f2e2177c33e9b35215f1ade50d5c86b288bf03b74300a0cec340a153c25f821910d510edd0d160800848961a3222fc08c0046102be10d2011fc0ea642588cf05895c19f1490819fa860033c242a00dc8d0da00d9f672d40dc453f36a38200a1229863e84120413011200892073442588110a19942d1c153c15c60ad20afe02be0d6f01cec84ee2192214e4199e1006472ba36781bdc0720657f0e8f45a38cf61220c96bc6f69040142dd215f0861e8a8e054781de90962ede20cd0100642da039590d9a07100391031382c142bf8860884b1022110371144c07825dcea2778199e06686ac10ee702b48ed950864dbea0802848a441381050118c08c7023201194092a0496039901d580ee442f1216242d582c890bb90af8f1921d4e84b1051310988121c86dd46dfa1b340da40e3606ef8383c78a204421bda015f00b74c2d91ade02bf8804e1d6a72aa87585fb80e6d03ad4de1085a00ea742589098a0d3d098522f8399d029e8dd5d1d9c875d595a22a78168e0df65c74858382c8816600b3837fa1bc210af10e6442a61d4f0e8e215301de00ef40ee72153906350a7a106c4370a37191b8e86cd036801b480ddc0d9f038e0ce586f684113136d0a7e84dd04004faf245f0827e8bce1ffe054203a081d0c0ec20ec603c601f200fb807de43f003f1c850e853d053f012c420d8877946e321b401b3e428942be03cf971d4bbfa1f5e8b27831d427a07d7a5f60831c8b2702c881de584f60a261e770c97109dcfcca81fcf27a84de8591213a81de56675064611ee0b2607db22bf83f3e3396790f333a84bf419d213525cb88291076a84ce41572132172a8200216e50965054e787e859c709509de0eb140a342bd37558200a1229834e88f721282231808ca073203ab03b188146c15702bd03b396e9a1d96080085b960efa15080a88054502e301d040f18040502de90639157c41e8211c83df96658051220a521b400e581006057f38a2a0fc308d50864332c73cf04894c0083ed9165c421a515bb087d0d8286c3436224bf90cd80cde033804a4c1a2e0cff1558a1209094c04fd026a9278863fa19480af8336a1c878618a1001085018fe8c3f057f015f09f2412250d8086c2436224bf919ac066e033801a0019de069e067f907980a6c8482425301245126c08be42bd38a28803239590e5886cd036801c141b3e071c778304894324a1b150d908cd60338019f00d800683063fa61681f6c8b2e20f08120927d049f20c8822ff83c50489497f21209126e49f283c0843273cf057c677741bf20ee304f03a2d0769096507460800b7fa1bc20f0fd3ebc917c20ab87f20827e3f3a080085b944b30259c096a05be02e007aa90f1a8539029f0401910ee0e574396272a91b3c06d065e7040042dcb06a8833a3c3f4259025981e2e1eaa429f040190f02872c4396a1b400da40d9f038e0ce586f6840c238ab059820ce83c7a0a45067909640736075701e301dcec1571e1fa16703c7506710af8f36a8318418d42a103b180ef2c18e42ce419188032f1690e58927962570a2602210c7da09dc5f61826d06160c0c10010b72896604b3812d0096a0756829f415720c10f289e1fc2898753c1005091485ba60b021050118c08c7023281d581d4ec15703b2a1670121c86dd436f21b341b3c0e26071b01c440af8415b063f231fd1d9c862913ad830fc0b0a855103b42ad042e8d0554787ec15620ab85a2c77b415f124341225122c08a681b7057e75010abe8299040042dca259812ce04b4025a83c5c0b7c413d1dcd3c3f42ce230386cf8ce59e3041001787eb7fa1bc207d790b300b2e08be01fb108e43837081d0a263899057e79b5044202ce326c82f6017c8826a859c0f4141174221070050ec8074507d783f580fd207ca06cfa8bf50da006b25c4fa33580af40676822b04015c4faf1380da00dbe0376837780e38379c1b4fa122109b4bc617e7133d10f4104e080cb04320276c110a06107748b7a2457033b4fce422f503083d2503083d04e682084c13b48aa414540faced9a0ec8f3420ec8857e7e13057e7de51c0146cfa7e7c0da0072c08030c52574bc1d0c1d8c0f8e07df85f607d52f3ba1cfe074e03a3215f9e6ec2af881c20eee439a03a9c81ca86d006cf837780e3833961bda0cf8478c28a7e71470dc60396041b0200ce28e09620442039e03adc67c2eaaa7930f0fe089c22de2d41031209dae3f60dbac0311b7f08e630a5064345a3816d50b5c40c70ca13c9b787f0cce02f90e57c0ad2efde080084292f8304005a1b048983133c9c83d401eb46e46d63a15fc1faa77da16ea0c86864c0326901d00f4a840044ef102b50a600a66029a05aa52f7e0d8e4364219b80ce0066d0341845f1da3502850b2205112051a8bf50d6486b5466b019c061ccdfae6f08117c779940735e32217b045fa86b2435aadb6519ac06700368019d819be070a0386845f0117c889603f8a2a788ac50200811222fd1940845f1caac1ac91ace86b5466b019b80ce0067603410337e03ac14c014cc05340b54a5efc1b1c86c84337019c00cda068308be331b857f03f5d79ba88777d0308f702be015a60364d59e00fc13b480cc8abe057f0d6f06d18da467e683f5e73ce0f56601421b401b8c0dce037a81c000e14070d038b01cb00e6005682029228fc0a40334845a3985b8245216e90c868541452b82958638e8650424cac5505e02914b460701144799e3a73562c0fbd415cc89bf423502ef80ba28c4f55fa21b48392410050b748a8e054781f740fc43b760fb106cd0369038d81bbefdc208a40459422ea10940898d486462810065974c6922dec40235ab286769ab18d66d803ed6b667c2e28a080088ae03060117508bc844d02260d485109c084f2004233580d3806b9061722b580c0827a0599821aa90a5c0670034831878244a1a000d180d1e1f7604918277027787ffeb5480d050f3742f908bf56ace359b4359235991ace8cd60336019b80d720d1f034683638091289b71ad92ff910a4a05260248a1925089a0604022ea1384617422b80800845d480621131d9ac1229095c095f0933048a47ff833380be422fd45ef81fa10d648d6646b3a1ad519ac066c0337019c00cec0d0e034a01a701a3e068203468363819be3f9003d72d66d0f4489b704ef0fe80121e84885fd80fe8d0a4a0a460837a3e1d09340476024caa158589c371a080084c3042701369081c86ee4417020bc0d9a045d5e5ba1154093441be20189a5d022a906f836ea36fd0d9a06d20366038d81bbe0fff026d2f18409860f8743dca2918202e1302207b04ee1bce21b401b8c3f85024421b751b7e86cd036901b31c84c122908cc3f71024ca129014ac106f420023ffc0f72bf43028e03e1d0a6c85240324a8b290c4204bd420cbf3787ffabb19fa605ba87ff8fda85762048a5faf849987ff81b851b8c86cd036801b746e4807e85fa501fb9798c3f9a080285ba47ff8fd2511dc047507f321fb911ae04165e5ba36990d9a0da7037701c747e9407e85bda0b2e8459e26da0b24ea021ffe090f436ea1b3479663cdd0fd1099e023b0df1d7942243e080287085ac6a369c084406f0136d04567b7d10356f21051c08341a159f10bcdd830c81ff9f3743ffc7e4087dc03ef23f180be43f2943348fb7c3ecc33387e42b0c85e4f0c9710fb2853a1991bed89994b04d9f872fc617e2e876903b603b7c7de405f22db73f001eaf05b94b658fc410b820bf605fb817c8b7ec5fb97e101fc21ffe0ff603fe03b582dee1eba7de41d9a1ffe3f044bf72fbe9f80c3ffc7dfa11675f7907fc87ff81eb90f5afbca1fde07f908b387ad87f781fe42dec1eb60b7285fc159f2d45162c0c8519164fbc10be4f36a7dd68515075f01e25f38426ddd1fcfa207d563c5a02f90fb84144c33231936214e87db0fa0e0a28fb7e0cd4e86e655a3308198f21b400e583eb118283e8382770b51458b03cc653cf01b750dbc8dbe4366836780da006d5036b01b840dcc071107230397c629284014245216e90c868b4705b722d780b5c0499422d0194111ac2d9f4b590c7400b140588020b21745134c10c60dba86e043668369c1c6c072a64f53e8d5f542f93080342898168e1c0143662367d0d9a06d0071782db916bc05ae02452190d1b8c0dce03960cd0109328650446b0f33915bc1c01436621b340dba071063090cce1f41a29fc199e06687cf505fa03b681e580fa40ffe7cdd056905a3be4b8b7a21ac90d6a8cd60338019d819bef7020c86be761f3a21e25f274190d0f90f93a7cda3c5a428a83af81f4c07d602f93cdd82452190d08643e58428a828d81d7c0fa603eb01f390be4059208b388f14651e87a843df211486f2c9c0151848dee9f26864382dd2190d0bfc0bff064f88ba91c2eb3210e1b06435e2d2194163a61cb27b7a85ec1f23a17c9eba410050914be3a42218223c08940e660737039fc0e86074e03a88f885ecb4f8c50bf4074d03b681e580fa407e007ff0f885ea6410050b74be1e42a102a38151e074203b103c5c1f1e07c903ee81f840fc83e2003ec2f71cb7a42bf82d622b1e0be43dca1f0d2d5707e7cf6180e8a0f9607d781d901fac07e903e501e34144c34054359235991ace8cd60336019b80cec06a9034103538159e3ddf0200af7d50da00d9f06df037781c3c07120487a160079b00416442f05ca826d412290c868daf06e301bc81bde0700038b01c640e420b6e45ab841582e560f5659570bc04093285b142a0a19885506baee091484320e00ad66c0d9886ce46cfa5cac1eac86cd06cf01b400f4086e50717837b80e400dc603790f33c655e2dba0f1cb957022133d8835921ad519ac0670033b0337c217a045e577301151a2d412290c86bcda1ed122cf80e94076903c903c981f3c07dc03ee83fbc0ff007f903fd02db91c5e8719436681b400d980e0e1ed20f3747e7c2bf86256dc3a0802848a5ec9a223c08940e660737039fc0e86074e03a88f3740e8c8a9e057f11159ebe214541d7c0789078b01f200f920fa607d381f581f5c3d861e6e8f96857f016e11c5e8719436681b400d980e3607070c4ad9d1410050b74bd461ea60f5d07ada8a8e0547bb7982dd2190d0c38061e07ebacf1515fcf3167aca3d69479701e69eb1cf5987ac6bd570fd33d571fad04b21eae078d9eaf21d540f14078c1cabbb899eac23ebd15fc334c088321b41ba3cf559ea9ccd31cf3c1f2915fc334c6df50a261ea681d9076cc84320b953cd7857f37ae82dd2190d0bfc0bff03f522bf9bab42af87a7c85fa03b681e580fa407e007ff3cdd8200216e57a16840d02590259812ce04b4025a81d500f100f1703ca81e600f3205be03c8228987a5405927a4f3d281e720783845737738667071310a1c0f0e42aa8f47464d884ee03c1a22b9ba2410c8380296e602b12d0180d9c878346a3a94491b3c052804cf019b8181e0dee0274a33bc08a4117a080085b95e76a15080a88054503b081e301f1c0fbf07e303f1c1f6cbcfa450b833380b24c13679dc3cd7427701ea50c18331d435421aa519ac066c035c81b19286410c9a0ccf3950c32077003ea81ff80fec859214a43a809e70bc3f82770cab43802f35e79b6305c182d0f370772eed9a0b243b3e0b241f360e980e9f64c908d74697048a577c8c9b1650433080487abc1024cc1f29db342359d3fc12290c86864a02d20ccd516bc04994290b79493cf30509ba7871182dd21b311b4ca7be43668369c0e0a071d188782b390acc8a9f02f505d18200a12290d9806e162a10401424523ffc0d9806e1071b0ded06f308ddf4369036fc121e848858a907ee8513077d827707ad87ff87b98b45a303836ea1b340df013c678b63c5a5d2f06064ce50abe793132810bfebb4282768135015fc057c1b7d2f239790e8a26047b8cf85d5b4f1c4790e88f705130dc7178983aac7553048a5e3ea1b401b8c071903960401862920b6f59e9b0fa8200a16e91b3e0e0e038e0ded06e24056645672c3e90aa20552672f05b9464783b7c0b780645165cae2580d808cd603350f19522f8e97a6e383bfe64ae393c08be3b64990d89b686ef01c7038aab7b4643717fd6637053e641b053e0803239590e58872e436681b401b4ecb560af8e97a0af8393c0bfeb5be86cfacb11d4c4f110788e86dd436683959e20c1d996f5cb2c4657706e446d381cb8200c37ae0ecd3bb74332014f814fe1006472b2395d0e58872e4366836780da00da7036e81bb80e0a06ec06cf81c700dc8057c785104426f2b38c11d4d05b95e0321868186c0c8f032403b7c0f3407e402de0191418ee86c0436121b0d19ac066e066f019a819de0d760352013b45fbe3a5e47eb210c822f80eff5bda012216f3004da481ab79382002122577d68460023081188123e075503b101db0080631bb42768e30438023a9a0a2233665deb0eaf525dc0c2f430c2335865a006b24997097f02602efa82dcaef5117ec0bf7079701f840c2886b946bb233580cdc066a0361013b4752407e95deb01df962562d4514ef2ffe8288845f1c91413b4779a878a07c78cb481dde851173df3bc776cd05111bc20dfad72440cd6722104321dde8e680772e3bc04b6802bf99d041e381decb2bb0fcd040142dd22a38151e3b7612fc87d88200a16e9741a88f71d38015f0770c3b7544b7025bc0eaa078a0797013b4772c84321dcdacaa0650217fd1cda01e1109dc0cce1b8d8bad43c34cf8c460ee27e772e078e5cab8d6f1b354e4f085eced087726bac972af34a01dc4a45a8758a324e1947ae57c0f0884521dbf350983c72d6f00884d9aa080285ba454702a3c0ec40f8f03f0813b5dbe4303c4a24eaee4a84393c1dbb81f610884edda217ae50e15fcd5d2757ebb7142768ea49581c13b476443b241d9cbb69835925e9919ac045438ad3b6643e521109d934ed4064ae040042dca117908a804561a2d0ed4d19ac06b90617a8d350c1206c845c7219c06510068376870400433501a01da1c10010ccc16a955d781b150d908cd60338019d80d06045e422a011587074103a650239554b54a1b150d908cd60338019d80d06cc6e08640a261d9a22bf8b9542139a90c122964d8aef91aa38c8915708320803680243d0932871904ab02db9168e1f9a0f948a26756d076442213af182002ebb908640434021c0ebc4081c866a466ba19b519be8cd60336019b80ce00694035c8347c1a5e0d8e035a828980912848a42dcad4050a2c0a2e051781460739684ee19362bbe45708320818ee012650910890f43dea3d9908cc046e04770143063800502588c07cd8244a247c144cea920800848942dca15a475ba846002308247c08060a2618c689508158c856242ab02e3949221aca75928cce02dcae57c757a8cd603590e6791a8e86a44337033781aec06c3030c230bd0c120b8e45d30bbfc63fceb1472be324e12a13abb8b54a1b151b1c8cd60337019b5d5ec13b47572eae20cec06a205632e8782b14cf04e00c2898756aeab665a6c8ee6b1c86d006df012211f2e8b4718f4280782dc4ea89d55c27787a34ea2074e2c9b272aab7d642700277873683cde0800ba8b091304004244aea48751cba8b1d440c9b122d404ee050f87a6824521b31305293734366825596a0c16e517ec0bf703b625cd82002122575008460023081189ce8cc4986b1c86d006df0375c1bbc07281d3f0488866724b68228ba738200a16e9643489de082f8d05d0c828b8f05eb013650844130a169c0a3f128f356b2e5505b9430d030d8186e0c8f032403b7c0f3407e402de0191409da3a46450b814d00af83a52063ba1b010d8286c2466b019b00cdc066a034001ae019de0d76198d90ba82190e93c712ccce2748490bd421c019a934460cd6030c235bc0ad21816747a843205130e219d20ce8447eb442f474243f5a0c18052509c90a261d080e8517452866a4336a33580cdc06760351035bc0d720682045f211790ac4ba2a02ba8181430b4cc24244ce86d0cdc069606a382b190800b83d420021078107c04f81eef0400445f2e15422f4100119de0682022f21150081caee670750fd642210e25991dce259a2e415e80afc384c1fad05b95cf02285c7400861a032403b7c1dfe8f774667031fd6e66b6bf0d8104ed02be39fc83c50ce803e5416e573e48bf605fb81db00efc86165cdf01ae52460e48a73d8875e0777ae3b10d38b6bf720d39e61cf40333855ae1dda7340e47215fcda82080084894230011841d4cb15e718304004244ae3a10af4399f42190e74108c0046102310247c0eaa076203b603b7c0806c6ee737c39c84777a21dc15fc1f2a1e9e96d8045704e482dcae6e10c340c36077fa45f10cd48cd603600333863bc16e517ec0bf703bf213b46ebc45f209da39a01c9e042f5ca2410010912860c086b84590115c045d4226811300922b52142928213918b412250a6c8a470292012450c9285a15e1f393c22f904ed7311378f0b7304004244ae6340906848242388237c081c88ce0248a1a0119ac06c0063f231fd0c5a85ba19fe86700362031f9707831fe080084895cbfa118008c2091f03b603b7c62c2c62272e83964432403bfd72ee866a466b0deadbf5ce5d415fc3f5a6f56e4ce0b728bf605fb81df90c2c86b9435e233580ce0066a033c8e4890a680a1e1cab29704987ce5250a683948450f03d99cac419a919be8cd6033801a880d7206b55615389572ad0afe0f1d0afe0f6d32811ca5a33580cec06b9198da18610d06b20c030211f9834001b15bf6ce4d01dde393c12a10e50c15fc3bda0b72b28e194281589117c855608ae86768335219b519bea53a466b019b80ce006b94a893906720f04005c95a33bd0cdc0d4705632dd1825e6103a080088be422f2ca3908a806a4420723378106cdeaa1aec86bc4337019c00cfc067971fb04895bf5a33580d0006c50b548e4410d7893d90338012450cf25b326b9230be09128d7649ec819b80922867e642f0e3606efb7989c7638fb834e21a791a7c8cd60337033780cd4067e033c0120971a0120e0b72b7eb466b019a80d8a16a912430dfe818fe84824241ae3412dae8ba603292a778244a28b8c024ce5979d41b343884df5071988489428b028b80ebc0eef4276833380a220536434e21a791a7c8cd60337033780cd4067e033c045f03ebc848342be01001117c845e441b15f1820021225717e8460023081db01dbe0ea658af013b5c60c15f9961c14446ff4120271228a67029a014441dfe077e03bd0e1504910b8a3077b215f8302a34a003baa14a009dc099e12e8a10c8651e84520274a303c185ea512129d09f90d11ce128713e86d006cfb85d838001c64220c8b6f42452190d664a912446631bbe84ef07a482bf0c9382e5290686f1b05b95c3aa1868186c0c8f02de019141dfe84ed1c41a45f10cd48cd60360063e82be0dfad19ac066a034008c390c7c86c14361219b00cdc06b806778cc6c302c16e570b28bf605fb81f840efc84ed1c2e0e1ac70ca1fa60afc061646bb2688d0cdc12f334590fde46670599462928f5e4368013b86f66339666630432043b8da803f4ce1240ef404ed0667384f820e329e98930d6390da0072819e38ef79c2603bd90afc92da624c37b4683509de0ee9383e4276b7cd8200a367c1bbc0e0e038e0c96c082cb7b41bac04d98276b83b9ba3040e8316a1f89c1bb8168244a12450af841a20800848946670dfe86e8404834241220d8119c3817466b01a000d6404914252822dd19dc8cef433c219e50cd8066e066f019c00d3406c2069f01af018fe8c7e5164a806451f415f1bf5c33386fbe04005bc2010396ff4048342412237808e237421c03233580cec067a1bf904698244a1a001a6c0491449b8dfc919de86784337033780d840d3e389f067c467fa8b2019ac06700362031fd4584860608008489449b023382be222de6636b2502daf04004244a19d80cf808be422f2120d09048936041b010a0094a43020af808ae08b2045e8200a16e9151c0a8f02b207d8827707aa84ef013b879bc1d540f140f2e03cd03b9d09da37956f990cce6f970cce6f95378422f907865bc2045f1ba1411d8121e9689141f0ace42b32defd108e0bbe672f04015bdd813610860105a0b74b7b405672159909b08aa605eb85d1953e05ba86cfa1b40664a9124452b9bd198a4a1b401b3ec726143c3dde19fc120e0d82866c068781a557ee429780a1c051004e325a1c266c19410ba285a80313168d86cf837780e38de620da41cb609b4b2c1136d05282d4b05111dcf08d6128f04014487aa77810bc269e0ac4b2854a71040042dca2bdc4a84375a19448c9ac2b14ca28753416683e64de000b728cdf491e973a82dca19a919be8cd6033801ae40d8006b5063f231fd40320ba62423059a1f2f060c04e3a5a691a3e91f72d530cce0b3f21ae50d748d76466b019b00cdc066a06bf01af80cfc06c208d1831f92cee31fe65ac185a1c5e92c00e3105280a110af712a13746821805668b32875a9ba822ea8200a1229118c046503b9374e8386242cc2dc43b39168e0598054f0160d2574441a2cde1aca1c1cdbfe15ee0aae0ac5060c2d3532ab0905372c1a19831fd3e9806210324a8b391b1c86c8466b019b80ce0067c033681a0d95b416e50b8805c5074f83b7c59728eff436021b1119ac06700335033fd177cc8542814110839a4289979d412290c868dc6038c841b10b3c0b3e0b6b0a266b9505b9436021b0919ac066e035901b141aec326f185f040142dd22b396264159a0914864342cf016800fda85b8454f038bd0e3086cd06cf038d80e18185145d535bc6cc30b4702dc238bd0d9a0e36674504ed1b7a0dabd0fa40ffe1b77229f814fe053c04ef0d5701e8ed5ae0b7486435b57a17e80bfc0bfe05ff81800193c074d03b681e580fc036de48362db44370cdb381dfcb5bc07afada11b4ec10051b3e0dde0707013690acc8ace42182aac83668385c45d43f7e6d9290da08b20435c22f8d66e1ebe8fdf454f02d1c0ae0870c46cf01c606d7a85390b710cd60335117c824522a78168e0570470ba1c310d9a0d9e036b01bd80e3004e842db2255d75dc12290c86b6a342cf02cf86d4c355c42db214f9ac9c15000a7a35930b6b36a0429e8d5b48364d8e82dd412c4144c243e0b7486435ae3a13b8144c05fe05ff02ffc0c000c9e0487a4071b00c16e90c86861c030f02899b16c16e90c86b685430e01878144c36236c59367242dd2190d6b8e84ee051302ff80c000c9e1b38a1b310d9c86cd06cf038bc1b5c0dee1b0fa14e5b02c3d7dae3c16e90c86b5c742ff02ff817fe06006c030f16079303cbc1e6c0ee743c22d639144c04ee460f05ba5b20a3e9c1f5c077843d42289809dc36480487a12216c9686cc46d321b341b4e06ee038281c74597405d145f7b1a383e62235c6b1a9bae0dba8dbf436681b480d980e360707b3a09b1f21fe86c381df20b74b635077f01e006b1cb57d4368017d417de59c60b7486435b0e218700c3c0a261b118d8b06c56243e6c5086de46cf01c45b10412210fe2a6eb59e2a438838341b310d9a071019e287f1824522dbd12ac60a60b7486435ae3a17f817fc0bff0300032781ebe8a2602770d8050d9886ce4366836780dba0dae06f70243d6c0a8539052b18298245213a1353204a908b3048a5af2a1b750dbc8dbe4366836780da006e1037b01c300e3235ee02dc22dbd169c049942560255c274410050a7204e844e7210b4082c855002b9211407a3c243d0910b5d4429c8d7750da00e0e13758fdf8245237181bde27d3027426a64139c84a904cf27eb82452d7310da00dc6038c816e116de8b4e62670e0e18a68fdf99f0b23b835901b151a6c12290c868a261ab5a1678167c07ad42db213b9ac9c33380a20d2ee6b6485fa03a701db81e5c0fa603f083fbc0ffc0afe6b250cce1ab18d59c6b36b56a0200222b80c18045d44178d485109e084e1a998271d136e868c4346a33580cdc06b906b388bf4617c122508bc906904538124568b41068117e93cd9999071999e08d6390da00e0e69cb072c6add040142dd21c151c1e8708436681b481b4e06cc071b036fc0de004164487a217854f8136a67a2b3c10803239590e5886cd036801c140e38ce760ac88705470721b340da00e56080333408370acf746e34cf05aa6c5ff519be97fa21b5067648b2233580d648bf60d04b54821af043009b50643478b03c981e6ca3ea0914864342cf02cf81e4c07f803fd02db915fc0e2f438ca1b340da006cc071b354999f08cd01624c06d0070733a088bfa2fd83348d3ec6a7a874003b001f241f4e0fae03bc212c5a3ec16e96a688b9f02e801d480ee40780457f012c5a6342bf9a964347d0d20866c033801a980d540acf4f4105ba4321ad4790bfc0600074f03b780b900c96077f212c5a4cc1001081c97830879040142dd2d445151c0a8f03a203b1c0ef484b119a021b401c1c04420ac9350b425883a9c1dce07341a75906c9a720d1eda83c273d14de13aa0802848a5a3fa207c124c34d70e69234d4a7508ae0993a1179159eb2c20ced048a4321a1678167c074a03b503c980fba07f803fd01df115fc051402daa38bd68d21c660dc28dc6436681b400e0a0d9f038e33a08200a1229104e041404630231c092c0ede03b903a9d15fc05140bfc890e828a05fe4088405f819eca122167b006d0038c81cb0220c8b6f4b4ba393d1b3c06d908db05f8158f051411a4a39390e5086cd036801b300e32312b02dc22d391a3c10010b72b4811a36022f908bcb48d022b0115068b417431a53a1824469a8b8e4bda835d9081c866e068b167b8200230bd4a740d764207219b8106e878a0dec8dee4366836781c5e06e2072bb22f828a011080bf033d807a3a2778464a234703212d0a10c5086d01c8f06c543632363919ac066c0337034380d14068903368359c2e86cc560cecb23a647131261887b41a9a3ba3c581dce8afe028a01108bea4d1c80ef00afe18930c43da284145068ba8afe03cf2d1ac13bccaea68ca117a1bfc8700436681b400d98312b67b3048948348229c68b417430ba804f3520d0124615fccc92644886d04f9f04004244a359d0d6a866e033801a0819be04914834040e83bc03bf81dce0afe683504004244a1ac91ace86b4466b019b819bc0674033b019f00d28069c0341036381a4e08be422f2192545ce0536428e01245089c84a52fad06b246b3a1ad519ac066e0338019f00d040cdf656d0fff04ef07a28245237180e3205b845b7a2d380932a34704ab01909121e8628436f236787234cf099e8c1001679616e6080285ba46df01bb41bbc071c03940c8694e2c890f42e8a190909dc05de026ca2178141c269e09dc5bc61ffe33f7425901e241e4e879603cc83b990be4078d457f0167008840a2667d333e8117ea3ffc0f1807c803ef21f801f8e077942f9028981f5e8afe02210cf859e8c3ffc45fa87de43bca17c9996c27783c1414f814fe1006472b21cb10d9a06d00382b32e84ef079e8707312885a382a780b708ace4b50071982d702d79916c2bf8624c334059e081b401c1cce760a8605440202810219cac2d1c6438c9ea168e0a9e0b0515f111fd339646cfa4dcd0da00dc603960c55088341225665033a9590223058185e86b946bba1af119ac0cde033801aa01a7c067902bb222f9197c5eda0c9286c5466b019d80d7208be48798618854f06145382416e9672c2a7c0200a16e9159c8566454f81540629c1746665610060912b34619b2215a466ce8afe06670144466da86b9435d235d91aee86bc466b019b00cdc0cde0338033dc0d8a0675034a819f81a7c0679045f21179089c845609eca1274126c0b26029b223f908e887b444fb0149093dc18610c0227040fb306804ed523358e0ec3ebd0a220b2725b1048943bcacd301f5e856043512351d4a248cd6033701a000d8a0cef022f270051b3e86d0060b011580c9284914328812686678cd2262568afe06cfa1b419a0412291b8cc99666768401457f0cd010da00d9f66570dc6038c81cb0645c441a168e1f660be43ebe13bc3cfa0be4323b64b9051102f9304d8321a1c640e5868c60da00e0e665d05364a72915b992d9c5582ce0faf855f22ff843f0110420b4287c3da4115808bc96bd64d532162249178a62810e2f438ca1b340da006e106df32bb845701830577c10010912845e445f21130089a5fbe09ac840042dca22f95e6a2ee518f0220dc16ec25fa080085b944b31eaa822696af8370a37190dc886cd03680369c1c9c071c0397327a86670cbc50a70106c425881b891b8c8ee646cf01b400a221caa46fb81be59724cb650a721006472ba1cb11b3c06d006fb81be434ec1c4c0773272a90f0a84f10d55076dd3e7e0f0e44cf07871141e8629023717ff8d3b071303d543b9a24601ae60dba06e4657709de0f3b1c01195d8f9782dca1a891a8e86a4466b019b819bc06b206bb01b0c171c9227185f16ad200d04ed630b0cd60d4b0401590c85ba83070139909d084d00c1b059a6479048a4321a14640a3415060904b2b30907099e63a304004244a233c08d048b609328a5647c30d9f4b56b29582002122508e44852080084ed1940842f4653a32781947a2b190ac4854a0215040e8b54a1b1519ac06760351022f90ac4844c21fb06cc46d321b341b4e0e4e038eb27a9927045e820022b190ac4841c2d49059a0ecd328655d7a18092a7c468c08008ac65295856282ceab8492a7a18100cdaac4f529d219b80c1097ae0b32105f645505b943512351d4a248cd6033701ac80d8a0d76030c2180c0c08930e5df2c3960aac40ee0d5006c50324a16b0182c15e254f6126608008489420502058088804450248013b59224bbe5871c16e962f68bef05df0ace833b219e519ac0670035901b140d788d3a0c0831e50c9306764677a19e52dae8cd60337019c00d640d47035e2554822ea19d90cf28cd6033801ac80d8a06bc469f31e809112ef95e630cd6036296a9833b233bd0cf28cd60337019c00d640d16035e17ed82dc2c5505b7cc85824cc19056450190a0c82b2220c8505ba4321a18c40c64c43a1b3e1c01576d05ba4321a18940c4805d143180650887205b8987604da86ef31e984cf813418744237c24146fdc321c13c84efc39390e5486cd06d381b300dc206e04fe12d45200d068058ed233580c066ff20dc28dc6436681b418f5c1001091285b942a2015140ec20c160617a1ae519ac06800354012450b5815da200c8e56439621cb90d9a06d006d381b740dc8048858f407d98377039380e38adee0914a344046b0499833ca5e4d0ce00608035e0c2f820029e8d2ffa1a16099d2b8418df090f82dca1a010d048cd6033701ae41ace8d560da00d9f38030528141f048a42d202db916bc0499446b0bbd5669436f81c1cc5360914864346e301c640e5804994b460b6e82dcac6e827b4122908ec114a4dcd04ed637305d613df05ba58d103a9962bc31a5453f840194f1a8e564396217480a2206cd036801bb80e3805d148b9212e4417a3ada631ac6620ba28a9f159d04d418cda1990200cad450767a99e97e8cc634632e853418be278d98be09e3514cc16a94362a33581d6c8d0e034a012f5093417480af8318246670bac815fc1d920c1808ae09cb087762c3058342c5090e98b68c5890da0317b03b22333975942778757c10050b748d9f06ef038380e3805d14c25a17d40acc8ab705eb81059108e13660802843218b301d910882087e18b2041698b0a70051b3e86d018a487668753223fd62ba8534625d067c433f233f919ac066e066f01ac81aec06a45615048a588d8643846b0235c09328475082d0ab7082d312b02442243d11acbc960914864346e301c640e58110645b7a16900b4ac4666256048a4bfc85f90625084884487a1b401b8c0719088322dbd094009560933055a055b01745154c105a2d5286c5495aa2f48200a10f80880105a0e380728622f048a4321a38d90e3886cd0368038bc1b8c072c088322dbd169c05a608838499862f0b8e82dd2c43c4f6c864242b322b390bd405dd0ba317540b7505d14623865082f682f7c491030fa03ec816e51e3c0fde05c721ac91acc86b5466b019b00ce0067c06978337d87c43bdd164c1fb20800848947470c3c108c2046203ae29b1428043bdd0f8287ec44731f5e8200a16e909a404d1142f05d183380337c8be4bcc40af80cce17ed2c31461b8878803e52c3183e6c10010b72b0cb44b30259c096804b5039a81d500f2a079802df01e350f2085920e262299ce234c13d619004ed61770faf42c90fb682c9304f824529e7860a086dd46df21b340da006e1038c8c21824cc10050914b0691844812650dc286e246e32371d0dc886cd06cf01b400da40da7036e837f81c5e0dee038a8367c1bcc072e02442243d60a008d7182d0c170082c842505a382db95e020541451b890686124859203a403b3d845412250ec8074507ab21830115c2ec4448b19d98c0487ac91a221b400e32c21616bc8f8a080285ba4321a2d1c5e082a52553da2db9121e8520065782d780dba86de46dfa1b341b3c06d20387038d81bac071106ef816000b04aefd442302a9d1afc1229143e050e182c01265468886d0038c82d1c16dc87b645af016487b7c3f590b241fd60fd285921fcf06e146e321b340da006dd02442235c20421eca20a610065fdc2ff66077040042dca150c0a880f8e07df83ebd157ea51243512351d0d488cd60337033780d8a0d7603619b9d8200216e55ff8b02542a1815101f1c0fbf055fa1a890d488cd6066f01aa00d8a06c3063fa31f90f688621165b21970324cc00d0e7c04ed03cea15a4168e30020200a1229093286e14371237190d9a0d9e036801b741c5e0dee038a8367c0910890f45b72235c08dc04164810811e00f9aaf0e57808babd181e6a6609dabfc64688aa5243680148153dc1f1130b43f9e0f9407e907d781d900f6c84ed5d8b0a67050f83d98517087b4020029ff90806bad20b7285c4030d030d81d3e0edf07eb231dd0d8486c343370337819de0d760352013b43454a793185f0f77579d840083b301fc05ec60f1e027683e5c5fa02e9703ecaa8793ada7648200a190d58b02d4517da844913f3e06d006df01221121e847813e9a10590dc28420021101b341bce0e2f02dc22dbd0b5c0650432c81960137e1e860802848a57b3a1b340dba06ee06ff0385c0910890f4237023b808f20478024ca1b891b8c8dc746cf01b400da406ec03818389c1b3e0e1e070b0105915fe082e021002118084407d907ef01f991d1c0f6e52430bdc40a82840042dd2190d22d009ae42e8a157409862ef10b68a16c80cb2058d4328218a4196c063c43108aebc0c92840e485e81b1908a80aae0336019c842bc29b80b74916811a9a26b90ba289a745d78176014ae4a76091486e106e78bd5024cc299c143e050e0d3b03d980f68048a57a0a1b401b8c06e9024cabd505d2e26360f6d040142dd223b816bc090f550da1b750d9a07020387038980e4a0aff02c7217a85e86842e0abb04ad48612f0086df0243d5e78ae97423c87b2931b28b8918089ee82dd237780e381c55565d22cf820029e8d2ffa04c62f1d0afe089221b401b3e06da036e036f80e080e0e02442243d5e34840142452235c46880416424ca217c0dc28564436681605174411b50802881e04230612c0ac8855e4477011e44fa6a01e303b06040cad04894517028bc0f9a87bd4667018b8185e850248a606b98245225584d8c8d124f9c190e0a5218da143e3d9a199cb7da0c868caf032c858495fa05d182452124809340cce5dbd048a449f825180942bbba0b748baf02ee09b6824421b791b7c8d9e036801b980e321b35128f10bd2d9905b95626a9e8d2ffa098f026b225d85c7412295d54893f04a3028fc091086dd436f236f91b7e86e04366836780da006d206d381c381c6c0e56037301c441c8c071906ef81ca975f4921955a4122521ae060c0248a30bd0a4a4abe1ffe2eba4d9a87a291bc040187ff816000f44aa67575807a1850faab483b601d911d6c8a1f4cf32b7b5b3f07d10b6c03d3d0f9488ae2d352c4956240b9485cc4ae95174ba23580b4a04884c0fa1b750dbc86cd06cf01c380dcc07110723016011aec1fb10b241f9a0914ae8317462128009108dbe436801c005a2a15060802a7fd43680367c1b7c04884487a11a85ce6105a0c86864a05a78a8f815fc2a6e02a0a10050914ad1502442243d08d404a017348b04910be05ba457f044190da00e0e038e015990ac885d92cd106434810a14a80da00650438b01c6544b43ffc1fcc859203f421fb911ac0488436ea1b790d9a0d9e038701c440b000a9e02d485838200a3ffc161c2c5816a28b76d08f0047916fe015055c5807fc079383e7c0fbc2e40020b29e783f7416e91ffe046a024421b791b7e8d9e036901b501c1e04ed170e215e80afc07e842a80227c30960ace4d0b84249710a11a8091086de46cf01b985bee064356faab0d80cc219420c86aca7168821941169eb4620c868fff0235012210dba86de46dfa1b341b3c06d2037e81c940dcc0ddf170201eb90a5a8cb603308b7d5157c05944356aadd43574190d1ffe0a5703282b7ad5a94094742d507ee83802b2950da0046a06df0488857f1adb89e587a98321ab7ad0c940a571653a11a809108dbe43680b0e5645c190d1ffe06505688211a8091086de46dfa36780da406e603888397c1bbe2c3616c407ee8321a243d0dba86de46df236fd0d9a0d9e036801b480e1c0e26038a01c940dcc071107230397c0e00071906ef815050a442d9e553b215e85b6c2dbc03282b441169eb6b60c86864a066309ff5163c85a515ff06434314819840ca0865105a782db916ae05895b59046a2d6505ba56cf83e5c1fbc07f01689a16e9171e0636429403d5d13ae060c550d08d646bb05ba4321a3ffc1fec07fc074b03b581e4e0f9f03ef0b5fc0fd087ee446b0b6310cc2065042d52d1487ff8b62114ae2c810f5d040142dd2190d0ca0ad1042d50251d59a404212cf10abe16a80b5ec594eb4420c86882e02350b5d40b208cc60b61040042dd23ffc0ab405d142e90b559196c0a57029501eb91f0e89d70287016510d5a8d5e466b019c00cd40680036285d750d88040e4837a19250c5a04c9031e218853d14190d0ca085b0058f22bfd0b54b34a0c86866103282b50108d42abd4200a108422e409ae42830636872b29ecd0d9a0478036e890f8200a16e95a4a090f436ea1b791b7e86cd06cf01b480d98070e071301c500e220e0f020b22ad80b60058e457fa23580b542cd202e8a1798153c159608028478023c810590d9886ce4366836780ddc06fe0393014b5597418da0802847802c62c2b857f2a769669017450bcc0bd609b504014321ab340121e86dd436f236fd0d9a0d9e036901b300de206f6037c01bf40e120e26038a038fc1cac06e606eb01c300e220e5f06ef810590ca085ba47ff8b3a80fdc88d602d50b3480ba2855c02d8059082dd22d3c59c40947446b0b17d0ab82ca90ba30401424521838127c0451026e0b34c58be855c0217010c00c1a09cf0296a13c547ac8d8122fc06260b0d040142452190d08f0041653d981b311b3ea79e032821b340da006dd037501bb81c2e0722072f01c28091084a0049f2cae8268102e82dca1868186c18f2080085b942a2015141f1c0fbf07e308b882bb416e9595205d146278452d1af445f80c0c5b460c8686615945040146ff240b4380410050c86ac800487a1b751b7c86cd036801b300e1c0e26038001c64082c8541452b83318163c8590457fa2ad8591685a516dd0fff07fb01ff01d2c0ed6079383e7c0fbc07ae43f42275c8b54100509148fff023c010590d98a79e03668b1c50dba0e2f058b8122109400b6e0fdd04014321ab17d0d9a06dd06ff0243d0a8284780663010590d9c86d153cf036780da40e27070f96b38200a1b300e1c0e26020b22bfc08f02c7e1c6c871c438ea1b340da00da7036e837181b4c9fc22f3a16e60da04086080097fd0207212e826b4adc15766ac354235012210dba86de46df21b341b3c06d0072b01b9858708643432502d393fec190d0ca08b4f2d65064355ee0b0bd0c942bc543182a6495f7ab03d58308b4f5851041645b72438c3664b08108f010e102fa0afd116dc86d2071705b18200a10590d988da643668369c0ddc0e4e5769064355cfa194111ac0e56536c04888200a1059258423da080286434487a1b751b7c86e0436681b401b4e06cc0387038980e280e56038c81ca8082c865045a782db90b62863215fb219010c482bfe0c64055c163f040143688377c082c89a609b505ba42e8aae551c6c8e37438e21c75169e06cd06cf01b401b4e06dd071781c541b8c0da602442a8b4487c16e9171e2bc515caa311c169e2bd4151e064095d5843440cb496ba072f2397d0e6086cd06cf01b400dc20725036f0a778575a12220914864343250a9110cc2066002a0a1c010e0286d006d3836f80e34048842500b6e86ef01c715d841c755bdc3ffc570a88d60fdd072856f7066d528d253a8487a9f4c637410051c9c872a43668369c0d980725037001059121e847804778c6e82dd2190d0ca0ab95472b21cb1171e06cd036801c88c2bc10050c868650472b2395d0e5886cd06cf01b400dba072606cf840844e2c890f539f0c6e824421b751b7e86e0436681b481b4e0e3606ef81ca80b74905f13658190509b48bd60ba30cd6033701ac80d8a0d7621630fff1553012210dba86de46df236fd0d9a0d9e036801b480d9806f1071b039580dcc06f4072f81c001bbe054142910ad0114ce0a1f03dcaa9d90af4050e050f8ad341ecc0f770d3b01ed15a4c190d169e0650429507b284a3a3ad84ffc2a924200a16e90842166d0f6d055a163f040042dca3ffc5662896604b3812d0096a073503aa01e201e4e879503cc016f8e264acb4555c0fff156b07b9953b215e809da040042dcaac890a86054407c703efc1f8cabd60b72ab0b430d030dc0c900e9f076f81914461c8c7f430081b010d8286c2466b019b00cdc066a034d033bc0f48aaea051f2ab19584ab0692aa061885a70251d08a21e765604876c13ff02bf83f4c16e50c86aafa45a781941196c25ec45bb2a9684a3a9ff515be065a461fa506857f02d381f5e894753fea2afd15be06511171a9449187e938e08008401556f0251d112c089e020b21094081c88be420c01064d4ec12290c868b4f025101941137c8a5709bb2ab64a0d0fff07fb01ff01dac0f9f03ef013b40b72864347ff8aad10d8086c2466b019b80d640d760617aaaf116ec25ec43d1232d808a2065045ab09478321a3ffc54ee90a70328844583d7418840c44a9de18fe8c7e43112a298361219b80d3c14da0af42a7655570550082d0fff03f721e8908a205a9128f048a47ff811a8094008d603f723c781fbc07f003ec815f055240f97154ba13b554a413b44f1a2a294ec90f6e43112506853381438143e0f66075b01ec94ffc102143db21b4015fc441a4cb01f9a185eaa2c09b686b98245224fc147e0488426e21b750d9a1bc617de59a20c86871903960441c5b74942d346c190d0dba8dbe483321b340da00cc6072b1bf6824521c010e0286d006d3836f80e348c760914893f04a3181f82452a95d0da027fd425001694091086de4370236781b4e0e460395230886df0391c0e5004885506864082452a9250da00dbe0487a12a812ac05414c2a0b6e824521c000e32054142560b6e824529c594fc006d00244212813fec39595422395e09148e4e439421ca90d9a06d006d381b300dc20714038c81b800910890f425009f4cb5dc30bd197e96a80d7305ba4321a3ffc0c520a2613e40a7890b9a0b9e064f01d341feeaa0c143507c582452243d0dba86cd037081c381c4c0499457f82d7858f41b341b3c0e2f038a96bb846b062894f28a7ac54108a6e53d5048a42dcaa79d0bc205e40316030bd0fe886b9423c83358121e8680068f01b751b7c86cd036801b840e0005414291014a40a50049947afa126809ca845520e3053914f3a18b053361fd24d1a8a1f1eed0b2f03fa2a4147bb4a54d0a720a7714b229dc82442a694487c12290c86a9cc459f02cfc5232286a07c32a7390c5807f2423c8243d4db22c7a4d1a8a1f0f71040142dd23ffc537e896e025c01e51200c8e575435036781e1e8df70a11299414d1219a4199e1006472b2395d0e58872e4366836780da00da7036e837dc0e4c0d9f037c81b900910890f53e98a69450d429a4431607c294ca848a9346a287d4b643ffc50d40f875466a3ffc0c580fe6423c8243d0dba86cd037c037d89bd49f50810c16e518de286a14c3217840c580c2f54c3a1670165e0fce43a409fdcd11c3ffd490c16e51ffe0b8e5346a1ac91acc8a1f066b019b00d720d7f0617a32dc18be8b0e03dca333c200c8e574396236780da00df703930367c0df207b24200a13c40f389e1c4c3d81344308e105a0b74864347ff830f80ffaa86a03e32a565165e07f6548287bc94a4a18b00fec84790487a5a24284c16e90c868fff1493a30f80c9a075003feaa4a8528e268d450f87bc8244a12290b7285e102f2030bd0d728cd603400347850d4062c03e321fd908f2090f436ea1b340dc20df60284a14880a520528024ca1ec5093404e54457849182ce016744ffc3f5e522ca919148f83ffc519c862c07f3216583f741670165e059d13ff03f39520a1eda1ffe0fee4597a90782452190d1ffe290442cf02cf81fdc8b6e438ca1b401b7c090f543503e1908f207f243dc2287d3adc10050b74a8f344b7012e051fa286a1e1f28f5423c8a3dc3c8c19411cac86cd45e3275b450f87868487a5a24285416e50b748fff06378a3284fb2286a07c3aa34c121e86dd46dfa1b340da406cc071b0377c519ea8ce45df817840c5405d14617a19250d7286ba466b019b00d2206950278281987ff811e41fcc862c519d28cb07ff89a35143e1ee64fdc16e60b72a86905c721ac91acc86b4466b019b019bc0694035c835fc1a4e0c2f465b8a2dc4ffc268d450f87b68321aa250121e86dd46df21b340da006e1037c037d80e280e56039881c6450d40c5f4587019254d1a8651050f819410f64848a544d814a809328b5f4f9b048a4321a1248512c28240ca10643432516c2943eaa1a809e006495346a1944143e28801442a1b851b8c86cd036801bb80e38a1ce0802848a43d9211d811de9f421b3e86d0142d87b2824421b751b7e86cd036901b301c6c0ddf1435013c00b7486495346aa064143e05d142fa8136909a41eca0a1c9e7e0b728bbf02f0830bd0d7286ba466b019b00d2206950316a85d82608416827809ff942a4190d1b8c070003960a0a4328410055086122a0b74862c0315019250ca228105411aa12c5042243e0802848a541c8a1000f8488ef023b010590844046a08a51c558200a9f4d08f00dc6420b21b40084471560914864343662367d0d9a06d006ff038bc1b8c072c03282a0a40f8485ae047705ddc5b74122908ec052a024ca24fc2a0c14a89bd416e9091086dd46dfa1b340da406cc071b0377c0ba2840145f7826d909b484b9026086a50082c84d10f6504014321a1f011f9c84790487a1b750d9a0df60381038981cac065042d7014a80b208a164218055d855f26588321a1c000e32072c02a0a444c5b7410010b7285e105e389448157e841a0ac5048853e9890f82f082f1c4a249f8e0802848a424ca23d908d40db751848416885ea4c887ff83a584be61fa20b7486dd437021b341b4e0e360395271382dca337d4a74867002f09739823b27a48200a122908f09e9a4f48105a15fc9f02198c16c60c868c0f065b8331c21b619260b7286c546c7233580cdc06b906b3868ac617c12292ff29cf60b7486cc46d321b341b4e0e4e038e85d50320c1ca04e2c8be70c8304014245239590e58872e436681b401b4e06dd06cf81b900910890f420b223b808d412662ffa135611ce0a472ed9045415df062d4d1b048a43662367d0d9a06d0036e837180910890f446b023b824cc1001087005624563215d4083811720800848947ff8118008c4091e03aa81da41dac876d03b80100c101c0917024689b100ec8a76f13b72285c0b72a7715346a1784185e8d76433701b0933ec9a3c25d431fa0b301d9a4eb29006472b21b340dba275f4487a99e84d1aa76312430c7e8316818b00eb884791d9f0ea6428889a3545909c5e0c580c564bd905b95387830bd0d728d76435e233580cdc0670035401ac00d6406c50673819f80d84067905c729ce84e3288f7063f214400a1c043c03ae29b7822f411e020b41221220c84a0224905b945e389c650c5406494328818b01ffe0ecf42d6815e508a408ae03aca9c990da00dbe0487a11e40c5a1d720914864346e301ba40e00071903960194114ae05ae086101505366a12661d4ca6c745e9051145e905ba438e01ca00ba2864142ec064083668e3682dca9bed0bc20b8e4359233580d720618430081d9915fc0b47054f016e11c5e87184366836780e12070c253d26ef030c29bd80b72a51b2faf05b9432901824171c86b2466b01b0063bc16e50d728cd6035917d78200a2a7811ae0564442f841682dd237780e38072813658417c0ba28c660c830452045709b5c3acc141514bc140e1c4c86cd0dbb052804cf0409d0da006f206f781c0009cc8541426e228fc202a45da0b74a333482f817783214287875b444285b74297917a416e54d06a6a7535f899b5285c287c490c26b1432909ad00c9286080617a1ae90cd806be188d06c5466b01ae523fc16e518ee85e105e3818a84a240c2f455fa1ae52ae21aea0b728b8e43592359d19ac066e033a019d81a7e06a2035c81b001b1c0c2f5348031dd196e06494302011380a9c045d42ba8abf832922e2850b89a2c4bd886444c97250b4ed08194818fe86c1433601a5413de3ada0b728618435ca33580d64267b171d0c7f532ca50b9338a287c75b499c44bd886441325a921818fe86221d6d05a40cb505b945bb0942d4cbc86040329031fd0d8286c24361a19b00cdc0cde0350035d80d480c2f42a70178855fc18611aec866e0361031fd0c423ada0b72a636473f03e98199c2637132822dd9325497b10c88264b52a82941c2dcc94282dcc98dc247a250b531fa194818fe86c3466f01a90217a24c8492105b9430c235d90cdc06c2063f22f1c217a59c2143e3d9e0800848942dca97f108880445044701d3008040cce130a22dd84c300618435d235d90cd8066e03500353c1a8e06c2130a816e54a168c7e463fa3298178e056e24d926151285a19492834287c73bc98482dae11760b72a60c05c721ac919ac067608bb05b945d381808174c24860d53831dd18fe850e022ea939d0cec8c16032e033580d5015e24ba287e10667092184be4860902ab094484a7410bd0ac525ea52f7894e885ec30584bd88a1f0f6b24fc4a0b0d8e0c9325de460b0978c0b72967042b1294a9279c15544a6ea4f152ad81439282c10010b72a512129d030bd158c8562435ca2ab819ac040e435902a585c7416e54b7c8bf605fb818590d728d76435e233580cdc067003350351c0cf210bd0563210013446841c117d05b95268833384aa0a57c52d021b151b1c8cd6033701ae40d7a06c006b3830bd4b4a0b8e527e22e9c0c040ba60287031dd196e1aa749cf05b945bb0967c0bc224da18ef259d4b250a1f091e90bd8200215580c1225120617a2afd0d72841a066b093650d4a42ee0b72a5860617a1ae51aec8cd6033701ac80d840b8e45d30663863fc960c4b041a14217b060245c505b945c721ac919ac06bd0360256f82dca94a84ab6256d05c721ac919ac06a2035c81af40d8005624617a94910aaa954e0b72a5651289030bd0ac486ba46bb22f1d28c416e50bc405e10304015890c9286a44329033780d8631de0d8a8d8e466b019b80d4406b906b38932c617c1910383a850e49e3254a4a6f066a4336a33580cdc06b94a8b10bd421c019b53446066e0bea861886c701ad51a6c1a891a8ea512466b019b80d6406c506bb234d83352947c336c15585c7410010b728cce030c259c1261e86b9466b019a80d64055605c722a58b52416e50c040ba705d302b1949c6944a0c92a2e1465b8287c188c31de19ac066e035c836392864359d0cdc0d8e45c5066c033701af80d840c77516624da83512351d19ac066e0362835d82d5230be243a8c3e171ca2e10e5906b285d30921863fc16e50c929c1d466b01ac843020b8e463fa456482d416e50d8a8d8e466b019b80d7206c006b38479030c42e3922b81a8a0b72a4e705c7235991ace866c0337035fc1b1c0c5f49b705b9430102e9826a031de0d4486a4466b033780d8a06c30324a32dc63bc46d063bc194862341001185e86b9466b019a80d50040e42130aef88b5091f8199c24b642888287c3bb416e5158c970a0ac50400456329305083816bf0d650b8e430406498200216e5158c8562482001070171c88be42f1019e5262630be4920843812592335925741a880d721c1d0820230f82dca1ac8493e0ac646a3a1a910cdc0cde06bb01b0c185e8c7e463fa32dc0bc28606080085b9497701070171c88be4677a19e50cdc067006a381af00ac485e2185f0cd625b305b94d150688c18fe86184617a1948174c8b860a22050e1ddd06c04361233580cdc06b20362835d91a741824617c12290b74864342cd08e8848a485d0030e830f80f628cce12308126546888a56036801c6447c4848a44ab02d78121e87f6436ea61b40d9a185a06fb014243e3410050dc28dc6436681b400dba0d9f0487a122111ae1021020b21f1908f023c50fed0401424528f1111ae243951d9812650dc286e246e321b341b3c06d0036e81bb81c5e071506cf8243d481a8a570b680105908f005b147c504014245216e9480c04994370a1b891b8c8dc7437221b341b3c06d003690369c0dba0dfe0717836b81bdc0d9f06f301cb8121e85415206a906912dc096f020881164273410050b748643420b26a6510bc042c05ff0139909b885200328219891f1410050f080cce0810810591e9c847847e323f003c203338468886d0038c88fd0121e86dd436681be01bec0725027888f8916be0b5e0c3da3f2823b023b81e9ca3c50f5905ba4321a8f68468886d00379037bc0e32072111f1a2ff80c00233247c523e105a38b6e8245216e90c1c0b5f04ab8788009b875a20802848a42dd225b812de0cce11e48243d0dba8dbe45a381b340da006f6038c8139912ae2dba08ec08ee0787a1e4530da616a09148488436ea1b791b7c86cd06cf01b400dc206f60387039580e220700038c81265475e848a4256068f114ac3d7e0a828b4702dd2190d16dc8b5f05af016000b088caf032822ff80c008cca0802848a42dd2190d0c1c049202d282358091086dd436f236f91b7e86cd06cf01b400da406cc036b01bd80e1c0e36072b01b981bac0711072301c641bbe0e3e05b7216e146e2236d45cf02ff80c0005c805cb03d7d0bf22375027422739085a116608028a6e0b590681c20b416e90c86861c030f05848321a8d750b0085ae0d9a85ac80ca08947422882b780b0c86260b68016e90ba284c222e505ba42c22160d0bba2357056f09478321a32bc62742e390c1030be080286d80377040c0236c5aa4185e85b9460b1a0985a3815502c1c16e9467c190e09148e4e519e11258200a367c1b7c090f4244211d4828418700c3a190209148728439521b401b4e0719037002dbd12ac243e20be26da09148b5705af0255c0fe884e802aa83d7d2fdc860c04570359920a815e609148a3f118e026f90de88d9e036f01c60205e12220914893e0251012210b70910a1b7d10cd497f980886cf8377809b489b644cf9bf091708c2f82dca1868186c063e466712ea86cf06ce83140640836803778b6841fc10b303f5a1dec85981def09ef420e84bd83eca16607d7c8bd82dcc8bcc7e74315c11be063d42402279c28142f7c0bda2e3a448c3a9a3f9005980fd906ee2da105981d1d0400497f21209393484682d4f0a9e05a38570871785b88244a14b80a480a4e45a505213d270c160c9305b9516b819250d8a8d8e466b019b80d800d670d158c7e82dca1820196e0b8e51658c7e827801245119e27be098017460d6406c5403f0a1f18fd114e0d65062109f3122e091305b9467fa47050ce005e103620c7e82dca19f10cfc8cff466b019b80ce006b206bb01b10403831fa080085b95069289c10e82076107df810200b7a0b7f1155814487bf489ec45380c7f436021b0919ac066e034401a7809a804cc452301ed10a6c851c307304d403da2188445028a461144031f90d8086c14361233580cd8066e036281ae01aec0649460b841612cd4185618ae09ff0324a1b1519ac067c034e21048266284080d128c7e43360315c8e8c275c09d804cc508101a2518fe8c7e433601ed118ae06c6253f05b95100831fd0d8086c1436121b1119ac066c0337019c00cd40680034401a300d2206b20362836580d6c06b8034f035d819fe225545bf08894b3f48908448c04f01128080811274275c09d883720800a1df1077a8371353a84680b16a213820741001091284600230848082dca881444508b7605e30132809da06154617a10014460040e511621060090084fd029b21954b35439dd2cd49017427d1aaa8244a4bf9090488ce24f905b945c72888d13ae04ec42050400426a0883c420484c80a54a29182c5a841a020c02eb90900860204db827fc0c9291f4460b841610ae832fe08008489422281118080c0e774266247d0148c10170c9304004244a118008c482fa080084894276885cd43d28460023081db043e43ada0cf88cff466b019c0430286c43c6106210240219f119fe8cd6033801ac80d8a06c4403f040050df087852cfca17e46bb22138b3d4345826b487041cee21ca020028765109c08560b9684d682002874119ac068a080ca10e43014040e4bdc04ce8200219a80d10040e4267210e4b2f410010b7285e4091e8263c18fc840e4361a10e4bc5c1884418c0876203304c604c7085f8436e86210311212485af17698200212250b72a19842010123043480c7e44ff8315c09fc2181466b019f00d380480429b24c24194e68660d8086c14361233580cd8066e10c0a1a680d3c06440292028f829b41001431e0c7e436021b0d19ac0cde03350345d0bac100113fe0c57027f0860519ac067c034e012090a6c84390653810392d8019260b7286b203629f8d820021d302cfc86b946bb233580cdc066a068b0103908724066427c0e771077a3ad80f7485b618ae7e52080085b950ab2179013fe0c5710b0a47100990165e4a54a1060240410010b72a0fa431002e980c9292074363221380cd80689099905b9463f21b010d8286c2466b019b00cdc06c5035f01a781aec21434292029180c92a102432902f1830ac14d9194e06495076247c0623416e50c420622108888490425e8bc602f204874244c8c2f463f21b050cd806b83cf1040042dca2e391acc866c03448265d099a884e2b6904005089848982dca80a40c928c57063f21b010d8286c2466b019b00cdc06b2035c035d8171c8bc60f55922682300118827b459f90a240d7646bba1f110cdc0cde033f01b081a7c0c7e427f027fc0a6c84f509010400436021b1119ac06700344033fc41a81332080085b942f2027fc171c86b246b3233580cd8067c0344a0ee828907b2826622138241416e518ae0c7e436021b0519ac066c034401a441a5c06be04ef8140908e204cc45bb0c46820021b010d888cd6033801a2019fe0996442702158241410010912a0bc4206011880ed820bf075b214480eb89f3f1014905c83452345d19ac0cde035901b140d86807e35543ada353a3ada0c446a7608008489500aa205808880445044701d300804040602460123840408e7742dca3ffc405220674322018840a3a0c7f436021b050d8486c3466b019b00cdc0cde069701a840d5006b00359033d80d2a06a006a78357c0d940cef06bb01a9009f2a06d452f882210c5c062d02d6881d85c7416e51ffe05044473011f00b5a207605c7281f50c200c260af11306457b016e50c28856d42f1015882a6c16e516ec0602098ba556d260c8549056b81564577481a80c30857d260d2068460f845d82be0c2f8324a315c3e7e8524063f21b010d8286c24361a33580cd8066e066f034b80d4206a80359036580d2a06a006a78357c0d700cef034f035d80d4805044473016e54054203645bb081100af811760a6404f9423e0305840760614498ba2bdc15ec15320b728c2605d382bbd158c15660b728fff05c721820258c8cbf42ab02b9c0c28860545a3015342b642798fd0416e50d8a8d8e466b019b80d800d67063fa7b1c63f4144839ec7d30324c438c370c7e5c200432dc0c5411e30c2b05b9432901880345618560b7285120fcc27ecc400007b243da0277d0d228d264693a33580cdc0cde0360036380d680c7f463f218b418ae7e3609129fc00ff82279809e4051c063fa12450d8086c4466b019c00d220cff02782237c24047f8d3fd68c57029207e9463f43df809e086914693a335819bc06c0035a1f4c8fed013c10d228d26466b019b80d800d8e094f8c7f8244a7f1919ac06c50324a188418fe86c14361219b00cdc0695034f013e5119e04914523813b480bc1654165c1f9a0cf806c0063fa31f913ce04fc09010680434121a0d19ac066e033801b001a4c06c8063fa31f909e08621366d05b945fb02fdc0f8887ba4fd507e7513ee04fc3f51053204f3127e8fd22279c18fe9fa20d850480433f219b80d3c04ed0a6d181445af1373863f21b090cdc0d760276967e82769f8c846701279105e120e0b7286824341a19b80ce00d670364046005c7412253e781f31432207cfc1efc07b24fa3a33580cd40680034301ac81b2c1f4c4360a1b090d88866c0337019c00d2a069e067f87d743edc04f6429b2233c149c1246091285b942970147009229f620d4ea12010c44094e05c72182065fc100108d0040e446f045f024141001091285b9432e819700c54053645c7214700c4404914d4ea11a0081c88de024121098254416e518fe8c7e4311018a85c7435bc0d7206c0063fa31f90c440cb70f55861582920315c206e6ce62cfc87c443dd21ae50d748cd60336078950d2a051c046784f68200216e53dfa8cd60335034b80d6406c50324a6aa80f6487b40f12a14783e1a0b8e4316831f90a0686c1436121b1108e2066c0337019c0081c868506bb033fc119c04834417812790ca806090c2b04004244a18800c040c7f498ba556d0d8292ee456b812700cd812fe43500468c083415320cf80694034e035bc0d7206c0063fa31f9187e1ee44d550329c383a87b247b7215e830b40f6f42ca814d913fc0480457b8119827b61eda091286494363236391b1e86c84336019b819bc0670068f834bc0cda0d2606b381a380d061eb30248a7b2c0f649eb5428e0233c201214da3d9009b709851ec585231ec58311018b45c7412253d6604914f5aa7ae80a6c89fe024021209119e07b422f904894f02024dc0f68117c09071c95428e07b282dca5f681efc07b2431102e39245685e10b350c2f8200212250b7284b204b3812d0096a073503aa03c5c0f2a040402df017003c42849a0f4a214481e1c87854f12a6aa8f204732cf4942d3c32d41e151e3c85a5027687a31373079de091287834d47872d129d88491466b078100cf80d6f035c81b0018fe8c7e427a8120108e01350482c24a3d0afa18160b7486434f22015051bfc8dff438021b341b3c06d0037c037d81c6c0e56072f8377809e21e510324a32d80ca09e2d466b078941e1c899e0f0e2283d0c52046e063f21b110ce00cff0241210c8135c9cb109b504894362a1b190d908cd60336019c00d800d2f0341831f9092286293a9704894294078d43c783c3a19ac06c0063f2315c0c9286c64364219b00ce00d2f03419e228f17a14a019ac0f0e43600315c63f4732439681e0e0d7206c0063fa31f9187e0cb7032d2180430ac12250d000d2e0bed049182769e1a8321a1c000e581c470a8306f9037e1d3d8ef1a732c3c14852e0f06233583bee06494364214480ce00f0e43c2a1a0cf0241b143bf419263be606494efba33583bf085243be9048942970147036728491466b0237c0cf806c00b0484808efba3358367277d20d800c7e462b81448787412250d8a86c64364233580cd80670034a034bc0d060512078721e152fb404f6446784918edc01e0d2cca9cb50e65872d119ac06b90360031fd18fc8c3f0e60215e8397e8a370297077300c9286c643360347c116c403209148cb6060b8315c18ac0615478721e410c021dbf02a0a14a4253a126609148dfe4380a1b341b4e06e1038d16678e5a9da28324a1b150d8c86c8466b019b00ce0067c0360034bc0d060c7f4ebc8c7e834021a0d19ac0670035c81b000d901209185f1ccb3b3f0655065392eb8244a12293ae88a370e63215e83b2a8cd6034007324ec2c1225091486b90360030bd18fc8cb70324a1b190d90866c0338034bc1afe06830ebf815051bfc86cd037081265094875ee09129aef062fa5f680922851c0f0b048949f401209092297da27d51d074537074f0224886d0037c81bf03a921d5c466b01b143aca1e1609d084e642f4860d8244a12293a368f1e42d2016e11c5e86cd03709d108244a1a500d3806c0029b231f90cba06290324a1b190cd80d2f03c2a13c409ec88cf0248a5f6839823c3a0d008683466b019c00d8006c8063f219250c520c5707872267809e214220af407854244a12290f0285200e8da33580cf80694034e01ae409ec85364617a233c0cbc0649436321b210cd80670069781a0c092284a40bed0129809328f0e424122678086472360912848a4321a1a000d8a0649465b019410e5c8da7037201265094804914467813d90d2a866c034e81b04d25c1e151e3c9d03466b1ce0834001b140c928cb60e65210050912848a4321a37f91bfe87014366836781b4e06e10387039580db20711038d012650ca084a402d20124516dc88cf05af06a750b000c3f02c221609108c11b20912848a434a01a700d8004f6429b231f9119e0522032e815050c928dfe436421b340ce006e10341812650948124635541e160a828522029406ce478741229227e0499452b044ccc2b42678284472e03c1c1e1535541cb44a7623358119e069409ed07854d5506994e5a47144e57c34780d8a6a2625fe30be0bb405e60ba31c5203c6a21dc38f41ca90b328783827001e151e3c9aaa02ca81e4130021c9a063fa31f918ac06494e4aa1b1509ea59be091286c0497f23358119e5e060c9286c54363233580cd8069c069b8293c29b416e90dc286e246e321b341b3c06d00377037b81bee06f9038e026b909e204c0026f014210ba285e8139d048942452190d09480916024ca6fec0dc286e443c1a1b341b4e0dfe0397071740a828781429001e150ca09aaa065b03c790c9285950362a1e4119ac047023f50643452b814a00ca08f0e43288237cdb9c19d822f416e91bbc071c2cdb05981e3d0f1e42cc1a90829b231f90cba293e38181c440d62013b40af8711a0a401942352c9aab3661048a4219013b43832087f0e00a1b310d9c8d9f4368a1b341b3c06d0036901b600dba0e2f06fb81c981b8c072c037d01265200c1a440d558190d121c96f1452b0707816dc8b5e05af81e410ca0865102789b0985a3846d835c81b000c30865218ff04014245215e8377a1bd2020b2367d0da00dc6039601265200c1a91228f048a424906ff5200c8e56439621b340da006dd06cf86ff90802887f021e84168d559ae68b971bfa835c861882929a748dfa81e0d13ae6a5a0e58168c220d1bd00df786aac372a04ed36cd097f082d04ed0d558100537b4087f021e810590d9886ce46cfa1b450d9a0d9e036801b481bfc0e2f072f037dc0e5806fa36b3040142bd06ef437a404164c0a06f4535de1e42087c6ef23788122a0802848a423706b7c37328484027686ed90af41bbb0dde810590d988d9f436681b401bfc110644a305418220015f83c6c100535de07904c0a021fc20b410050c86887f020b21b310d9c8d9f4366836780da00dfe0717836dc1bdc06f2039606e8d14ae10db36e7048a4321a1505128c0521051f9b7f830c231fd18fc8cb723691aab372f0a3f0f031b790dca215e8d76413b40914864343c2a6aa836e60541449f825180a420a3f024421b751b7c86cd0368036d80de206f6072b01c6409b806504d9a82db90cc418ab11ed0dfe438021b340da006cc06df1ae68291014a01e1c9b394280233581a5e86b90360019b0185e8c7e436312088487a1b750dbc8dbe4366836780da006f806fb039581cbe0700038c812290c868785427886aa836928a6e04a301484366a0b6e432821e410cc01b0202848f0e8321a15050a440a570294019411e1c8b4f0d9ca33580d7206c0030c231fd0c020c3f0cb50d2e03628140518ae19260914864344a3014842d362dba091486434d3b01e1535541afb0487a1b751b7c86cd036801b841b9e06f806fb01c941cac0719024ca13c409480a56078f26c240f208b5e05b7212b50b4804520328232d80c9286c5466b019d80d7206184879845d858706c081e1c85094c3da18a4196c48860c5c185a4360233581a5c06c50bf285018200a122908dc1adf0d21812650dc28dc6436681b400dba0d9f355b05220294068bc78746ba835886b86091484920bc006b780802890f424426b7c08d4105a0f0a8a1f359d08ef35670dbe436802d38883410050c868b2f0c0a0105908d404884c0fa1b7520cc8b4f0366816b8b5641005224886d006cf836f8121e8488478f2235c3568105a0802848a4803239590e58872e436681b401b4e06dd06cf81b90093284a40d2da1644d29411e0d5843c3908f0050e03c8211b811de6902082c9a5e0911059a1e3d06210d4a26a6c63fc1554157e86a246a3a33580cdc06c506bb01925182c30be18fe84f84360a19b034ac100510bc042c09d3078342be1a88850f818840a3a27ba0b380af70f1b06814341a19b00ce00d1f0364069d4324c122534c61067435ca1ae919ac066c0340034780d8a06950248a69d40c92851e0d3b01e150c4227ba143e1e16182e433a08aa04e2468f2347d19ac066c033a019d80d7206c6022ea186120b006494302044e866b01ae4833c1494115e060c027124768617c235c78f414d9300c271a08029006472b21cb10d9a06d0036e8367c349e090f4244211d4d2642cbc0b38059a340d10501e3d0a1f028e031fd18fc8536431081974324c11b811dc047603c823c3930b4862e08a6850382452190d0954052c0487a1b751b7c86cd0368039580e32065042d20b6e8c2d218b82eec1b021a8e2b1a0bc22e3a080086c0436121b0d19ac066e066f1861820021ae51aec86bc466b019b80ce0066a06a3819e4c2f4192521d22e3a0bb417460852117a097a13e60b72866a466fa33580ce006a2035c81ad4157e861845d38b8e8324a4168bebc267c26d410050c8686640334014e414ee053e053f8333c16cc18af0276867400fd407d807eb01d140ec807ca03c683f5c1f5e078e0328239591cae872c4366836780da006ee03740367c082c8425023a812b508a40458021683d590af8060c0ceca17b026d41225279a90d70617a12450d7888970338019e422ec1001080285b94321a2bdc3378854202a1815100f1807e007e3819410be40e574396261341b3c06d00c5a07a982f901001080285b94321a667d09640967025a03c5c0f2c079903282395d0e588d9e036801ba01b3e0416423a812b508a4045803c1a47590c1806b948ec89c782002190d32ee84020201866183328879a03f203ff833021942331a9990479701f84cc0c630931b48a1f1edd06434328217e80fe899304c6d21438c91c18640ffc07f64c6d21438c85c10051cac872c436681b400db006dd06cf8105908ea6162080084014244a190d0afc195b4222822380e6c074203a681d400e908650472ba1cb11b3c06d003740367c082c84750256a11600e74855508eb218309e241001080285b94321a1d9832988619030d030d80f3407e407ff031dd0ca099410d8104004200a190d327485fa079701f840ffc167e432821ae50e588cd60368019a81b3e040e421284168c61263690a1c190b0c95064b03260192e43c5060243c241f4830123d7e0c8698fc0ca10f8f0c0487aa8321a648c0ca08e56436681bb82da064620b748643430702ff80c0005c805cb01f15133c09ce4c7e86f682dd2190d0c1c0650472b263f10d9a05ca02e603dfd0ddc071e04cf16a182dd2190d0c1c061d061f01724172e07c64852811d80f62850944cf037d90d9a5a8e08008401472b2395d0e58872d4366836780da006d206f381ba01b3e0de6020b2109408ea040e4256a19a908a40458066b013740cec06b9022ea30bd0c3088960b6c01804137c18091e6f04014321a1fc40fb40fdf078f83e5c0ca0986d072ba1cb130b40c7e46cf01b400f8286290374037dc1b3e0476050b21059085a12b60802864343fb01fd01f6e07cd03c88194130120e57439621eb11b3c06d003740367c082c8475022c04ad8200a1040105c0fdf3155099e139d185b0c2403c7809da040042dca62490c340c36074f83b7c1fac87f5463ba15f80d8086c3466b033780cd406a40207242f40ab0158a0c8687f103282395d0e588d9e0368037dc0e4c06f90278861ec3100967e47f3a1f111aec916b30b50766074701f990afc18761edd05ba423b01425141e8bd60c6b0a1f07cb81fb130da185a063f21f050c5204760a1306c0436121b0d19ac066e066f019a80d6406c506bb01a90217a5cde0cd40cef035201039217a10fb0ac505f20fcd050e03170c7e823684858314110385b7a15050e348da70e03062e161f05ba45672612c175e1746157e91d81a8f05ba42b222f38567416683ecc401909148e56439721b341b4e06dd037281b900932889e02350251d16ce1222091286c04361233580cdc06800346034780d8a069e0248a26dc202e04550324a305c272412290d988d9f436681b400dba0e2f06e3012212eee16e209109148220d040142ce01221121e8b6f4423023d9162e15920afc5be60914864346cfa4dcd0da005ae06e301cb0220c968c0933169f080105f222cf068c068f10b9860b81478324c12250a2c0cce0a6d08e60317012092ce631fa080088670437840e8b9c1743836ea36f90dc086cd03680369c1c6c0e56038c81ca8bacc5b9c20745bd08b3c16e52e8604d64b6ba30bd09aa85d405e30b8e829206498382a38391c1e86cd036801b481c6c0e56038c81ca4bacc237c148e14020afc3ebe0c122e3a106c23fa1b1c5aa60f1c85f80200a16e9096c096e03c721365166e06ee46ef2377d0d9a06d00369039580e3211064394977582dca1780266419d90cf08cd6066f01b141a7c16a90a6d0cd743360689824e853682dca19a90cda8cdf466b019b80ce0068a035c836380d6a04d64b5482e390ba81862080086b2435aa33580ce00676066f822f90898103a0cd4866d466fa33580cdc0670035c836380d6a16a9225105b9433b25b5d19ac060322d3040e426b220dc45f4454426b416e91b4c977446d3817d817ce071d0ba3066a466b0ce683400491824521b311b3e86cd036801b741b8c110642442128024cc4530280c5a5c5b7c1b311b3e9373436681b401c9c072c0b4b91068348834b813be1402093285ae2d19040046b321ad10d6a866c066f019c01a5e0d27066f975c8ba9040082072277c08e214020b748b3702dc22dbd2d2e8be702fb05d1833505a1820741a010d048cd6033701a280cda04d54200216e5098a10b405c7259ec207416e517bc5ac2091286b246b3a33580cdc067c03411730833801ad45c7419c035ac16e52de816a90563215890c308ba72deb04914238048284ef0781868ba5a98241413b87ab427783d0410012e3a8cd6033b01a8822a888be4563215890854041c022b10c08244a16e50cd40680035901b14092296a90b84233bd0cf296d74337019c01a8e06bc056321589185e8ba702f10b8e82002122522a888be445301294081c841c041b02b1922f223fe21ae10da030b24c4884a4399c1d4c11674b6596f485578b8e82dca17c00bdc2e3a080085b944b3812d00f06860c04570271d08bc96bd1a3d08a60923040042dca259c0968079042aa81830115c056244e3a476435141d981d1c11671eaf060c1e9f0676433ca33580ce006c5035e16ae82b40ae68200a16e9096c096e135d045608bd06b246b3a1ad519ac066e0338019d80d040cdf21290b4f2d7709de1e7f10be1b1d0cd6033b08be866b06768368071c82d88b6e8321a1b311b3e86cd0368039780e5853b615fe1636113e251e2d40441a0be22e3a08ac12462d5218620da01cb21cac19420b3a0b371ded066521510cd61b2d08de081d0cde19fd099e09cd0aae081d06ee038f017e426d41b40707410e4086a14a9491e840e82d70650857b815542d2430be0c8686424320a32b80cc019420d728cd6035281aa0159e2bbe0c0c196a169e19420b38059a0fcd06dd43668df68b3f84008200216e51a3c06b205c72429c0bfa12b309c905b945fb02fdc30ac25dc26b413590cdc345a22e41746080084824241a4ae4b34c1b110ce033fe0e3817462256186219ac067c090709b648b902fbc2e8c2bd8302c4ad0207417d42e8c2dbd16bc1266080085b94b2f21010101e05be02e0159182dca58d02c80164b0b16a2fdc0bfa0b7705bf018552be086b946bb233580cdc067e02412120d119c571a080084894222811180e980402020304ec82b22860a08ad125f8200212250b728bf60b16a1114088c0402020304ec82b22860a24cb040042dca150c080a040802de82dfca6dc1001238804824241a585d119c13b20af821828247a040e442b010a02c36961a0360031fd0ca44fa224568cd6068f04a804e3c58192c2216130ae492a0895304ab04dbc58210caa09b74346233580d3206c0051f213d463fc5394254257fe2bcc95fa0a72857fd19ac15c6430115ef834e01b000a6c8c7f429311b482dca19542bde8cd6035e81b0018fe84f505d30c468214040e8ada14a98244a16e50d0006c50ae3212450c928b76025291f48200212250b7295cf49448124511bc04a5046f811c023bc15d4466b019a82b8c840e45bb010789b641b0024560c7e463fa329c9a845394256406494adfa18802b8c8cd6034e048ac99dc12250d000d1e035901245214e0525242b0c7f436021b050d848cd60336019b80d0006ca034f049a829b410010b72880f02040568917ec0bf70647018550d728d76466b019b81afc067e036101209257231fa080085b945c7247100d648d664241233580cd808560239011c4085006c0068f835fc20164ae2080085b94aa9a150c2b0c14a944b3812d00f2a15144a8d15828200212250b72840a29ab040042dca52a512ce04b403ca854512a3c85260ab5a55cc18fe86520324a48789f441b010d828cd6033601b140d4006494302054e8ab0818610d728d76466b019b80d8a06c20324a547c63fc54e00906867d433601a800afc153618fe86c04360a33580cd806c5036501958324c1001091285b947ff8536d12ce04b4039a839b80eac0789078b81e481e4e879503cb01e642a2889160a8d054790a4c0a460a9ba33580cf8048344678785867b81b140c92951f063fa1b1125fc86700233033fc1e3c8482423a22c38168e152409e181e3515fc54860af415210986878d82cc02a7899a418843c2c14d90d388cd6068f130a8244a14b8126e051e0241a53c833e412252a0c0c7f436021b1119ac067003400347819fe0491424121494094a138a091294f70241a19f10cfc8cd6033701a001a3c06c5034f012450a4a09c6494005368a6f053b10a5c04f50a77233581a3c06c508c809c6834c8a3e832d06508a72819250a4c0c17029b2271923b21a72091286c54364233580ce0069c0341945586538188428b811a60800848942dca4f40298688160222811180e98048c05c72471023e806b246b3a120d19ac066e033d01b001b1c0c7f4324a1884234c1001091285b94a54a1510294085614351235191a8e86a4466b019b00cdc0cde034001a680d3c0cfe03618120d18fe94ab08ea84918244a2458939c10010b72840e43352468119ac0bf605fb81ae430ac12251ffe054203a183b180f9007dc03ef23efc0fc00fc707d7a5055187e14694a3784fa119ac06880346034780d8a064942930305c28ea0536449b8147025fc048344db831f90cfa8cfe44e32315c0cd80cde0266a343c1a2e097e09ad069d434f219b00cdc06be033f13e6832901f650b3013dc0241a4de433f4122528a68ca703108517008d20483433e219f919ac066e034001a78a2ac12250cf48cf6466b019b00d00069d0248a149429b41225288e06494362a1b2119ac0670033e01b000d06048249f60c7e82930305c285812fe0241a31f90cf8867d433f233f918ae0cd60336019b819bc06880346034780d34069e068b814d9136e09c64266a135909e828fa28508cd6034c81a709f4c12250d00068c068f012450912941c029b21a790cdc067e08e284828244a13d4136e04e442528120923ec19f609128c7f436021b050d8486c4497f233580cd8066e03380119819ee06800346034780d8a0cf6034f033fc090493f70248a1494094a053649fc01925182e42d60a3a11a609128916049b81f650a6c85980523011d1161c0a9e05a393348248a237c08e04d4224d614da0cf806bd0241a233c623419480fb2861842cc035d90cdc067e0241a1198153c0b472643048946bb21af10cdc0670033f019e409068936117d057a09da04f2c080090da081d040042dca15100a8a060c0457030bd209e2bbe0b728ac64987a1a891a8e86a445fb033580cdc0cde0362835d80d86105808da0c7f820022058974c16e516ec0b7702de016f40b7c12fb08d9846800904848349c82122508e4047109bb224dc272c0c7f436021b050d848cd60336019b80d8a06ca034f11aa82dca1880174c131d095904d4063f410010912840e422281118091811f409c1a188823c484694362a335833d431fd0d8086c2466b019b80d8a0d760324a18089bbc13c4284c19b81aec060c0c2b0400420302378988c1b311b3e86cd0368038bc0e584182243c1926091285b949a604ce50c4005d608d98481d263a0483463f223382622852502528237c08e01350460b818550d728d76466b019b80d100d1e068b013588f94192518be86c643360d7f82dca2e980c040c7f4360a1b090d88866c0337019c00d34069e067f8120d119c0468051f014d90a4a4c4608008c7f498ba1b11083a4bf6265c106c088321b401c3c0712265106e146e321b340da00710070f016002c1c1830115c057c022f215e1209c19da0b0c92bc4388240f083641b010d848cd6033701b141aec47c218fe8bae4360a19b035b419c035e445cc35e4122523a01246158c912a0c310af708eb244a8563418304e3419e80d8011ef18ff0fff0234a16880a3a195a182e10a748748649866b06b98362219c019fe120e08008489440b8118008c2091f03b603b7c917c1001083c041c0241a454845f416e50baa0ba7063fa456430c410010912840a0222811180920074c087c247d00cec8679466b019c00d6406c5035e10b8869f854e82002122522de8ac64222835191a8e86a44336019b819bc06750677833f8117c8483449b020d8227431f90bca86c0466b0d6e8367236786dbc1b341b3c0709038611578883216190da01c4a08e24ade18be31fa08e4317e0d648cd60cf90468188d0429138d0526060b818551aee8cde069f0536834621a3919ac0cde035c8363c8c8c329c18fe89b7436023358346433580d1826de0c4219260ad015c20c8686e1437221b341b4e0e5e0397040180ca085a60cb50d0f0363019250a3a25fa09128c1708ef21855094a11561aed06804341a33580ce006b9036001b200c2a8c7f460b8329c324c185522b231fe11be12460c92862113df06d01b3f048943408343c092288cf097d127143361270835d11d68244a1a04092288cf0f69054e157f04f5147d04894292814b80922849c0cad125f4360233581a3c09c74262925382dca31f918fe85e403150271d1a3c8d1f466b019b0245686c6236906c04360a1b0919ac066c0337034780d2206c5068781a541aec04e4430aa14980a5c0a460324a13c00ca404bd04f70e778335219b519ac066e0360048ad1b1c46de0b72861a076f831fd234686c0466b066a88e2048182530536820722378248c16e50d7206c0030aa178463f416e5243a061542f08182018fc8649436023358362c1ae51aec8cd6033701b140d84064943150c7e825284e48207211c0119c12460cd4866d466b019b80d7206c006c70185518fc8cb70c9311fa466b01b140c928482433f233fd0cdc067006bb01b100c2a8cb718fd067c09050649433806c8833606c6833601a6851f41498182e47ba20148c57099b11930b73062208d305b94272234791a3e8cd6033601ae40d800d66030aa31fd174c2e3a0b728ba60310019250a4c0c17030aa13910d728cd61a3d066e06bb018308e1414940a6c84f506538a3e8363064982dca1a010d048683466b019b80ce006b903600359c0d904656094a42d62366860a23830af7185f067c433f233fd19ac066e033801b141aec06c4030aa31f918fe862a0329064982dca19f122ba85b9467fa463d0ce00ba603620c7f8244a24dc093805364293019250c40445e08008436021d040e82dca19a90cda8cdf466b019b80ce006b90360036380d6a0c7f45c722e980c400615460b864982dca19f10cfc8cff466b019b80ce006b20362835d80d880b8e430aa31fd182e06200c93066e1acf05ba45db917782002219810dc103a19fc8cde0d4905dd0cb509ae42732137826e419c033cc16e9136c8bcf135d057e043b8455122a02b1a0cdc1b0a0afc459e0d642e3a206a26ba2102108f084a219d90cf28cd6033801ac80d8a06bc21870b8e466b06b282930649830aa449836142d1c0ad015c60900866e0cfd087702bf045e88a7867e866f0d1786a3a19b8677c335836041b0119ac34ba181c196a0da00dc6093306d01b7d064343662367d0d9a06d0071781cb02212441a0c8686e1437221b341b4e0dfe071781cb80a8285b845b7a1698889c12290958111242a0a16980e0285b846d3871a82b1235d90cdc351e171c86030c31066e1aed103c0933048a4321a37180e00071903960441909328b6f425602d7c0a8286590ca106020cad0a570ca105b8487a05718663065082452190d16be04ac0328215051cac86cd1bfd06d00e330b6f42d302d7c32841c640e5810060b7105ba438e01ca00ba2864042f306428200210390854117a148c050d0a0504004244a1110088a117221661c32091286494362a1b2119ac067006b781a0c0c0a844d09230d6743370d8e82a0040190b6c8e5643668e2f86cf07118200a38bd209a86cd021e821fc85941944328416e50cd490d4211f05b943402420519ac0bf605fb901a82dd22ebc176c190a0a4c271a20b00c2f4856214c00d8c8d8f4336033781a3e068e207b1058216308ee029604ad820024014244c19b8336c1001086840fa0ad42b3e0c0a1862136e40320800840a074f90b184db84e4826204d586cf07188366041682dca42b117ee10a7482d064982dca1859185e8bf60333064982dca2fdc839416e50c32075003b801e640faa07fe08408423c21288676433ca33580ce006b2036281af083bc1001210a040e4453810d022f416e50cd4866d466fa33580cdc0670035c836380d6a41de091284380834041a4248c16e50d0086824341a33580cdc0670035c8359c0d9010580324a199820b40c2f43050b8e8244a1f48248c12251ffe0f9f0923048a44af012c024cc115422f4225c45f41830617c1b751b7c86cd0368039580e32100616df05ba45f7017d02e8c1225123e19260ccc06020c310665060b8c2f8306022b82bc419b0354c243d09108478046b8416835ca3358354416e91c5e8719436681b400d980e3606df037780ba2848842fa040d426d410e0152c2b1a0870103a136e271a0d9a1b86171c840e435aa19c066fc33580d8031fa080285ba44d302f3c082c8422136d04a00b7105f509b506cd036801b301b7c0416423c090f8200a36f81bbc10214244210884d7410051b3e0dbe020b223bc487c1b750d9a1b320d72185a0a200be609ad051d02860536824521bb91bbe86cd036901b841b7e0499423b090f84eb84e282930305c272c291814bc04f009ed10040c871002081d0ccf033406508336a19b80d041246

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16137 20232 == neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 102 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 102 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16137 20232 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b39 b42 b45 b56 b60 b61 b72 b84 b90 b96 b102 b103
