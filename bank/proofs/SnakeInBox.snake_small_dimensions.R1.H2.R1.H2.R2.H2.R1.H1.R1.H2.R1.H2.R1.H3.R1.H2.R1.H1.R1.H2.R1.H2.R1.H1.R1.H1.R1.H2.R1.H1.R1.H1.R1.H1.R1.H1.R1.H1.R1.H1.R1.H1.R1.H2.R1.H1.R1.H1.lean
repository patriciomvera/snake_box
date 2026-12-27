import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 118482109776551452418818180)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 81605370651179753903570950) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 88520417992845)) (.fork (leaf 88520417992841) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117)))) (.fork (.fork (leaf 46731190509573) (leaf 83418980840616371454885892)) (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 84023517546408279781031942) (leaf 118209782145159)))))) (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 13745439023113) (.fork (leaf 31337759285257) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 88521357615255) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 1335331) (leaf 54428308889603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (leaf 128104447402121)) (.fork (leaf 128105521160357) (.fork (leaf 128104447385737) (leaf 128104984289417))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131403384971407))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 1450033) (leaf 35737416622125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702322573477)) (.fork (leaf 134702859460773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307581975)))))) (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 135802505322675)))) (.fork (.fork (leaf 135801968418983) (leaf 105015642742935)) (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125908377215173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 127007486173319)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 128106595131529)) (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 129206509478091) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 130306960629963) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 131405532717199) (leaf 122609439662223)) (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 53331750412361) (leaf 53331750395977)) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 114912858316945)))) (.fork (.fork (leaf 114912858284177) (leaf 132505178595473)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132505178579089))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 102158438020455122562727954)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))) (.fork (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327672045589))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 1761367) (leaf 52232641470535))))) (.fork (.fork (.fork (leaf 52232641470487) (leaf 65427317907527)) (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081)))) (.fork (.fork (leaf 136903762026697) (leaf 142661511833270045606740120)) (.fork (leaf 142662397308512430458568856) (.fork (leaf 142662397308512430324252824) (leaf 1794139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 53332690001999)))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051153) (leaf 70925010329693)) (.fork (leaf 70925010280529) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100627510491568734376) (leaf 1925227))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 110016824881924623630630988))))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 110621361578709332567834702)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361578709332567638062) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419347177)))) (.fork (.fork (leaf 141303419314385) (leaf 149916247450678124873580752)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 66528306045013)))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554777) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))))) (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180221)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889394241)) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4309261) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4342037) (.fork (leaf 4210967) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4309293) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389)))))) (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4292925)) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4292975) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4276597) (leaf 4358517)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))))) (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 4424101)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4555181) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4424141) (leaf 4440525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063)))) (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4522495))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 14227767331) (leaf 14228414548)))))) (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 11274772520))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 116559775957036) (leaf 11543470124)))))) (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 12214558774)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 12214689846)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 14227767355))))) (.fork (.fork (.fork (leaf 14228611156) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332))))) (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 131955757547606)))) (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b49866287b1416121f390b98826e26a931fa10b3e495263bda08291b244a5261a620b7098a4c584c16b9214985058576a7c930d9b0685835aa6c931ded0fe485fa4121d2a498fa1859d42f852249845d85f1a78931e3305ae8fdc4102d24499444834d270930dbb0fa34a1262cea17349824c7a0c4411204986dd8209a7f1309ad06244be262d8e08bb04d385f9c7c0235d099c4c2c2447130a170bdd857ea5b1308bb0f9d87d024b1317f304a54e62610020921069082ee24313179306c98264c10c639409344c29a42c3d3a898bc9859cc1ae6084c9144c20ec5aa13c8996d88341a59130d6d0bda4d2262fca36309244c22ec134d388996108f80251130c231844c7f1c15760b669f84c78cc16861fc29b84cb08413cd27098bf985f6c5aa12b098bf98212c1ae123098fa487d1415a52d098fb882324199216649c84cb5442bd929098fb883624109216649f04c5e4c1b26099315e087e8c2ce60ba71104c78cc78131ebb040b4b0262cc60d929a04c252c101124098fb885e4c145a1e2d0f06480262ee2094b06658f5c4101127f185f98302c2fe60a0b0b35820ec71e12df18b748204c3ef125f186c18356273e308a50bf9859aa63e309810bf982fca7de31e9b0405878ea6de317430f21877a275e30ad31f1085a6a65e3082b051585fcc141617db04b58e3c65aa208a49478c7ffc2d6e09fd0bfb4fdc63d760ba697b8c323c1826084e93b8c5b843e813b7186d482d7256e3080b06254cdc62c0e0bbb17284f5c62cda1f4896b8c24ac1956307092b8c35843ec2098094b8c27b42cda347090b8c5e4c134e0ba71e60822ec3d7609e7040b8264c1b260be316204d1c62bda316104f64e1c6578208229438c204c16b930718f4c8336240e31de30bb94fec61ace1767045d87aec2fce1de718104cec6184623b1841182a0c6b012db186dd82f9a6b630d9304dc8e6c62bce0abb06234c6c62ee20b930b4287a1460c136b1845d82c5a4d63096304d94eac62d0a08a49558c202c2e5532b18bb882e4c120a0d0504524d2c62e520a9c9258c5e4c15061e8305ae878cc1ada27d09798c2e4c11661f330f2c4ecc63baa15d50ff285a5416b93d318b638371c11760dbb0bf382f9c604131318400877843dc21f409718c25ac11493631854a85b524c63203106b34e8c62ee20b9304a4879b41ae20ad31f108212a4863163d05ae4e0c62ee23dd105c94c0c615760a869018c22ec144d3fd19d508e5442d3137d184ca82d724fa30a130f2185dca57a3098506594cf463bda0b65057a4f7462e5a1f2d18304d7462d8e09c71ce8c22ec3d7617e70bb38cb427da31dd516d08db46102a1f409368c5fcc10953ad186d88260255a31e3105b84cb461846258104114f3462c4227509668c2f241b2216d09268c2b342fca1dd49468c2004754216991da8827541a422751863087d0276a308010b4a87a5416ba0ba90fa04b546172608f3067982b4a72a308010f5485aa442a30b5d0f7487d025ca308011d5085a6415d209a90fa04c94610020be104f087d0258a309cd10b04d1463dd617549228c77b417260a1d0b0e82b4a40a31ded0fff8799412ca095705ab859dc12ee0b8f058f8337c3dbe09df05ef87f7c107e09c916708a4446e2215ed04f68a24412aa22918575827ac2fe61e0b04a58592c53c128918afc82fe4185e09fd0b1f4bc46562208009b88c266c14161eeb04aa4ac4651021fa70bdd877843dc20bbb0fa0494463e7608bb063d4a44610020b3904aa82bac3dd609eb0bf98282c3c16094b04cd8592c2bda09ed14f0857e417f20c2f0b1f857842dc21df30fa087cec2d760bbb045d87aec2f760d67040b87e9c79c129e18bb882dc41ae20c891770c2524101136e18bb882e4c2cda0a6d1970c2024155a0ad29e70c35d47d012ce185c9823cc19e60ad30bed85fcc15d609549fb0c7cec2d760bbb045d87aec2f760d67040b87e9c7d012d618f84820226ac31f7d0f3e82d7272c31fa705ae4a58654021f4098b0c29b468c1216185dd8f4043e7616bb045d87aec13ce081718104898611760afa9e30c31b410da34618bb882e4c195a08ad1830c202415a6174b0685828ea6f430a91058449e8617261df917108224c47430b331ed0c5ecc15a52da18aea87754172a28209cd0c581c1ace0c2304118ea842d320c3d0fde82d7275430d39054c4aa8611760d669950c359c2ece08bb0f5d8269c2fce1de718e04a2862ee20b93057587bac2fe60a0b04a585f6c133629210af6827b45a431f2d0b968948610121e6d05694a4862ee216c90f64820227c4317f30bed4b8863bf21e5506498e88613d62a218f058776a6443091b040587a6a7843080b048d4b086117617e69a10c364c13260c6318a04a0863fca0b5c9810c5e4c1b2609930fd18318c4f8328410f194ef064382179295e0c364c13260c6319204f706114a2dc185a2820226b830b090fa087bec3d7616ba98e0cf9042f2521c186b385d9c11761ebb0bf38779c55830d9304c987e8c72813cc18bc98269c174e08bb0f5d8359c13ce081705e18364c13261fa31b204ed062f260d670bb3822ec3d7609a70bf38779c4481394185f1878ca52831fe30b3e4c5063fc60b5c90a0c2a0c16b93e4184c9899046c8316730f19499061b2609930bd18c9062f7a0b5c9120c364c68822c418559878ca68830d9304c987f7450831de305ae4c10615f61efb045d87aec1ace0ba713408308a5703086d05694ce062cca1f850f194f6061016091b0ffa4d60612860b5c92c0c5e4c15061e831d804c60610ea08b490c0c794416113e81861189a041045368186dd8371a4d0309430bc982d7419060b430f194f20616862c818f41878ca69031e450534827627103083919804a20611fa097d05ae482062f260c23041185a0c13063b0185ae8790c3c6533018f22829a419b13d018bdd87e9a5a031771058f85a7c1302080906058840614160b4a9f00c5e4c3de615f30f19498063e821fa71500c5eec177532018bb882e4c17e60c0b0bf98282c3f560b4b06c28294c1011) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1755124a87d524aab0aeb0f7585fcc1416094b04cd8d7925cab09a705d3822ec3d760d67040b8f8043f853c558bd485e443eb134558bb8877b4153a0b9b0bcd87e6c10b617f304058282c1a16084b05b582bac19d60b4b048582dc41ae233c91ef2831d410ea21b905aa8268413020c95051888a563d6208089e4ac77b42bbe0c3f054e4925616e20d7106e08c25613420980904ac7f0c55422598978ac77b411260cbd045e8e362562b0c75170a883947a2b0aeb0f75827ac2fe60a0b0f058252c1336164b1af24b85617e60c0b0bf98282c16963de4990ac212c16d60aeb0b4d82dc43eaa15ed0afa886e2602b0a6510f282bec11760d670fba8360c3e861fc299f2c2e441b061f589ef2c212c2d3635e5928c857b24bcb1771061c8e194674a080890f2c7dc41b920bc905844db9615f609fb045d836ec190e088705cc85d6259cb33c91e124d3965e32094a9272c20043e8225110ff04c396146208089072c31d460d13f658b3d835ec11760dbb0bf387d1c4d8933658bb882e4c143238650615828ac2c56080904058282c3c16086b04b58266c2c9608a506b883614129208b30f764d19610720c390b574e1962ee20a190515858ac14161e0b04b58592c114a088905b84ce962ee20c39050c830ac1456162b04058282c3c161f1b04b58266c2c9608a506b88cf243d0a094904f687bb4694b0c750b5649296184209589c52c200418f633c51d62482962ee21ded1b8c85fcc17e6094b059d8260410120a3105b88292c2c9638d905058782c117a173d04cd858ac3dda0a1905568209414e624509e12c2604112a175505aa831d417c928259eac82002604b17fd05ae8ff164912166697e2c28c41362098093e2c5fcc778b084b05b84af1617221f5899e2c7f043fc123c594e28f71617320b5896e2c2c243c660be305b685dca538b1f7105a882c24108a16650aec825624d8b3e010b324eb1610020c7b064387f8418421f589662c5a1c3d760a469262c5bac13d615eb04058782c1a1609cb0b25878ac56313b458bb8877b417262df90fea8e2145b0a089306498b564197a08bd057182cf43ec638d905b8835c46e3209d1196c85fcc17e61deb040d8226c2fb6098106508ee143de20a531c024ee1617260bd512288c604166623d896c2c276c3bb60bdb04058782c1a1609cb0bb5858ac13d61e4b1d42cf21416e12a85845d859ea650b0a871142c2aec3cf53c858ef6886e416aa0abd198c4e2162ee20b930ff887edc2de215f10b298354c700a1edb04ed8576c3bb60bdb0bf98202c14161e0b06858226c2ed61f1b04cd827ac3c9616ad0f768fae416e2096d10dc85c5416a938058ef68224c19260cbd045e82e8c71b20cdb05b88342c65b20b8b06984f7e62fe60b9a96fcc7ffc3f9e172f0657820bc3e5e0d2f0b178365c125e0ab704e488be418ea27e8917cc5dc43ee217930fba8dae43db609db0aed8776c17b617f304058282c3c160d0b04a585dac3e36099b04f58792c16e20d7110dc82d542e2a22690f17828c410120a4904a485ac43dda17cf0b56824cc6b721e130f1985f9c142e08bb0bdd8211c2cce15fb0bfe82c242fba1ddd1c4c4d6e66fb225990eee822ec2cce17fc90dcc370417c93eb9843a834542ea936b98ef682e4c11260c930bb1822f415c616e30fb18328c467208750baa82bac3dd617f3050585f6c13360ad30599857b2467325391bec85fcc12663518929cc2fcc113617db0bb8877b417260bf904498324c2ec60cbd045e82b8c2dc61f63065182b4c12660b331bec8e36447b209d105b84df662e5e082f0be7858bc57321e2e91ecce36416e20d71196c826041562096d0f7687a6c1336080b050585dac3dd62ad985f282d5265b309c106e08306416aa1e2b0685857aa71b30c4b0b258202c3c1609cb0b15827ac14320c1905aa830e417820ca89eacc7e842bd12d598bb8877b43e020a010680827c413920bf90449822f415c616e3182c82d5417ca0b6b0bb585fcc1016178b06258ee6260b30aeb04f585fcc3c16178b0b258ee662f620d7095ccc9664117616670bfe85f742bba269892ccc5e4c2fce0b171f00878cc16860d6d0b6285dca4d331f7104238359c61320a170bdd857ec713224998ba882c22713317850b9882ee2613317931f008fc227e3317db178cc5fcc6e33084b0f65820ac56330b71198cc2864183209c1061c832a26a33175b05d14946653c209ec9c8cc224c192631198fb1884662d460ad29f0cc2004134e1fa7045d85eec2cf6160705dd85b4415323cd10b4c490667c023e809c0cc269c3f4e08bb0bdd8cdc27fd317930f018240c2f8527e98bb8877b417f232690baa87d54117a1ee50449889a417b609d110f4c342c3c960b709774c20042bc227709374c581c120e08bb0f5d8269c2fce17671f008f38249d30cad04568a3a62ee20b9304a585f6c4a412f69865982b4a6ed317150baa49da617260b9b0fcd85fcc1416169b041d8b9a26ad30b93057587bac2fe60a0b0bed8266c5cd315ed04f6822b457013a698af68f18413d932699d9482e4a44d31ded044a822f413022469844982fcc2fe61eda9834c5d543eaa08950f72826026f5316e50faa49ea62dca2f289dd4c5e4c3fba0ab305b148ea62ee20b9305cd87e6c2fe60a0b0b4d82d2c10763ea98af6827b4195a08ad12904eaa610960aeb0b4d835c412aa29710af6827b4134229e1064a8352c10160cea9794c2e4c15e61f551d94c2bac3dd609eb0bf98282c3c1617db04cd8776c2bda09ed0449822b47b412e29924482d726c530d6d0bb9498a678123e009d14c30942c4a172516a889fc42fb60a3b0bf98342c109630298ba58cf224053169b04cd85fcc14160bf304a58292c6793177105b8835c42c621e31146449726134e0ba7045d87aec13ce081710c44bb263fba0b5c9b64c5c9c117609e69d64c2944156220089964c202415a60d850fa282292699325890415493262c0a2c5119284a32613020ab10404483263d420a189fa4c5ac41ae12f49864c82f6415520d989da4cce243c65) (ReplayFast.packedGroup 6 0x8bb0bf38f38243070abb05b387f0a5d070b2d063a857b24d071665045d8351a5507288119684ca0e3bda082b0b1585fcc3c160b9b0eed89b54153930838f5185ca47e070c9316a6858626e0717710ef682e4c76fa17f30425820ac2cd6371906b882dc46afa0cbd0f9e858c43fe60c0b04058282c2e760b4b041d820243c9209490452829cc50071e8505694c00e10b6098106858242a5ffb1ded16ce85fcc17e6094b19e48592c3c961e0b0685858ac17b635dc94fecc5f4197e096f05bf8797c17fe16ff187e85ca42c3222fd8415858ac2fe61e0b05f98252c51fb164b19e44c3f668aa3b7d0bf98dc643cd21f510ef74edf617e6094b19e48592c3c16162b1abec586414320b2905b48260262fb17710ef682e4c4bba303d1c3e820b4185a299d0f768266c14160a2b0aed8d77270fb1ded165e82cfc3e7e17af1a2a8b6742fe60bf3135e82ca42c323a2d0b15878ac16e21e0b0685837043bb615eb04498daf6117a0b54935ec260416d224c5050c8f09469aa0c2a965ec5dc41726291d10148be7412a60c6f171e85fcc10960aeb0f6d8c8541ae20b7104498324c10ea1df505fa87bb416aa09490646825b25c7b0bf304a58cf242c961e0b0b158586414320b2904c0859a4707b1f5105774a0f62c3a229c981ec77b43d3e085f1958859ac12d63bdd8bf98282c17360a2b0aed8b776153a35dd9cce828624bbb1ded05f685fb43fda2add146e87c7c65621ea31f66825aa55bb177105c9820b4185a093f0f7687a8c7d9a099a946ec77b417262c5d0bd78e5342e5208750b0c8e8b41056162b0f15835c42fe61e0b0685823ac2fb61ddb0af58224c19260aa3056e82b4c16aa08e31e2ec268419292c5d8f518324c48bb1edb05ed85fcc1a160bf304a5895b25f3b229d16ce85fcc17e6094b19e48792c723a2f1496cec77b43db637191ccec32f41125299d8bb8877b41726082d061682efc2cfe3a9d8f7682a747bf2169a914ec77b4763a17f3042587b6c4daa0a9d0fcd8216c14160d0b05a58242c67913b1d8ef682fcc12960b9b19e482a743c9626d51c8ec342c17b5291d844d8326c2fe6080b042587fcc1a9633c89d0ec59d416860dc2990ec77b43f92082905478313c129e0ccf04e785e3c1832082b0515858ac2fe60a0b0f058266c2c961ddb05b88324c2c6216a30efa8c7b651d21eec90f6c2604165209c10637859bc7a6a096e9576c5dc43bda0a810b40827443dee1ff70f5b82adc2c1e0b7104258792c745a17f3068585ca417360bdb178a82a725adb396d0bb84d5b62c620b7092b6c792c6791396d84a58b70462db0b930bed82cec5cdb0a7305694d9b63ee21f6d0f1a834d43f120bac9136c58f410d13c6d85058302a58db177105c982c1418b21eae9436c21b448a1306d8531826e240db2aad0fb84feb6128608130b3e4deb610da1eec93d6c2fcc3fe617f304058212c3f163b9896d6c57e417f20aae92d6c5dc412920d7118d6c792c1a160bdb06494bab63ee21e35069a87e2446592aad845882e242f1228489e56c5e4c164608a304dc492b610020d6705b3822ec15761f3b05438f1543e81272d84dc87ae418620d291b1648cb62f261f6d0b5982eb26a5b17590fa882e62725b08010472828fc529a24491c4485f1a6c5b3a2d05b8498b618620b709d16c592c3c16162b0b0c488b63e621f409e16c5e4c168609431e24490b610020b910fba8308c16ce1767047382aec3d7617bb0543829ec16f633e50b6885ea42f421fe09ce6c5d644faa0c2298e6c5f9c3c6521cd91a687ce27d9b0a0b1766c576c192536cd8b988ea324d9b3f350f194eb361002176504728360c73693ccd8fb885e4c17221f7506118359c16ce08bb055d82bec3f8e21e50516824b41669334d867082602469b0ac505844f53616e6166496a6ca8842c55354d847385eec16f5394d84e488932529b08010bb2823941a693e4d840089394144209b5069a4e9362d5a15ec9526ca9241731324d8f3d85b42449b1ded05c982b84689b2e151226cf55418960a4b0b258792c10160a0b0f058342c3eb6099b04f582f6c2bda1f55064982ccc15ba0ba294c6c7dd4172217c30bac877641731368d8b3a8250c2f853a8d8fc88fe22551b1f7505c882cd2451b0b910bac4f2362f262a75123a82e94661a0a5d0f0182c0c3fae1df7055483564190e303505434cc361b06250d0b8f85b7c147e210c9286cb8341a7e089f045f88436155228f51f004b8363ee2179317fa832143cae0a770b2f82aa41ab20c870543822ec15761f3b04d38781c4fe92ff595fa82aa477e927f597748ff4277eb31f51e7a4afd610021f71048882c441a12093712fac5d647c0229f596108321a63eb08010fb882f443fa21e0905078f8042d7217e7045d8211a79eb1793187a82c8c114638f59c1a87ae251eb3eb50bf34c3d65d6a08bb0f9d87dd45dd216990f038241c5e6a0abb0f5d82a1c2ece1f590be185e441a8636b490bac5f9c102e08bb0f5d8581c2d7637d4953ac2004145216290f14832641b0635b4923ac360c170a0aa915da82d9c15760a8719f24ded6173216bb0f5d87c1a576b167506114ced62d7216650b6287ce25b6b36b106b34d6d6170a21b50f034e6d63eea0b9112244c6d616ce21b59818835627d6b08bb175ac321c67c936b5840087cec134e1f4105ae830541ac6093d043382aec3c0e0c990fd085a62416b0c150f1a4fcd63d5a26b0979ac581c3c0e08bb055d85c1c150e0b9906ac4f4d63bda0b7104258592c3c9617f30f058342c173609eb05ed82a742eaa08bd04494c8d6134e1fa7045d85eec2c0e0bbb1bea4e0d6108e0c47181ac22ec15761f3b0f038df565dd2169893eacc0c416cd3bd5970a8c2541ae133d58af6827b474d224e90bf98eaa24bab15ed116a827b253ab084b05b585a6c16e20be51b6ac57d42bd926d58ef682e4c2c461e230f8948b563e5a172d14744b35619120d309a6ac202c2ed524d586b382d9c2ece08bb055d87aec170e0c470ef3826e42d2608130f9c48d565caa0b5c9eaac95545aab))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15d5040a829843e81395b99cd8208c7c1209e7045d8269c2fce3e80932dc269c138e225a952dcc3941301325b8f58835c244b73ed104004f16e18da0b8c962dc269c68b708bb04f38b02270b71e8305418f0b260b70a99102dc5a647f37080104d4836a442a1279b86b38ee6e11760afb10f24ce6e76823fb119508b9525b3717e7040b822ec3d760d6705d38866e42820c229f4dc5dc4182216110b2c49a6e17261e6b04ed8dc2c1149229b8ef685f6c107617f30505820ac3f3637ab050c858643f2e1e691a5849c6e2e5216189d8dc5dc43bda0b930608858443f2e2d6b050c858643cd21729054e82e6c2fe60b2b0f6d8e9aa743717710ef682e4c15a6376b0bed828ec2dba1f5d0bf98342c10960b2b0ba582dc45ac21e589df5c77b417260b3305518ea727bd717710f6d82f6c2fe60d0b05f98252c3c96080905b8835c44dd70a311d684ebae3bda0b930415858ac2fe61e0b05cd85f6c3bb60ad306498224c15462f6b857182a726ed70b93056985f6c2fe6175b0f6d8f5ae17460c9296b5c2e4c10560c2b0b1585fcc10161e0b0bed85cac3bb60ad31d35c59641a660c929935c58642e52386a9e35c7bb4112617ad0bb185dca70d71ded0b0c8286416521e690b348c6aa6f570c0b051587e6c2c3217291e1548eae3bda1619050c82ca42e520d6904b48c6ae60060a9c90d5c5d0c17b13eab8bb8827c411e228ab0f42822943cd6096b04058282c1b160a4b05158c8aa51572b2b0bf9820ac2eb61edb0b0c8324c2e520ba29595c2e4c173617db147482b4c3dda09ed1a158276c3bb60bdb04058782c1a160d8b0b158792c6457161905948a52278571ded1abe82a7268571ded04498324c3ec63dcb04808207417461f5b066d8202c1a160c4b05c58a5227b971ded054e85ca42c320c2b040587c6c694921cb86a887d027d971ffb0423821a4177126cb8ef682e4c3ffe2ad318418fb4c68961fc9061482a5c3c0225490415830ac1456162b0bf98202c14161e0b0bed8222c2e561e5b04b58266c3bb60893064985a8c15a61fb30bd9822943dda1685059687c0c19220a589a25c5dc43bda258b0b4082744778a17f305cd82a745a860a19065e8bacc1125238b8648859627b171ded0b4d8ef741335258b8ef682e4c6566096506b282d9412ae17010f0e8dacc2d46257319f98842c4e161eed0b4d8266c2fe60a0b0bed8576c15a6370b8fd98224a4e17177105c9831cc15a617db051d85fcc1a161e1b0ba587fd46217163104044842e1726300b0f768f02c112617b305698c6c473e217da9e05c7b6c2bb617f305058a3a412d63ab09805c5dc42d360d9b0bf98342c12960d6b15f9ceac4101133f38bb882e4c11e233731db985fcc17960cab0bed8a3a415a61eed04cd8366c14160d0b0525828ac2bb60d6b0b0c82864112608a505d98338c3f320d710474859243db13b738b4d8e8c43dd933738bb882e4c2e921f451d7887bb24ae70b930f96877d46ce60ad313e285f6a5ce70b4504744d9ce2ee20b9317598224c3f660bb306718e1cc101227c504a54e1ce60e62073050c4c1ce6f66362c9039c58ac3c16164b05b84dece4f8a0bcb0655823a44b6608a504b58282c14960b7092d9c5dc43f321ed90b24886ce1ae23eb39d598592a5d6721e905ed4dace19261ddb1d59c782c13d60b549959c5dc43bda0b930fff8cf4c5a860a1918a1832f41ad21f3d0f3482da41822161104f88224c3db609db0aed82f6c2fe6080b05058342c2f160a6b0bed82cec2e561e5b04b58266c3c963fd30fc98ef4c165a1f030b2c85f1457a60a729fe9c2e4c15a608c50f428229277a71eed15e9c21b4773133d38ef682a74173617f3042587b6c192624c30efa82dc243a71ed904744fb4e3bda1f1d044e828dc3fee283c9569cd38c59a60a370ffb8a58a59a717710ef68954c13a21dd10b008824c13b61ddb04058782c1396091b0b158586461260c0d0f6e832a24aa717710ef682e4c5e260c8105008340415e220930f6d8276c2bb61ddb05ed85fcc10160a0b0f058342c17960a1b05cd85f6c1396086b048d825ac1336162b0f2585864143230931d4985cb415a628931f49c3614114a174506a2823a275271ded0f768e24c153a1edd0bfa82bd4111a0d709c49c77b451270bed06544c24e3d460ca89049c324c3d463f229789c77b4754635130bf9820ac3db60a190449832f46b85351385c982fcc12960a1b0bed8b78c4c260c931e71884624c2709db0aed8776c10160a0b0f058246c1336162b0f7685864143237e304c082da45b8537e385c98270417821ff5050682bd42d462b8096f1c5dc417261f2d0b968202415a61f451e718276c2bb6080b0505821ac12d60d8504524f38e11261f631ae14d38e17260ccf12a4820ac18560a2b0b1585fcc10160a0b0f0585f6c10d6096b04cd8776c11260c930b518e08a52c71ded1d518cf0c2c3a2d430b0c82864197a0b690f9e8224c3db609db0aed85fcc10160a0b05f98252c143617db048d8266c130209c105e08a68c3dda1ff5050682bd42d46286c94d1c5dc43e5a172d116a8202448a21f4518b64ea8e3bda1fdf0480820747e4609db0eed8202c3c1609cb0b158828e195216189f91c2e4c11260c930b518b88c195216190415830ac145617f304058282c2fb6086b04b58266c70452e2385c987b2c13960dcb0bf98202c141617db0f3587a6c18d63823856987ecc2f6608a50f7687cb41b0937c38f6e87ca477870b5506d08260267871ded16e187fb445392dc3922e8d70e2ee21ded05c98324c49861ea30b5187cb4153a0b9b0fcd85fcc14161fab0b3582d2c107632c89261c77b417260893064987a8c2d460a9d05cd87e6c2fe60a0b0b4d820ec7b421eec96a1c58ac6c861e0b0b518776c192531438ef6828646afa0cbd12344d90e1726082b0b1585fcc3c1617db0eed82b4c3ec608929221c2c542ea938438ba48202250871e910f2887d0240870b290f888586414b22ab106154ee0e15f62aa10f7d857ec3d7617bb05d38285c55053983850b8cb425307) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1771054485a243cb1224f85f98242c2fe60d0b041582bac10b62f8e9827c5d541b423dfb050c4be3e3bda31fb050c85d54571f0abd054e4ce3e3f360a0b05a5820ec5aa23de492c7c5dc41726094b0bed8b5442bda09ed1e4782024155a16890569831cc611d3c8f8bb882e4c11e217491474822cc611f08a51978825ac56ce16189b87c5dc4169216509d87c5a6c133617f3050582fcc14561eeb0faa8c5dc2c32310f85e082602421f2f670b4d8266c2fe60a0b05f98292c3dd617550faa857e44929340f9dab8bd9c2d363df910ab4c03e3bda0b930ffe8200c18061603046985f5c2bee0d9f0fdf85fb4143a0c5304a987f5461ed31f78bb88202459ee094b06508ac224def0ae5187d4ebde12920d70957bc212c2fd60b710b60830d259ef17710b28820243d16080b06a54c3de10021f3515bb823041672277793d38872a76ef1e3d0f0a4adde167227b70b7f82bcc3bf227d718bb8282c1336367698bbc28ac3dd60a19173bc36842ea9367784f6857b46f6e0da1050c830ac2c561e2b04058782c1a16176b0eed857ac192629d70faa4dede4522175493dbca2dc12960d4b05a585fcc10160a0b042582dac15d6169b064d8302c130215f905b8835c415620db104d0825b412aa16ed1a5bc57d417c924b78f41836b42e6928b7911b8260417e61ff30bf98202c10960b2b057585c6c2d360ceb0bb8857e45c2a0b7106b88589463ae08090f5882524192a16ed04aa857d42d5922378afc8bb5c1096164b0bf98782c195609eb0baa836842d4216d91c1e49f5e13020bf30bf982dac15d6169b0f6d87d542bda0c9314ebc27d417c931d78bb887c242cb238d6976bc5dc416e20d710558826c41b620809060f85afc2c623757059f4e35e57f60c6e946bc77e43eaa0bc10b0c4fd5e15761fc7059a4dd5e2d9a080514334ed5e772e215716ab8252c72ae289696abcbe5c44ae17db1cabc7b942fe60aeb0faa4855e3bda169b04cd85fcc14160bf30f758c95e41ca3f7a912bcbe5c2fb6083b0bf98282c10560b6b05758302c5b2e098097cbc5dc417262d511f544ee5e3f3623a919cbc282c451123978bb88b48417252d978bb8877b417261f550baa822541b420a19040c834943dba09ed0af682a743f3623a9050582f9410762d209c4bc79b4101128978ef68252c169617f30505820ac15d60c0b0fcd826043eaa1755044a836847acd25179b738bd9c582e361717f38252c742e0b4a9b0bc5f6c10763a178bf98282c15d60c0b122182602582f3de717f385f6c107617f3050582bac3f3627e697f3cb54457ce15ec93f3c8f9c3bca1f5495f3cb5446dc209ec91f3c93ec3bd93de78ef68252c169617f3050582bac3f361f551f5c87794153936e78ef685a6c133617f3050582fcc17361eeb0faa85d547d720b151873c2a743bca09809fb3c5ce42cf12f678bb882e4c105a0c2d0b764ad9e17820a0b0f7587d527acf0a9d0f6e820626acf177105c987814120a0d0505828595c3f6e0c7705478247c3d3e085f0b78857c42ca60d530fea857e45f4d286799cd892ec10462b7b19684be9e119a33a715d349e9e17763d0114dd4ae9e10aa29a699d3c2bcc114a096b0505828ac2bb626fb0b0c4a69e3cbe1df31da38d71c554d2ea78baa87d541b4215e504c04aa9e3ffe31270b0c82864764e17f30f858212c3d960b2b0b2d82dc43e061e3111c5832a2764f1ded05f982e6c153a0b69055e826043c6215e51493cfacc16e131278ef687ffc1056162b0bf98782c17e60cab05cd8296c1ab60adb0b258c9ec7bf60a9d06b882dc410ea1e3104c082da4194209a104d8833643dc616430b5e4d71e3bda0bed04f28a31c1056162b0f1585fcc3c160d0b05f9823ac2c9615eb05aa87d5410ea0d71193d8f172518f16190b9487abc170a1e3919fd4dd1e1b421ea110d94ed1e3bda2507043a82ce4688e0bed1bfd87ffc1056162b0bf98782c2d160cab06ad8592c18860d71140382b643db21ea10b284d11e3bda1fff1b43820ac1856162b0f1585fcc10161e0b068582fcc1736172b0bb58796c2c9615eb054e87c0c16e23c2504e08afec58d936878ef6858641432370705f98242c2fe60d0b042582dac15d6085b05b882a7443720abd05aa4dc1e6a0e0b9b0bf98212c660f0d7105b887a84138209809a83c901c3bd92507859c8c01c6c0e17f305f98f7ec440e0a189b03c212c16d60aeb05b8886e43ea922078ef68e3ec2fe60b9b1203c2a743cd228078fa8835ba600f31fb0bf982fcc7bf637fb8b0c85ca43d5e2bfb85c28cfee1b0623fb9e66890b27bf7162b0f158782c1a16164b0af58b55263f71ded041582bac5df716190f6e87d524df71ded181e85b74192532fb8b668ef0442e2342114c18279a49f73eb9054e4e3ee10960aeb16aa4c3ee165a17f4907dcdda47ef737a9054e4bdee4976339b04118820456f737091f044cdee7706237b91dd859ec16f608bb0bdd8269c2fce08e71968485ee2ee20bf3060585fcc1416084b05a58e1ea64f70b7106b8878c475a12c7b85d8859e268f7080117dd87dc270f70b7106b887ac46215207b86d887ac454b52fbb90f285b441aa217511bd087d0267770989045848eee10021f7110f28b3442da2284305844a6ee3e7616bb045d87aec1ace0817196849aee40b63aa09d5dc269c117632bb86b388aee1046385b06114b2ee10463c810611492ee647617929c5dcccec18460d670bb38ca8411761ebb172a85f9c3bce37da999dced0415061e831e168208a6a77094f06678cbc44a91293b8bf982eaa62770823061185ef45d912e3b84008ea842d3209a90f3087d02647709a705d3822ec3d760d6704f38205c5077082306118364c13260ab31b204df6e2f260d9314ed8264a57b716c704f3877542baa0d9304c9828f410fa0b5c94edc298c10c627c090edc932469b608bb04d38f4c444b53adb8bf9832aa55b70ba71f0c87aec3df621e4966dc7ac43e9134db84008581c2d8e0a990eea857543cc236d097adc7cec177608bb0bdd87e9c7341335b840085b1c3baa) (ReplayFast.packedGroup 6 0xc94aed0dd4841432082b0615828ac2c5617f304058282c3c160bf30b858252c2fb61f1b0f1d825ac1336164b19e49ca82ad43177105c9823b43e5a172d11848202295431f1505aa5ca86d9420b5504d0835c285430b93059987ccc13b96ca18bb8877b417260c55056e823749e427f21045982ab4114a080906a48792417417f218bb885ab419120b70a790c5dc417261eed25908202457a20ad33590c31cc70c94b218bb882d2412920ba0b190c5dc417260ad30b5687ecc2d1208a4ba90c77b41b421ea105aa87b742c32162b0f058592c1ae151218ef689b2cf78257c1291085864143216dd0f948324c3db61ddb0bf98782c17e609eb1de1548862ee20b930415830ac1456162b0bf98202c14161e0b0bed87c6c12d6099b0eed8324c11260aa3056985ecc3f661eed045285a242d5957c18ef687b7415ba3f02bde0c77b47b1646c1050c90704db820b69272082a747bf20b6ab6e0c77b4e182098105f98242c2fe60d0b05b587b6c10b60be504498daf4153941c18ef682bac13d617f30f0582e6c3bb6399d054e51b062ee20b930415828ac2c5632830bf98282c3c163643044d825ac3bb61f9306498ebac898317330599822943dda174904b65c3063bda77410b0c858ac65061e0b065e8776c112577418ef682f0416aa0abd054e82e6c2f3617f3040585d6c3db60ceb06498224c192a0ba306468efaaaa831ded0ff68587417fe3283136a8586414321edb05ed85fcc1a160bf30f258cc1a9c830c0106d08ab62ac831ded05c9974043ee61df305d283194c8821f1d044e8588c16a61ff70ff68587417fe1df91eef591063bda0b9326c082c742e3a1ffd046987bdc1b3e1fbf067f85fb42dfe3e010efc85f9c11760c873dc0cb8547bf63d550b0c828642c960d290f058cf9413d62e7710f6536063bda448116d69c60412ca0d650b3b8237c7a2a0954b8c0dfa0411ee0c4f1d878bd9afd031ded2b4085cdc3c020c1d165f55a062ee21ded11e78580419e2160f13659e004e4020aeb04f5857ac2fe61e0b068582e6c3bb61e2b16ee51206a1021df905bf858fc2c1e09cf1dab542063bda770104b28359411be163f193482552ee034701047b8313c681d4701a98092c042e6e1e01165f52c0676ae51010b0754c063bda0c1d13d48583c76ad5d018bb88adfc1502168104e887bdc3fee32febc80cfa4c15a55901974182cb415ca3d810f4d544063bda0b931ec5857b413da08ad13f482a7417361f9b0bf98282c3db6083b1ed08224ae4031ded0faa85d5417ca0b6b0bb585fcc10160b9b061582a74157a0a18bc00c77b457fe0a0b04cd857b47bfe0c930eed8782c2c5609eb177d49ffe10560aeb17c74affe3bda0a2b0f758bbea7bff1ded05c982b7416661f550b5685bac10161f1a9f7fc7a6c1336080b050585dac3dd6393e997fc77b42bf20b7104258592c2fe61e0b05cd858ac13d61619050c87d542eaa1edd15c74adfe3bda3dbf04b283594163e08df066f87b7c13be1fdf041f8255415d61eeb04f585fcc14161e0b04a585f6c13361ddb16a8857b413da27a114508fd3c2c7e0d7506af85d7c1672339f0b7c88a427b7f293f06278253c199e15f914dfc952410560a2b0b1585fcc14161e0b04a585f6c1336164b16a88d792597f09cf0579877e44d9625490415830ac14561e2b0bf98202c14160d0b04a585f6c2ed6099b0af58be5c727f0be50faa4a4fe5c7e0a230f3f833fc479d2e3f8ef682e4c785e16230f118248c16a617530f1b8303c14be097f057f87fb42c3a08530f298e27c2bf22e15059c8b77c17fe3ddf954f8d67a5bbf2edf18ef82604663e239f04df4c77e100208c10fba89dda5dbf215f04c08b3bc3e7e0a05186f87dd4673e09bf146f85fcc15d635ee946fcdc7c2ee130df8bb889a7c3dca1f3f1eaf85fcc12960d1b040488bbc563d3d5f842582bac2d360d7104aa827b4151a2b1e90afc3004663e0a0504df82ce444be269f197d87cfa44bf17710fba8ce7c3e7e20290af6827b44522279f0bf98252c708626ae93cfc212c53aa2b9f9dea82552673f16cd143348e7e7a3e1f3f16cfc281465f5359f86498ca0c3db61ddb0bf98782c17e609eb146b826024d3f2e83191089bda553f0c931941828643bb60da10f05827ac2ea9389f8579830941a4a0bff059c87f54523d371f84a58346c45de0808958fccbec137d331f93f7836c456113d1f9b97858c412362b7105b84e47e3d761de6948fc59d44f4e3d2f1e7787cfc7bde2a1f1577826fa543f177113f785fcc10960b6b0b8d85a6c16e20d7105f282554151a16ed1bf7c32242d5927ef85f98346c13020db10f8a85e327bdf080116f7c2304439535ef842582dac2e36169b05b8835c443720a3104aa85ab4151a16ec9577c5b34140a28669177c7ac478b53cef98778b3be2bca34ef8f1882dc4181a28ef9e108312a61df17710fb8880a4523a26af0bf98212c3c360d7105b88dcbc186239af04c087fcc1816217b04058282c19d60c1b05a582fac10120bd5052485924129216ed0696857d412aa0c95065a8210c10460d6705b3822ec15760afb05fd887945b5f0b0906c885e14189139af84d0836c4156209550afa85bb43e6a096c9357c5dc43ffe0bf304a5832ac1ab6098119e48312c1016091b1b978202475920c431d974dcbe3e5a163104064ecbe3ea209ef0b348314413b13d2f8575827ac2fe61e0b05f98252c2c960a050bb88cf241ae20b710f9f8a19c2d9a207b04df4f0be1aea300f108788f3a485f0d93189d8264a505f0c250b128b54465e217db041d85fcc14160aeb0fcd8be3a479f15f911674f73e2bca1f5496e7c32443cb135cf85f98302c2fe60a0b0b4d8873e10763ecf8af688e5c13d936cf8bed8266c559d3acf841d8ab3e2bda3f4f04f648b3e761e224f1da78963c2fe6082b05758ce3c5f1d20cf9d2785ab27e9f177105c9821b418da32e09da7ce53c13012b4f86c9834342bce0abb05934b53e1b060c2318448aa32729f31770505820ec5aa215ed04f688a44609d264f86488bcc2749f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f49115d8359c16ce08bb055d8269c100e0c47066387f1c3d4e6f490b4e85ae41372086904318598c17220d8305d697d2676ee1734b7a4cc1b416b94f498f3e87df416ba0da7055d8281c3c8e4b48b5a4c21a42d714b49842887d44176e15e90bbc85edc3c8a0a69050c820ac2fe60bf304a5897945ae159498400834443ee149498f3e95ec2e2930b7b39c485eec3cfa08e7115d579269e625488b724c330c146a17b4bb24c20043ee22cd106a885d446b815a498b689a9261aa21e910fa05c9267d02082304d38c1041176167b1a3d5b12610021f710bc9836043d220c210510820843ea217510584892dc3c661de33dc485dcc1b6a1eb50b3e824d413d2080514845ee26194a0aa50b6287ce42d7173898b3d82dec117617bb04d38239caf616d89857d87bec11761ebb06b382e9caf6179898bb882e4c6f56229b050582b4c1696096b0ba28afcabd130bbb1fb085eec3efa3960ab44c7cec177608bb0bdd8359c3f4e0b5d0fbe82a0c184562898ef6858ac13d60a190b0c82af417820b54aa44c77b417261fff29789a82418024951050c8586413821f2905e082ca43d820b7104258312c1496164b0bf98202c14161e0b0b4582f2c12560cab05d5823ac1ab61f4b04cd827ac3d321eed05aa8dc3c157a3455064a8788c12460d230f298a37c18861e890be287b6458f608e8a304c5dc41096169b2b285a8262ee21ded05c992fc413020bf30ff98302c2fe6080b05058212c1056166b05b582bac2d360c9b05a582dc41ae216190f76825241012163104448229418e6096d054682d543dba0be4a5f8c77b4b96217f305f98252c11360b9b3cf882864e5e20b690b349f2c4153979f18bb882e4c18560a2b0b158202c14161e0b06c58266c2c961eed05b8835c4679209490f50836c41a626b2104b65cbc6f1e21deca978c77b411da767105f6975c491e25cb10bf982fcc12965ab13c78c28642c321edd1ba3523c62ee21ded04c082fcc3fe60c0b0bf98202c1416084b041582bac19d60b4b05b8835c42c320c890f6e8202416aa1eb1064a575c62ee20c010f94877942c32082b0615858aca0e217f304058782c129608eb05858592c192a47e12738c8a541ae176718400956c4180208c12a388288c14be097f057f9d1c43cfa1f7d05ae87e9c2f760bbb10e55d1c64eee0800aa38c77b468aa47b1055e941c42c320bc104e08a49aa0e3162b0f158782c1a16164b0af582dc4ef630dc105aa55ec645761f7d05ae51ec62ee20a191f8c8d3941056162b0bf98782c414a0bf30b25835c43c9225e519b2556c69f227eb10ef682a74c4a26e9105b485fcc143234e505f996ac2fd631ded0b0e9d2c4b96217f305f98252cb56242b1050c56ac61856162b04058782c1b16164b29c850ac62cd27cb18fa8827bab963084b0415883241ae174b184c082fcc3fe60c0b0bf98202c1416084b05b582bac19d60b4b05b8900c41ae16f3185248b6ba9e6317710ef682e4c3ffe1fc90414830a4199e0c1d048e8d92410560c2b0515858ac2fe6080b05058782c12960cab06ad82b6c2fb6172b0f2d87d6c3c76096b04cd8592c16e20d712e18823b4191208090f58879242c9216b104f18d4ec19b208b305218c5b2b863177105c987ffc3dda09490404858c411121f0906d18229410b20c7304418bda2806317710644820243d620c952c285df463bda0b932d68820a4199e1e01058083074123a364904e7820ac18560a2b0b15878ac4d9617f304058282c3c160d0b047585f6c2ed6099b0eed857ac17ca0c93044982d54192a08e3064682b4c16661eecad68d5504a242095f059b8783c2efe1eff0bff82ce4c4225a513fa88300468aa0b69044a8d3941432082b0bf98e36417e633c9135e5fd462ee21ded1a2a9e54413020bf3060585fcc1416084b041582dac15d6169b05a582dc41ae20a190f7682524157a080905aa858c417c97951a4a8858641a526850a4a8c5dc410560a2b0b1585fcc14161e0b04a58266c2c9656518f7682dc41ae20a3117705694699220d2937c88d154d0a262518ef68260417e617f30425820ac16d60aeb05b882864157a58519a5b82d52d0a30801046082ca412de0b8519f28321c1aa22d88b7c8c3004fb214f9185cd87e6c10b617f305058342c1316084b05a58242ca723177105b88cf2459a97d918ef69ba442fe60bf304a582e6c153a0b69050c830ac2c561e2b04058782c1a16176b0b25857ac59c96e918ef6820ac16d60aeb050c82da43d420aa1272082a742f361f9b04058282c15960b4b041d95a8299231ded2388830042c32082b0615858ac3c5617f304058782c1a160bf304a582e6c2ed6164b0af58b3941539671184a28b9ca8e2317710ef682e4c2c32082b0615828ac2c561e2b0bf98202c14161e0b068582fcc12960b9b0bed82c2c3e36096b0b25857ac13020a9d3308822cc155a08a50404879241ae16611bd088370416e17a118ef682d548fc208bd0b9e8a68c2d5962118ef682fb4d7c216190415830ac2c561e2b0bf98202c3c160d0b05f98252c16161f1b0b25857acbb4258e104c09bb843bca47e119e485ab28fc31771064482a242f816be18400834a42e52096f05c88360c170a33e5064382a1c130e08bb055d85eec3e760afb0bf3879ec16ce0c2711dd8f8042f423e4d0fe15bb8612667ce1069485ca412de0d8305c28cf94190e0a87045d82aec2fce0b67184c5f3862c32082b061585fcc10160bf3062d826043bca42a0ac70df984e6c217f305f9823ac13021f290ef28586416aa0a2b0b158325414161e0b04cd8592c3dda0a8d06b85cd863bda082b0b4d858ec2c321eed0b6e87b742e521f29066e82d5413022bd1065987fcc6402080b0636833ac19297e618ef682e4c98c217f3041585a6c2c321eed0f6e87ca416aa09810ff98302c10160a0b0675820ec57020c94a630c2e4c17e617db04c082b4c3e521de50b0c9ae8416a970618ef685b743e52098105f987fcc2fe6080b0f0d85a6c19d617f50f7687c3419296ba18415828ac2fe60a0b04758266c6f5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b792afc5b8163ffe0da50fd28879415f61efb045d87aec108e0ba705ae85d74187a1fdd05c1829bc17720c3105b88212c2c9617f30f0582fcc1736162b1e155c0163ffe56f90eff94fe4f782175d29109986416ba161905378269c1a520b9105c2822ec190e1f58a9fccb34c61062ffd19e95f7e62cca09b90f3c87ce29bf30b9105c2956e2abf31ded054e82e6c2f3617f30405820ac16d60aeb0be58286464d623ab2720823a29df30b5d1fe282ff2adf31fff273c85cfc140a16632bbc85d7416ba09a728bc822ec14de166704f385ca417fa0d930b49858642d9a17630415858ac3d7e17f30f058286c2c960cf505b88a37c146227eeabbcc7ffc68aa6579053796de6baf217f305f982e6c785626bd060097ae492a15d79842587b2c10560b6b05758ea12caf30b9105c2945e416ba1fa932dc8b3143eb1517984d382e9c82f308bb0f5d8321c3e0e4878a73cc7ffc140a507905ae8269c174e08bb0f5d8321c3e0e48790537909e66f560a0b05a59a1e42e5216190415858ac2fe61e0b05f98a3f2d0f337031a2a521e61722707985c28d4b2a0f308010fff85d7414c634551b81829bc17221fa905c287d64190e0a870b43822ec15761ebb0f9d82bec3cf60a471a3d82ee4104221caaadcc7ea43eb165b985dc830c416e2084b0b2585fcc3c160bf3314489af2837316d10f489d922bd7308ed2a385bae62ee21e4906a485d24ad421eeca35cc5dc417261e4904048322414621eed04c0831cc1b62096cae5cc5dc4d9d20881040883044142216110bf88225c14ae1ed705eb828dc2c6e0a01068082bc4167274990ef995ce6e2926739840085e4c9072170306c182a0c3d0617971e169e8e43cfa22bb1fb08359c16ce1f67045d82aec1b760afb060382e1c18ce17e7058b8311c3f8e1f471a3d878ccd8921de30fa087e546a917a3985c999da41b664c393f4c820ac185617f3040585f6c2e566838a61cc2e4c17361f9b0bf98282c1656083b341cca00c2cb148398bc987ffce2b217f3042587b2c10560b2b0fd5859ac2d36165b05b8835c4143216190618831a4feb26d893f1488794b9b2179b040582aacb5b217970b949dfa4140a799904528fa6c2c8a1fb90f818215c1266172d3bd487bb43efa17ad16cd96da43c655ad98fb885d441612084505029e6642cca16450452573663bda0b93322c9fa64155616ab06548202c14160bed0bae87f6c3f9677a904999e402feb3080104a1879f410463f6106b382d9c3ece08bb055d836ec15f60c0705c38319c2fce0b17062387f1c3e8e347b362487d043f2a3fad14a08215c17620cd6b8acc200419560b9b322c9f96612861e7d04118fd841ace0b670fb3822ec15760dbb057d8301c170e0c670bf382c5c188e1fc70fa38d1ecd89254598bd087d02c8b31f710ef69b624bd127e2910f28d1ece7320a193f4c85e5c17221f5106a885d443f2e0b090f3482114153a3ac50bae8b8a2e7331f710b158782c2c960b71061882814f33232f10b22996662cca45998bc289262f3330a850be296ea4bcd22355042187d0c3db21f96bf4cc77b4143216190b9482a743cd26a18b34cc20043ee20b9106a885d443e820b09050a82084135a08451d4685cd4993320490bfd5d2663bda0d37136587d5cea320ba50f798f8042fce08bb064392c64efd217f305cd99c64153a2d8516ac59c66a44266190b0c85e5c1a522bc4a58cc77b41b0667690bcb834f4cc320a9d05cd85fccefd175198ef6968642e060d83054185e5c8c320d3d330c82a74173617f3059585d6c3db61659064987a1417456619a91089c6a8c330b5d18128eaeab4334a19350cc7d443f2d4a19846c9b064cfd217f9042b9dfa475b63880b60cc77b41a7a09430fe182d9c15760a873bf485fcc17360a9d2910858641a5217290bcb82e44170a1f58bbf4c262c10962948b3f4c77b4172649e93bd485d747b1646c1050c858643cd20a9d05cd85fcc3d96175b0f6d832a419260ba30fc987a14763549e98fb887e147e6a09630b0b8785c122e08bb055d87aec15f60b8704d382d1c16ce0a4710f282d74457616650bee89cb4713221ccb674c5dc417266f690416830b4189e1eed0b4d8266c2fe60a0b05f98292c14567f69850c8cc1c2c316f69bbe882c4c3be60b392cd459da62f260a830f418f122b6d30b430bf18e8745b6a1772a9b4c5e4c1ace24d5045d8218c63996d698bb882e6c3f3617f3050585a6c169638970f765a5a63ee217930bc287e1416121e330bb6881c2bcd317930fb687df4150622bb16cd8359c16ce1767045d82aec3d760b870f0b8329c3bce1f3905318e2ec2d2617e30609878cc7e6a0dccac34c7dc49b520a63059885cc4171217892fa487ae2bf531e830431836b4136577a99e1688d52af5308010b0a87f042e697ba9842387ae2b7534da9115d95ec43f861f7d04d38f0b4117608630423826e29b530d6705b3822ec157609a706239bd22b35308010fb896524bc920bd10be887f442c121e09045b877dc181e0a0f05c082104181271492364970a4fc520a053b9485b4417221f5105db93ca42cca0a8532e485edcfe520abb06d395ec41ace08bb06038591cde517f2985038791cde5315e90bbc53ca6194a5b28bb94de4a4194a7b29219482d72f653492904d356ca686520b5d04d3822ec3ff6084735a450ca63efa22bb05b382aec188e306cba94c5e4c16ba2355182482e9af2531665054287d44a2514929845d831ec3fc1512985db998a4cb9217b6bf14c351c3e8e08bb06dd8269c3ece57b0b314d88a415760da72bd88359c11760c070b239f0a2c4530a070f239f0a6504a1778ae14c5a743cfa0943115d8359c16ce17670fb3822ec15761ebb06dd85c1c2c8e17e7058b8201c150e0c47065387d1c140a59c9046887d44176e0b9921e485994150a4dc8a1e4c32942d72086906c185d629b9365c90bdb8204c11f165c98f22829a465e20a18ace4c5b44e3920b9104345c7262f261f6d0b5c8e2ec1b720ca50fc282a4c2cc61e331b14837328d931f6d0b52836943f4a) (ReplayFast.packedGroup 6 0xc8b0f958256cd86a08590b2c85ca43e0552758bb887ffc926a0a810f68827443be20c970f9b821dc3cee0cf704fb82fdc3fee080f059c996d414ca0da510f282bec3df608bb0f5d82dc4190e0d6705d38212c2c9622bb0bf98782c2fb6162b16a8858641a5233e524a48abb2cb6b6ab50fb987a94174a08650ef98f8047eca160f040b8285c3d7617bb157689b2c2d7615fb06c182ddccd32347ab55ad82d42c1e0af313659f2d416ed42b59ec591b02f96b78b5230c8305455da68b504da99092c96b3099225ac7e147e6978b584a18abb4d16b0d8305c287f0c1aa224acb05adc52416e2084b0b2585fcc3c160b9b0b158586414320d29050292e543bda6d893f1490f543efa0b5d04d3822ec190e6b9519f287adc2e520a9d0f3487d441b6d49358fff9ec543ee608f30579830942c4a4cd50fe685b5c13ae0af706278593c2d3e0adf0bdf831fc2cfe1e7f05bf82ce4e2927434b61ac20045bde0c90ba1ac2814972a6d893f148879487aa1f7d05ae8269c11760c8735ca85994f7aa73950fd78deac141616ab05ad93752f7ab0d8333b487ebc6f560a0b0b5582d6cdda943d5915d9c9541ace0a831714537563ee217930fbe82d74134e0ba7045d87aec2c2e081735ca85994ddaa1e332fd489262ddab1ded0fff827142d8a08ef0ff78c9ac14d2082b0bf9821443d560bab1a4085ce418860b3d053c533563ee21ded05c987ffc6a76599505118788c1a460a370f1b8303c2d9e0a5f061f825fc15fe1fed04ff82ffc16727149050292e54db127e2910f29e554ced2659904e285b1413de161f0534829e452763718bcaac7dc4e4aa1f7d05ae9dea446aa09a70fc287d0c1176166504f78585c7e6a5fa90f9f82c2445fa0ac5134482862e4ab08010bc988aec5b360d6705b385d9c11760abb0f5d82e1c134e1f7b06238331c3f8e1e170ef382d7414c6169335ca85994bcd27df904b987ae4b0d21e211366822c2d72b45990fb852e56fcb20800b9cac2e149bf223fb0f3e945e416b95d95864382a1c11760abb04d382d9caf6209430fe1566562ee21fff16a88cbc44fe217db0fed820ec187617f304058282c3c16084b0f6582bac15561f9b0b0c8286418d26f150408828442c2208970b4b8295c1aae1ed705eb820dc2c6e0d37059c9c5241ae27f59322c8360cfd321796b78ac77b46f564715054e98a24195147159be1877b2f62b08010fb887ffcc2ca17410be4828a42c521e29049485a5c132e0cb704c78593c3c9e174f046785b3c3d9e1781062082e74167251650ef9910542e1e0d8305c882d64190e0a8704c3822ec157617bb057d85f9c16ce0c27184c87f0c2ea209b50584836b4166944159bd58282c169616cb04b58266c107654250f7a85dc43ee20b9305029a39411760c7b0b3d8211cadca1eed0bd69ed94101217090b42822942c8a0c730569824cc493217930b7d857ec157617bb06c385c5c142e1e3305a1886ac2ee6088f0bf199724191d56e58bb887dc4172617930f9685cb410120ad305249bae41b6608a5054287ae410c61e33050b85eec2bf60b090ff08b342d1cb1771057d85f9ceeca1eed0f969cd9410120a85375c82292eecb17713db2820242e126c24bdb2c2e4cdd721e6d140182292e6cb17710fb882e4c2f261f2d0b9695a9410120ad30f0a829241b660ac70584878cc3d7609172fd454596a24215ceb0b2c20043ffe40250bb287d9411ca0d570bab835dc1b1e171f056f85b7c3bbe17df061f828fc3f020d9d059c9d0943be60a05321282ebc6f560a0b05a58232c2d960d2b0f95825ac1536099b041d824eca84a1ef52ad28369443ca0bc9057d822ec2ef617c70b53822c47d96232d2ed2c334412696da5850b85eec2bf62498aad2c5e4ca64a44a5045d82bec144e17e72b5287bb42f5a17b50fa882d0c3ede1e33049995712ad4b17710fb882e4c2f260d2d0f9685cb410120ad30524836cc16121e3306c887a0cbf52173510248345a894b17710fb882e4c2f260d470be3859942c8a08a50f4285a1415a6080906d9829243cda1eed0696824d43c6a0d910f418ed22a64b177105c987db4150a17850fc282294dd7208090f9687bb418e60ad304b692714d84a08bb0be385a9c6cda0bad0b81824d457a217110b2c87a2413320bf51935820ac3c5617f3068582fcc2bd64aa104c05b0963ee20afb124c5d096a2421e3eaa12db7143bd9642586c182e441a6a17c70613822ec2f76170704c3921e2804b1ded0fff972e413fe15ff041b830dc2fee1f4f0fcf831fc14fe08ff3ce2828e42c721eef05379d714db8b42c505f697812eb8b22fd19355571617260ad30f369e622f38b7545069e93b14858949c58bb887bb418da086d04048c6c412621f110f4453b1668aa09e5117e85864e5e21f2904c0923c417e670610bf982bac16a942c59a2a9a3142c3272f10f948260491e20bf30bf982bace6c27e60b462c5dc410560c2b0515858ac2fe6080b05058782c17e6094b044d8362c12d6099b0b2582dc41ae246b90452822241a625d7124a8575162f063f34b6a2c212c10567f68baa2c7ffcd70a0ba504329a1142e7e08010fff9f11414de0b91292282d74134e0ba70fd3822ec3d7617bb0b3d8321c3df61f0705dd92214477552458bae8358c17065778be22c5e4c3ffe5e050bae9986416ba1dff05d3827cc2de62208b422d09e4a089484584f985bcc3c6550458bc987ffc14de25530eff827cc2de61e33040b87aec174e4e7905c182d72d70b08010fb887ffce00a6e052d42909e414de0b8305c882d74134e0ba70fd3822ec3d7617bb0b3d8321c3df61f0705dd88eec3ea20d510ba882e6449ca0b0906108211412b15a858fff85cfc10021fff2042829bc17060b9105c282d74134e0ba7045d87aec2cf60c870f8385b44910b1f5106a882e64494a24e4a042c7ffc2f3257050502877fccc327bc0ab82c5e4c3ffe5e050bae998642e520b5d277c877fc2c3209a70bd38598c2c5608bb06dd8782c108e0d4704b38279c3f0e164b0fc185a4c16e21eb306189f7e2bc0b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a3db3fa85d9411ca6424b91ec7a94174a086531ce508f63ea216aebe1ec2e4c10961e4b0bf98342c2fb60bdb06498224c19c616e3056982a8c68a9503d84e49b772c07b1ded041482a3c189e36491a648a482efbb1ded14908252c169617f30505820ac3f3637ab050c82a743cd216aebeeed9094175d5ddd865e82a72dbbb15f9292e5377610c61eb8baeec5e4c2df615fb055d85eec2e2e0a170bb9878cae3bb177137ae82e4ac3bb58dd0bb85077614c60bb8bf6ec5a2c1956165104ec53b761a8e1f47045d836ec2fce1f67184c56b763ee20ca5056282c241b220d350be387f1c104e08bb055d836ec2fce0b67068b97ea4613158dd84a58332c3e920808b86ec5dc41726169b0b1d87bb419666f5d8436831b460c1775d8fb89f8a4dcba1f710bc988aec5b360d6705b385d9c11760abb0f5d8269c3c2e1de705ae8298c2d2617e30f1987e14bf52234d0b325c576157617173fa65857615f66d89045d879f465756e5d8fbe82d74ef5209a70fc2822ec2cca1617056297ea41611725d85c89d672a4bb1ded0fff9feb43cca096506b28327412ae0b570b3b825dc171e091f058f8237c19be1edf04ef82f7c3fbe083f0b80820743c3a0b3922f692674f73b0b912dcedd6743d4a0ba5043282994c73b3e011fb285f9c2da208bb06a88e292eb3b67f506d28879415f636e5045d87d0cf539499d86d792c74aa3a15fb0bdd8285c7c025a9d0b1f82becdb1208bb04a19ea761ace1fc2ad4ec2e4c15e6258b05aa82bac2dd61eeb04f5857ac2fe6080b05058782c1a160bcb044d87d6c12d6099b0b258776c3c560c9304498286417461f930f4282ccc114a1eed3388825b42d1a0d70a58ec59ec117617e71f009c5242c7e0af312c5940341abd751d850290f52aa3b0b55057587bac13d615eb0bf98282c3c160d0b04a5832ac2fb6096b04cd8592c3bb61e2b16a8858641a52641d05d2821943be63e010b1f85f9c192608bb06518211c16e20c3105dc590762ee21f7105c9821443ea20d510ba885dbc16121709166882024168a08a50f4287e6415a628e90f6c836cc3dda084305d9834b43f86089305b3858fc157624e525ca87f1caf527528a2f6c360c3d060a8306d78f0b410a21f510ba885dbcd6da0b930bc982bec2df61efb0afd822ec15761ebb0bdd859ec1ace171705d38285c16ba3e010f1988aec1b661e7d05aa98db42c7e0aeb0f75827ac2d0a0af30bf98282c3c1617db04b58266c3bb60ad304528324c166616451e355adb63ee20b090b84989b4c6db177105c982d5415d61eeb04f5857ac2fe60a0b0f058342c12960cab0bed825ac3bb61e2b04048b5442c320b45045287a143f320ad30f6c836cc176667690449858fc3be64b94b136c5dc42cf608bb0bf38f804e292163f05aa82bcc4b160aeb0f7585fcc1416094b04cd82024168a3eaabfd6c77b417261fff327a834742e3a1ffd04018300c2c0608d306698775c2fae1ef70afb82d3c1b3e15df0fdf87dfc19fe17ed050e8314c12a60b392396829942d4a1fa510f282bec2df61efb045d82aec3d761fbb06b38791c2d760ba7115d8200410a21f5106a882b4419a20aef0fa082304a91a17f30425820ac16e20d710b0c8286418620cb10694831a414d20b21060f82f7415f209bd05ae51cb63ee25e2d0fb987a94174a08651f008fd942fce0817050b822ec3d7617bb0efd85aec2bf6347b042887d441aa21751046882bbc161217093ec6578b6cfea0c6f36e69c524d05a524d040087dc42da20d510ba88939410420a2105029c834972a5ba936c4979a4161277a905ae892dc449209a6b416c20043ee20a83292685b441aa2175112728208418420a0525ca82d74ced26d893f148269c2f4e0b09045d836ec2f0a08470fc38ced2db9b08010bc985bfc15e6588d0f4182a0c8c323c2d2ba6859ec3cf60b7b045d82aec2f761f3b057d8289c2fce0b1705fd8239c3c6622bb04de836f4fe9a6a4904008872c11821f71042887d442ea20aef058495234166217f3062485a6c1a5a6e492066c5eb43dd97f4d8fb8832942f0a17730bb682c22ae9b08010fb894934849a08510fa8835442ea209a5065285e1415de0b09057d85bec3df615fb045d82aec3d7617bb06b3833ec3c8e17170b5d82e9c142e22bb0fa0892c4137a0bbd0460831c415f2548d060f85fcc14d23718a926c7a4411a27648a126c20042ee21f710b68821443ea20d510ba882bbce71a0b090f7d87aec2d761f410460952342fe6084b0b4d85d6c3db65cb136a2835c4192674b105d1906343dd9738d8b849ba3411761dfb3ec6c20042ee224e5046082084a91a0c490bf9834b41096169b3bf49b5143dda0d7120c6ca47442f65e8d84a4825b2dd1b08010bb887cec3e8208c12a4685fcc1096169b2e588dc64efd26d4506b89d2c414d2217b0f76825244f59548d85f9832ac130216690b6c5623610021f7114fe87bd4a01a440d39069d834861a08bb0f9d8d1ecb21a0d510ba887d04161208210510826b450924c99062450c362f8e0d670b0b87f0c7e6a3099040b87aec2d766e0d1a3d564362e221e910b2c8296449ca1685059485c8463e277e8b706c354411a23e4cbb06c2bec2bf608bb0bdd8359c2c2e0a171f9a8c262e41b1f710fc285e142ea20b09057d857ec117617bb06b38285c6131440d8b9587cac10160a0b04ed8236c7ad5500d8b3d879ec16f608bb055d85eec2fce1e170473992d2cfeb0d8305c895bd43ea2175134fa88aec3f86094304da9186417ba17dd069a85f1c184e08bb0bdd85c1c130e3dc4b4fac7dc41ace0b67045d82aec15f61707054382c24173208450bac55bd610021f7138a4976542da21f5106a885d4449ca0c2119f282d64108a0b9905848221c1b7609fab27ac5dc417261fff293a87814120a0d0505828315c2cae1fb7063b82a3c3d1e0d1f054f8267c2f3e085f062f85bc42be2165306a98be9c167233a70f2f877cce2921e7d2f4487df4db120b5d1a3d8269c117617c7273a87abc1b060b91172a835447c994e758fff8deac1416) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f304058282c1a160bf304a58226c1b160c5b04b58266c3c9609dd06b882dc41b8246b91d58834c2b227177105c990b8c13fa0d7d067e977f43c1e09a706d382e9c11760abb0f5d8211c118e17c7045385a9c2c2e1e470f9385c5c102e61e306d982d0ca7c649e30bb18224c3db615db05ed9928c2fe60a0b068587ddc1296089b0bed8266c3c961e130569835c42f6e16b104b682024e7c70aad0f7654f8e2c8a0ca50b6282714137217b705db8328cf87a1fd90649835c4870616b118d85278e11f21773313185edac3c717930f199d4a4ced21f6d2a3187e142f9a1e1504dc8bab4194616b5055a8324c189a64a30fbb50b8e2f2622bb13748359c16ce1767045d82aec3d7616470b938269c2fce0b17062387f1c3d4e1e1706538779c88c61e0f32b182d74150673630f19836a43cc60db8b9b1c5e4c2da61f6d06d485a641b720d63051e82eb411a21734b2b1c5e4c1a7a0943323185ddca8c61e3306d99398c142616130fbb9628c2f6d4e63b33185edc2d8a08f8b331d498c194a09b906519f18c63627263be1e8fd22a4c717733131c35b4b1461f76be31c5914138a0bb70fec90e0c192554638f41912d2c8c72c5d114e5118e2f2638bb2031878ccbf460b5d06d48298c1b7140638fc28218c13715fa38fb68778ca246166306e685e541ada164cbdd1c7dcc15e60c250b1285c943e4a2d510f0789fc42fb60a3b0b02827f42fe60d0b115d8212c2e960d6705b385d9c11760abb0f5d8269c2fce0c470ef385e4c1ae233c90bbb8ce7c2cc61f7704dc9448c1b720bb10fc2836a42f6e31490f195328ec2866f2338515528e19d22f48b251c2f6c91460d0b0f255628e17627c3d06b85228e64b63deab851de3f4cd7a5dfd120c9fc8e2fce2a853ebe5bc8e2f260a23059185c8c11461637040782b3c18be083f0f3f833fc3cde66bd20919948cd24616f9289182fe42ffd65238fb982bcc2ffe160530915a48e180a66230bff9448e3be6612384fe85a4a824709e70ef3822ec3d761f3b057d825ec91796623aae185914194a16a50f529cf0c5dd21f3b065d822ec157609c904238791c3d723cad0b8c878641862082305b887d0c10960a4b3e1e857bc2fe60a0b0f0f87f6412d60cf90452832c43d0a1685147482144c3b973c3a2a1906e43cf60abb06239370abb870ad30fb182a729b87080134e187ae2ab877b4327619270c8a86080134e1c26a4439549c3977487cec197608bb055d82724108e1e473fc153b0e3ee20a8505d285e1413526743177485c643c320cbb0b5d8208c15761ebb04e48210c3e861e470f7d857bc3ef20b090fec8787c14921e453e1e90e0c114a0d710449859ac136208790bf99fb72ce87080122a18872af687434306d29fa0c5dd216bb0f5d87becd7294343a8419bc0c2d321ec332a185994fffa41b8b2a1d6c0c43c945438f9d85aec11761ebb0b3d87bec43ca41b8b0a1c5e4c9efa0a23059185c8c11461637040782b3c18be083f0f3f833fc3da666bd2ac187dcc3d4a0ba50432829943be617ff2fc19910e5dd21f3b065d822ec157609c905fc8211c3c8e1eb93fc1c7864e0055f83a0dc859ec3cf608bb055d82bec188e0cc70fe39360c3d714b838f6d90e0c2fe616851a0450e0e2bb67683050587b245c614d83b94183644f7f955838fe18308c13fa17ff05799c40c180a708306d283294a5067e83a0dc859ec11760afb35ca5da0e2ee21edb0aed85fcc1416094b04b58a4847b817283924c87dc2a5072ee9068c87cec197608bb055d8272417f208470f2387de43c3e7c3d05b8830c41b717083a0419420e5dd26b030f9d5020ebe067303166857c0e86064b02b781c581c120e08bb0f5d87cec15f6097b1a3d56c0e15f66b03845d9eea2960776493981c79ec15760c470f5c50c0e3d221f710fb6826d42ea20b09057d822ec2f8e16a7069a82cd4142a0bacb881c20043ee20b190b8c826d41aa21751290197ff416120afb0f7d822ec3d7617c70b5d90ff43e815203840087dc41b4a4403058482bec1176167b3b24858842da144038fb88364459a208491fab879eae0071f790f0f9f0f44c5a3cacbffece1241af55ffd86c88b3443cf60abb06238331c3f8e7bfd84d487dc4795a17890b988eddc509163fd8489859f287fb16210690834d2bbfb0d7d2e5e5b7f610021f7106888200489fa0b41050782e042d6e0d8305c89dbf41176170732be82d9c15760a87383c5dbf6118e17c706b387d44d9fa1fc3061187af4136a0cfd069a8aa34ef521ead0f0a5b3f67c025f3d060b82e641b760886a27ec360c81f978fd84d382e9c3f4e08bb0f5d85eec2cf6637ca07edbdf4195e0a2f3dce5bdf61722597ca7bed9af4cafa08bb0b3d9f5f47c0262bd05d387e9c3d7617bb31bec7bec177652bcbebec205c142e1ebb0bdd85aec2bf652bcb2bec269c2fce3e01315e565f61002427d0bb2828fc725a294d0be387f1c184e08bb055d85eec15f617e70f3d82d9c130e21e5184c85b44188a171919f2509f6cd7a73bd05d28219414ca1f511b729a1f4117661bd06a89fef2d0fb1f3b0b838bba4173223bb194285d62ff7b47bd0f9d85aec11761ebb064387c1c531947bd84008bba43e8216a9179a85a62e77b08010fe18308c3e8676bd06a8986f411761f3b057d85c1c5dd21f4105cc88eec2d521e7b181882d62c37b167b064385b442e322ee91bda82d62ed7b0da51b7288792cd7b0d670473822ec2f761f3b057d82deca57b2ee91a3d58af63f860c230f5e972f619fa0b5cb65ec269c174e1fa7045d87aec2f76167b0f7d82eec917b2ee911dd5c2f617d2503d0bec830e410726f3caf9ec2e944be96f3da39e87d442dde0b6f067796cf28e7b1f5104475ecf63ea216eead9ed6524e67a4b3d8fa882edae67b713d05328879415f608bb0be3908f43ffe453d0aff8c0542bdd453da49e9e4f617220d8314a69c972927b1fff309e5c4f63ffe5e3d309ec7d443ddd413d86908eddafc7b48450bc9578f6ec7a6e3d8fa8857ba9c7b5a3d04005d8f61002423d05c88360ce47a) (ReplayFast.packedGroup 6 0x6a6b8f419f1ac1a5a1ead0f76880a416bd7c6b8f1a87f1c104e0abb06dd82d9c1a2e1fc32a31826cc10860b5f06519918c192652d30f6d85fcc5ad96fab8bb88c6c4ebe6080910858224c12961f630bf99918c2e3616aca9d5c7dc42fce0a173095822ec2f761719042385f1c19ce15fb124c87dc41b220935069a826b42f123ba905dc5faaeed560b431644898c4104576ab8ba887dc42f2662ab069687bb440520b5f0f56826b4769162ab8fb890b2cf95717933f05878cc16ce1e83055d87f1c3c6944abb8ee9928cda56325b04258312c149617f304058282c12960cab044d82e6c2fb6172b0f8d825ac133644a53c65950cc3dda08bb0f1f82bec2fce56a4b695c5dc4601608090f768252c169617f305058212c2e360c0b193d85ab2c25717e72585822ec2cf62cd0b715c7dc41ace08e7045d85eec15f60b7b166882c22d457177105c989fc4114a43830b35879ac12d60d6b0bf98202c14160d0b04a5832ac11360b9b0bed85cac3e360a4b06cd9e32c3c7e09fd36e594f2c15a65bcb0f7682ab49ce15bcb8bb887dc418da51cb040454f2e17261f9304369172afb9716d1114287f1adb970b930faf9872c3f2649cb22e5c7bb4f397177105b88cf246fdd49cb8fb88a3a4a39717092f855872e2ee20b9305699db2c3dda3af704b65db2e2ee21f71069685cb4155a0b5f040485b3414923bc13f0590b2e2fce0a17045d85eec2f8e15fb3b79824d2c997177105a4825b2f19717710ef682e4c192608933da582b4c16660aa30f7682a7415c60cbd059e825b4169209d8bda5c77b417261f930fb185ecc792a1eed0fae85b743d4620ceb6a5c5dc417260ad3059997a343dd9454b8fa887dbc3fb2608b04fe878fc15e609c905fc93a2c86666f0b0faf9d12c3db609db0aed82f6caf1617f304058282c1a160bf304a587c6c13361e4b19e4950cae8971f7106498224c19464d8b055d85bec188e1fc710f29ca0c7eca0d911668824d42e32178905dc55e2e17261edb0aed90e0ced0617f3050585d14168a089b0bed8266c12da73e305695362e2ec6179305a385c5c2cca21e5057d822ec2c2e6e8b0f19824cca8c652d3323182d7add170b431b1453a2e3ee21793054287e142f0a6a8b36d2878cad5170db305a19a22c3ebe2c890b138789c15760dbb0b7d87c5cfe9a17630f098224ca2a617eeb445d928cb1460c9323858224ac117790b0fb89fc2e2f0a5f0bb6d29ec2ade1764a32c518324c112608e32385c2b8ca6a57b0bbf0596c2e1ace08bb361252c2edb4a1f70b985c7db414360d1b3f6e836c43e2a0d8d0fc6833d42ec61ef506e68264af21743333f059a42e1ace1f67045d836ec15f61f472a995f82e59761792af05c20043ee20d113e055d82e53762ee93905822ec2cf60d6711dd88e2465a1720b857d85f9c4776354d19685f02ed8a60b2f0fe7832bc156e16b704578365c125e0c2f0ee78243cc2a655f3050285fe4155e17cf0fa882bcc13920bcf0fec87914f87a0d710b589d7cc11260c930b718338c68aa646318d882a8c743575f3a5c185dc2abe709c934f987dcc15e651f305575a7ce96e60aaf0ef9947cee292615d10f2906e4cee65773065295bcaede70d91058455bce2f264b9521ea87df416ba09a705d385e9c11761ebb06dd831ec108e17c7040b87e1cb1e616d30f419b834ea5158f3840087dc42f261e330b62837143e720b090bd087f8418420b310b5c55dcecb321f70b3b9c7d1cfc520dbb0f3e87d9c45754b7385899c1cc3d4a0ba5053287bcc7c023f650bf38205c142e41b9045d87aec2f76177b0efd8211c2f8e0d6705d3857ec9ce60ac33706539ce10025c7333b482d742f86175d0bee82f743bba345505dc8ed1410421ef51036571ce3ee20d3d3231858bca49a58730ba885cc4161158738fb885d447f120b08b839c5dc4e26617cf2c519f0f43c5e0b7106b8830c42d6209b121d987e14eba608930f6d85fcc17e6094b152d50ece2ee21793265985914194a16a53759878cc1b6609c518d882f3c3fb208a513f8859ac130217f305188d022dd6708010bf38205c11761ebb0b3d87fec108e0d670bc3906e445761f3904dc85ae43bba0c210434532ce3ee257330bc29b6942f261e3305a19ae5415f616fb0f7d822ec15761ebb06b385c5c174e24b10fe155cce2f2643330f1982d0cca664619054193b743f86279b0b3250cce2fce0a17045d85eec1a8e15fb2a99c87942cc9653386b68284cebba27d110f289a0c162d71338bdc9e0cc3db609db0aed82f6c2fe6080b05058342c17e6094b044d87c6c12d6099b0f2582dc41ae233c9235c950cc114a1fd90fa882f3aa8671e850b4285ab463d97833840087dc42f260893064985d8c194641d3065285a942d8a0ac53ae9878cc2fce0a17045d85eec18f6167b0423857ec83720b090bd087f8418420b3105dc5d74e12661e8329699918c68aa162f0bae8fcd48c321e1704a18860a83a750d32469824cc3d061f8529699918c2c5e3f353b068785c43ca0abb05a385992a5a71ded05c982fb43ec60ad31bb585f6c10760a3b0bf98282c1a16084b06058c0a291a717932ba9878caa1a71f710bf38285c117617bb06a3857ec43ca6598aba9c36cc16865353069e82b8c8c321e2f054188252a6a71ded05c98d15415ba0aa3056985f6c3fb617f304058212c15d616db06b882d543d1a15e2a8a9c7914870561538b7c9054e13f22dad0be7877cce292615d25ca88794fc52751d3bae87df4ced20cc305ae85f8c2d8a0da738ae85992d8a708010fb89328c3da20bd10be887f4410620897045b831dc12ee0af70afb8303c141e0b810604826dcf32616f905fc8783c3be609fd25c9c8aec1ace0b670bb3822ec15761ebb0b938269c2fce0c4706538779c88c57993bdd183014139259130f5282e943be615f31f008783c2fce1fe7040b8305c11760abb0f5d836ec2c0e084706b38339c1b0e0ba70443977f4137216b90651834a41b520b5d1e1682d8c1a7a368d2a5187bd42e060bb70fec8324c68aa1edb04ed8576c17b6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87714335bb1e10aa6047058f9b91c2bf209c906188233415c260c6a563c7b5c19ee0a4f054f8337c3f7e097f38a3821bcee8e26bb0618833bc1a5e1fd90afc82b84139208cd3063d251c65fd40c78fb885e4c5ef60a2d04968b53aee8f0c2304118350c57820b5d0af387f74107a0abb059389022c68f21571c7d857b413da17f312745351e3e760bbb045d85eec1ace09e70fd38e1c2d28f5d0124a3d461cd48d71478fb885e4c145a1e2d0b318ad3abc8f1e3917bd5b91e3ee217930b82822142cc635b0a323c208c77821f5f19cd5a91e10ea7faca523d461c479e08750fda9feb2848f39b10f5c5f11e16e22fc506b85b11e62626046a623c5dc416e20d710b188bb82888f0afb1a3d5e11e3e760bbb045d85eec2d8e1fa71d985811ed70e5f8736c38d1eabf0f0afb0f7d857ec11761ebb0bdd8359c174e0a17120c5ae1e2d7626291fb05ce1e2cf6097b045d87aec3e76265aaec3c7aec12f56d878b3d82dec117617bb0f9d85f9c11ce3e0139245a61e100217650fb282752a30f0c751a075861e2ec2334ca0c3c20e48e797e8785c982fcc181617f30505859ac2e36169b0f6d820ec19260893055187a8c15a663210bd987bb2b90f0ba51f008a7d41ab174878532836941ab20c87054387a1c11760abb06dd85f9c16ce0d172ea28c262be0f0afb0afd822ec2f760d67050b9f82a8e0f37ab050582d2c524247fb33fd5cc1e2ea26e2aa983c5e4ca6f650fb04b094feccc0e1ffd06818353c13be0aff0f4e85e742e5e1eff0efc9e3ec3e7608bb0be38599c1ace3fe90bfe83354c5b566078ef685e4c3c6617e7040b822ec3d762dad064385aec67ca3131377d87d44e00e171d0bf6831bc165e70bd061c82724f7017007a8fd877b468ca6ffb044e82724aa816ffb8ef69efec3c020c1d3f7d59fee856a326aa3fdcc20ccc317bfbb85e99104efba292112c48c7eaa7f708010bc9830848df61e33040b87aec2d765458aafdc2ffc139e16ff04b782abc187209c9385e88f3aa3f708af0ee78243cabe57efbb01e9df44597d6efb8ef683594185e70bd102859beeabe61dcea37dc5e4c3ffa1e0305818353c13be0aff0f4e85cbc3dfe1df93c7d87cec11761ffb064388a3410d178fb989882724e17a394d162e8be72a1f717933095906e48a863e010b3d879ec3c060d030f4e822ec15760afb062387f1c15ce54baa9bdc5e4c14460b23045185f4c159e083f067f826743f3a0caf0bff877e4ccf65e7b06c1905ec10aa507aa0bdc7cec82f216baaf3dc79bcb0f60c39055d879ecd4f5667ba53d879bc18727303353dd21ec83714a7b8fb882e4467ca0d830ba887d44150e15ef1b7282aec10720b090f3d921ec59a1587b84038311cfb75487b84b082724a241507b84009beec837217a1061087d02df77167b0f3d825ec16f608bb055d87aec2f76170705438799c11ce228d0bfe8a932fb77080104348788479594dbb8bc99faec12ba0a23059185c8c11460acf041f833fc2ffe73c304b09910afd7708010bc9982ec2faa70a30f19828a4125215cf0bf3984ac1176096104238272417f216b90f5c830c4194631ad05b8552ee10021f710ba88354416121f4106c8834d4142a503ab05dc20042f26753b3851878cc14521629049482e742fce612b045d8581c108e17c70673832643d8616b90f5c90b6c2c1a0b62ba9dc7dc42f26165d0f018240c3d3a66bd0be1857f4d4762ee90f9d85aec11761ebb04238231c2f8e0ce70f7d90b6cb0762498b51dc7dc48372167b0f3d822ec15760afb06238331c3f8e0ae70ba882c241b220d352c1dc3644166a09ad0f0a940ee16c63988b01dc20043ee26dfd2f05879942eca1f650472833941aae17570f3b835dc1b1e0d1f056f8577c187e0a3f051782ebc180a7cdb0fb9877cc7c021e3f0bf387f9c142e08bb055d85eec2f8e16270afd8272417f2249906c8824d41a6a0d2d04d682b0c16be17b5101490332c5b71ec3216dc23441a697cdba2a585914194a16a50fa887dbc3fb258db346d5e36e59a22498ac6dc7c9491b568db84e49396a91b70af30b12834945aa21e3f13f885f6c147609fd0bf98342c1096174b05b88cf2418620b5f0b319156cfc1617e7040b822ec3d76084706a38279c2f0e6c9aa2adc359c16ce17670fb3822ec15761ebb06dd82e1c188e1de70fa39b26a9cb77ceb05129326cf4b609fd2e0d5e96e1726179305fc827e43c7e17ef0b6282b14c5560d2d0f7685a6c3d3617f3040585f6c16761e3b38cd82b4cdf361e333f0587a0c1ace22612d6e5be6e3ee21f6d0bf387f9c142e08bb055d85eec114e0d6704f387c9c2bf6082305848210c2e1209ad053985d8c10a20bb504c9987741b9a0cb10b265c66e3ee217930499878cc2fce0817050b822ec3d7617bb04238351c1ace09e70bc3857ec18460b090b8185e2419660ca3364ddf7e4a2454c9b8fb885e4c3eda17ad04769f06c12660bf904fc878fc2fde09fd0b6282b14c5561e330bf387f9c142e08bb055d85eec2c0e08a706b38279c3e4e15fb061182c242e06170904d682d7ca2361f5f06e696f2c1b26094b065185fcce1b9511b86099448c2c9a0ca30658835e419660c990f1d834ec1a52080b0f058312c151608ab0f38879643c620c90be0ddb06cb8370bf90f1f5b06e3ee209fd24e585fcc3e161ecb05958786c13f217ef0b6282b14c55675eb0bf38285c117617bb06b3857ec18460b090b8185c24135a71dd05af87d7c182679eb04f285794192208a90f2c5d7ae2f261e333f05836b4b61579eb8fb885f9c3fce0a17045d82aec2f76160706b38279c3e4e15fb06119448c2c9a0b090b818328c1af217090506832643c620d2916e75f3ae2ee20b93351587a142d0a44ab0faf9f9ac2f5a08ed1e058a3a42fe6084b059585c6c2d360b7106b88e8c4196231b104048c7dc10e66d6906a582d2c2e96080b05058342c15560c9b0605828ec13b278cb0f50878fc130209fd0f1882d7c2cc616cd06c98db2418997e6bbf55827f43c7e53ab0bc99beacd4d61e330b629c98c2fdd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe30b498298c16ba1e433b73832942d8a497729db830c4e8ee77b705b85e5de104632d10f218b66a92ef0d6705b387d9c11760abb06dd82bec170e0c470fa38879467696677b03b87dd4a4ee5a77bbab82cbc187266570637549de84ee15f920a9509dee8ee77b705b8830c4b0ee22baba3bc58bc2f1e23cf061c9f99c2f5d587785b394da415760b5d062390772c0ef59b7203bc5f9c11760d6725db5bede2d360a3b1c845dede10960a4b0bf98282c2fb6099b16a889752976f1f75115d5cede876e356ca9dbc27e42bf217cea1dbc5dc410960c4b0bf98202c12960a1b048d8202415ea372eacdbc5e4c3c660a452d858f382a36f09e705f3822ec1b761f3b06838df529d6f1fa73f8b8ab6aad6f37db36f3837328d6f2ee9135d5eade3ee20dc9056485992956f5d8704835cade3dea59492e5b58ade822e6096a15bc2e1415520d58ae5bc2004bdae17650fb28239419ca0d8f0aef93cdc13fa0a2f11e7830e410720d7505d787dbc602a4e3ca79bdecdc145e23cf061c8eb34175d7b3785f485814afae1e25069287f1413f217ef0fba8598ce06e1f5f348b99a5cc86e16930bb185f8c986e17e7045d8229c1ace08230421918dc2fe6169b0af6834b42ea262aaa31bc77b412960bcb050d8346cb7960cf5117782634e6160da1055e87da2986f17930f1987ab4f955643784f38779cf06f08bb0f5d85f9c2ece7e0ab81bc5c342d9a3bc123238364c184609e70f41822ec87ad57d7a6eb9825c3ebe1f750b668ef048c8e0c230f418d16c87af17930b9385f9c75121e32a6ebcb544822e17db0faf85fcc2d9a166304258364c16e215e7061882aec164e0b0caf6bdd65c8dae16f90afc9239c3eea4152a36bc77b417264e570479833cc184a16250b929fd5c13fa575730ab8200c140616030bf682cbceaae0bf30bf982cac6c0e5a970b2c82244efd17f57a7ab8a0bc822e4696a7abd239ceeaf2b7f059755d5e3bda0b9304fe9855c10060a030bf682cbceaae0bf30bf987b2c105636072d4b8828aeaaf3dfb0b0c82864660e164b0f05827ac2eaa1f5506d08c43ac2af0b93056989fc42fb617f31c7d5395e5c2a44573d2b9995e3eea4e9727b35e95e3faa1f75274b82cbc3b9e38fb1eaa85fcc1496094b0bed8282c13362fe705029a7ca88af1ded05c982fa4fcce1fd51eaa8312c1496164b04058282c3c16176b0f8d8266c13d615ed0faa9b65c100616030bf68314c18de0be50b56830e440856d9791e787d4468c9759784a790a5c17d215f914df9665e18727e6705875265e91ce08aeb8cbc238416c20980b0cbd479c193d41978bb882fc4e5cd5e97843a9c2f4ce2d4e9784fe9c39aed2f16052df355a5e2c0a32fab34bc7d443edd4697a4738b67c3c5d5a978f728abdad52f48e7055752a5e91ce1fceb94bd239c1b2d5297a47382adac52f48e7061750a5e91ce090ebe4bc23dc189e08df17b385a6c11c20b6118f85125e17e60c0b0bf98282c2d360b4b041d8be5ac12f4fe7358b5025e3ed209d8bf8bc5eec17762ee8b78bc77b41aca08df102855c5e2ece2418b38bc7ed418ea087536fe9f02ad62f2e1512aa835c416e24a1706d88252c130217f306e085a6c12aa0a8d04f65145e2cc60da9143885a4ad22f1fad048a827b413360a0b1a285045e184a1625069285c945aa227f10bed828ec2fe60d0b04259a85e2e964a1786b89ff9c16e15217866082602c42f1e45340b8212c18960a4b0bf98202c14161f1b04b58266ca86608a4b40bc27e417620d70b80bc5cc418915017b19082e8c2e2540178b6e97772ffcf1771192d89bac10114fe784258292cafcf17f305058252c6d9d7be796a88ab3ab7cf16cd36535af9e3eea4e3ca5f3c95c42e9a0c0b13f88282c184a0b4b1ae75b79e2f260da50fc29db9c3c660be30f219679e2d2669e7853182d7293cf0be30b495c79e4f4e237aa8f3c5b34d54d61e78bf187de283cf0d9304c98298c62816ee78fb883294569176e78fb885e4c2cca17850fc28b712b5cf0d9304c9831f4486172e78bb882204190208110608828442c221e110bf88355c3bae0a01068082bc4c1ce48e786ba9c28ae1cf1f75365e9d82ac1cf0d9721b383534eece616735b353d9e1b06725cbbb3c2cb415ca08350ff58202c2dd61f54b5b3d569c5aa21f7538a4857e4ce7143678fab9999c3c9a16cd066b857e4c2ce282f2733859d4ae7159678bed820ec2fe60a0b0fcd89ffac2cf0c390bcb9f99e1b060b910fba9d6729ccf1ded1ab489da441f56667b55387df43cfa0b5d04d3822ec2f8e0d670fea859d4934e08cd05c99569c5aa27ba70fe19d4a42e060d8306d985e5c15a61e851f4d85cac3e56080b050585bac3ed61f5505f2857e457fd7ba785c98210c785a1f4328d3824cc3f2e15ed056985ab42e8a171b1d6d87b62ab4f17db041d85fcc14161f9b0afc89ffa934f0c393c9e85e5aa34f1ded0b4d8266c7dfe17f3050582fb417960cab051587bac57fe4aa70faa5aa9e1aea6ca6a553c7b743f8a1ef910e982062854f0ae104575f29e15c21fceae53c341c4d756ca7a6a39929a994f1fdd041e89022a94f0d07054c5929e3ee2179339939ac9cbc8e170506429029aa14f08cd057097c9a814f0d8305c88e732be4f1ded063a9461c772e1725158a8855c153a16e519ea5ac9e2f26163320635cc9e100269272e93834bc5dd24fc6ae93de49c50ce082f162d8598c4d763c8906c95e49e5dd2082f1cad5a49e17d25fc704b08c4c4a84e75c733138d194187209af19cd87d0c10456627ad139289c1b3e2866ad13c315c13923566a513d071cbd8e4227052b8a19a844f09c91cad82c7c2bf208cd24a38f0baa84f1ed7067b8293c153e0cdf0fdf825fc10de0c3904e4857e4119a6946afe3c20049b8e4fc7b8a38598c3e620d930fa08279c3bce0be7045d87aec1b7609a70bb38341c1b8e2da125635371eab8e75c7852f8a19aab8f45c7052b9811a8b8f69c7061c826bcc08d69c7b8e38781450cd71c7b0e38367cc08d61c7bf639071e2d1e2866bf63dbb1cbd8f) (ReplayFast.packedGroup 6 0x7b5f0fc798b7cdfbd7fdf8bc985b3455816fdfb06f9e37c109e15cf0b66877cc2cea63df0687827f42c0a6437160458f7e830e23cea1efd3b7c3f9a09d7057b8313c11be0adf17b385a6c133617f3050582fcc14961eeb16aa857e417f2092f340f82dfa9dbf495f0aeb85bdc149e0a9f066f85b7c3f7e7b5f069f90b7cc5bf0d252a1750b7e1aea60df055f9e37c91be0d2f11e7820e43ea20ceebc6fc77b417260bf91a265237e2efe1df304fe9da5ac1bf1ded2caf9157c3eaa1755050585c543e2a0c0b0fcd8c39af6bf6dcf3bdb8349451424f9f0faa85d54903e15e505cd826042fe609a10b4d8db543ce1455f85a58266c759d595f857595f9c3dd5495f8ef69f17c3cca096506b282d5c12ee091f0f6f8814412aa0aeb04f585fcc3c1617db0b258b5444aaa0d7514489811af8bf08010fb891a7c16820bd10be887f44106208b7063b857dccf3e16f90afc82fe42d6e1e0f0ef98a3c4af3d4f9f8605884046b9d579f8fba92e4acf3f6dcf0bbb950bc5c2a539f3aab820e49679539f8b5b877b41726542f304b8b8543eee38fb1eaa85fcc1496164b0f2582b6c14161e0b06858266c13d60bdb04f685d54ad3e756f0f0755a7e3be628f12b4b51a7e2ee20b9327f78595c151e0d1f0f4f85bc42ca6649f069285c9491ce1fcf11279d55ac93f789f0afc92a5af13f1fd53b8f82fcc2fe6084b057585c6c2d360b710af685ab42bea1f54bb8fdc87c16e2651f0fe787dd471f62d553aab85fcca23e0c3905cd9387c3d5e1e5f06c182e443be6759cb28fce3ec2fe60b9b16aa9447c9c3e681f0f2f5447e2dd61eeb04058282c3e36099b1d265387e903e1eeb04f58282c3c16099b0eed857b43bea0c92b90fc212c18960a4b0b2585fcc10160a0b0f0582e6c3e36099b04f5857b4903e16acb40fc77cc9d2d481f8ef687d542eaa15e504f282604112a0a9cb7f7c78c461294fefa4b787dcc3d4a0ba50432829943be61ef30af98f8047eca17e7040b8285c11761ebb0bdd8581c2d760ba70afd95bbcd5de17d70aef87dd447762ee90597991041872083906379a3bc15dd56ef85fc8b6b43c7e0b372efe91adad5df1ded170a87f54e1de1e9706c787804183a1f7511dd8bba4121e642f165f830e4161e68ef86c182544714970ef8ef682e4cc12e6daf1eaa8e3ec1496164b0f2585fcc14161e0b06858252c15b617db04cd827ac17b609ed17f3835d42eaa796f3ab7c224cf87a08bd0bd98578af2df0b3726dd94c1ad2df1f75245e525be3bda47cf25d7959bc3d2e0d8f04a787804183a70e73f17559be3bda0b9320d79b6bc94de6dcf3137529be17f22dad059b9239ac4df542f170a8f55471f60a4b0f2585fcc14160d0b04a582e6c2fb6099b05ed98d1c5fce0d753dd799ebcd65e7c3d259785fe4729a7832b3d7c2cdc729a0b96bdd7c20043ee20d11387352ebe3bda0b9336d7926bc3d2e17d722d782cdadb5f1ded05c98363c2bbe1e3f22d7c2bcc17f22e1536e789132935f1ded05c9992bc2e3a41af8bf68314c2dfe0af305fc8b8547aaa0c4b05258592c3c96080b05058782c1a161f5b04cd827ac17b615ed0faa8324c13ea0ba2b257c77b4a65e712f2be78b6b4db9e542f170a87f543eea3d551c7d8292c2fe60a0b04a585f6c13362fe725979acbe9ece55faa597c8934f87a17cea997c5fe4b25e652f2be78b6b4db9e542f065f889342c5d652f84e782fe4af9e6fceac97c77b43dea6e2f3897c7804183a1f753a179f8be121e5997165f5b8be3faa1f753a178b6b4a85e2e151eaa8e3ec149617f305058252c2fb6099b17f393d9cabf6224d337d5d0bed97a5dfcaa17c3094c05d642f8ef687804183a090f0f87820e4597d702f858483644e02d602f8479833cc2c4a172530ab5bf3e139e090f05798c872af9f5dfd0fba9b2f28f9f72b726e75ef3e2dd20b5cade7c32e43c321f78a5e7c5e4c3eda17e30609878cc1b9a086306c95b73eef6e5d4ea6e7c2004b292714f0bb287d9411ca0ce506c78577c3f020b5f3bdb9e53c17d209fd0b029753c3c4a0d250fe28289413f217ef0fb887f543eea3acd05d79fc2cbe0e1f710bc988794f69e474f0f1985f9c866608bb056285f1c1ace0b09041183644126a7a5b05da834b4d83615ed1f789c66a8e9f16c53c855ed3e10c61e831c968308c1b220b6722ad82aec3ef608b0aea7c80a474520b711450857b43c6215f515cf5e53e145e23cf061c835d4fbb9714fb027827f46ac209a705d385e9c3f4e08bb0f5d836ec2f760c7b0b3d8211c1a8e16170f7d8205c3f0e0bbb10f287dd447760a0535ca87dc42f2616653827878ccbf527ab705845c13e2f2616d32c795813e91ce0a053b0785e4c3eea27a726878cfecfd1e5d8f04d382e9c11761ebb06a38359c3df6082310f28f532bb1f08010bc99e5dcba1e0b670bb3825cc1b8a0abb0f5d9b8ac100e1de70610889b42d257e8fbb479ca3c13ce39d10ef35da3e2f2609a705d3822ec3d760d67040b8b2041845728f84009743c2d4a708f06118cb44187a17e7050b822ec2f76167b0ffd857ec10d20c2111dd5c23e1002179306b382d9c3ece08bb055d836ec170e17e7390587dec188e1e170fa3878cc18425fa90431822c4fbf21692ae87d0cccd21632d0a687c5e4c194a1f85055c9643c80ee1e32ac87c7db4bc1e09a7125d822ec114e09e724f383732bc1f79770bb38e47ca5ed760fa9078279c3bce08bb0f5d8269c2fce17670fba8cb42a41f1f710bc987db4e5ee09a706d382e9c3f4e08bb055d87aec2f76167b06a38229c1ace0a070f2387bec102e0bbb10f287dd4b4ee23bb0411892ec18460dcd0f4185c343c660b730b398790c2e8616650b498a0942f0a0ca3045c82c243ef20a4929db9d1dce76e17710fb885e4c3f0a17850f1982c241b660a4904048e0c41296174b0bf98342cdf6d72f7ac7b999daa5ef1f6d06b385d9c3ece08bb0f5d836ec15f617e7058b8329c3e8e56b6ac7bc7db43eea5a773cbb8359c2ece1f67045d87aec1b760afb0bf382c5c194e1f4710f28df6c1b9a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9fc1d7e08781491cdafc1e6e09239c2d1e0b1f38cb9b9fbaf83087769e065f06165a0ae52c8087fd45aa23e210f0d6ef062c0e09070683822ec3d760dbb04d385d9c17ce242ee9e0c59d5520216990b3aaa404497664372d738ea83bb8309070ef38ea84b5ce1698e6e0c302c672e4f9efae0c23359c01b5c18fff82ce412721f2ef2e0c7cec2d7608bb0f5d8279c102e37daece0c5a4c12f21eb8f4e0c20042c0e16c715ed85a6415321dd50aea87e9c1a421e6114b0607062d320a9906d49ef3bbd834ab7182d67b062fc286c0f760c5e4c2daa16c704e38371d6d8308bb0f5d836ec2fce176705f38a0eb0d8369870b6387b1c138e0dc705e3822ec15761ebb06dd85eec11f60c070b2385b9c2fce1f7b062385d1c2ece0be705838208c754216990bc9aa3043c66167305b98dbc4132616930f66832e4157208f91684831c351831f710bc985b4c3f0a086328918364c3d9a09cd0689825e416f2406319dd859933e830be953a07bd061672aa8152a073d06109643b70bf9825142d621eab05d58fd9b4e8315f976a071d063ffe08cf0ef98573b76830d4d61a08fb3b36830875327a7ad063ffe0b39047f72d063ffe0b390aff7cd062c6a1dd4d9a0c2df415fa0b5cc9a0c233586822e153aab70d063f6a0875063a972e37a8316391898b15033a83784773207b50610aa08cd2523735065e2223bac6a0cc6d41845f5418fda9c2f36a83954106ba9c2f32a83087572a0c23348d3da541847aa1c038a8321e50b68820043ee2169104c8886043e81a9418b31828141b2589418ef682e4c11c60ae348a0c2b4c15460a9cd0a0e4e0417361f9b042d85fcc14160d0b042582d2c1216cb80c720c7ffc17f21dfedb20c2e4c2bda23a104f6799063f6a335b39c3822ec888dfa41847e8270c2d861ec304be88d535483084b0b258792c745a17f30f058342c1736162b05edb4e03048370bd0b97980eb78830c130f9c7710615f61efb0afd822ec3d7617bb06b382e9c7305d4418ef6830942c4a2d51197889fc42fb6083b061d85fcc14161e0b0f6582bac3f3637ab0b0c82864de2a0aed6fc082f043e522b8f06aa77e063bda09810654836843dba0d54c7c0c2bec13f65f87045d836ec190e0d67044387f0c3e861ebd05cc8c0942fba25f0d5c0c2d344d95cb8184a69285b17030d710b589f11c1011d381df408286327031ded05c99928c1926089305718238c153a0aa3056985f6c10760a3b0bf98282c1a16084b06059a85b4b030d8315467160615d61eeb0bf98282c1336c680ccc0c5fcc1416169b05a5820ec5fcdf1818ef68ee5c892e21570af6827b449d217f305758c95b7d031ded06499005c1125ee818f748ea835d031e6505ab825dc171e0b1f066f8277c3fbe083f5d4071a0610ea7d7ec340c2ce50101fa81859ca1c0375030b39764087dd5e902aa8194408269c174e1fa7045d87aec2f76167b0f7d82eec6262407efe40c7bb4131a0aad319067206159a3630f640e32043f6a08f536bf632070e02f481e700831d4bd2dd481843a9c2f3290317710ef682e4c11e216310f969cedc16e21eed04258312c12da17f3040587e4c14361f5b19e8ab40415ba09a2c040e9c043d4a0ba50432829947c023f65040b8285c3d7617bb0b5d857ec62627fbed380c9e9d0a02337ac380dae1cd88dfb018ef682e4c17e60c0b048585fcc14160d0b0f6d820ec10b60c93044987a8c2d465dc2c180c7a8c1539fd0185588e8c41ae226d130ee7b40612da1eecd680c58c43e5a0b71147787fd36a031e4505a285ec32a030ccd04af79406199a177ed280c34e42c0a339ec280c2ce44f4e3130dc80c22ec3d7609a70bb38cec3520316073c1b8241b12030acd1a447c4063e765689045d8250c1ace0822d080d207c7b9e0b9b04c08a25c2fe6082b05b585a6c5b2dce018fff9b5fc2bfe0c370bfb87d3c119e179f0fcf82f7c2fbe0c7f053f87dfc11fe6cbf0effa48042fb2093911e787cbb24031fff7e0087cbc479e0839309e7f0063ffe16052dff85bf42efa7b5f05ae85cfc134e0da705d385e9c11760abb0f5d836ec108e0d4704f38251c3df608170fc388794fc7a62df0fb885e4c3ffe60df0f5f85b342cc61e93060982f8c3c661f850b329bb9c15920bc4adffdd7fcfc7a17e7040b885d411761ebb0b0385aec174e2ee92fbf5d7fe2f261fff37bf827e4143e50ff0f9d832ec2d760bbb045d82aec3d7617bb0b038351c114e09e70f2387bec102e1fa710f2993fc979e169305318218c16ba1e330b7485b1415325bcf064c593fe2f261663228b85a4c193217e305bc8ce02a1ff2ee90f3a93adcde06305aafbfcfe6c15316f7f8fff9b73cc56e173f0f5f85b3442c22ee912e49079c17ce51b706dd8fe6ca94d7d7f84a585f6c5fcd6d7f859c996fc82fe717f34bf9b9fc13be083f34df5a5fe3ffa0cff34df5c5fe3c0a099f062f990fa82ff098f0ba787b3cc87d6e7fb33f85a3c1a9e0acf21ef599fe2f266cbf31df97efcd37e1e5d059185c8c3fa60833049b8283c2ffe1df304fe858142d2609e70ef3822ec3d761f3b057d825ec5dd2407f86ba8d1eaff7f1f7511dd57efe2f260a5d0f018240c18660a330feb877dc3dfe1df304fe82f0c1aea66bcb1dfd36fcd37e172f11e7820e4f6794dbf865788f3c10726e3cb2dfc593c2d3e17bf0f3f90f7ad37f1f710bc9990fc3c0a17050f8282214190a1e57053b85a3c131e0b1f0b8f85a7c1b3e6cbf04af952fc13fa082f11e7820e4b97f1f5105b75b2fe15e60bf936e79e37aa97f1df3285f85814105e23cf06ba830e4814e09aea85fded7c113e773f319f9d4fc105e15f9299f5dcfe10960a4b0bf98282c129617db04cd8b544559e6196a99fcb8547aa9633f86929045c16e20c9f061885b34dc8d753f8b318e3d41b521f75365385b34193e681705f7908fc5be20b5d2b448bba470316e3f8400908fc3ef22df1047c82ba4ad120cb10fa0879c413520c311c1a85ae2847f16470f23822ec15761607065d8bba45ca1643fa1ef85f243d1e0b8f0b278793c169e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x697f4aa0b8e8354a3e7910bec85c9578a2092f06a6a99843f6a0c756128c21d415c29f20fe28c7dd4f279bc518ef68353508a2096506b282d5c12ee0b1f0617901fc12c20b55378bb160527218451fbc8830e415c2b0510f4b822dc2d1e0b0f10f2835d4cfe9b051d0c8b3e441aea70bd66e0b3184903e0b9b0fcd85fcc1416169b05a58873b9f230c750572ad983ef23082f05cb85adc121eab90f3c8e2e44185e082f05cb85adc125e090f06a682ce55723c191338b9ed7b1723174d51c8a9985a723087549c8c7ed5c7230c7571d068e4616721ded5cc8b26443f9208290f4b822dc2d1ec191040c820ac145617f305058252c2fb6099b16a8857e57681b99185ab825dc163e407f04b0aba0393230ae128c3a86441aea9f2166e0b31854201a191843a8945b83230961203f6064616721f710bc9b51843c9ab8910fe6828b4125a1ed70aeb833dc2dee0a4f054f8337c3f7e097f694885be42c0a0d2f0570b208515235f277948c7ed56523087571d074a4790421fb5043a831d5c7420d2f78808bba5492294910b4c8c16c134e08bb046385f1df1225da4ca48c581d72020906d248cf865bd828491ad2482003f123413d04006e24726c21fb5063a821d55e4290917f8882044112e0a575830642463da20c97043b9811c91ce9060ff88c20043ee217930fb6bbb84e17a9f21301d858143c0a17050f8282214190a1e57053b85a3c163e169f06cf9029de20209af177487d4416de1fd95d08880a47452291d4308af8450a220dcd0b86ba44413ca15e51a2a826041a7a17210fa0826a4646a69e71c7a61446114e0aa7045d836ec134e5ca6f488c327dfc22094b0bf98212c16e20d710f188260413620bef06099b8fbfc233eb319e46f8462ee20bf30605b2d8442f617f30505a520410960b4b0404835c42d62381905f76184618aaebe169086e84613f2e1e105f78241c7032423f0f5d8b7c42ece219ae908c20043bda1f6d10148e8a4523a8811042585fcc12960b9b640885c342e2a1f1506e682a74130208a7055385d74118208bb06dd87d04134e0d07774082d739023948158086204616e26fef06b86c0462ee233c904048212c18960a4b0bf98202c14160ccb04758286c2fb61f5b04b58cf44f6ca6eb90f7685cb50fc216a17e8061f863bda0981064a8d3bc17da09a2f5f0c7db417e61ff306058582d96c217f304058282c3c1609a7042582bac2d361f8b055582d2c1076161b045d8b5442c0e08a706b38ea841b9a08230fa8831a42e1a084305b78cf443fb2e1e105b89311c3dda15f550f082d53c3c309f94c50687862ee20d715680826841012b5010b2482763ddc309610b2abeb854dc2e6e1058f85a7c1b3e9ae0f370d6524c08da6e184bb82bdc2bee9ae0fd70c78142cae0c77302366b8755c20be970506ab87a5c2e2e10f4b822dc2d1e70e6e970c20bc172ebf20f170c20043ee2160517ada3384b29248e705e885f443fa2083125c9633863eda1e57053b8238416c2719705f987fcc1816160b0bf98202c14161e0b0f0d85a6c159617ab05a5820ec1b56161b16a8b2d84134e08bb0453837342e1a33d104d3822ec2c0e09e71d5087d4418d20b6f4a508328ca2461763060982fbc3c8a09f90b9c829e396c3305b048387aec2eced36191d898af326c3ed610f028295c10ee168f058f85a7c1b3e0a5f62107b5874ac21ed1044b822dc18ee0977057b857dc181ec420d2b0fe58413ae1e3769107e5863bda48e744b0a45841a3a1ef76b3082cbb12c317710f8085fc4146e9920c8b0e99853cc21677048f87f7c185ecc610570ab1833cc317717b3082a0413a21ff75a907d9872cc2d920db30f31843ea9d6618570bd7032cc30b930fa9b2c834cc308f706278237c2cfe2f67049785a6c133617f3050582fcc17361eeb543074986165a0ae5041a85fac3fd617f3040585f6c3d362d5117417b1865aa2455ed630fd1843bd9cc61857589c245141f46184b28359412a9d461f03087f342dae09d7047b82bdc2d3e167f06a6b2184f92e69bed430d861c903dc8618fda831d410eab061b0239c39d20c309614f90781874e421fb50ba6abc8410020c75043aa8e842bae16f77880b8e841a5e16051774aef04754216997a5096b9c132609a706d3831f411760abb06b38281c10461f431728831843bd1e3a185709c2f3474308010fb885e4dc1420be90b02aef05d1421e050b828321414ae1e57043b829dc2d1e0b1f06cf82f4c814ef10104d78bba4754216997a508364c13265ae7065185d8c18fa09a706d385e9c11760abb06dd8359c140e1f270f738249c10461f510b7a8210c5ca22e3b05b7877a417de0d130f2287f642e42166104fc85c34189acf410bd6b0a84130208e1156870a8617261ff3060589fc410160a0b0b1287a142e76083b17367d28613ce08bb04d389aeb2943372f06068b40414e21671375c85ce418f298a1972882fbbd143603b125d825847342ddc1045d87aec2fce5716f050d65253e4209616f9082b857e4316b7302377c8615c2082ecf90dc2f4105e8240d790c78dc181e0a5f04bf831d410ea70e72153a09034e430b93719087d4c146e1e3706078297c12fe0d4d6590dc39c115e42a72b20b4c86187266570b3778c862ee2174d6410b48858a420a810b4087b4413a208770f7bad4842c0aac20da90c2adc15c232ff061c9f99c3d6dc521d910a6484112e15f76c90f6885eb8199218bb8ad88411020c810608828442c221e1105f88295c3bae0a01068082bc41b2e0ae14c109dd9cd6ce1fa5061c9af9c2f2db621dd10b58863bda0b93058e8334c1b3e0b2f057091f3b744369bf6d10df29d9b8208e105b082b84121e0c2f04c06c8862c0af420e910c20043ee21641040882424192e1e970b2b82d5c2faea02172a06b087e8421ed1043b9c39be843f821044b822dc18ee09770afbb10879b828421b8cbbd703f043c02104b09a6fd3043177105f88295ce5cdc8218f6b833dc149e0a9f066f87efcdcfea021e6e09c65b8043d7c15fe08367ce1cdbfc1cfe08295c91cd) (ReplayFast.packedGroup 6 0xb3098fffb3dc414dd93098becbc023c61309615084b94243ffe0ae138cb87cbc181616050505beac43d7e1e75365e9048d50123420f284c7ffc3f6a0ae10f97858151412177d0b7e9b2f416b9a9098efe8b14443b589098fff85cfc2e9ac1094884c5f65e012a1098570ad70382130a050fffa882524121f2f4b0485df42dfa820905ae9c65d9b821fb5365e658279412097574e093adc11761f3b057d8d1ecde06097b1c8fb7dc39413c4214504c7ed49d6e41233781b7dc3241315f90570ae023441309617a04a08263ffe08553daf87ed410ea0c7571d087cbcf1faa808fa04c7ffdf0121f2f042abd7043f6a2ee9275bb9703f01315f95c04c21559f22a1917aa09b73b5013177d0b7e82d73101309751a3d7c0273e82b5c0d804c20043be6a2f10f3285d943eca08e506ab85d5c3cee0d7706c78347c2e3e0adf0b6f8577c3bbe0c3f051f87e041482085d7d7882ce41aea8bf0cdf8c22ec1b7617e705f39ff7b17e381f10517827f42c0a85f17760bd704119a096138cb82fcc1816cdc10bf98282c16be169b05a5820ec5aa22acf232382d0cc2564c36c2f8c793533e29ec138cb9f17b33e30bf30605b37042fe60a0b05af85a6c1696083b0b668b544559e1f5ec0f8e5bc4140ad661776082735ade21e4d05af87d7d9b8277b777b875bc63d9aeec0cb78c7bf415c2e540d378c30e53e81c6f185f9a66041815faf18fda8215410ea0c75059c82335c742603b05178258413fa730730959f82b45e317935fb88780c12060c33051982f5c3fae09f70efb82bfd71e21efd04fe85cbdacc21fb5043a831d4119ae3a0dc78fad0417860d670473822ec2f761f3b057d82dec80fe096117748c4c42e5ef5c10466a83437ee308554db877dc62d325ae7054c7bdc62bf22571193d73dc61872a740c7b8c58c412e1f7718450829c4111a0981056087fd34ee316ed1c1887ac43e9209710f909485b36e3e5d10466b0dc356e309a705d387e9c11761ebb0bdd859ec3df60bbb203f70dc74c62ccb104b082ce42f268571059185c8c3fa60833049b8283c195e160528918279d1da21de6c2b8fa5c43da20c97043b833dca52de9718fb885e4d0ce2edb10fe6828b4125a1ed70aeb85bdc149e0a9f066f87efc12fe0d3f0697827f42c0aa33138cb8302c1aea0a0b246f820edd8c20abec338c7dc42f261e050b8287c14110a0c85052b8795c14ee168f058f85a7c1b3e0a5f044f820bc13fa160549d887ed418ea0875052a8bd6cd94e16cd2053ae844e32e08e105b0a52443ea20c9f04d782fcc3fe60c0b0b058ea842d320b6f65b085fcc10160a0b0f05831a41a521fd904d387c2c1656166b0b8d85a6c3d160aab058d820ec2c3608bb16a8833d41ace08230421bcec4131a1eed7e408993cc641f3b19b87827643c8a98a0c9d8dc65c18160d7505059b29c107616cd16a89157c193dedb1ecd8827f46ac228f105cb8269c174e1fa7045d87aec2f76167b0f7d82eecff7dd9b1840087dc55d62beb10b02bbac417a217d10fe8820c4112e0977057baeac43f6a4b92df58c24bd1d621fb569707bac6b29248e6d758c78dc181e4996c758fb2c52d620811044b9ca5b2d63bab105cb85adc1aeadc4156e87eac61076ec60dd58faac42cae0c7724737aac6b29248e7045b857dc2eee719705f98302c1aea17f30505a94042d360b4b041d9ef9c3eedecb185ab825dcc52dccb1dc588255c16ae1677058f8337c3fbe083f0617834e4ce2e69bedc58fc2c43da20c97043b833dc101e80b1055b7c2c7fe620a230f1b8303c14be097f0457a02c61a7248e6ff98f3cc50e621e050b2b82a7d8da21fcee798c2044112e0a570f6b858dc1b2e1605069c99c5d304187318fb885e4c1672b5310516824b42bae16f706bf834fc1a5e09fd0b02bd70546631fb57880a52445dd2305b04008269c117617c76698c872d1a630a150f48824d36a631f710bc9ad8c42e0a0c850f2b829dc2d1e169f06cf8597c113e082f7ae0827f42c0a1fb5063a9b29c2d9a40a77880a52443ea20c9f04d78bba5c3c20b6f208b87f64c42e98a0db18fd705ac631fb5063a821d4c075a6318ef682e4c17d2a231068e82c7411a61dd70f7b857dc1b3e1fbf067f82ce5ac420ae14fe8688c62ee294310ff88781418ae1fb7063b8247c153e085f062f9f29c16729fd124af650c750621ed7067b8293c19be097f0570a86441aeae3917ae06a0c79fa21e81054b87a5c2e6e08b70b478313c199e0acf0bc782b8416725cb74fe8e55043f6a0c75412073f47a72297d1052b821dc14bed660cbe8f774416720d75057085dc597a2168104e88325c3fee080f5a9072f46b2921ded05c9bf74587a21f1d0ba9828dd7ea1c3d1fae082814832dfdd18511858ddeb81ddd18f688225c181ed660d6e8dc79c3cfa35612b448269c550a7fbecae8c31d56521e5d18bc987bd5f5a20a23059185c8c3fa608330b1b824dc101e0a0f05678317c107e1e7f067f83535cda2a0210fdab2d05dda20ae106577bb4613fa1605209185a4b1da308bb0f5d87cec15f6097b203f79b47f6a20caf6368c34e50da367177ae07eb47032209fd1ab08269c174e1fa7045d87aec2f76167b0be387bec177694d10f028315c2cae1fb7063b82a7c10be1fcf06a6ad345e9a3a0d17ae06d34612c20b39203f653463bda0b9367a887c74113a0b530ba9828dc3c6e1ff706078297c12fe08af06a6a034412c20b393fdf683463f6a0c756a406034616721f755fa8c57e5a642934106128589499a9cf51cda887f343dae0cf705278337c3f7e0d2f06a682b85f6a3b051069285c95a8819b518bb8ad544150216810f68827443ba21df1064b821dc3dee0ab706a6a5f041672ed5104b09fefbdaa3cd510fdabf9439aa332ff061cbf1443d6db5518bb8ab94411020c81040883044142216110f0885fc4112e0a570eeb828041a020af106cb835341672c1915f2887ed418eafe51843aa09037ca3d26135b3830e5f8a21796d728c77b41726aa51058e8234c2fae15f706cf82cbc1a9a0b3960c887f543eea)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173905f682b742bc60c790bb483254130208e105aa685a73b52c329043ab49a42ee20b930be287a1415a6210b0f3687bb42d36099b0bf98282c17e60bcb06558292c2bb671970449835c419c6ca6985d987d8c15621649204b749a6af16c26913f885d15cf51c2698ef682e4ce32e08930649abea415a60aa31a2a822f4197a0b3d703487bb5d0d2096d36a59932c168a0d7104ec8eb6c1095e869844d8326c2fe6080b05b582bac1a9646091e12781a63d36099b04058282c2ed60a4b0f7582dc4ef623c24d7d4c2e4c2e8a17b304528f9243dd9d7a9e1949c65cce2de7a985f987fcc4fe217f3040582d142d360c9b76807aea61002454337818226415d21f410f4887cc416421fbb043d822ec15760afb0f3d88eeb3b53f1a95ad485d15eb51cda9b8cba85031b530a6526dd7d6a6e32e688adad4c2e4d335216850f4282b4ce3ba08e30f768266c42920892ccd4c22948706166b0bf982e6dba91f1a98ef682fcc121617f3068587b6c10b67e8717b58224b7d5317710ef682e4c17e61ff306058242df60217f304058282c1a16166b0b4d85d6c3db60c9b041d8216cfd0e0c93044982a7512821f63226082e8b255309a705d3822ec3d760d67040b8f8044575dca9f394820bb39530ae136bf7b2a612c284a8d654c7ffc3da20877067b827dc17ee080f4314792a62c0e38895480712a62cea7e0ac254c2e4c3ffe90a9051185d4c3ea60a370f1b8303c15fe09ff069cb9ca32153df290f028295c2d1e0b1f0b4f8367dd651df298fffa5ca4102208970f6b82f5c106e16376b94c34e50c5197298bf0bd703ce53cb290b4782c7c1b3e0a5f40e482c4c15e6eb29ca80b0ca356530d83114672ca691ce0a4f066f87efc12febcc90579b98a586530bf94194c21554451fd298be387f1c11760abb04d38781c3d8e28d0c694c7db43e760cbb05dd822ec157617bb0b0385b1c2f8e08a7067d87c9c3f4e1699054ca78a416baee810b74831f414fa087104ea857542c9a17e505e6778a6150620b4cf14c2a0c3c7a1e34d714c250c2f69ce298b038241c11761ebb0f9d825ed0921e6298589b94034c5316f947e4718a78de28420c314d5f3ce1ce1ea505d28219414ca3e011fb28205c142e1ebb0bdd85aec2bf6696ed114e108417e60c0b0bf98282c2d361edb041dab0a794920c92e614c77b41a3af2c90fa6a80a4165e0d392be79c39c3d4a0ba50432829947c023f65040b8285cdafe1ebb0bdd825842d7615fb3fdf680a61672f6c8e014c2dd5005386817d20b45237f9309c90666b3f2416720c757b6473f2701620b2ec7e4c7ffc17f209f90afcbbb25bd92fbc90b27b2b2418fdfbc98fffa0f243bfe095f0ae78583c17fe0d370b1f87bfc3c1e177f0bffb732410aae8c8c1e4c7ffd5b9209ff041b82fdc17beacc8d6e4c20042f26b0090514858a41252098f0f2785d3c3d9e0c8f0687834e413fa0c990b038781c11760abb0b2385f9c188ec1c90f1985b14c3cdc1c98fc2937730393b00904af7fb2616268e40df64ec0242c1ddec98fffa9b233d93b0090b1f7bb263ffe17c90fa7ac024139df6c9842a82b84d37dd6c9eba48bc45f501e6c9c0588365b4d931e8f0bcfac0243cbdfac9840087ffc3c82ee49061b7ab2760121e3ed564e02c4125dcac9d80482dfb1593b00905ff7cb27601216fed964c2bcd9e91d2c9847aa8b2412c2d748d164e9bc52e92096ec164c793c14febcc9d80485dfbb993b009069c82abbd993948944846b326119a0c75042aacd25eb81b4c9bf1e85f9c102e0a17045d87aec2f76167b0b5d857ed101198c98fda9c28bd19308cd063aacd248d3d88c9840087ffc145216290f148265c131e174f046787b3c109e15cf63a08343c2c0a8448e7a4c333516918f498574888b3ee93391905c96dd26180a2e3aeba4e4d250e019749c3848a205f501a74984e4b51238e930b9305a585d2c14160d0b5d248bb35b4920a3b188c62d2618eaed4959a4c2724892e7196c9a4eadc45101e349840082a642d3281c10574826a44c01dd498449a25041925ed49863abe5235a93094b05a585d2c2fe60a0b068587b6c3f360a3b0649a59241125f949eca48a485e301d9498ef68252c169617f3050582bac18161f9b192b745274e023b8314408269c3f4e08bb0bdd859ec1776cd40cf24ec0243dfdee49d80482cdb5c93b0090bff739261a4a17257b24c30942c4a9a896a20659263bda864905c9699263ffeaa49041b619262dc60ce348a06e9262bb60892ed24c77b43f36830117666a92760120d36e524ed90411258a498589835d52892e2490b4bafa23c493be89040085f24145216290f9b87a3c171e164f05a785b3c193209c95a24c343da89308557544651262f2616070483adb041a0d84498b86a062530921f8eec24e0624109d984984e485d3533121efd0f66a962419320d0f0afc823d56b12096112b882fcc3fe60c0b0b05b37042fe6080b05058782c3c36169b056585eac1696083b06d58586c5aa233d165c48279c7736fd88e5c4c5dc41b260993065185d8c5ee2372f04049bae42d623f66fec4c779c17ce1ebb06dd825ec2ece0dc70b68bcd041845b589d37885c3c170a0d8346a0696262c0e0d07045d836ec2fce0be710c466627d5120d0f04fe832642c0e0907045d87aec2fce17676210b06263f6a7e0ac0c4c5b35bd12be8984e4ac023bd1308010be4828a42c5209290b4b87cdc3d1e0b8f0b2782d3c2d9e09c9554487bf413faea89068766a264fe26186f544c57e5e911aa89e14482ce419320d0f51448598d52820b85212368a27f912170ee144c581d37e20d06fe44e9bc412c215f97a44823d552820be71b4089343e91308cd0570a2a45eb8194898fffac024106e0bf70fa782f7c2fbe08cd5444662262fca0a754e406a227c612f3090fdab82256b820be90b1cacc23c1131fff0502b3c2552121f2f5984a1c25668221611898a75039e131fff063a821d5c7421f2f365eaa02514122161177461c26134e0ba70fd3822ec3d7617bb0b3d87bec1776bd40f984c2155eb81) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8b98400bbce4510209a70fd3822ec2f7616c70be382eec3daa8d310fa0836553e71df398566a7ce787320abef79cc200587320abf126882b342d8e1ec7045d82aec3e7617270fe3a34c43e820d95043083133d673cb395fac834bb96730be9699c8bba546721f3ae99cff4e4bbfa09a7519cc22ec2f8ea5815e9c7f4e7da72bd39843787d4585320ceef69cc2e454b022d4f0fe3829941576324cea9cf64e4b29285395c1c825850da18539dc9c85add0051b9398bf0ae0e3b273f2392ca4afd6410021f710bc98a205f48209a706d382e9c3f4e3b83045d82aec3d7617bb0b3d8349c3e4e081705ddb350417a217d1041885ddc2fcab839056a82354121ac3990f5687ddc3c660a4d0f3983133e4732f895facb0e65f872c2390bbbbea03847398890fbbbea03f87308d7448082b5bb8731fff5c1c8315c18ee1e8f068f8267c2f3e0c5f0fba87f550c5280290fe7aca45ed91b8398bc987ffd6fb20c5d052e859743c0609030efb823fc13a69e49058987dd5dfb21fc305d28219414ca50faf7ecc359c11ce08bb0bdd82ded98b1b7d9840087dc43ffedad906a082d0417a217d10fe88225c116e17f7050787dd575b21fd56194ac76417f2e1d905f4857f4bbfa09a706d3822ec157608470f23b5ea417e60c0b048585fcc14160d0b0f6d820ec10b60893064985d8c194696490bdb87fe411f20ca504dc6c76617f2e1d90602a0763c3b316b7043a82155c74181d985f482155af520bf306058242dc95292a90bf98282c1a161edb041d8216c11260c934b24a07042f6dbad9d8048783bb5b31fff4c6c822042d2e0d57041b858dc1402a649058987dd43faa862940148365c3bf20ae1726c85e5c17220d834a6c829941b4a8f8110f265366e47a4e3cf26cc30e53682596723fd8fbfce4023a215614663663ffe99590aff87d3c119e17df0b9fbf56410aac0d9506cc7ed58651c0d9cfac877e43faabf59d00cb8e8506519f598fff87cbc17f26f033c7e9150c180a1fff5aacacd6417e60c0b048585fcc14160d0b0f6d820ec10b608930649a5925c6b1b3598fff9c65d05d2e359850fb906416ba0bdd4a0c7f5663ffe1dff4aac87cbc2c0a1e75365eaa0256ab1f559843ab18a36ab36f0322a18c16b2ab3b9590feaa95663ceac5598570a8644e17a9200dcacc27356992a888ccacfc965dd92f15958ac83575d591f15984aeab92362b3be5958049239c155e08550fea87dd5fcb3c2517b646f96610020a290b148573c3f1eb44963a08581413fad849044ca29242c0e090704e6822ec3d7617e70bb3b062508423c6d22af6296613f2adc8f92cc2c4d58b217c906c782b3d44b31f3506bab5b24e146090f0570a72a418ea9f20d62cc7cd5e8b1cc598f9d82bec4775f459c6ccace6568920d7545cc87f554e920caf0b17b0ca4c076454305fc9c65c17e60c0b0485b1a642fe60a0b0685878bc3db6083b042d8224c192617634b2485f3c2ff2c799053285a941b4a21e52b9987a0cec19c799c248984ac2cf61e7b1f00822ec157625990f0b9518b1733a7490657a00a367330d5d0517877e41aeab2c97ecc70e678d32257150a07f6663ea21f6f664c820e4175ebea912b891c1b1b330be9040087f543eeac5990514858a59631c599c14c85e4d0c521ed30ae9822fce60e4543042aaba6483728a990b3d879ec11760abb0b8382a1dbd320d83694c77a663cde0bf90fa8a8a635d33080106d287e9443ca0afb045d8211c795a1f3110e571a6617e60c0b048585fcc14160d0b0f6d820ec10b6dd48c54cc7a94174a086526dd74a663f861f4305cc90adb453315ef614cc7f65293182998fa887dbd99320baf0fec8215417f2d498e64cc360c172276bd3ee58a533a9330baf4a4cc20042ee20b930fffb6da41a5ab1e9418c828a42c520997065b8793c119eb4490fbab2c6412c2c329043aa03a59b5282e9758c85f142d0a1e8537d585ab42e361f1b0bf98202c17960cab0bed8312c13b60ad306b8b29a41125eb198ef6a38641725cb19f98c830141131f3198fb88581c120e08bb0f5d82bec12f678dac18cc7ffd1a3216df0eef85f7d8652d63140749c65b1a3359490fffa94642e5e0d2f7bf487cbb4a331ded05c987ffd083215ff0bfb829fc11fe173f0602a086412c2eca91774821d43e7616bb50a0822ec3d7680e94174877ec3df621e5630ca3866af160893064982ccca5a634550b6eaa8638c331f71054285f142d0a1e8537d582924e05daa198ef695e2c11260c9329a987d744d36080b0b9587c6c419d82198f3a9b2f48a866f030fffa03a4e32e82e9050fb906416ba0c154a0cc36a5d751e419840085ba4d3860898c20cc7dc550321e090efbbdfa330330961338bbb2a3503317934ff48780c12060c3304e98774c3eeac018d00cc21d58651c019b35e87f0c3d4a0ba50432a36a33fd3c3e90fba85e4d6fd21fd37bf4e03a5af51b7e98fb885e4c91ce092d069f8200501d271970602a0ba4103ee0e90532ac3a4bbfa09a70fd3822ec2f7617c705ddb34c387d31f710bc982585d9521fb5338b824b41afe0d3f177487cec19760bbb50a0822ec157617bb055fa03a42f8e0a670fd3a0ba4bbfa081f7174b78a416b9b1e98fb885e4c3ffe17050f82822143cae0a7704c785c7c173e1f9f0b2f820bc113e1f750602a03a59b527197064fa0ba417dedce91774832ec17760abb0bdd8299c3f4e5dfd717482d741ac6d0e8f174c250c2dd2179531fe60ba62ee2ad493e1ea2e03b9d3080170748299561d25dfd04d38369c3f4e08bb055d85eec2c0e08470f2382eedd1d216b947a482263d1d3080104d4824643e821fb10bbc6c3a72922e348e874c36a419fa38f4f074f38a5ced25dfd71a4603a617260bf3060585fcc1416166b0b8d85d6c3db6083b3f438324c16665016f3b4c269c3f4e08bb0bdd859ec17768490edb4c2e4d42d217db0fed820ec2fe6080b0505859ac15d6169b0bad87b6c2f560ceb064d85b6c181609ab0af687bb410ea0893064985ecd9b5217710ef6825b4168a0949045287a141746) (ReplayFast.packedGroup 6 0x17df053fb3b13238bf1595f64ac0257992bad94564a7b2503921e3f4b627bb163ffe9e49047f73b163ffe96c5063f89fc4e32e3a28cb62ec0259592f6496e64a6324155dfac58bb882e4c3ffe83450f0282414160a0c570b2b87edc18ee0a8f0f478247c1a3e0a9f0f4f8267c2f3e085f062f85bc42ca6c345059ca4d1491ce1fcf0efc87f55f18a0b257b647e317918a0bf30bf987c2c1656165b67a272316c30eef450bf982e6c903e09eb0af58782c1a161ddb0f158324c14321ea320e07bd1610560aeb44c273d163bda1fff05f98242c449e17f30685833843d96082b0f6d8216c19220c93044987a8c153a1f03065e8596461261fe8c9a2c7ed491ce8b790fe770d161392dec8c1a2c5dc417261fff6b2287f34105a0c2d0b6b8275c11ee0af706278593c2d3e08df056f82efc2f7e0c7f0b3f879fc1392cac90f7685a6c3d36099b0bf98202c14160bf304e58292c14560bf95564877b44ae2ba496d2482dc4197a2add198c759163ffec9850b7c824954f0a09ff0aff820dc186e0bf70bfb87d3c119e1f9f05ef85f7c14fe1f7f047fbfb243bfebc450afc87cbb788b1fff05f4827e4143ee4455382b51155012b5c13c7e751176b826f0371a47911612c2e7857c2287ed52e51f845c98485e4c10aa7f233c7e8bba482467e3d0f9d832ec2d7608bb055d87aec1a8e08a70b8b87bec979e21e50b498218c14c61e3305ae85b14118669690b3279e163e328208d3c2fee1412ba0bf957247ee162f26ed850b1987b5c2bae0cf70b7b8793c2dbe1fbf043f825fd7992a6290589877e41a5e0d39739487ed508f1ed85f4c2a661417f2fac90f7f8257c3c7e1e0f059ca18a45b59c5858f4b82d5c3c6e1f7562bc766163faa8478ccc2c2fe42b9de9858589857e514b1c98584e4bc613130b2ea7050c7c6163ffefa850f688325c3e6e08770f3b833dc3dee09f705fb8203d7d92c68505f487dd4167280290570aae041872e6790f5b71a16156e0d3956547ea163bda0b930fffae9e5b10a1f1d044e82d4c146e1e37060785b3c14be0c3f04bf82bfc3fda161d04ffa2b244daa1edb0bf982fcd490a3b1d059cb2ca4c30e08aed242c7ed5710a08af12b88ec73710b0d393851762163ffec0850be482a5c2d1e094f06a787d3ddd920b130fea87dd58cf1c0858fffba3e5f592d6f96f7c85fdc119e1f9f05ef85f7c14fe1f7f047f877fd760aa7058fdab3704e32e0a757ae06ec163faa9109758266c1615c2a740f582c21542f261fff0fb6bd5658ab21f2f0b029b2f482467f2354049f8f56ab2890904b08bba42dc2f5c110148a4743e760cbb0b5d826ec11760abb0f5d836ec3bf6160706438211c1a8e08a705038299c3df61f070fc38373443ca170d5002a4015290296050f0c8edc42f2a1fe314a085a4c118608630f19658161932ac0505aeb28142fe6084b05b8830c414c616935e20836e3940b177104a58332c2fb633c904048292cdd720a0b04b582294150a1f510ef48298db381ac058fff833a42dd21eef050f87ce43c8aa8050bf98252c14360b9b19e48cf4418963c2152fc6a0161096166b05b88229418620a850b5c64016104ae7f963fc680162ee21f7105f98302c2fe60a0b042582d2c16e24c470618858c43dda080906969bcc3cff30aa90fffad7e38ff31fff064cb8fe4129617f3042582dc41ae21e3104c0826c4143e16e925e79679bc7f31fff19e48212c189617f304058286c1736091b19e8a97e416ba95f95afcc29bc3fb2613ccafcc2e44170623c4d2fcc77b43ffe0d3d063e833a42dd20a9d0b4987bbc143e09e50651ab4042fea34ef21db823b4130216b10628987737df30c6d166d77be75df2098f0f27a3be35df381c95e64a3be62cea96f8fb7cf7325ce520aaeeb7cc5a5d4c9196f9f67cbcbe53c92a6495804aeb643c7e80b1055787f5515f20b39401462be61672fe58f97cc2004145216290b4b82e3c169e174f0ae7ad1241a7209fd725483263d9f317a54a7c85a5c171e0b4f0ae785815689194f9cf24a992560129ec95d6c878fc3faacf79431482abbd1f31fff0589adde43ffa1dd70beb857dc169e0d9f0aef87efc3efebfc96b9482cbc1672c0297948b30a39ef308557b6482b856a81b7798fffbf5e43f6ab37904088225c2d2e0a5706ab87b5c17ae083740588365d16f30b396b64a574366f3937962dc74de765928678c9bcc7ffc171e0b1f04efa99e417bdfd798ef6ab5e412ca0d6504abb8ee35af3d17946bc735e63ffef578c6bcee5e58651f5798f2b829dc131e171f05cfb72a43f3dc5798400825043fae95b8dcbcc7ffc102208970b4b8295c1aae1ed705ebb9b24106dd1798fff82fa593720811044b85a5c14ae0d570f6b82f5c106e0b390fbaa00a415c226cb061c85e5dccf30d833dce699e618eac679859ca11e30cf3171f0b3aa11e374f31fff04ae8288c2c6e0acf041f833fc2bfec5b95724749e617d217e14c0c789e63ee217e505668c4c43e7616bb045d87aec1a4e1efb0f0682c34135a0c31058482dc55482083905a8857bb08f31ded43dc87a043f9208290f4b822dc1b1e0a4f05fca00a5af72096143148243c1832082b0515858ac2fe60a0b0f0585f6c13361ddb6340a7c855851d7b9f92ca18a43dea6fcf05708243b0f731ded41dc8799412ca0d6505ab825dc19be802951dca18a4185ee3a17b6478ee651421e54d1dcc21d58b021e54c1dce56e42eae16df042ab36e4145e1df95fac736e617d2b5b904b0a96e36b730bf962dcb70e32b730bf962dca06e34b73d6316194716e7f6027197122e8b17411260c93114e85a8ca5a5c9b9fd80b1d244ae2245d19e48212c2fe617db7ba49918b03731f710bc9b54e4145a162d0f16824b42bae16f70504834fdd67217e56e5c857f42fc2bab90602a34a375739ab9045db2ae3357316070b63add2413a9cab985138269d79720b5d0541878d43f8efd29055d8219416ced360de5cc5a555c51dcb98697b7ce5d1723131178887cec177608bb0bddb0e642d8e17c7069387e9c157e16d50f1a9329c6fa1))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xfa64f072e169415e6bf59057087ed4d97dbf658bc987ffd6c4a85a505798257416461f230be987f4c106609370507857fc117e0b396d6c8258546ca0caf61cc836fda6ca1fd506baafd63a6cb85a50579aa995c4f1a365c2d282c4c15e6aa65693c6f5961002b62542d2828a43c520cb70ba787b3c3f1e0ccd05fc82ce568920be90feaad8950b4a0af35c9c87dd582caf1650fec91cf3e2cb1f515b12a169416260af34a4c8223b82cb1f710b878360cb90e0b853a4390adcec1a1e870ba8836ec161217fb1b66659962cea85a5058982bcd54cac018fd32e169416260af30fa6859d5b309aa658fff879941aba0d570f3b8363c1a3e0adf0aef8777c2fbe0c3f051f82724167285a5058982bcc3e9ad378fa32c5dc43ffe1ed104e885744192e1f37043b879dc19ee09f705fb8203d01620ab7059ca169415e6f3a57bd287f55e522097104258292c3c9617f305058342c2fb6099b05edab0a3ef4b85a50579825c410960a4b0f2585fcc14160d0b0bed8266c17b6ac290fdaa00a3974b85a505798d793e74b0ccd42d26ce962f261fcd0b1987b5c19ee0a4f0f2782a7c19be1fbf043f825fc1afe09c942d282c4c15e60ccd059cb0ca516921fb541dc616963ffe09c96f64beb25dd92d6f9416487ffd6c4af8a505f4857e5254a09ff0aff82fdc2fee08cf0fcf82f7c2fbe0c7f0fbf823fc2e7e1dff6952bca94139aecc93f1e85f9c102e08bb0f5d85b1c2d760ba759a08c4c42eea225af952c2334a14ea558e952c5f65360992a5f8acb72943e6e0b8f0b2782d3c2d9ed448ee52fbb157d92cac95d6ca2b2503929ec97964ac0243c7e0b396964ba324119acf78fc52c7ffdd14ab7255d6c85fdbd14b08010fff828a42c52098f0ba78233c3d9e15cf63a08343c13fa0d390b02832642c0e0907045d87aec2fce176762546dc963ffeb6257762bb89413fe15ff05fb87e7c17be17df063f87dfc2e7e1dff0f97858156b8208cd6f12bb3242d9a1ebf7eac879d412c22ee920919b2f4fe461f3b0b5daa02411761ebb0b038351c3df621e50fffa649414160a4b7f12664962ee21f710fff82d2c2d9608510fa885d443dde0b090b8482024168abef8ff12da05cc9fe0a1eef12df8f43cea7f22f712ec025e2b281c96e64878fcd52db6258f7a85d3410021fff7d6287dcc11e60cf30579830942c4a0d250b9287c95f592eec96b7cb7b25bf8a0a290b1487cdc196e098f05c78593c3c9e0b4f0ba78233c2d9e1ecf0ae789fc45aa217db0fed85fcc1016084b0f0d85a6c15960b395a24bff142c0a09fd064c8581c120e08bb0f5d85f9c2ecec188ffe2f3925cb8a88c8efe2c7ffddd8acfc5796487dfb9f8bb9c56de2bc5657d92b0096564aeb6515929ec90f1fbdbe497ce3a28ede2c7ffc13fe15ff05fb85fdc3f3e0bdf0bef831fc14fe1dff66e08b544ef6eecc90bed87f6c2fe6080b0f0d85a6c159684210fff87b343d7ee5c5a08ba9dc419daf77147b89c773738b1fff48e2827fc2bfe0bf70bfb87e7c17be) (ReplayFast.packedGroup 4 0x9db0aed82f6c2fe6080b05058342c17e6094b044d87c6c13361e4b38cbb2e94c94679cb043a87bb44b5a096cc08ac5dc41726a2150416830b42dae09d7047b82bdc2c9e169f0bdf879fd402a85a50579aa99413921fd50f7685a6c2fe60bf342109c65c3f6a0875385e82ce50c52092ed10ae169413920bf90fffad8950b4a0af35532bd195802a0811044b85a5c14ae1ed705eb820dc2c6e0a01500a87f54167286296d6c87dd41b2e0961726c85e5c1b060b91553296e73402baa6577a0700577ecae4e547f287ffc10aa1fd567f2b83943e5dcfe585f4a27931fcb179359d2a9f9414661fd7059cb0b934fcb87e505f4a8b930fcb08550feaa6f94105e90e4cdf2c7dc50b4a0b130579834e5a7ca090962c274f9785ca1f710bc9aa9942e0a0c8566bc831d50bca5dfd6af2ad894180a3c8d04d7acb94b97dd5e5db1283014791a09af0fec972fb0bcb09a7045d8321d56521f5104d782dbc3fb2b2e4c4f2c7ffd6c4a85a50579aa994186e17f70fcf829fc11fe8b495ae0b6b645dd21f3b0b5d822ec3d760c870f8387d443ffe1eef05ccaeb943fb2aae4dd72c7ffc11b20b995972aab9614de0aa905c882e1412b1b2e5db12a169416260af34a4c68b9610aac4e4e172c5e4c10aac4e50feabd3943c0609030efb8274c3ba69664fa72e169416260af3506ca0ee3c9cb1fff04cba639389cb1fd55c72b8394172db8e58fffb239531cb098f0f27af594119dc8e58fffb83943e5e082f0b97a43961672)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x29211a6487fa3832b1ded0fffaa995692a096506b28255c16ae167704bb82e3c123e0b1f046f8337c3dbe09df05ef87f7c107eea954058830bbd52b85a5058982bcc3bf292950fda827254cf19295c2d282bcc3caa0aeb0f75827ac2fe60a0b0f058252c2fb6099b0eed8a4855851b4958fffb02543c0a0c570b2b87edc18ee1e8f054f8267c2f3e085f062f82155212a0be93e5382725e9a190958fe7b82561a72aa652473702563ffe9f1504ff831fc3efea214cf8ac77b50b4aaa6559d2a4c541a3a1ffd0eeb85f5c3dee15f705a78367c19febfc9500aaa9941392cc290fda821d5c7420b39431482cbb262b1ded05c9a169415e681150b1185d4c146e1ff704298794c13920bf90fea89b543db6) (ReplayFast.packedGroup 1 0x21694199a1ded0fffa1695832a17c90fe4820a4152e1e970b9b822dc151e168f06278293c1a9e1f4f066782b3c17f2e0950487a46541672aa65512c64656164a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 52] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113)) (b1 : f 1 = true) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b52 : f 52 = false) (b71 : f 71 = true) (b72 : f 72 = true) (b76 : f 76 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b113 : f 113 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 25, 52, 65, 73, 97, 104, 143, 145, 152, 181, 193, 205, 207, 227] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 16 ||| 2 ^ 25 ||| 2 ^ 52 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 104 ||| 2 ^ 143 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 227).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h52 : (2 ^ 52 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h104 : (2 ^ 104 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h16, h25, h52, h65, h73, h97, h104, h143, h145, h152, h181, h193, h205, h207, h227]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b71 : CertH5.Sinz.extAssign p w 71 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b8 b12 b26 b32 b36 b48 b52 b71 b72 b76 b90 b96 b102 b103 b113
