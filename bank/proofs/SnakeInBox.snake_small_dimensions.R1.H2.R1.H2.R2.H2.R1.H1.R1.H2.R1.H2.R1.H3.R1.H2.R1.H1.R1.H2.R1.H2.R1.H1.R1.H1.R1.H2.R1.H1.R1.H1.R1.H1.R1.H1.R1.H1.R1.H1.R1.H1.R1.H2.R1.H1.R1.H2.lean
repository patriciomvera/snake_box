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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 25840603750407) (leaf 43432789794823))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 120900256599710839184916616)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46731190509573)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122109329903209914249134212))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 13745439023113) (leaf 31337759285257)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 10671579275)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 24741763391493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 126945623549545180858433668) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 128104447402121)) (.fork (leaf 128105521160357) (.fork (leaf 128104447385737) (leaf 128104984289417)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 106114751766673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 103915996995749)) (.fork (leaf 103915996995733) (.fork (leaf 134702859460787) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 135802505322663)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120453701)))))) (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 44535120437257)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147973) (.fork (leaf 128106595147913) (leaf 128107668906121))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 129206509478091) (leaf 1679437))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 130305886871749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 130305886871693) (.fork (leaf 130306155323589) (leaf 130305886822541)))) (.fork (.fork (leaf 130306960629901) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 131406606491847))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 1712209) (.fork (leaf 53331750412361) (leaf 53331750395977)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327672045589))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 134704470204565)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 52232641470487)))) (.fork (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 65427317907479))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 135804250415255)))) (.fork (.fork (leaf 135804116164807) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417)))) (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762026697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397308512430458568856)) (.fork (leaf 142662397308512430458470552) (.fork (leaf 142662397308512430324252824) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))) (.fork (leaf 70925010280529) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))))) (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273))) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016382146554406048989228) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 66528306045013) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)))))) (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213253971786519461942))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4342037)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389)))))) (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4292925)) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4276597) (.fork (leaf 4358517) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4424073) (leaf 4473225)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4522399))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4555183))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (leaf 4506063)) (.fork (leaf 4538831) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4522457))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4522495)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 14227767331)))))) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 11274772520))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 116559775957036) (leaf 117659287601196)))))) (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 14698266670)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 14698332214)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17349ea4c2b0c7b112d49855d8231a6a931575045a495263b063d089ca4c2aec144d2949866287fc2629315c7069d8219c2c2e25011fe8499263fe23a49858b87aec15f5324985c1834ca44930d3b04c34f1262e761e469624c242c2e9534498400824841a4215b89424c314c3f2617930b318ed025f1309a9048f4de2677120c5293c4c326411b13b898fb982bcc2a99338985ed8fd42471334710f034f626100217a10f6c4d62611da0bb492c4c7b947e613989869d8219a5313212112804c62612462189861385cec15cd2e8986998230c2c452689909087f9a7513090b0aed8fd426513090b0f25876c27913084906a287b4a69131fb10624829242f4928899fa88307261131fb10b8482a242f492f09862987e4c2f262821053187dcc14ce3d0986998b426117609169a84c558c3f2525098ba5823c272131fb1062982cb43e5a0b0c9f04c5ec42e961ecb1178823c274131e0b0b858242c3e16166b05ed897c268131d690b09875e270131783042c4a026164a090b0b35480261302090b0f054bfc619860b43057449fc63da62b210b4d4afc614561e2b048587c2c2bb6096b12f8cfd44164939f18fff85edc17fa0c0e90f8c22ec14cd3ef18b478784c189d36f18670823024de31f29056e4ebc61616094a9578c301c2d763d509178c2db410913cf184b082d84130134f18f8587aaa49e3081d05b68f5c251e30c5304338299c7d820d3b045d87f9c122e17930fc98204c6c813d71860e8ed841039357194108788a4ae31613056e4e5c63fc609f294b8c339c2dce0d3b045d8585c182e32209338c248c74e31e2304c18ce0264e31fb1062985cb43e5a154c9a38c2aec142d24718fc985ae450e308170b9d8311a40e317b1042983214150a3a6093d8c34ec152d3bb18fe485e6257630b6304394cec6190a0b2491d8c2c2c11553db18bd88214c2c0a1e0505924e6c618a609830ec182b741a6608ed1d184dac610da08729358c214c15660cb30bcc4cac62b8e17c7069d82aec2c2e0a1719104e2c6100209e10570823024163096b05924fcc63e2a08d49798c788c18ea27319f188339a766317b10429876242eda1db10f698ac843c9525318b9e82b72726317b118188214a62630a6d059a484c62e760c869f18c34ec3c4d2e3196d089d442e312631854a82b727463091305a1827ca646316850b59488c6143a0a650f7a4b0c610020ad50b9a829842c4208c09818c5ab43d5a3a609fe8c571c178e37d1869d822ec2c2e16e71ce84cf463daa30611ee8c2f9411812dd184858792a6ba3093104c0497462da20bb09ce8c248c47021e2298e8cb6842e322cd11268859f415aa1f3d056e4ab4611921691052848b463b9a1ee50f6a4b3462e320c751268c2004112a0c951868c2b74115208c09fa8c214c3be60bf30f6949d4610020b2906948cd4615ba0b6904604f54610022da10b8c855a472a3172904604a546100215e10b70823027ca31fcd15b04b9462dd615549b28c287410a6171d0f8e87b4a64a30a1d0fff87e9410ca0cd70b6b82ddc3eee178f044f82b7c13be15df0bef820fc187e17491f708ec4459220c1d040e8ea442caa3191867587bac12160c8b0ba58752c77c13a918f7c857e4185e0bfd0f1f4f246712208009648c266c3e1616eb0b2a4e24679021e670f5d8278415c216bb04604dc4612760d3b0bdd4ec46100216390b2a833ac2dd61eeb048587c2c1916174b04cd8752c183a081d1df087be42bf20c2f0f1f87b8419c2160b0460824ec3e7616bb069d822ec3d760ce7048b8799c43c13be18bd882ec43b6216091ef0c762411e12de18bd88214c16da1d6d14f0c23c43b5a1ed290f0c5dd473013ee18429877cc17e61ed30aed8242c19d616549170c24ec3e7616bb069d822ec3d760ce7048b8799c73013f618604823c25ec30afd05be82b724ec32a0104604ed863ada3e6095b0c5aec4e02093b0f9d834ec11761fe7048b8c88252c30d3b0bbd4c5862ada096d1f30c5ec410a615ad04d68e98611e21ed3066585a2c3fb53c618429827e466421e931c30c7ccc50c316730f694c1862daa1ed50f4a8a8825f430c0706738248c3c462da10b8c834f42cfa0adc96d0c28e4163135a1869d8339a4b430ce70b73834ec117608670b0b8305c678136a18bd88214c19d616eb048587c2c2e9615db04cd8dc84183a081d1850c7ab42d5a3f21847885db43da537218bd887524169208f09590c242c2bb5332184fc8295413262d218f758d48619161eda9290c786c16161e9a9490c2c2c3c353121845d823ea42430d3b0b0b4f88619da09489710c298c10e536218fc985e4c3cc633409510c779415b93221862987e4c2f260a630f318908664820d329c10c8f0418a528218fc985e4c3cc621409fe0c2c945f831e4504784df063fe208c1047d822ec3e7533c196a08314a47830ce70b73834ec11761617060b8a7063f26179305318ed027d830c5304338299c1a7608bb067387f9c122e0c230fc985e4c14c625409c60c314c19ce16e7069d822ec10ce1617060b8f9027683081306994ad0614261d7c99a0c284c15b9234184c182b727a830c99056c4b5062f26394112a0c7dcc1a6539418fc985e4c18c62141853e82b727c831f9313208d90613660d329320c7e4c2f261e3d1920c7f8c15b922418bbd823ec1a7608bb06738299c430209229820c25b43da520418bd28fe063b0a0d3297c0c2c2c3c360a0c93c0c7bb418e93b81864c8560c15b933818ba182b7247030c5304c18760c410135818f3d831424b031675055a4e606124621810f114c606157617c690c0c5d0c18a60add0f418230c1a653a8184618aa063b060d329940c7d0c15b922818eec8bc02790316fd0bbe82b7269030c5304918788c2b060b831040c2b7416860d329780c3114135215589380c7aec3ccd3b018bd88227c2b3e0981047885c2c6a031f0b04654940618a6080b0505834ca62030c530bc285c941a660cc30f6c4980611821e671500c7aec2d7532018bd88214c3c16170b048587c2c3f5608cb0f428254c11e1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c11b8882f8274ab0cd104784a9563cea2418992ac21ec2cf60d3b055d8585c118e32a49c2ac5ec410a60be91b4a858ac3c56092b047882c2c3e160c8b0435825ac13361d4b0592876c43d0a1d89055987fb27d2b1dd905ec85aba6d2b17b105f4878ac12561f0b0645825ac3a960b25050482ec2712b17b105ec82fa42c561e2b049582c2c3e160c8b0b8d825ac13361d4b0592876c441520a850ec4820743fda1e7505d64b85610021e27043382b743cca09650bba85ed2782b17b1050e88d6412161e0b0ba5858ec130208f1066882ec42a961d4b1c5c87c2c191609bd0b5e8266c12561fed05f4876b43b8a1d731b284bb9613020b150aaa825543cea16e49972cf4e4100122e5860182b7459cb39890bb34d3963ffe28e504c2879ba51cb17b10fd88314c17b20be911ac878ac1256090b0ac2876143e160c8b0f0585d2c14d61ff10699825ac3a961e89063982c9417621db1047882d1478cb0cd10f188260268cb090b1232c792c176138658bba82b0c2c463ba90f6c4fe966f4a080097d2c7a442cb137a5841882e843b620be10f258330440113da5840087ec43f820a9105f087fc42f420cc5188085e925d4b0a99062c4da963fe20d33040982bb413e532a5928085e92454b0a87045d8291a594b0aeb0f75827ac16160c8b0b4582f2c3a960d2b1aac4dc962f620a1d04298b6143baa38c511e287a4c13262d390ade826f43dc60abd06718e2e417621db111ac879446572090b0f05857ac3fd6089b0aed82604194237c50f388254c708937c58429827546ca225810f9988ee2478b0adb0f6d8276c16160c8b0b4582f2c16d6092b0f7582d2c6d8b3cc505d849b161a76087a9d62c596410a232c5864388b162e760c7a9e62c287443f209550ede89562718b17b1042987dc43cee16710ab88554c2ea63845066d82b6c2db61edb04ed8242c16161f0b064585a2c11360b6b0b8d8266c3dd60b4b05d687fb47df20bb10fb6887e4122a09549c22c28743d2609930ade826f410c638b90bad82ec42d1632b90625827427b0b090b0ecd4b6163ffe1fcf0b97832bc105e1f2f0697858bc10ae092f05db85d24450a1e751fcc48a162f621fb10629833d46df20cdb056d85b6c3db609db048582c2c3e160c8b0b4585d2c16d6171b04cd87bac16960bb10ed8887e412aa09151d0c878bc19a208f10f448762414621fed0be782eb4166635f90589834cc2c2e0b17069d87aec108e1767057d8300c3fe2163d061e8bd626bf337b912ec830f41a7617670601487e63b8216e49f7cc59d42c2a15549b7cc287410a61e9304c98238c137a1ee304f18338c134623790b3a8555419d616eb048587c2c2bb6099b0f6987ccc1839237992bc8dee412160b3310ac495e63c16089b0aed85ec4143a08530afc87a4c132608e30ade826f43dc609e306718268c3da60b330f998dee4717223b90f2882ec26f73172f041785f3c2c5e2bd90f1748ee671720bb10ed88cae413020c310fb687fb43d36099b058587c2c16d616eb155cc5b9412a932b98ae0877043bd20955069585a2c13d538b984a58752c16160c8b05e5824ac3dd60be90ef48255417b20bc10f144f4e62f4208e8969cc5ec4143a1f0105008340412e217490afc87a4c137a1ee304f18c0e412aa16e50eb582dac12160b0b05258252c77b13039867587bac12160c8b05258752c77b30b310ed84af664bb20d3b0bb38300c2c7a083d136c4976618a61617054b894041a6608c304768231413e526d98fd88211c19ce27590f0b82c5c2e761ebb0afd82bec5eb21ff10f9887d147c412f598ac282f442b7127598629894045d112b598aed8cd66121623598f258772c1456355985d88956617d21de90ae082f643c5121598aad8218a7cb33be1040e4b9663d260993132cc338c74b31da30f694a96610ce3259869d8896610f60c509e2cc940473012c5984338799c1a761ebb15784a16618a60b030b818288a7f3317b1050e857e44c3215550eaa826f43eca1e931d0c8276c3ca239998b4582d2c17613199840087b846de13e9986038581c1a7608bb04338585c2dce250110f04f2662b5a09ad1a4cc5ec410a6174b0aed8fc82613316b30f6948266122a15549f8cc214c3b36179b048587c2c2d360bdb188c48c6610a60ceb0b758242c3e1615db04cd8c466183a081d04d68c1025c330c1d18b0820724c332e6904294e866143a0b1504de8260478331e930f058242c19b524198aaa87554162a1f6504c0480662eca1d549ff4c5d9462d12fe986338299c2e7608bb0ac385c1c4a5123e98629878f413661f629af4c785c122e0d170b9d822ec15761587053387c1c77020ad89d74c5ec410a61d9b0bcd8242c3e16169b046582f6c51d30c1d040e856b4135a3f2097b4c792c19d6169b0ed88595449e20c1d040e8268477c217150fa582c2c11d53169842985fcc3aaa2e69867585bac3dd6090b0f858322c2bb6099b0f6d83074103a1e9304d68a18260d33989056e481a611e21e890ff84bea611da09f29bd4c27cc12f20ce89dd4c892419cd2ba98b0b8245c1a7608bb06738299c65021e229cd4cb4244a0129a985e282094124a3f511d048576c3fb6090b0b458792c45530ccb10544f2a62d36099b048587c2c3c16174b0aa5882a62f620bb10ed882b442da230289d94c219c14ce0d3b045d87f9c122e28489a94c78f415b9252984008314c2f423d89056c82b1464920c989b14c5a9c1a761fe69d14c764418623e089914c23c43da61e8506a282c9268532c490515490a612921ff09c14c30147ca229509814c2604186208f09fe4c7a8417d12fc98518876c26f930d19066c824a419312bc98fbd833ec2e760abb0ac387c1c7a8125c99324834ca73931745066288722639315871ec4487263fe2093905e885ae26d9317a10ebe49b26143a16c914644ab2613a20bb09964c344c15b922c98f8585b6a79930c5305d9826cc161924c98acd85a2c2ad528c9850e82b243dd2170e9fa4c2b0c2aea0a229ba4c561c2e761e169da4c34cc15ba21f1048b48d266312) (ReplayFast.packedGroup 6 0x80d0ff6825543b12098d0fb64980e3c16174b10548752c1916092b0bf482fa43f921ea904c0856a417520aef050f8dff62e8a386493fec7c7451793bfd850e8767c14be3db10b35825ac6bfb090b0f858766c3c5616db10fec2e747dfb36bd05f44bbf6143a161d0f0e8247449fa277d054f8f6c417463ded04b5493f62f6208530496834b41a7e1fed05d18f7b41335277d850e8214c40fa17af1db6820a42cea17e91e0e828ac12560d2b0ed88242c1916168b0fb58576c3db609eb0f498264c2b461ddd0f698255415c6307d84d085c5240fb0ba304c98bef619b609db048585a2c3c16174b162e48ef6517a21bd04858782c2e9620a905a58d8f4756921bd850e8336c46b236bd8ade87a4a4d7b17b1050e8214c125a0d2d0bdf879fc697b1fed05ce8f6142d3528bd850e8d4f412161e4b066d8cfd4173a179b0fcd87c2c2d1608cb0545882a26a7b0a1d0f0585d2c3b3620a905ce82d2c67ea363d8b458276a4c7b089b064d8242c16161e4b068587d2c4151343d8aba8230c1045383d850e82b242d921e8f05278553c199e09cf0fc7877a414561e2b04958242c3e160c8b04cd8752c3db60bb104c982b443b461ff51d6ecd2643fd92add840087ec410a20c510b4882e84485124dd84c087f242b820a6f04b78ca343add2f5d8bd882874150216810f28877dc141e1fb705db8343c17621e4b05a58f0741216168b04148766c13b63ab505ce4a976144615b51fce4897668ba17b09e2ec2b4417612c5d85a5882a268bb174b17e08e17610a615db0b1d881763ae61ed29fcec7ec413da0d350b9a8322414d92b9d8b9e85aa2673b1f0b0b8548e762f620853048285664135d259d84b68d942733b09630b5c4a6764e3a1fb098cec2b0c15b1219d8ba18584c3af92e9d84b687fb26d3b1ef90afc82aba753b17b10ec4876c4453b0b4b0b458276c1325349d8fd8834d42e6a0c89148e4c27656aa0c50904ec2b0c2db13f1d8400828842c4209b8938ec7f443e1208891aa44cc7618a60ca30f5185ae25a3b16b9055c823442f92321c948ec314c13da15b305364f876100209650b1f8adb44692298904134c876783a0bb0910ec234417613c1d8ea58322c125617e8920ec2aa42cb1381d85d087de2503b17d104604c07618a608c30ba18ed225fdb1e91067a89fb65eda09229df6c2964641a092299f6c585c1a6523ed9876824e27bdb1f0b16f6c5b6c132535ed98c6834ca4bdb08010b32825942f06344c90f6c7ec418a61e91067a8248c19ce0ae7069d85cec2ef60c2715aa82cb4115a1f349476c7d84130130ed8fa287fc241db16f30bd24fdb66a42092a97b6c21446edb09e70f5d879ea76db174914b64adb61002166504b285cd27adb0bad060e4b5b67e920a989ab6c7ec417e2322c9cb6c31ec14a1296d850e8214c11c23e6d9d9a8b9b649ea094b0aa58752c16960b0b0f858322c2d161d5b04cd87bac13b60c1d0eaa8264c3e661ddd043149eb63d2208509dd6c55d42e860a2299d6c33d43d221f349ed6c7a4414b12dad86298cd34729a16a5115682d7416060883049b87fdc1252085904438e434190d22ad8bc18e2b4193e1edf0b1f8fcb2715b372d059f85a7c197e3f2d84948c7344a01372d8fd88314c6c5a1f05046b875dc12be0929042c8221c190e0d3b0b9d824ec10ce0a071d164d8b6645a092915164e8b663322e309516c80b45b99322d840087ec42c221e110bf8832dc14b2250110908221a405b08010fd8875442ea21df104878940419721617069d8211a5b9b0c5310e68328c3d4629cd9a8682ae2639b304d0b0b48736409a0d3b049d833d46332171905038581c431a173b045d8321c2dce16590511826443e863f8c9fa6c585c122e0d3b045d8301c3e763e0c99a6c2004139215c90ee4834642f063c4c9ca6c5e0c130a0929132682b9c2e760c87161a499362aea09229d26c32e42f4a08c5049c489364f620ce69e26c2614509a0a069a26c33d43d2223489c26c2b9c509b2131042c4c1361a76204d84438b0d27f1b0801049d8219c11820add0bf285d8c117a15670b9d8281c1a3217a10b8c4a6362fca0d3498c6c5eb45761218d86038281c1a76173b06838321c153208589946c287417621e4b0ea582d2c12160c8b0b458766c3dd609db05ce85554137a1e929d86c219c3cce0d3b0f5d8301c2d763e0c9a86c211c188e390d869d85cec12760a071f06cc6642e312e0d8bd882ec43b620cd104c4823c2641b2131057348836766a2eb50ed84b036183a081d170c8f26412162f689806c30746bea081c9ffac792c3ad6169b05d885b9457eb17f5060e4cfd6143a0853059185c8c2d2535f58f5685ab4693139f58b048274253eb0b0b05b54c7d619ce0ae70b73834ec2e7608bb05c38311c182e16b90ec98584c127134f59dba82b7249eb30f51c7ac5554636a1d54987ac33ac2dd6090b0f8585d2c13362cd49dbac219c14ce0d3b045d8339c122e25010b11495d62c8e1df90fbc4a5d62f620a1d05ce8766c1736179b0fcd8242c16161f0b0b458792c3ad60ceb04758232c15160bb10ed8882a445aa1e750b3a887e412aa09a104c085c5419a235b58b18823c24b6b0a1d0eef828fc173931b585d8876c43b822eb584d0826026d6b16231ad089762756b0a1d0f49856f4137a38b89e5ac79d4766a2a55125ac33ac2dd61eeb048587c2c1916174b04cd8752c59a93b358f0585c2c12161f0b046588b525a6b1e4b0eb5833ac2d360bb10eaa830742fea21f8971ac2e9456aa177b069d8339c19ea178305618588a586b1e910bc185962486b1e910bc18eb12506b30d5181ac5a4419222dd5069d821ec73aa0c510652894045caa37491ec44b7563f62177b14a48dd5273ab0801043d8339c18a21e230b118b954107a17a1056e8d7a45fd122d58f2585a6c59ab3e59060e4d3562f620bd91b4a8e25411e130d585618214410f60d3b1baac341c130e0c990b6c4ad563f621f49046487fc27aab177b067d834ec157608870f8382a6414b1215590548bb927cab33590ba54b9561002))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b0b458792c3e560ccb05d88fd842f312f9b850e8214c3e6615a31a5e4ae6e2f620cdb04ed8242c2d161e0b0ba582d2c11e20bb10ed88fa6e19a235d0974dc287410a60a2b04958242c19161d9b0aed87b6c3da609930f498568c61371ee305ce4826e10a61ed30aed8242c2ab60cdb158dc218c1325331b8429828ac2c56092b048582c2c191615db045587b6c3da62e1b85cc85ccc1325261b8bf4820a4143a17e905f487f243b5215a911f54906e2e161e2b0bcd85fa410523dea9ff5c28742fd20be90fe4820a42f520ba911f5c908c17393deb850e8950c173935eb85fd8211c2d5215b894f5c287410a61fff10f98928c6be63a6b056487b243b2e1e011364828ac2c561e2b04958242c16161f0b06458576c3b1608ab0b2d825ac13361edb0f498264c3b461ed30f39859cc164a1fed064282ab415061f110ecc4e9ae2f620a1d15d585a043ca2246504858766c173a276305f4856f44b161e9297d5c7c44173137ab850e85a6c6bfa099a95d5c287410a63e8b04328319414ca0cd70b808227473161da315a58ff2c5a5628ab0ff685a6c1336090b0f858576c2db61ed31c55c79cc3d2528ab8bd88214c2ae61ed30aed87f6c1216168b0b0d8332c141a3d2b8568823c25a5708531e1587fb46c561e930b3987b4c40e228090aed4d8ae19b616db048587c2c6932096b19d84f0ae2f62169b0acd8242c2d16174b0ab5880ae676208f09fe5c5ec410a608711fa58c32c12161fcb05558576c69321ed30ff68266c2b361f0b0b458552c3c5616db0ab585fa417d21e930592829cc2dc61e990ed8829a4131217589865c5a6c76621fec9fa5c5ec410a61f8906a289fc43fd92b4b842987ab43fea394b0f698d1942bb5254b8f22829a2729717b104298962c3d261e73053985b8c649608f11a3285d2a64973c4b162582fa27897384b190e4b12e12560c8b0ea582ec2709734650fe582aac14d22b8b0592825ac3e16154b05d84ae2e2f621e990bac826245b171db11ac5cc62c3a95258b9ccc8276a731709930f6d8c62e19161eeb04aa4fa2e2f620a1d042987ffc7fe6276305f48f58c2b7a17a90f5e876a43f521fe10608825c43d260cdb056d85b6c13b6090b058587c2c2d160a4b05358576c2c7608ab0b2d825ac13360b4b1a058294c60160aad054182e64138a200b0eb94d02e10a61ed305a282a141649300b8ff68802e12da3bd89ff9c2874173a1d9b04858792c19b60993157187fd417612df38bac829a26be70a1d04ce856742e6e0a0f13fe487ce75a626f30b9b8283c46a526f38bd88287456e61e510aa88580459660adb0f6d82c2c19160bcb0f0d824ac2fd23cb30f0685f743c512b738bd88287410a624b30640828041a020a7116598336c15b616db0f6d8276c12160b0b0f858322c2d161fcb060d8766c2bb60bcb04358786c12d6099b049582d2c2fd20be91e598c6cc2d5a1ed311598d6ce3d0a0b2504a28591414d131b3850e87fb465660b9d0bee830343dea1e8d0ed84cace143a22b38b0e878a279670ba30f144b2ce13260ba31a49492ce143a31931d998242c14560cdb05f487a4c2b7a3be29d99c214c3c16174b060d8576c4fa6293304c98db4c74b12933856d85b6c3db60b0b0f858322c3c36099b049587fb42fd20be91c19826043f5227e29c19c214c2b820bc10506824343dea1da3182049f4e2f6208530f5685ab411e21ed306a28db4c15b616db058587c2c10d6096b0f4282c926da71e9306718ef8a75a70853066789b241456162b0f15824ac12160b0b0f858322c2bb6086b04b58266c3db61e9304c98768c64252353850e8c64c7fc61f1d13b185fa417d215bd0fd487af43d260cdb056d85b6c12160b0b0f858782c2e960c1b0aed8786c133609810ae082f0447261fed0506824343dea1da312ce48e4e2f621ead0b568d7d411e2365106a28e17263270a1d041f824041a3a3493056d87b6c16160c8b05e5824ac59271e290bf44d24e10a61e9304c98768c4a261e290bf4828ac2c561e2b048582c2c3e1615db0435825ac133632129289c214c3b960bcb0be58242c16161f0b0aed879ac3d360c6b1909c7b4c3ce61673059287fb43d5a1e849c09c5f741852301384aa8568413013fe3850e89f8c123a28bc93f1cbef477c717b1050e8214c13262ae305d18768c3d5a0b9d0ecd85e6c12161f0b0fd5859ac11960bdb19144ab8e143a08530f498264c17461da305ce8766c2f36090b0f8585a6c17b628610ff649d8e1256396306458768c3db609929eb1c287417d225430ade8f06272c708530515824ac12160c8b0aed87b6c3da60ce30f494a98e3c2a15549931c7e2411e122638fe482c4468c52c638461827ca68c717e90ecc88ec42c5528638bbd8d68411f60afb045d87aec14ce0b1718d14ae8e162e39d099d1c34ec2c2e21e09ed1c5cec15ce16229ad1c2ab43cea0c1c9cd1c5e941a760b4698d1cf20473a121a398908299a7d470c910b9d82cec118126a3850e828ac1256090b06458766c3db633f505ce4928e174608291451c264c7eda17e89051c5ec4143a085315a18242c3c960a2b0b3588d643b620bb112a1856f43d7a0ad1068585c2c16161f0b0f1d8232c17b608f10ac487624164a1d731a11c2a143da524238fcd826042d160a8a9811c2874437a090b0f0585d2c41521d4b05a58322c2d16092b04ed8fbf26b872143055f875bc16fe155f05ff85bfc2c7238c3041485fa455870a2b04958242c19161e0b0ba58930e3a9620a89c61ca5d45686090b11ac87aa43b5217a90ef78dff4163d2b438f0585d2c41521d4b0645824ac4a8717e905f487f243f52098090a1c5ec4143a0853177e8eff45086092d069689af43fda099b0f85878ac2db63efc9421c28746906173f045f85ebc52ea21bd04858782c75061fc90bf48f07412560d2b05d88322c2d161dc10f6d827ac3d26268384de82552750709810fd48b29417d22ee514fa858aa690717b10429898f4795223bd05a9829bc2c72260304858792c19d60cdb169a876c417621e9304c9859d43fea) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8b0b4582dac3db609eb04c98cddc3aa9298f98c885552631f330f0ba587d2c1196090b058587c2c3c961d6b067585a6c1936170b04c087be417621db10618824c413421f6d0b2a85fb4561f17f50b724cc3e6fee09810f058342c12160b0b0f2587cac19d60b1b0b4d823ac741d360f86838321c5d493a0f8bd887be4766a0bb10ed88209446ee08f10b18876242e2a17ed0b2a85fd4175937f7840085c8411820c910f7c8d5dc3c961d4b04858322c15561eeb0aaa856842d420b59057782b0c3c460ce704f3834ec3d76177b0f3d893de56aa08509c7bc26043c16090b0eb5833ac2d360cdb0eaa830741326337785fa85b9246ef17b1060482e6468ed35778bd882ec43b620c310f18824c411e20a1f0f5f82b4460ee173e953bc7be4176215c10f608766468ef39870537491de13f21d5505e085fa260ef0bcd1fdb481de188a31da9fdbc5fe4612d2fb7979b8e6dc676e174b16db8d0da676f30b71d5b8576c5b6f1f650485833ac3aa939b7850e85a6c1336090b0f858782c2dd626b7952a88c1a756f30b70aed82f6c12161f0b0515875ac19d6170b199b82602616f17b104298fd4451d12f378bcd8eba44e6f1f0b19c44ecde2f6230a104294ccde2f620a1d0429875542aaa0b150ad082fa42bd216250bee82074183a0b9d0bcd8eba43e1616e505ed8c282586f176d04784d0de143a174b04658242c3e160a2b067585c2c2f3609810eaa85554162a15a115cb4f75e42ae3057196b8875c61ae174b176b8232a43af15db05ed8bb5e12161f0b067585c2c54c60980996bcad5c61ae15db05ed8242c3e160ceb0bcd8fd5a61af3f511bab830727eaf3b570572875526eaf3f5116f08207276af2f07050e4ad5e143a174b04658242c3e160ceb0bcd875547df20ae505ce4855e143a169b04cd8242c3e161e0b0ecd85bac3aaa15551f7c8785448af0b9d05728260250af1e39063c4c15e2f6208530496834b42fd9379785e087c2c2dd61d5495cbc2e742fba15e891cbc5ec410a60a050b0287814120a1f570f3b855dc3d1e171f04cf8767c173e0a5f0b2f859c42ae215530ba9877543df23716944bc7f242b31309790ed8c5ec3c4639071ce84dc5e139a2317198b4ec5e2d7627011b7d4cc5e2f2a3116918bc5fcc164a096b0f85878ac2db62c870bf44c45e2abe160b04028ae9c72ce2216930bc55543aaa15a1067282602442f1fff1f7385fa417d233e704858562c3c961dcb0f958296c17620a830b688beac3c5133e7850e8782c3b360b9d0fd4876f4130216d106728879e6b160bb09f73c28743ffe0a2b04958242c19161e0b05558766c18b6095b0fad8752c4ff6318705ce876c4176216750b68826043f520ca104d0878c42ab21de306a182ef272cf0a1d0b0e8239440ce0a2b0495834ac12160c8b0b458782c3ed61d4b04f5825543aaa16750ed889fec60f920678bf4820a4135e08391cc349e9e2b421ea116c54ae9e143a3947053a859d42c7234270b0e85b745b0e1fff0515858ac1256090b05858322c17160aab04ad8212c11561d4b0f21876c417622f2705b78ec1c764d2f278eac85d643d420b909d93caea415861e23067385b9c3dce09e7069d822ec15761ebb0bbd8261c3f7608c70f3d8c27456aa085106888f694133209ae9a13c28743ffe36c70515858ac12560d2b048582c2c1916168b0f058766c11560b6b0b2d8752c13d60b9d054182ec45dca15c11cc388e726d8f0a1d0bf482fa43d5227470f0582a2c1216168b0f25875ac19d61f9b05d882e7443f21dbd04aa49d1e4a8e1d9b04858792c468f1db105d887a842b82098092a3ca11c143939478b1c8ae1c748e090b0f058c61c17d21ea916234e91e3c961d6b067582ec443f21d549623c28746e0e090b0ecd8a11e173a3deb0bd4876a4135e0bef05b785e0c6ff92b879d438242c3c16318716c3c5fa4105209af1cc3c5e0c530f21ed17f64c61e12560d2b064585a2c3a9609eb1c7a4ea1e143a0a2b067588a1e2fd217dd0eaa4b21e143a3bfd05ee8264a710f0bcd1c108a3c46c4233a30ff34bc1e7df20b9c9b83c792c19d638f49d83c570413a12b07855683032660f20991183c806417393d0798bd8876c3c4634811c83c9a245e11290794318c41e613a087b0f3d834ec3d7608670b0b8279c73a1320786738279c1a761ebb0bbd879ec613938078bd88782c2e16090b0f858792c119623fa93fdc2ec43b6216d11ae84cfee1a620c7891fdc2ec43b6216311e954d7ee12621631141d4e7ee16121fd094fdc314c2cc61593069982d0c3af936fb849d87cec1a7608bb06738245c73a13cfb91ed8b68259f708671a7dc34ec49f70ce71c7dc788c77b60922987dc200419ce16e7069d822ec1276086705e387b542daa09e50af282b743d2a08c09cbdc788c7502092298bdcb6ec18a5217b963d8248c19ce16e712d0834ec11763b750b0b8305c55752c7b9c608260c3b06301d0f114a1ee2a9e0ccf15f889b227f77090b05d54beee3c460923053e8d4a27777080116d085c642e520a6104604b6ee10ce0a67069d822ec19ce1fe7048b8faee3c4609230fc985e4c13662540955dc314c3f263f3b0bc94f2ee2b8e1fe70f6a85b543f261793059e879f415b93f3b84b18598c4841373b9c148f4ec1a7608671958880ea4677090b05554f4ee10020c070ae382c643daa16d505308f7424277093b0b5d834ec3d761e6717d04e8ee43b61e23178487f9c1a7608670b0b8e6024877086705e3880ea50773a5504c04c0ee2c621db0901dccf4410013fdb8ab6821325fb708671bedc34ec3fce35089dedc760c1306301c99edc2c6447b717191eedc20042e521f2919a84976e19ce39db869d85dec56a931db84d48756243b738c114b88968476e936db8b0b8245c1a7608bb06738299c79b7234104914b36e2f621fe1060882e6271b708530f3582b6c71560b249fadc20a42fd12f5b8bd88287410a61fe106088795c66360be90bf4876a410520b9d0ecd8242c3e560cdb170d4b96e2f620a1d042987b4c413615db0fed82f743dba) (ReplayFast.packedGroup 6 0xa0f3b1059a866b661ed2a350cd68c155a0b6517c087a6a95430a1d04298deac183a081d04d68fe64173a1d9b0bcd8242c3e160cdb05ed8a1843d2568a1850e875542aaa16e50eb582dac12160b0b0ecd858ac173a1dbd05f459c86143a4d210f858266c183a652104c987b6c1916092b0f7588a1aba430a2b06758a17a9a430a1d0f1585bac450d6521850e8214c3bba1f330eaa82eb415d60b0b0b8d584863d36099b058587c2c16d616eb34605d886143a1ef905d88792c3a96090b06458766c12561eeb0bf482fa43aaa15550bee8be7a98430a1d32e08219418ca089f066f82b7c13be15df041f830fc2caa0ceb0b7587bac12161f0b064585d2c2bb6099b0f6d8fd44183a081d1e308da8471be1e3f0bba82d7c3ebe16393b40823e4632165c1a4608293c2a9e0ccf0f7c927064d920a2b0f15824ac12161f0b064585d2c2bb6099b0ea58fd4459a946c184e785fcc13f229eb1364828ac2c561e2b06958242c16161f0b0b4585d2c2bb60b6b04cd827ac616e68c18b7287552918340c10691825fc19fe3bdea060c287410a62a3f059185c8c3e4608a30fa98234c116e1e0f0f2f855fc15fe091d0f8e8594c3aa668810f7c8ecd42c72794105ff9150699027a80bca0d8904a28209812b8095a043b7d51418fff833441762094b0aa582c2c3e1608ab0b2d8266c183a15ad0541833d47b5e096f0fe48f97ac483738104c08dbfc117e08052420833d4ed021dbf34208242c19d66000b420d7c042f6148418bd8972043eca08bf2bc08242c2e96091b04788fbfcee0157818f25833ac2d361db10b2a820742b1a7700b9c0c3004ae0208050edf858e4eb025c811c43822faeb0317b1067a8ec5ced0208bf1e5483074103a31912f408242c2e9632631cdf57a063c963ff52740c88342ca9768185e68c25aad034701045f91a06100a3886bd40c264c4d460cdb0f6d8242c19161e0b0f75891dc13015c819ad18948443dd4c8184c989a8c17d21edb0ad08322c3dd61554b440c5fcc178a08250b1282ffc2c721dd5398057c062e96091b1f7f823c2ee0338870edf55c06dc020931194451c06617e0ad10f0d8ebc417614b01845d8305ae60315751d8b8acfc5dfe08bf23009d4045bfe1dbeba80c5ec4dc02090b0f25875ac1636169b05d8876c42dca16550ac685fb4bc03160905d65b8063c16091b04c0824c41a2a0c4ca300c5ec43ffe2dff0edf980041216174b05d58246c4bfe08f1066882ec412960b0b04558596c1506700105888e61c12dd70019ed78eec412dd60018f25875ac1636169b05d8876c443f20cd10b2a82eb42b1a17ec96ffc2f34100a309692ffcfbfc3b7e3077048f828c418f13eff8b188ff6a5dff22ff1b7fc33944dff16d105d88783465ff292104a548bfe2f621fb11e54898f4737e090b0f258586c3b620bb1185f82344577e0981068585c2c700e0b0b0f85823ac103608cb0ef5823c413aa1e8904c4876242fda0cad0bfa859542e2a16b50b218788c19ce0ae7069d85cec2ef61efb15aa8defe3fe216910ac285a22577f09a10498830c42caa17f50bf6832d43ed939bf840085ec43ffe1e0b0ba582aac12b60981105485c84129608c105858786c617e08f11d148790c7e7d30bf8f5682b442c193f3f8f448bbbc13de15a90ac887d62567f0ceb0f758242c19161e0b0ba58752c100a17b11054876c4176208bf184b82f346bf61dbe951fc5dd4683e251f1def4f0fe3f262fbb0bc94d0fe178a08251fa88afc42bb60bdb048587c2c19d6179b142f4ef7e3df226de95efc33943aa933df8f0585c2c12161f0b0b4d8977e17b639df860e8ecdc103931df8aed8266c5dbd3edf85ed8bb7e183a38df040e49b7e7e3e265f1faf88e7c12160a2b06758de7c50bd24df9f2f82eb271bf17b10429825b42ada29e09fafcf57c13012f5f8fc987c34102e173b05534ad7e2f06092310c48ceb27abf2c4f0f8582f6c7ea20c1d040e8c64468bd215f8f8889ac27cbf17b10f04824242f31265f8f0582a2c1216168b0515833ac3f36285e9a2fc55542b42318705f44a17e143a3a8705f4855545f3f1dbd05ce4de7e2f361f0b046582f6c7ea222d491cfc5ec410a6174b0aed8fd44183a081d1d4f823c43b5a09090f69855cc693d3a9f8bd88214c10e21f891a4c82acc693f0b2515f8825ac6f2e17e8984fc5ec42f120b909f8fc5a6c1336090b0f858782c3c5616eb0eaa8b13c2fd2351f85e0826024a3f30570b4d8266c12161f0b0f058552c2dd615550eaa87be46369321f97db8c15c2d363d851cdb4d07e143a085305018580c3c060d030569878dc2fee179f043f878742e3a1e5305a98775466dd35ef8bd8823c45ede174b06508ca2243df0b6515834fbbe3b121db09777c7ec415861e2306738279c1a761ebb0bbd879ec3fe22b5504488214251df1e4b05f582ec43d8217d497b7c5ec4172208f10bc582c2c3e95336f840085ec4196a214f0600833042c723b1704608bb3c12161e0b05c585d2c3d960aab0fb58f6bc14de286f1d9789ebc10e20b909437c7a6c13360b0b0f85822ac2a962a7693d7cecbc101225af0b7f827e444c53daf8bc187a4443da27ec92d7c20043df20cd105d88252c3a960b0b0645822ac3c361eeb179785cfc615e0aef05618eb3c3c461fa119034c2be2eb209c5144b8d1da5e5f0ce50b2a8953c2e293b2f8bd8823c4479e081d0bf685fcc178a16250b7f8f0bc2f222e0d0eac8252c3a960b0b064585c6c3dd6261705d64f0be2eb208490577820c41462163105618287c3d7e1e230f0985d142ed20ce7069d895d2479f17b10b3685e243f12156d0bac87afc15de159505618bcc25d9f1e4b0f958a9da4d9f1f3d040a4eb3e3f620c5305618788c19ce0ae7069d85cec2ef61e270b0b8b7543e2e1ff1063a85e0c2cda16ed0bf6834cc195a178517104d53e130e1ed892a7c7ab43da217ed0b4682832429f16391d8b8c63c2dfe17f304fc8e3dc589e1f0b04cd8a13a589f1e2b0b7582fa4709f15a10aaa4a13e103a0c1d14c78568417d2162b0495834ac1616)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5371383887ea412160be91f2a8782c92917b49850e87c74b892172131248242c3c16174b24a482fa43d5215a92f24827bc114a2b5505618e1942f062bc8a4a4c58ac12560b0b06458212c3a964670af24c20043d5215a905d4827bc123e0ac30ba28e1943db217830ac38fa8cff1162498f25828ac7f921db0ae24c26043c160d0b0b858242c16161f0b0f25875ac19d608eb046582ec4a1121db0a024c7a246f7d7f898ba28c352bf1317b1050e8214c3ffe0ac90b6487b24199e0b1d064e8a3241456162b0f15824ac12160b0b0f858322c2e960aab04ad87d6c2bb608ab0b2d8756c1876096b04cd8752c17621db12144857b42c1208f10b188562413120a3105f18a1ec2ab20ab304a18e172851317b1042987ffc3fda1d89047882b4414120c090fd182c94133215730b418c262a11317b10b04823c42c6217153cb85bc26143a0853230485b24199e1e01058082c74193a28c904e7828ac2c561e2b0495834ac53d6090b058587c2c1916168b0fb58576c16d6099b0f6d827ac2dca09930f49825542e2a0ae304c687b4c3e661feca304d3b8495221d5f0b5b82c3c2efe1eff0bff858e4f6627f7130048300452ea1fa9058a8f95417d20a2b04858e2e43c1620a91d41580262f620a1d14ba832f4b5e279f104c08782c2e16090b0f858792c14561d6b067585a6c11960bb10ed882fa43fda1d890ede823c412aa0ad10b725e7c693e217e90be4965c293e317b10515878ac1256090b0f858322c2e96099b0ea595bc63fda0bb10ed8833447bc15af185d282a9456aa177b047d82bec1a7608bb0f5d8221c19ce1717053382c5c43c20add041e830f42c7a275904398b0d42f5a35c2bfb8d4ec42f92717114ba94dc43f9259710eb782a9456aa2e350f4885e0c7aa95371850e826043c16090b0f25828ac3ad60ceb05d882fa43b7a7971958782552b2e31fc90eb7925c6130a2434b8b8c3004d4e151718ecd85e6c3f36090b0f8585a2c3f161e4b046582a2c8ce317b105d8882a473e96a71850e9c1c412161e0b0ba58766c173a1fa905f4858ac12560d2b05858322c2d160b6b0ea5827ac42a97071850e828ac3ad60ceb05f487ea43d420aa12e7082e741736179b058587c2c139608cb05ed93142a7630a1d2f58830042fd20a2b0b15824ac1a56090b05858322c2d161e0b0ba58766c16d61d4b04f58855417397eb185228952abd6317b1050e8214c2fd20a2b0b15878ac12560d2b048582c2c3e160c8b0b458782c2e961d9b0aed87a2c2e36096b0ea5827ac13020b9d3f9882acc3b5a0b250478856243b617f31b7988770417616f31850e82554bc6209bd0b5e88e4c17597b31850e85874ec6217e90515858ac12560d2b048582c2c1916168b0f0585d2c3d16171b0ea5827ac82a247d104c09f0c415ca5e31105482eb2bc6317b10b04878242f8176318be4820a43ade1e9104c28b0d4d46308870643834ec2e76177b063d893daf8630b33301885f2410521d6f0bc182614586a08870643834ec2e761617057389d62c06317e90515858ac12160b0b0f058216c13020ae5282851f46c5a269d104858782c3ed60981061482b942fd209550f15824ac2e2a1f0b06458266c3a961fed0ac6876c2d3a30a1d051585a6c107617e90ff682f742fba082906148577412aa0981191885acc1a1632010585855b411d61714b168c287410a65f510485828ac2d3617e90ff685f741852095504c08342c2e160b0b0f85823ac17b630410b8a57d4610a61e0b0aed826043da60c29057285fa4f2a20954b5a8c287417ba0c2904c08782c1a16090b05858586c2d3608eb060687fb42d1a1714bca8c28ac3c56090b0f8587dac13362e9d0b8a50546dd220be90515858ac3c56092b048582c2c3e160c8b0f058262c2e9615db0b8d830ec12d6099b0ea5882a4d0a14c518bd88214c2bda1ead0b568f22411e15851868a82552d0a37f9104aa826843b615051842987ccc19661fdcbfc8c5ec4143a08530fca8777413ba5d9131c882acc3b5a0b25047882e242b121da0b1c8c5ec4175a160905d8576462f6208530ff69664411e232310f699e6462ae63694acc8c5ec42f121d890ed05c6462f6208530f6982eb43ce6090905925ba46143a15a10f50825542fba17e904958322c3a961db0a548c287453d665112688922442fd20be905ee830a413260cdb0f6d8242c19161e0b0f758c04a912317b10429828ac2c561e2b04958242c16161f0b06458576c2e36096b04cd87b6c13261e930ad187b4c2ce61e730ff682c9412120baca688c28742fba1ddd145159446143a37ab2a0882fa4a4227e110fd497384173a3d850eb55f846143a6be104c08782c1516090b0b45875ac19b61f9b0b7287a4c4d060b9ca908c287419d61eeb04858322c3b361edb1b5e82e72a82317b10429828ac3c56092b13518242c3e160c8b1cb18226c12d61edb05298264c5d3657e1845987ccc164a1fed0fc487db2d7c30a1d36f085fa4125626a30645856f43db61e92b6f0c2874178209550ede82e743b360b9b048582c2c2ab60cdb04758264c3d2617150431826345f354ee1850e824743e3a0bff13518cfd42fd20be9066d8276c1216168b0f0582d2c468d5ce186008568455714ce1850e8214c834215f30b0585a943b4a776104ce8567416461f530507824743e3a0bff04fc91502eec30a1d0429979842d3a1e9d050182b4c3bee179f043f833fc3c3a16ff1280827e42c2e0d3b044399586766a3187127a85fa417d21d4b0be48322c586a1eeb1c2789372bcc30a1d2bd08da74d4c20865063282ddc19be24b50b2a5a986c4c216f705278fc7c60ad6261850e931843d6e1e01058e91b0298c317b1050e8ef7c2c020c7106878a7acce4268a1067587bac13d6090b064585a2c3b361edb0695887f2af434ba104fc82dfc3c7e0d0f04e78beda97430a1d36d08219418ca0cdf0f1f898642ca96da1aad085bdc149e321eaad0d2684b3421eb70f0091b02b3432fb725508343a93430a1d058e8ffa41a1e2fb6a0d0c5ec498420a810b40879443bee) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22e10673834ec2ef61d6715aa8c2748a3208c10eca85e84433a08511ed78555c2d222dd511408795a880b611934ac8ad54c00a500513d68295aa00b16992cfc580163f62092b06458752c17621db10468820c4100a5df915f8821142f4a15850ec287fc4ffb20afd1a7d99762bbf3088504e292764a27234f50b2182b0c2eb21e56acfcc287417d217e9041482e743b5217a90f2b8555c158630353fc45dbe6143a0ab714f58275ceef216a50405894042c2e0d3b0443923e4ff72090b0ecd993e4173a23c5169c593e6912265790bf48295c2f922fa4a47cc28742f066f39052b832f4caf20b9d0ecd8242cff717779850e965e41906178304c18295c8af20cbd32bc82e743b36090b0f958556c19b60b9904c982a1410c56579a4488fd6a8af30add11728b3eab2f346790f2b82b0c2c460ce704f3834ec3d76177b0f3d8ad5410a21e910b488b7528cf31e59313c9bee43bf215573fdc88cec45016279850e832f42e861623057385cec190e7fb904858766c173a48910bf485f2410520a570f48826142cb17fb98fc58792c55916fb9850e8214c8b727fd90b6e8deaca8220be90bf4876a4173a1d9b04858772c2ab60cdb0f148264c10c60a5305428bd6a8b731fb10ec28c63416c617170f8b8225c1a76173b045d85dec170e08670ba382b9c148e2b55056e8e3ec2f4a163d168e8bd6447d962b98bd88214cc172092d06968293c3fda169b04cd8242c3e161e0b0aa5878ac17d223470bf4582e6de120c930b05858e495b16f3986298260c3b063b48ab9cc230c1826343d1126827cab6730c5306738c7d41a76166319f658ce62f621d9b0bcd8242c3e16169b04658b0dc3fd965398fd88314c2b0a1d850ff8834cce27316ed1cb8544e618a609ed057e8260c71f636db067382b9c2dce0d3b0b9d822ec170e1f170ad38305c1272096310bd8764c18261e1306998c634105954398fd895b6412c615d105e887c2411125699055c540e63b0616630636821caffb3301d1a7a57f6610021fb10629856143b0a09630ff8834cc3b26164904618204c18ea0c6105ca50f6615ba34f504338c0741a7616632aecc211c157165d98629827ec2c2e094934ecc5bb41a6549d9ab6c8e3ecd5921623057e8219c603a0d3b0b318211c2d7156d9867382b9c1a76173b04338311ccd314ad9840087ec4993253190ea882d442ea215f10ef887fdc3c1e090f05c08310415e27b1939cc92964d2b20805062898d642e4a77592bac82b72eeb35559043355d6615fa38fb057385cec188e399cb5acc314c15ba34f512a48299ac6b317a5044291564158608510f488dd54aab30d3b0bdd82f828ab30a773f2c96e642ced695985a38231c1a760abb043387b9cd5917e59bd2c85cec18ce6ac90673834ec3ff61647352c5e966100e1e47352cccb942af14a598bce82df42e8638fb067382b9c3dce0d3b0b9d82aec1a0e09870b2385fec188e08c70402821443d220c990b549be642e4a0cb8b7ccc5e942db20885053b96e642cee161305bc56e66188a09a915f882fa2e73309ed0552826948d3238fb067382b9c1a76173b043385fec188e0ac7061385e9ccd32179d065c85ae42d5216630ab187a442f060a6d2b4cc9b3c116966999cce82b728d330b7d057e82b7410ce0d3b0bdd82fec108e0be10fc887a442d520cb8a64cc20043f62161105f885fc4126e0cb70ec082104f6321f9105f085eec3f760d3b045d8219c2c2e16e710f091c6616fa6ac8bd8cc79ecf2321ebb05be8279c71f55319afc49d062c6330c850f5683422fa330c9104605746673021e230433889041a76087b184e5146619220850bc8cc21ec3cf60d3b0f5d8219c13ce6ac8b08cc5dec11f60d3b045d8339c14ce6ac8bb0cc24ec2d760d3b0f5d8339c3cce0add057e8260c12455219850e824ac3dd60be90bf4876f417820954ba0cc287410a61fff343496ba4180249f105f485fa42b820c2905e087f2413820bb10f258252c2a961d4b048582c2c3e160c8b05c587f2c16560aab05d587dac12b60acb04cd87bac3e321fed04aa8c27c3b7a29750b8a85c8c3e4608a30ea99a1043c860d0904e285d6467f60a68b374c5ec43c96169b2b7856ba62f620a1d04299ada413021e0b068585c2c12160b0b0f858792c1456166b0eb5833ac2d360c9b046582ec43b6217e90ff68762411e20ad1050482c942ae61f6d0ac6825542fba16e4b5b4c28742e42624904858782c2e96089b0ecd959a417d258690f5487ea42b520ba905ce827bc3cbe157f057f8247c158617451c32979242f062bc915aa559a62f6208530b15878ac12560b0b0f858322c1096099b0ea587fb417621db11054876243d42093104e89e6443ed95869b3d482872d0d30a1d0656857b4d952161d20d496ea4c492090b0f0585d2c929267a985f485fa42fba27a6add4c5ec4143a09810f058342c2e16090b058587c2c3c960a2b0675823ac11960bb10ed885fa42c1217dd0478825542c621714a0d4c5ec418020c29057285fa41456162b04959bb2412160b0b064585d2c3ed61e8b0ea585c54bc625ca99ada876c2d95317b10fd88287410a668c9060083304d3920d23059185c8c3e4608a30f2f855fc15fe36ff045f9f8a416fa0afd056e8219c14ce0d3b045d821ec11f62b55042887a442d22096f0ff887f243d1217e90515858acdd92090b058587e542e961e8b2f18823c2fc5308010fd88ec5c71f608c1067382b9c2dce1ee704f3834ec2e7608bb055d87aec7b5e177b06838261c2c8e172704338759c154e1fbb0463879ec12de0c9915aa8c27410a21fc91fd287e842f42169118ce87fc413de43c9048f826a4188a1ee9043c8feec145543c98bfc8c1dc433a1f450abc857d415ba17a5059c85ce42fca0c8cb4e4c287452ea72c90ede9bb242fd20bc10ae08879add93092b06958322c2d161d4b04f582ec4b5931dc104aa5ab2671f60afd056e5cb262f620be915ac8f9541456092b04858322c782a1e0b0ea5876c42b1234d51c2a5a326a2e240c90f2f855fc15fe7b48a064c2874173a) (ReplayFast.packedGroup 6 0x1f0b06458792c3b960ceb0b5585e6c2fd20be90f549a6d42fc2081106088265c172e1757056b87f5c2c6e0d370f9b82adc2c727b190ed894c14c232440515aa85e0ca00a0a56b4dac2874483641b505ce948643c5141b59c0982872fd6b080104a083504993216b6bb5ac20043ffe56d50fa08332413921dc905e482e5c3f2e1db70ec78793c129e174f046785b3c3d9e17810520829742aba163928ea8582cde6a0c8f0bc187a44d4620c58b79ac906c3e1608cb0ae5825ac1536099b05ed9a2543bea17b104029b0d41a7617bb043d825ec108e51350ff691f5411e20809389a82a9417c20c50b89ac7f44197151358bd887ec410a60c530f5685ab411e21ed30f449031418e60b25044282ae42cc60d33058b87aec15f61ff105f08ab42d86b17b10bbd8585ce06a1fed0f5692f5411e20885206282c92e06b17b10429859b48faa08f1064282c942ae61ed30fb682ccce3a947d58429903142eda3423059252f562f621fb104298314c3d5a16ad252a823c43da608150f44831cc2d8e1ff10699822ec112e5038b8eac2a34c3a951d5a5488573ac3ab0c530f638789c2c2e0b9506998230c18e956d5840087ffcae2a16650f328259415ae1ed7047b82e3c193e16df0f6f82f7c3fbe0a3f0b1f87e0418ba095d0b1c962542c160c53040292254175e241b0f858232c2d9615cb0b95832ac12d60a9b04cd82f6c147668950efa93954154a2b55046485dec3ef60afb069d85cec3d76097b049382c5c3fa235eb0b31834cc11861fb4bf2ac785c2e7609270bda539569b2a5055069d85dec2c2e4a550ff6859b45c294a558bd887ec410a60c53065687ab42d5a08f10f6987a2418e61ff1069985a443b065039045a8e524192d50558bd887ec410a60c5305a38209c2f4a0845059282a14190a1ed30478831cc3d12176d0ff6832b4166a0d350b488760c4b914d958bd88214c13da08850ac287614164a40c5047887ab43fda166d0ab987b4c3eda6115170a834ec104e0ba71fce829b419060b3519188344417320d09044c820344c360a2b06958242c2d161e0b04f59614413015895a548824fad12b7915050e522562f061e910b9a8209c184e0d3b0b9d85dec18f62b5513d655c56143a1fff31a2827fc2bfe0d37059b8303c3e9e0c5f053f859fc11fe49150bec87f643dde1e6f348a9e456d82a161d21325a4565586261aa48ad5794197a6615360a584562f621fed0ab6825b411e220710f6882c441a11661594ba82394558617e92c34830a413025ba90f059ad4412160ceb04aa5b05652ea50150bf4961a4185209812dd48782c12160ceb34e898b42a02b17b10515858ac3c56092b048582c2c3e160c8b0f0585d2c1136084b04b58266c3a960bb10ed89dd14164a0a0904e8906a493e175e586218c632abcb1fff287285694174a52e50f9f87ffc9dca1e6f0f4896d942dba176304219d4929dcb0c530fff909942dba6579056e877fc14ce0c0b0ff98f422a5cb44253e7258b9618161ff306995f39618a61fff0f378adcc3bfe0c0b0ff9834cc122e08bb05339089410860adca872c7ffcd74a7c6537b291094cec96f658fff87cfc3ffe536533b2c79bc10861e912db2c2b7410ce4b65869d821ec10a153658fff85a649aca08050eff995e4ca214d65862987ffc84ca16dd32bc820a415ba5ca50eff85fa410ce16670ab1824ac1a760abb06458211c168e08e70ff387e1c3a960a430ec982ec42f6608d130d250996f24a4ea4be32c7ffc154a09a515aa85dec11f60d3b045d8211c14ce0add0b6e834f43c7a08430f37856e411a20bb10f258752c12160c8b0f058766c12563deab5d2c7ffc994a1dff24d2994442dba489132bc82b742fd21e6f043385f243d220985069d8221c2cb149a593798928c60463ff2b0d2c5e942d720a79049c57a963d220985376253a96143a0b9d0ecd82e6c12160b0b0515875ac19d6082b05f48986c7fd65ce105345729615ba2ce50401532963ffe4bc5211287cfc100a15633a9285b7415ba08673912834ec3cde17670ff3820a410061f930ec985fa4179a08e30515824ac2b7e090b06458306c3a9616f505d89a10419a26e00ba92c7ffc52ea56250f379e496fc4a090b0f058766c7bd63a8306009831493e17e258f258772c14561d6b06758db12ac4b1e9104c29c89415ba0ca92d6288a942cb172258433834ec10f627aca112c7ffc9f8a0add0433834ec10f627ad0f379109648361f0b04659bf14105217e90515824ac12160c8b0f058930adf8b20a314ba53f163ffe16dd14ba8828c3cde1e9106548261475894bc58fff82a94134a2b550bbd823ec15f60d3b045d87aec110e084704b387f9c14ce0b17056e85b7452ea4ec51051879bc3d226ec58654859629d8b1fff0f9f8798c2fca6cc50b1e96b162b7208d105d88792c3a96090b06458782ca4323a82b662c7ffc644208bd05e685f242b7e17e9048a828acdd92090b0f058ea0ac18b15ed34e4503162f62158905c487e2498a21fecbba2c5ec410a6158904788582419a21fed04c0855cc12621f6cb1a2c5ec4c57208810bf087f8410220c110bb88265c2eae1fd70b1b85cdc3e6e0a010680829c42c7276f90b059b916f6324e4584008314cbb0a0c830bc18260c3b060a57180e9c11416fa38fb11708339c1a76177b0eb38585c56aa309d0699914643fc608c10eca8db22e08b0853379c9846418e62b552dc2940141456162b048582c2c2bb608ab3ec256e1610a61d9b0bcd8242c3e161f2b05ed9f61668460b98aec2c314c3ffe610504858792c3b960a2b0f9587eac2cd6169b052d82ec43b620be90bf4823443d525305308c8ad54c10a0b9b058585aac4f5a0a5704149fee4100a5df905928b36c108a0bb905418555c166616ad3fec87fb415fa166d1b6d95ce41a656085850e8214c880a50050b5587aac3c520b0b0f85858742dba1ddb06159ff64166666a0a982c20042e860b7d0f1188b8419ce0d3b0bbd8759c56aa4519046087654433a2b410aab834c43bad6105840082aac3b3644050ba182df43c46))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b058587c2c1916168b0ba58576c1156096b0ea587b6c1a563f510bf482fa42f921ea926ee85a942b4a160b1280878fc2c2e0993069d8268c108e0bb10468856e29bbb17b10fd88214c10a20d110b4887fc43d1208f1064282c94108a38650fb7826a4128a09590ff787b4c17321df9059985ccc13261e3f307a94bb2a5bb17830ec18260c3b5e301d04298314c9cba455d0428821ec3cf60d3b0f5d8789c10ce161704f382b744a020d331c7d9ec6418e6087d0f1f8255418ea17f3067585bac3dd6166d048587c2c191615db04cd87b6c3da61fed0f998264a8abb08010648828d4ceda087b069d824ec3c4e0867046087ed43b2a0adca72ec27b4174a08a515aa85dec3ef608fb057d834ec2e7608bb0f5d8329c134e0ce7049385a5c3e4e0a67058b8e3ec15ba39b105be821f42bea09550516878fc3f6a1eeb0bf98aeac3faa0c35064582d7c3db60b0d04d18264a973b0a1d042987ffc925a0a9d0f4e8280c2c061e03068182b4c2da60a370f1b877dc2fee0b4f0bcf8777c10fe1f7f067f878743ca61639280e82e94114a0aa504d28ad543e92177b0fbd823ec19f60afb069d85cec11760abb0f5d821ec108e0ce705bd8561c3c8e09270b4b85e1c14ce1f07058b8e3ecfa3a1e91358e8260c2b860a35056e821f43f696b1d8b11932b42e8661190b7f85fcc6b857d1d840087e44c43a2e550bd087e8417425e1d1c328588c7aaa1743308c85bfc995a17f31a4185cfabc3b0c530ec18570c4a520d33063a82bbc11e61f79050f826a440ee233b11ac58876100215810410830842b720cb9061e824e415ba17430fde831f42c461f791cd882ac2a03b7eed0af9832942d4a15a50b058940464aa16ff0f0b82c5c2e761ebb0afd8791c15f6309d040087ec410a20c910b488b9543fe217a105d08ab743d120ced0f5f8ae6c3d2608e30af187de4143d7eedb996829bc96da7b1937b6821441922169104029f3b4c1ea1d85308c94bb6d2b25e8d057e9ff62f9db1fb10402983d4c23269592f4687fc42f4a0afd0f249ff645c2a1663069d825ec2e2e35eb18c687f42dedb1d8304c18c074aedb085133b6c32442d220a3506289f6b45ca94b6d862985bfc2fe66ead0ec18260c8af2301d27d6821ec18f61e7b069d85cec3d76177b06838261c3c4e1617054b87bec13ce0c9906998e3ec3f7a087d063e981b494da0a350fda529b63f620c53063a87ed415b21ef30b76830d415de32550ff885a243bf20bd1050f85cfc13522ac305f4541b62cda1fecb036c7ec42e4a158504f99beb62dda1ff0a7d6c2144ef5b0801064885a44146a0c513ed682304167622e10b9d821f4124e1fb4bed6c20043f620c530fd082e843f6a0927069385cec15761f7b0f0b877ec3fe20d330b7685b1412915ead8ec487db2dd5b35c30efa93cb4a15a48ad26568c27410a20d11064882e643b322e55064287f242e4220093fdc532b62ef60afb069d87aec19ce1717058b8c6344eb148ad84429ee34173150ad8455832ac16161f0b056d82d6c56354f2d843d831ec3cf60d3b0b9d87aec2c2e1f1704f39dd32e65b17830f489a4b4f69a08511ed785d0c1586087b063d915e41a76173b0b1e8d83ad25b7b190428524b62f6208530fff91f34140a16050f028241416ae1f570f3b855dc3d1e158f0f8f8267c173e085f052f8597c2ce215710aa985d4c6e2e1639118b8557c2c167b1905be9846456aa602d13d6826bac05b1fff120d87c2c19561e5b3dc68266417320829054151f362f621fff2a2682a042ca21e510eb88565c136e09770bbb87bdc17ee080f05078583c2c727ccd05d282a9456aa177b047d834ec11760bb104438339c14ce1e4b0ea58e3ec12160c8b0aed824ac7ea217e90be48b0d48e322f5cbe66de3342be60ca50b52856942c16325513d68bd72f19b4b4d068785fcce19948cd9bd595042e19b674d22bc85b746f5654110bf485f2492e22f5cbba6c9d64ae9b1d8518c659d362e862f5d3da6c5e0c3d222f6d0b1152d36f6320bb10f258752c12160c8b0ecd824ac2fd20be90be487aa4100a714d05be983d42f062fecb8a6c2874c23269592f4682bf415ba086706338299c1a76173b045d8221c2b0e09270b838245cce1a2c350fdb8326410520b9d0ed48c67418ed544d8fff9dad42be617f305e282094a61a1e2d041b827dc3c9e159f0b6f87efc14fe097f05bf858e4f6325b8cbdc6c344410a15b8d840294e3416fa3987307a54e36c232695915aa97a3415fa0add04338319c14ce0d3b0b9d822ec110e0927048b99c342f4a7e8d2f3a95a32fd1b6f0d379c57a3671f675f506738260c60d1568d8fd88314c15fa0add04338319c14ce1667069d85cec11760abb05fd85c5c124e09170fc399c342f4a6f0d06999bce4a0721ff10fa28214412720c910b5490f62de1b1fb10b629dc363fe21691042859c363f620c530ec2856141a66301d2a069ff62a61b1fb1050e8214c3ffe287b213a8348c2e4608a30b9b822dc3c1e16cf0f2f828fc2afe0aff048e827fc17fe16393d8c905d4100a60f5308c9a56456aa7ff50ec18260cde72301d056e8319c2e7609272c0685e942b0a540d8ff885bb410a2780d851a821d2b01b0ac50462827bc123e09a9043c8feec46b17ff58fd89d7d415fa0add3fec8d3d410ce1d850561834ec2f4a09ef0b8b8c634a07208bf0ff88ab0c3e8a2f8905f45d7d610020c531c7d8db6c19ce0ae70b73834ec2e7608bb04fd82e1c3d8e1e270433855ec188e0ac7061387c5c182e0add04b18764ca9ea17a5289c9869419e60ab92a1c878846bda1fd0aa7ac7ec418a617250ec285614bfb20d330ff8823cc129160f584008314c2f3a174305be8788c45c2217b067382b9c1a76173b0bbd82e1c3c4e1d670b0b85fec188e2b55184e91464118216a90eca85e8418ea219d14fd875f4127208f31fc082ae282eb1783233a979d6bd4a298705be9846415ba2b553912519d6110e0c87069d85cec10ce0ae7356485d0c2c4542758bd887ffc7ea22bf11d048576c3bb60bdb0bed8242c1616) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17832b89832bc145e66bcab89c7a44d2256713a2f19144c1a76087b2e8989404c3c60a670f33822ec3d765ae2ae89c245c162e08bb0f5d87cec15f64ae2a289c219c2c2e250130f15a44e10027c130b32858fc7c3a2b6d04138309c2c4e0d3b0b9d87aec2ef61617063d82b9c3d0e2b5513ac829442f0a42138b0c8b0d2f82745e32bf1832942d4a0ba5280982b0c7e920851121a821ec10320d3b1aa75404e7aaa4b65049d8341c63320a99184e8cb1414b157e38b1182b0cb7c64b6525f156f8e154a3d5515aa52f8e1276177b06838c6641532309d063d85cec190e75e384c282962abc716610eda825228bc70ce704f3834ec3d76093b0bbd879ec95c561e38b118248c2f7a5ee38f7e82b72ddc7086705338799c1a7608bb0f5d821ecb5c708fb0b5d92b8e6332309cb971c5ba4d7fa09d90f12824943f8a0c2505ec87764a006456320719c38cdec615af06379598ae1c71fff062f859fcacc540e38b7785dbc19de5462b7b1c7ec418a60ac331b19598c165a172d045685e0c675a08751f188209ac6c71fb1062983414160a1f050f4885e0c2db27663052c5158e10021fff04e4857243b9208cf064782a3c3d22178305618316415b2766391248221aacc70c530fff9518c2e060883049b87fdc11fe16ef0b3787a445c6a7b4d042883294b346087aaa31c20043ffe4ba338d18303c121e0b8106209418e10ee0a770f4885e0c15867abd0b1185b9c13ce08bb0f5d87eec3cf60be10fc852e8e10021fb10fff87844166e09570b2b82b0c2f0649a30b119ed3419ce08a52cd1c34ec130e16d8a4d1c5a946ad971a38fff9ba8c15ae0d370f9b97a8ef7fa0a56b751c7ffcf2460ba5045282a94134a2b550bbd87dec11f60cfb057d834ec2e7608bb055d87aec10f6088704238209c2b0e1f3b0bc38299c3e0e0b172f91879bc2d5e7f23864c88272be471fff2b91857fc5c6a15eeab91d6c8cce471e910bc18adb4d7795b23840087ffc3fbe1eef0f4887e448a461ed91ec49790c1182093906108208419714523a1e18314af24708010fd88314c3ffe7a4304ff857fc101e1f4f042f85f7c3fbe0a7f0f3787bbc3d220851043d831ec2cf60d3b0b9d82aec1276177b04fd87fec130e1e2704338585c152e1efb064382b1c184e1f1704639cb0ca7861725066282b143fe20d3306368310c10e608b50b44859641a1a73c3869089b3aa7870c533ae190f0e13861ec3069982b7418865ea4bae1c7ffc3db21ea920e1877fc8a861e1f2f2187da415ba16dd1a725070e958608010fd88314c170a17850ff8834cccbb216ed389c821846f514ac3840285e92e5870c530fff832942d4a46430eff98d0c3db21ea92f218787cbe861de90be48596418860843069982b742ee6157d063a57d0e10a60a2b04958242c191615db0f6d8264c3d2616e304f187b4c2b4626a2b1a1c314c16e61ec3069982b7418861eb30b2c87cf4116945438fd887ffcf4066d030ed88202410620d310ff88f8842b7d5e43840085da43ed208c1056e8210c48394643b1728314af4876843042e879742ade15ef0f4885e0c158608513da6829ec3cf6160b045d87aec3ece09e706018288ad087578304049be0c194a5f830b5785a4461a95f8385489320adf077983043787edce5055783840087ec4b306798305d785abc15865403066287fc42ef62bc9069d85eec10f608510628832442f420be0bcc1df20c100159838400832942d4a15a512808c9542c2e1e17069d85cec2f7615870428831443f820be11ea487a442d5d4a83853087ed2e5070801324187a4499067c83b9968599412ca4894a641c32942d4a15a5395e5920e175e16af04b7826bc3b5e088f056196c0c194a16a50ad28940461aa32550f0b8324418a2173b18e48b952b6071fb12a0185d14198a1eaf3681875bce0fa7b193b865b40e2f627a030ed882ec41a621e310518823c42e961f4b04658242c16161f0b066d823ac2e161e9304c08278c2f721715195c5e80e10a61e4b05a58242c2d1615db04ed8264c3d2616e304f187b4c2b462974aa01cc354506a3755069d821ec19ce16230ec19deb2a0071fff0501878dc2fee0b4f0bcf8777c10fe1f7f067f829bcf7fb1e910bc191af2d7fb17493d7e52ff6143a16c90f478293c519234291b90577f6d3fa17b104298241416de09af05f78906c69e22076b4fec28746e42174b04658242c3e160a2b0bcd8906c17d20b9d0ed485abacdfb489505d751bf62b7a0b9cbd7ec7be497795afd8b3182ae2d5fb0b95063a52bf618a61f7b057d85cec3d761697058b827cc1a654cfd8fd88314c2ef616172c7e9a7643fe158fd86298585c152e0d3306098b18ac1fb17b13f3e8214afefb517d0bd857df64d9e081527bec258c2b71777d85c582aaccefb0b910fac51df6168e08c7069d82aec2c2e1ee713ac54df63f6217250fa287fc42d22173504138309c144e0d3b0b9d82aec2c2e0ae7064b940e44eb1517d8ba587b2c109208f0bf3ec25b42ada3a60b73ec7ec4d2b27fbd0fd88314c71f636db067382b9c2dce0d3b0b9d822ec10ce1f17060b82b7412c61d930609834cc3b0a5039187685e92d0fb173b0b4b981b2e0fb177b308c834ec16fa24fabfdec2bf415ba7fd90433876141a7617a50b8b87d14a0721ff0b5dec7a44a5794bbd850e87ffc973a1fa50432831943b3a0cd70b6b82ddc3eee178f0b8f8227c19be0adf04ef8577c2fbe083f061f85c041a3a089d0b1c94b74e97a66bd8f4891af6a57a7abd865285a942b4a0ba5395ecc95410a152bdb99682a9456aa177b1eaa834ec15866f3cba5ec76bcac7a50bd057d87aec162e2501279e982f43c7d50bd95aa908f2c17b177b308c834ec2e866f3d86738588a9e7b08530bf98aeac12aa0ceb057585bac3dd609eb048582c2c3e160c8b0b4587f2c11361d5b04b58266c3a961edb06958264c3d260be904318294c150a1f33059287fb4fd621f6d0ec6876c2ac7b087b069d8585c4a027b190f1f85fcc57564f2d05af588f6100a5e8ca11ec255419d60aeb0b7587bac13d6) (ReplayFast.packedGroup 6 0x9ed2c55876142c5a08150b5c8d274134615b504da8264c3a9a682b057b5b1ae18a638fb1f4c8339c15ce16e7069d85cec11761ffb0b2387b1c3c4e16a704338585c152e0c470f8b8569c182e48ab05879a6ac15ba43ab069987ca43ac61eb8a1d5c230c18a61f29068c832e42e4a78b3057482de4162608f3357e5a6ae18a60cbd0ba19a2ac19ee58ab0699831cc8d560913068982bdca0561676a355daaac2cee08c505bc5aaaeb95617250b5c8268ce95620713e55de80c5f915cab84f99b2ae11da502b057b5d2ae108a0ac5053b85764c3660992ac55c760cae9968ab903e8a2f291570c5310bd93cac1a66572b056e87ca412c61eb8a795c76142cc616b8ab95c27b43fc676cb0ab1820b4132a08ed0ba65ccae2be617f305e282094124a0d251fa882c3c741215db0fed8301417fa090b0b458e3ec3c960ccb067382b9c2dce0d3b0b9d822ec10ce161706238305c18a61db11054833dced021563057b85ae4ed961eb90698876143e5216771964834ca8857737333e59ff2ab05709691be45a0ae13b6402b0b4582d2aa0570d313d01876c28057303b15cd5ff2eddc645e32dc98f164ef97161713629744acf970c5306918328c154616a30f5187cdc2c1e0acf0b2f830fc12fe0cff0f2e82f4c2ade45e333659472cbd9608f93b65857e42ffd51cb8af985fcc2ffe0c052b6557b2e3ff252cb0bff9db2e2c1656cb85fe8764acd971fe7060b834ec1176093b0bbd829ec95c552cb8fd88324cbf1608450b9282294194a774b18cc824ec3e760d3b045d85d2410f60847047d8cc7411a20bb13d018347c3e8a770cbba5d574ccee60c51043d831ec2cf60d3b0b9d82aec2ef60d0704c38591c128e1e270b5387e9c188e08c7064c9a52af2971ed3067182e72d29708010fd89b12c1a3e0ab90b94823042e425c4b0af787b14af2615d90f44833c469124d530f548206414c21e230ba68590ce0655c4b8f348c672d8971fb10fa287fc4100209ed055c8cc747aa215d10ae182064118217790630822c44f015f8b840097fccb6165f0b2ae999dcccb16154915aa85dec3ef60d3b0b9d8211c3c8e1729198e8230411a20bb13d019002acb170c51043d831ec14f6167b069d85cec11760abb0bbd827ec3c4e16a70fd39e2cc188e15a70463857bc2f4a15d90be18770c5b4208010fd8827b42e52331d1ea88eeec11820d1f04308311418ea408b0ff887bb417a2162d05a65022e2f621e892ad957c2e6332093b059d834ec2e76174904238791cb8e55b0b8fd882214154a16a50ac285ca4a41631990b0c87fa416761f3b0f1185cec117617490b2182b0c3c8e08fb0af7875e43fe215d9068f87a24188a7a0330d982c943b621e930b35878c42f72090b3bbe5482e10021fb133b9831441182087b069d85dec13f616470ff8946cc3d120bbf0ba48ae6c3d2615e32005c347c2ad21d78aff9dfdcc110a0aa52b7987b846332093b059d87cec1a76173b045d85d2410f6097b04238329c134e1e47047d87ec413da15850f5c87fc43fa208d105d882144f40609350f1a8347c161a0b790f98828b2ade71fb12ae985c6412320c510ae1821ec1a76177b04fd87fec2c8e1ec70f139e2cc2bde15d90ac287fc4b166156928d98347c177e0c450af1986cc3d257f73aee99574c2e3217c33ea99874c56a96773849d87cec1a7608bb043d823ec61397373862999c4c1a460ca3055185a8c3d461f370b0782b3c2cbe0c3f04bf833fc3cba15d30ab79178cc16615f3065285a942b4a0ba50b0585ffcd8e6467398cc824ec16760d3b0b9d85d242bf208470f2382ae4b8e71fe939a95b1ce18a2087b063d829ec1a76173b045d824ec2ef609fb0ffd8591c188e0ac7061382a9c2f4e15a7055c9e2cc2bde15d9040085ec43f626eb30ebc8347c188a16f9235987fc43d1217290460956cea3660bbf0af187a4cb3670cdb30d98242c190a2508a8d9c5cc47c4161b38b6d954cc3e160b4910585bace3d52081905118590cf56646b38b489c14af56708010fd8827b43fe21e89261982ba411820b790648878841a421f310516822d48967088d05365e2ce15863754ac59c7ec415d20b790f9885924d5f960b38b118248c2c860ac305fe857bc2ffe15d90bf995b4c3ff27dd3055285c94bfa655d3048c87aa418a2087b069d85dec2b0a5132aa99c5ec419b616db048587c2c2e96096b1b908ff02a2671fb10ff88200413da1e890628821ec18f60d3b0b9d824ec13f60c47061385e9c3d724c330460832442fa209210536822d2986708010b90855a410c20d1f04a4831142df20ced3819dddf4177e090b0af18336c3d255fd398cc8306412760b3b069d85cec2e9215f904238791c3af20d1f3d0182ec411a21eb8bee9d374cbba7319920e9824ea9ba749d337698ab42aba70c070b03834ec1176177b053d8c27293a71fb13f6987fc4c3a7177b20e9c34ecabb17ed38fa483144dda70c7b0b9d8311c157156d3850c820642c327f53055285c9418a2087b069d824ec3b76177b04fd8591c3af20d1f0b7c8561410021fb10ff885ca4118217493d01876c4106255e2bfa9d514c9aa67d530aa48ad542ef61f7b069d85cec2bf208470f239cd4e3af20d1f3d018887466397d53862885e945a92167aa6a9c20042f621fb104228229418a2087b0b3d834ec1576093b0edd85dec118e1ff10f448d2243e8a0d1f0b7c85ca4118216610aca82efc2bc61e93066d85b6c12161f0b0ba5825ac6e42202aaa29c5a4455a20c7b0b9d8311c158e0c273829c5ca4a0a71fb1198e8222417a226cf1aa45be4e2e261d7ca7c9c209cb3260c26abc9c7ec418a61ef30f2487b12b7271f7d2f715ae4e10021fb138c9835042c221e11065b8315c2f067693042882a9414b2088706439664e1a76173b05739144ae32708012f8985d04121e17b70bc187a44b5267693843d879ec1a761ebb04f39144ab5276893069d8341c2c2e4513128082b9c2e760c873af182a6410a21f91045282a9470ca1fe9161a5a24e110e0ce73d5e821443f22092305529084abe27))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15c50be2857e415f2093f040f82ff4ee8e0aa50ec28561499fa0d3b043d8301c134e0ce70ff38788c124673470b2182b0c19061e17058b823bc2e761ebb0f238249c15f61ff10f4485ed410a2166d0676859241a2208df3d6387aa4f38f71c704859ab1ad38f17390b3c9db2ae38f09ed060d8246ceefa0931068a87e34149a16f50471877d4105a1792bd63c34641a721578b563c772c3e560ceb0bcc85f241a321ea93a639631cbe8e0d0aba63c287418020d150b1485f7412a958c7850e8260414520bc104aa82454173a0b9b2fa3c2c2c2f1616ab33be5dd1eb876734733a3c339c3dce0d3b055d85dec118e443ab9a3ce5ec18a55347840087ec4d40e1e410bf085844122215970bcb87d5c2dae08370f1b822dc196e1d81042085bc43de20c573d5e9941c10a21549045282a94134a6a470afc9c91ad48f77870bf99c91e2d6e0bfd3123ce3ec19ce0ae70b73834ec2e7608bb0ebd8591c3d8e1e270b9385a9c2c2e157b062382b1c184e17a70f8b8569c182e5c86bbc3d661c17fa5b930b5b8219c18ce0a67069d85cec1176097b04238331c104e0ba70b8b82dec3c8e09c704938245ca10d59879c7d8339c15ce16e7069d85cec11761d7b0b2387b1c3c4e17270b538585c2af60c4705638309c2f4e1f170ad38305ca10e16b72e43c314cce0e217b06998230ca60e08750fda832c411da15f52b9582e52a10f0c533383834cc11865307043a8755c11da502b05eb59c1e3b0658ab0b9a87cd4523a1fd11367856e2a60f0c530461821d43f6a08ed047982e5415621d690fbc5941e10f61e7b069d87aec10ce161704f396e4c73a161079b7d8c664cc0e0d3b043d8339c613a3a491ce85981e2ef61617184e8ddb473a16a07aa4d82cbc3f9e0caf05db85edc115e08570497830bc3b9e170f2f4d9b7ec134a15a50f92820143bf20aaf0be7993ec2fe6174905e785764188a7a030ed8828c4bbf61e9304c98278c2dc629753455881c42b462e5aaefdd66cc2f616dfb8ba4917ec2be617f334fd82aba8bf770fb05578582cd3f77b19383e8ad5489f642fb0b9293beafdf71fb106629dc32ddf716910ff853beec1ea5e8d057e82b7410ce0d3b0b8b9d3ec3b065039042883244f9d942fb8bd2983d4bd1a1d85057e9d3ee603a576d3fec593ee15865402a27dc231cd2b20abb05be87b9c71f570fb840087ec4192643bb065285a94174a0a0b04058940464aa16170f0b8245c1a2e0b170628834ec2e7608bb055d87aec12f60bfb04238209c19ce15fb04038561c3c8e17e70f9d85e1c14ce1f07057d83264413a67bb213d85d0c65ca7abd0b48832443fe208c105d0946cc3e261f78a13dc2004a0f66f39056e8288c2dba163d051e830f452ea15b91b92820843bea299ca83ddeaf410020c9133b682304144617a105d087ef43ef167bb840085f3c12727a0305d8823442d720cb90b9e99cea877717b1301d85f3ca0567a030f1782ec43b6208d10418828c43c624ebb0ec29936c3d260cdb04858782c2e96283aa75dc5ec418a6473b042285c94114a64bb0699831cc158a207105e785764164a3a090b358260412160cd11284592ee10021617048b834ec1176087b05fd8211c19ce178706288e3ec127216b9065c830f4ce770c210b5451cee3f62463b0552856149a761e17058b85cec3d7615fb057d8f8843fe14d3b8fd88314c1a6608c3289d87fc4cbb20d3b06739f66c71f5513b8bbd87dec11f60d3b0b9d822ec19ce169705338e6c42c45463b8629970ec1a6608c33c1d915e41306477d0b118976c2f495c3b8b0b82c5c1a761ebb05a382bec88772b550bd25e0ee11da0913257e8e8c456aa39a3054b580ee3b7276db066d82b6c2db609db048582c2c3e16168b0f0585d2c1136171b04b58266c16960bb10ed8882a4ee8a162f2f6d82c942bb20bcf056185d14a8060aa515aa8af24995a1f6904c1915e2bdb70a85064282eb475b976db8fd88314c3d260993047197d6c2e4a08a5046287d14c9b60d330b0b82c5c1a761ebb043d82becee1964db85998760c86b668ab14ba858bc2dba318d22bc87c5c2e863da2afadd056ca2b60b330ec18761486b668ab0b178c634995a1f1715aa85cec2e8e17a4a1adc287410a6161d067187b4c413615db05ed87f6c12161f0b0b458792c2e1622a8a8adc314cd8b60d32a0adc20042c2e1e17048b82c5c1a76173b045d87aec10f61e470f9d82bec613a2b55042883244118217a11c0e5b16e18e608c3342d832f43dc645790f178260c6d69685b850e8214c52ea1ddd0ad187b4c2bb61ddb048582c2c3c960ceb046d876c412aa0b8d0bf15ae6e188a61b2a5cdc7ec42e4a1f450439831b43fe17d9b8fd88314c3b0a1585069989d643fe208c304c185bb48af21fbd043e981b418ea419b8f4b82aec1a4d5e9b847c9ba6e15f2369d0be78582cf632707d307a8ad54d2b2623d373e82bf4de7215c3056e8304c118a0c67343e85e92a93708010fd8910ac2ca21d5105a885d443ea209970adb855dc3eee09f70bfb8783c121e0b810620821dc923608f90afc82c3c2c160bfd318dce3ec19ce0ae70b73834ec2e7608bb0b538219c2c2e0c470ad38305c9155491bb99587fe42e9271eb065285a942c160a0b128082c3c2c2e1e17048b8345c1a76173b045d82aec180e084706738579c2b0e0a670f8396e4c2d720cb904d185f243e520add180e87d8c197a3bad2c15877d419060a770aec8264c52ea0cdb056d85b6c13b6090b058587c2c2d161e0b0ba58226c1096085b04b58266c16961fdd0ed882ec43b82774519d882742e3d717b104299b1ac17fa1f7d0f7e96e4c161e086706338299c1a76173b045d8211c198e082704d382e9c2e2e1e470f5385a5c122e5e6b06398230cfad6616b047187a4c19b616db04ed9a0ac12161f0b0b4582bdc2e96089b0aed8266c16960b130f69876c42cee0a310fb6823c486d71dad0ff65f5ae108a1725046282b142d721677053b8268cf40615d904c9876c4c3660a311038585ae16f209f33655859dabcd70c5306999ad64de72) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80106299ff2c1a6609c90ae48585c3c2e0d3b0b9d8301c124e7b77068c5963e19921d4f3fe55e63e10020c532c479ff2c1a6609c90ae482f2414820a5d0aae8585c3c2e0b17388b834ec2e761ebb0ef08301c108e08270af38271c124e0afb068c82e5417860cb9055c9c43c1a1a1f62ac47c7ec418a6175d050182c0c2e0615df057f87e742cba1eff22f18288c2ffa7e0f0f308c6642c32093b059d87cec1a76173b045d857e4874e084706638209c2bce0927047d826fce21e4ff730875c43e3f626bd73087c7fc419da0874bf07c7ec418a2087b063d834ec2e76177b0f638789c17ce0c4705638309c3bce15f9260787fc42d224ff70b9a5303e10021fb1043a833b42c920b950f89826fc2e420a6121d3895d42ec2161f04c08578c78314ff78b4887cd43f5a08150fb18d122f7ef53f70628821ec1a761e270fda54fde63320b3b0b9d8249cf6ed5df7840087ec4d72653470fd2859943cca09650ab282b5c3dae1777047b82e3c3e3e16df0eef828fc2c7e1641062e82574145e0baf0ffc96ddc2be6160b1280824fc2c2e1e17058b834ec2e761ebb04138249c15f617490afc90e9c11be40f70ff8833b42f6940f78b4882cd42e6a0cad0fd68770c2ebe0bb51e54941b2f6ef0bc30fda56dde9a2e08450b92822949aee08ef0aec9b5dc1a4a4976b6bbc5d249f6d4d77856187ed43c4e0927069d85cec10f61f7b3f7d525de2fe608250b128fd44127e3a090aed87f6c17fa090b0b458792c19960bb11054823442ebe1563223b9cd1c2c2e0917069d822ec108e0b470ff385e1cd36d4477867382b9c2dce1ee7069d85cec11760abb05c38311c182e08c734db53edee36e67b705fe926dacf6f0c530afc82be4127e081f046287d14b5ae75b706999cd1c3b060ce714b094df2eb6f1617069d821ec19ce0923049a82142d36f61a53b65526de2bf2093eb8dbc5ec410a65e57054283214d9ae08df399b859b42bda362b1a4c8242c3c961f2b058d85a6c17621db11d98820c440e208f11af7825ccc6721f4b04658332c16161f0b0b4585aac1936170b0fed87d64e92e1ea1049f8260417fa16d10baf8558c179a1f931b1487532e66f5dd705fe824fcb06e0c53311b994dc1a6608c53e558207aca6f1d83389b832b42f5a1fed1e5485d7ae26f0d3506138289c2e760abb05738325c2c4658ab04398590c2ebe09a334558264c86b60cdb048588972c46f17b11038977ec11e22d2b0f4985d2c19c6090b345582c6c175958378fd88585c3c2e0b17388b834ec2e761ebb0b0c8211c104e15e7049382becd7ae1ff10f2485ed2d7af1fb10b4882cd42e6a1fad044488fa42b715dd7aaeb8230c6b1227310f115575e3f627ed70f4487924785617b50ff68249c195a173b0f0b92b5afdaf1fb1062996b5c195a1fed1e5485d7c2f5a1fad12e456b5e3f624a97256bc314ce68e0d3305738760c2e760c27069a5b35ec1fa682b29ab8c0ec3c96094b0aa58242c16161f0b0ba582aac11361d9b0aed822ac2e36096b04cd94154e92e5edb0ff6834ec127e177b0b0b92952a6af17b11e15823c43fda174b04658242c3e161e4b058d85c2c4ff60bacacabc7ec419ce09e7069d87aec2ef61e7b156887fc2bcaf17b104298e824164a61b30b35879ac12d6156b048582c2c3e16168b0ba582aac11361d9b0aed822ac2e36154b0acd9d25c127e0bfd39cb91e5c3da60b332fcb87fb43b5a5ca8afcbc5ec42cda156d047882024fcaa55a6a3cbc214c14a6096d2ecb5ae5e14a222c506135ce5e10a608df34cb8294cab2e5d978ff69b65e2f620bb1105497802ab2f166d170a834ec19ce7e5539a35a65e2f6208530f699fa5c3fda3eef0fb65fa5e2f621fb1065685ab43b5a175f047882f343d12382139a392a5e2c2e0b17069d87aec104e0afb377d82cd2d92f17b10bc487db2e92f17b1050e8214c13261e933b8b87b4c3e6615a30ff682e743dc615bd055e87db42f121f58bb8bc287410a60a530671859cc4b6a1fed0f6e82f74174624deb18bc5ec410a61ed30f9997ab43fd94d17a8b3823bc2bb259170ba49289caccd591785fe824fc2fe67e16b88bcc9642c2d5117846192b9c83363588bf0bc5d242bf272e72e1d90e9c11be6417066d82b6c2db609db23f38242c16161f0b0b458782c2e96171b04cd82d2c41525edab20bc7ec413261e9304d19579c2e761f7b06238309c56aa65e7192a85a4455a20b350b0c822242b7147e784298336c2db661b32a998242c3e1609450f228226c2bb6099b0fb690dac3da555e784719479acbcf1fb115aa87fc42f4a0ced05a39c79e1a762e14a8f3c314c2e8e16970bd28ad542ef60d3b0b8b92b9c1a660b332c5590d6cd156175ea573c230c5f5172e78fd88314c110a0aa50ec285614b6ce0d330b0b8785c162e0d3b0b9d87aec10f61e47049385f9c15f61ff1062885ed418320ced0b248237c3e26502b0fbc8207ab6cf0c7304619659c11be358904938349c2e760abb0fbd87a5cc0da08e3058987a4cd736081eacb3da0aca05609933ad387a4aa2cf0ac30fda8249c164e173b0f5d82c1c3b0e7f22ab33ddd1c110a0aa53e338585c1a760ce70f119819c158615d904775f19e18a67347057387b9c2e760abb06138231ce0ce55a70ec187ecc1a6970678b488c224166960678fd8876142b0a55a70f0b82c5ca34e173b0f5d824fc124e0afb0bf987fc42f6a0ced046f90e9ed056502b04c987a4c15c675a78f719a16aab4f1fb106299cd1c1a660ce7069d85decdf5a2e14a8d3c7ec42c2e1e17058b834ec2e761ebb043d8301c134e0ce70ff38201c3c8e09270bf382bec3c4609230ff88590c158608c3064187a2411de17b50428859b419da164906888237c9e4e0ae904498346411721d92a793deb1c3d5269c705bc8238cd64e0bc53ce35ac9e2f626a2704a29e49c12161e4b0f9585a6c176217990ff685704726216093fdc5e49e2f6208530ba58306c2bb608f10f69876b43fda1e9b1e5482c2c2dea0acb04559b8041a1215c10bcc5a89e501271c6a513c7ec4184a) (ReplayFast.packedGroup 6 0x17752c3f5b1fe2fba15c5067c8b7cc2bd1647f8470822ba88ff08e10fe75e1fe3c0e3cfaac3fda77ca0fd687f8f1e824f47211707f8f0382c62a0ff1fb10629936fcbb7e4adf068287c14cf7d77bf84e682384f77d67bf8bc187a4477d97bbf850e879d4ecbe2f3704928f2d4736e0b9d0bb28b032bb7f0c53049999f7a9b7f08012f5f9e6fc1a5e3199359f5e6fe837e309704178bf6c2ac63cfb11c487e4a837f319904178e8eabd7f16e93d9f87984716270bf249f94afc7d2a0bd90ad78876c15861e22a95fdf2fcd97e179f184b5f2fe16ae174911cb5b2fecc7e7a3f325f85d5c612d64bf8ba48e8ec113e1ef904e695b7c547d70bf8feb87bdc2c9e099f056f821fc2afe0c6f05ec85d243df209cd3b6f5ecfe1002693f359fd9b7c2ac617d10fc9823043fce0c17050b834ec11760abb043385b9c3c0e17c718309b0fad27f713f249fc797c612d713fb09f85d5cdebd613faf1f82f642b5e6f5eaf1fd38fc140a3096a71fd58fc2f3e6f5eab1fd18fccc7f098f184b518feb47e7a3f84bb8c25ab47f179537af8227ce5be1ef90ba482344139a08e12bef5b0fe3fae1ef70b278267c15be087f0abf99b7c18de4bdf1e7d8234419de0d2f0aec87be411c2174904e695f7eadbe7620b3efc7ec418a63d070596822b456bd4bdf84918788c3e862821056e8205c3c7a093d0b9d82a9c721155df9cdb8dc1c183a081d04858f262d3bf093b0b5d834ec3d760ce70ff38799c6ae15edf840087ec42c221f90bb6fd0684adbf765f3a6f59b7e3f620c53059687cb42ac62f5ea56fc20e47a0d72df8fd88314c1a0a17050ab1891c2b9bf1e231c108237c43b574df8b3a92e72a9bf765f1def859d414ea4b9cac6fca1c4157168df85d88f1943b6170df9c589bd7aa1bf17b105d8876c415a23de0afafc5dec61396f5fbbaf9e57c6139775f8bbd823ec15f60d3b045d87aec19ce0a67058b8f162a6bf1f3b1cd488b8286bf08a515aa87de478921f7aa6afc21ec14f60d3b045d824ec4875795f843d879ec1a761ebb0b0b8279c4a025d18a0afc20046f821fb0af2fc20042cca1e65056a5d97e3cea321eab2fc758451d9665f84ec82f643bb24562ad2fcc674130e1587069d85cec10f61f7b184e5f17e10a61e0b0b858242c3e16166b058d85a6c19b60bdb04c987a4c2b460ba30f699c6442ce61fecafcfc2e94154a085904438321c2d0e0d3b0b9d82aec2c2e0ae7064b9d7944eb1639f8bbd82bec1a761ebb067382c5ce68d759f8652894046e920cd8a2cfc906c3e1608cb1b909787cfc3d719f84f387aec6b01619f8629991bcb2de1e61230f9627c14061f030ea78577c15fe1f9d0b2e85cbc3dfe09f93ab7824ec16760d3b0b9d85d9c19ce0927142c8300c2eaa7b76ac4fc287418a60d330b0b8785c122e0d17069d85cec11760abb1b4e8221c2b0e1f3b0f838b0d471620c992c7788274ca3e1e9d0f0e829bc165e72e305ec85d24cac1651fb577828747d2a711f0ace85d249dc1711f850e9b87c3c020b1d22775f87e919a261aaf0fc928ccaf16e1fb9719dd84d3fa372116248ea1a8c3f08010fd88314c18424f6f06998c9542c2e1e17048b82c5c1a76173b045d87aec6d3a0bfb041382e9c19ce15fb0ac38791c2fce1f3b057d8e2c4118217210bd082e847a920851156e87a442d2216a90ff885e742dba09830b1e87cf4a3660a23152e87c4c2c861df50fbc963bc9dde49ef85ff8273c2dfe1d6f055782f642e9272e31def53bbe143a5aef054e87a74165e72e31db656bbea5de6aef84578773c2e1e6dfaa977c287410a65f6f2a778567416461f1d39719ea02a9df50ef0f00913be97fa6f092360563be143a0c6506179cb8c64a150efa077983bedbf61dcea077d7dbcbbfa6510afb7c2f643bb25782a7b7c314c14060b0304418753c2bbe0aff0fce85cbc3dfe09f93ab7824ec1a760bfb04438f6b42d51756f9c5885d24e5c63b6d103e88ef2b2df080106299c45c18a267731280821ec18f60a7b0f3d82c0c2e061f030fce859741a76173b045d87aec3c4e0c270fb38279c50b20c030fda82d54192a7d190b9a591be18a60d23065187a8c10660acf061f833fc10ba1e5d065785ffc13f273af23d785e0c2f2a55aea3d7c55bcbb5e0bd90b9d831ecfb5d73af921a855bc17b26ed33ed7d36bc18a15daf8bfd8311cad5d4daf8f3085d24952155af8f488214410f60c7b053d879ec1a76173b045d87aec1a0e0c870fb38279c7b5a0c0316b655abe100216a90f108cc72f55f08010fd88314cd49e08dd06918328c154616a30f51820cc159e0c3f067f879742ffe45e32d2783144cee655d3043d831ec14f60d3b0b9d822ec3b761d7b0bbd827ec3ff60d070b238789c2d4e1fa70abd8321c188e0ac7061382a9c2f4e0bc70ad395f3c8c5e17fd058c85c649c5e2c31069087b94663a1fd10b48822243e694e2f84008770c72a24a830400518be157215f9261782c64a45e178339e7548be7e9215ef054c8f6b42ade15d93759530be100209ed05e1820643af20d1f0b94824a41182156f3c59857bc3f6a08750aec831142b2a408b0f7655f3e2bf27d4f37a794f3c2f8617830b8c9cf3ecb16156ea9e7c20043f6259cf05e182ae42e5208190460831d42cc246b30b2487fc2b39f08010fd8827b41632171905118fd242b6a68cf296787fc42d2250531aa4856043f5a0ae90b1682de42a9a0ab0a967c20043f6209ed06788252410c208c10574832443c421f311aa4828b4896568cf840087ec4106a0d212829823043fe2086104a45bd3e100209ed0bfe82c642daa0ad50af287b943faa08c106168288c10c215b50ba65f53e100209ed04da87ad4fc9e0c950f8a85ff4118217190511878841a420c350f6a8323418597e4f840087ec4f49e0ab90b948230418c246b312145e93e2f863bbaad27c79848ce56a4f84008314ccb1e7f8f0aea9ff2c1a6609c905e48573c2c2e7117069d87984108e17490afc832e4157208d104d188a7417617f8f862985d24f31e5b8f0bae82c0c2e0645e33dfb8288ab71f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bb055d85dec2c2e0a970ad38231c56aa2abb04168204c3b260963056e82d0d980217250462bdc85424208d16e90ba4841761af218f118e744168636dafb90c339c15ce1ee7069d85cec1576177b05c38311c118e2b551d2666c87ca420cf56990b2c8784820b2f05ecbfe0414ddd3219cc3a8c843df26e9ad190f7485d2420bb10468a348471f5dd218b1787e3c77be0bd9237f85ebb1a430ae72d9c85cec15ba0c4727be79486154a17255b10a14862c2e0d3b0673a4483b243169b0fed8a223d2431e4b0aa58242c3e1615db04cd8fd4460199121867a8e3ebc24381211e2e6848615f21ef90be7604862f621e4b04a58242c1616174b060d8786c11e21ef5185f6d88618a60d330fc2876cc3b261f9310f087ec413da0ce70b73834ec1176177b04fd8569c3fe2082d0b26879341291a2218ff38285c1a760abb049d8781c7c199c21955db68041059ac2198cc8f3eb98431f4904286308610021fb106a08584412221d810b78a4f0417fa0c05067a9941c10a20aa577e085cec15ce092304c18760d00420d3b04338585c73a1802184f68331c104e0ba7040a8c4c3df8309ed0abd8311c158e0c270bd387c5c3fa26707053697df4166987c1840087ec43beacdc106a08584412221d81042085bc43de2e3c149e0c5dd4fd69e3c185fe8301419ea6507042882294154a6246cee0f0c050101edc184c2824a410b1cdc18400a8d042cca1e6504b285594171e1ddf062e82575a3820bfd05178ef7c17b21dd90bba82ebc11de2e353cc17470703820a2f1def82f644bda0baec0e0c5ba4180a25ed5fa0830942c4a15c5057c8207c19ea156378608237d6602d2816c608764c11c60c1342608585c3c2e0d3b0b9d8269c19ce171704938788cb15616434e608242c2d36081d0b3685ed339830a1d0ba587f2c1836091b2fcb85bd47dfe178d38e3856843b7a0c68c260c314c1a6617ad256b763063fce0c177460c34ec117616170b739cd1be1830a8d05e68e084b9be1f93049187f9c3b060d3b4ba06fd070e828081046f833d4179a38212e6f8248c3b0637db4ba0c314c2d4e16171bc4834cb0e833f5161808576c11be090b05e68558c3c961f9305d88205c11a2173b0553822334683f6815f20823e415f21ef956a09bffc730efe40d6a0c7ec418a60bfd17b085f3c10ce0a670b338558c1a7608bb055d8211c168e1717047d8245c3f0e2b557f20826142f4abc010fa2834cc3fe20b8378407f90619ea6e9adf20c287410a6a0410ef982fcc178a08250492b490417fa824178208580c12060d030f0e82cbd88821e0b048587cac748e9c8105cc85c44ff71d241d1208d0fd8602bc80d120dbffd84834c21059760906143a085305febc1042c0609030f0e82cbd88821e0b04858772c14563a474e408b24b888331870bf482fa4468e1d4b064587bac2aaa1d550ad08d47be08308530f698e8242bb6090b1b8368106766abb816fc0bfe0619ea8a8135ff77e063baa0cf5454082cbc3b9e3707127a8242c2a96174b0aed87c2c133630d70402917eb77030a1d042985ba48dfe1dd5067ab06045ec224f504338319c14ce094b0aa58752c1a76173b045d82c2c3e160c8b043d8561c11f6170705b585c6c13361eeb15aa83264183a1d5548c08580c1a061e1d0f29829bc2dca0bad05ec8898b23033bdf1f4a9fbec4139c181a0d082f647d2a0a6f404087ebced020ac304d287c94a805f6818aa7ad2042dd21ef924e0a9a0617b246ff044761a06dffe08aefd40c5d842ac20980ed40f88043d3d9a818bd882dc53001aa818b3a9cb8d5e018a8185fe93ffbe5030c057b006ca06180a3886e940c20043cca096504778207c2eea174528b36f206dffe46810f17672063eca28eef640dbffc155dac81b7ff87f3b99036fff042b63206dffe0bb6fa40dbffc185db481b7ff85c3ba90316f705278337c60ae169b0bb0855844011b8818f0585c2c12161f0b0b4d8232c17b630b6f840c7e146d61b0818f0b8345c2e760abb0ac387c1c4f118081ef00adc03fe030c690fac6fc06143a0c65066f8c943de0316e71e2c6bc0614ea1e750b3a9ae4cd40db7019d9a8c3d43b620bb16a80824c42e9609810485877042d3616550ac682073960315630f94895c43b25b3018f3682854103a099b0f858b94386030bc5041285894124a3f511d048576c3fb6090b0b458792d6a030ccb6a80c76c502020bb0f280c2b041301a5018622ac4043c96094b0aa58242c16161f0b0b8d825ac13365edb05926c40615f20d310ed86440617a21688f080dc64410c60a92e080c2f748df981018bd88c0ec7d3608f0ef00c792c2a96ee01848587c2c2e9631dec700cfd445dbdf60185e6961fb6c030cf53cc17580614ea309ccb00cf3c42d9a170b1d0487c2c178a08cb19ef7680618a60aa50ec2b30041a66081305a1ac8063b26d20184b182b73240308130ec978806179a5c7ed100c304c3af1c2018fc985e4c12c63340de00c7ec42d8a08c510e47b0063f6217251ce4730063f620c530bd2856143b0a36a4ca00c20041632171904b4879a461a1f8018fc985e4c12fa2530cc00c5ec411020c810bf087f8410220c11050885dc415ae0a3705008340414e257ff37ffc5dd4ff954fff867a9bb8cc20d57ff842b997fc199a4bff2b7f977fad7ff178335de52ffe155a0b6505ea85fac16160aeb0eaa577fee2fe3f51067a9ec643df24e44b2ffc275ca5fe1f4d05e68775c3df256ff1a1f9abfc2aea6e44bf7fc576c17b6090b0f8585e6cba4156ff85ec8295c8dff17830f48833d4a5796aff850e88c647e323306a97fd71fc15fa0b7d056e8219c1a7608270673877542aea6e7f04e68214ce2fe3f5121bf8588cd6b20c830bc1831cc14ae1ed305428b36c11560cab058587c2c15d6176b0eaa85b943df24d20a1bfc214c2c86301d05619d9fc16661e57060e87b4c175a0945058d88cec2eb1717f8aed82f6c12161f0b0bcd87be4ba416e7f85ec99c8c14ad767f850e85a6c13366121048587c2c2c3a1fcb0555878ac2dd64d21363f87552b8ff) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc370afb8593c133e0adf0f6f821fd9da20b3f56e8bb7462c4a8010d6e8c5dd5c3a216bf64e885dfd63a2160b06978ef7c17b20c6f15af85e0c675a0afd05be9c79c104dc9d1850e8214c2bf23e6cd8e8c5dfc2c160bfd794078746143a8ad15568875542aaa1f0b048a834542e16179b122b73b4717c2e9210b128da853ea21d550aaab014419ca1d9b04c08242c1342169b15fa826c355a308cb04cd8fb7b15a30ceb770085bab65a30a1d626887e9410ca0c650b6b87ddc2e3e09df19288595419d61eeb04858322c2bb61d4b1fa88c3d42eea3a9137af7134610021fb16aa885d043aa20b510ba887d442b6e15770bfb82e041882cf51047c87be42bf217b705878582c73e2af50cfa8c5c2c6a0233ded7a8c33d4c635cf51c5f0833dd00223b35067abed442dd2c44105ec87764a0c5fb518bdb8287410a6801140408ecd415ee3707127a8242c2a961d4b05a587d6c3e160c8b0b458266c3dd609db040e85555eaa29a9105877d5462c1639f15940755462f62085367c887d5c3d1e1f1f0ecf859c42aa6b1510b1282494dffe1fcf132fb110362a391510f7cab20322a31dd547288782c12161e4b067582c6c2d360bb1060e82eb42fea1d54c728e11441762b2510fe7833d46e0e38f562208242df8a20bd90ecdb3144135e155f0bc187a442c1652bcd928cdc1c12161d9b1c7abf14598a2a0510aaf7f14615d616eb058587c2c2e36099b1eb67314780a216eb0f7587c2c1916099b0f6d830743fea0992c228c792c1296154b0ea58242c16161f0b06458766c2e36099b0f758307580a20bacd028c582d1501c051850e875542aaa0ce5047282604162a0b9cd7c8c5b445d69cf91e948857cc194a16a50ad282e942c16080b05058940464aa1617048b82c5c1a7608bb0f5d8301c3e760a67057db36452b221e370eef833d4613a319905979dd8417b2d1910537736462bf2369d049f85adcb726ac20cac8c2874766a1dd548c885e5c171e1e01058e833d4613a31990b8791b0417b2088f68c8c7a44f5799191850e8214d0102e311127a8dc1c2a961d4b05a58242c3e160c8b0b4585d2c3eb615db04cd87bac13b6081d186b85dd42aaa8a914d48c7a4cf40609bd0b3985f8b152316b73d579867b65230cf5257174a46143a97e15588bb2442f2e0b8f0aa787804163a4fff6a087b246143a08535a88b8c45a9228be15248752462bf2369d0b5b9bffb492380111d9a893d46e0e154b05a58242c3e16168b0ba58766c2bb6099b04ed9577c61ae17754788abc45d4227a035508877e476da76dad788c5adc76da0c56c788c20043f624fff32838584412221d81042085bc43de20851045282a94134a7786d588c287410a6e311568885e5c3c6ebd110b5b78c46143a085305c78777c127ebd118bf9857e4766a8be117366b446143a08537f0887a756a231e1d0f2985bfc2fe615f91d9a893d41296154b0ea582d2c16161f0b064585a2c3ab6099b0f758276c183a1d5504c982fd410c5fe11850ea28459822b7e11b4ea2f8500223b350eea833d449ea37070aa58242c3e16174b0aed8266c61aeaa117508daffc93ddaa1194b69e80c2f9d8a118efca7045f822b7e11b4ea2f8500220abf14b6858bbf82309cf0afcadf859fc19c11850e877d5c822cc118f0082c7419eac0116a08c5c3d4d0246c0f208c775419eac0111b4ea0044766a24f51b838552c12161f0b0ba58576c133630d735ff927bc52da60eee008dbb8cb725801185e2b7f83ffc31ff10b48a4403bfc31df305f982094124af040e7f0c273c2e1e17f31c1e6df86b7260cf5377165f86192687c179f069f863ad20adce3f0c7ce43fd21d78fdf0c314c13da0c130f09834cc105a16630fc962f87d242d0e0f9f0c20051842af610b328799412ca0b8f0eef87e042ebee9215fb082ff4180ad0e10612858942b8a17c5057c8207c3f620c53067a897b4175eb4e10b92876142b0a639f0ff887a2555c20d330b0b8785c1a76173b06038269c19ce1fe70f238249c3c4616437570823bc196a17b50b368592419da081d3d638237c2d361ea904859c71bd5c3166958406ab862f620c7306098e4c4183a169b0f4d8242c16161e0b0ba582b2c11e20ad104d8834241622098104989445c11bdb4e1b1cf8314c56aab8e17c70834cccf6e5c3afc70c2314ee8db8e18b318760c7c3a09230b4882b9c88ee173b0abd87f43a1c33ca914d482ec46d420c1d0b6885fd49d01bf6185178ef7c17b21775337e6bd870ac20bfd057e82df45ec2086706338299c2cce0d3b0b9d822ec1576087b04bd8211c168e17170493823ec122e1f8715aa833d4100a670d0fd88314c2f4aa56106999bce42cc6503925cd87fc41272cc2127958fc743fa1a56186298274ce9f58561b7ff82015d7420c53067aa7e84730efa615f308219c14ce0d3b045d82d1c19ce08fb0f118ad5441d9be6184008314d5e42bfa1057385b9c19e616c50b9d822ecb2ae17fb060b83084573a1d92fd30fa985c4c21fe71be88305bd4c30c5304338299c1a7608bb06738245c55020922f130c20057f4208a572308248c73a20d3d0b0b82c5c1a761ebb043d82fec15f616a906108c273c8c3080106298339c15ce1ee7069d85cec15760b870b0b9981c2af60c470f8b8231c1a660c21281c8598c3fa261a50ec96fe86b87667471ce867e8618a617250ec2822e56f42852106996de8613dabba104338c5ec1a7609a70ff3a48041059bba1d79085b9c9602d2a0f5d0e8e843fce0c17069d822ec10ce16170b73833d473a1a3a18fd88314c13dab2a104338319c14ce0d3b0b9d822ec10f60b4704d38339c100e1e47047d8245c56aa0cf565908c2743c46317b0491820b43b060a8d069985bcc3ee60b43066185e943b2632e50ac28268c2e721ff10ebc87a254242dd21709085ec43f620c530ec2856141a661ff1063987a2411e239310ba58332c1216168b6c906ca8799429b20e950c27b419ce16e70f73834ec11760abb0bbd8585c152e15a70463a7083994309ed067ab2c855e420ce70b7387b9c1a76) (ReplayFast.packedGroup 6 0x1639047f7fe263ffe16390aff77e263c6a1ed4cfc4c23f413fa0adcd7c4c2735ef123b3562207de2614ea16750f3a98d132f131fd91c588c2734f13179504e69537b0f133c91184e7ee26709a0922ddc4c29d4e5c5db89f5c485dd4e5c5eb898b3aaae26139ad550e5c4c2bd570118b898ab1820143f25b389850e8214c15c61ee351c4c7b4c2b460b9cc1c4e82243b36179b0fcd8242c3e16168b0f258232c1516f088dac4c7ffc2bf21dfecac4c214c183a3861040e7162614ea225926af834ecbebdd9898b7e87f0c178617c30bbe8d3d313131e4b0ea582d2c783a090b064585a2c3b36092b04edb82237d1372e30b97977db3d131e13049c7ba262ef608fb057d834ec11761ebb06738299c5745e689850e82f14104a3f5115f88e8242bb60bdb0bed8242c3e160c8b0ee5833ac2f36241b0bf482fa4d36a0bed764482f0418522f9f0f2a7b226143a09810f14856842fba1e54da44c5dec19f6775f069d82aec110e0ce70f838588c158617bd054c88b942c7a3808c444c2b3453d5f0898466b540361131db105189a37c11e1e089ce8482fa341130a1d04299a0ac13261e930f7182b8c173a15a30f698576c17b61fdb048587c2c2d161e4b0b85ad4030e13178319d67ec2619d616eb048587c2c1336f908d584c242c3e16169b046582f6c61add309850e8bcdd710239b7060e820747932090b067589adb3a130a1d04c9b04043d25cd0985b48b6831a131fa50b6b87ddc2f1e089f056f8577c107e0c3f4c847e4262ceaedb0dc84c58e57811d9098b1cae023321316396704833d5ac1289099e408219c14ce1e67069d822ec3d76087b047d85aec71629ab0ef04c7fb42f1a1dad38c86b8263b9a3f30e704ed82414ea0af566d86d8277012d609e2f8879d55501e6098b3a9cb8b4c1317b1050e8214c10e20ad10f56b848417621fed0f258252c3eda090b05858294c18361d5b1118bdfc43bba17a2de04fe024194a16a50ad2b302358130ae120af73026174a2501192a8245c162e08bb0f5d87cec15f638b175587e027b7e22906dc04d4d7ce1bdd809850e8214c3c16170b05458242c3e16168b066d82f6c3f3609930f4982e8c3b46794adff8c2e8c1739dff1856898c633fe30c311d98876c45ba27f7cc7f8c7db43fd9f7f1856887ab4176232ff050679fc6188a1e45059871fc62b9a1d5ec3f8c57342efdfbf1851c83014ed01dbf18b1c8ec5c7161ebf18ae38e6246561cbf1869d822ec10ce16e7133874fc6180ee8c10b0378fc63b9a2588d1f8c24ecec320d3b0ba18339c3c45ddf1856185b6477521e22d6f8f014457be1d9b04c08d0dc12160a2b0eb585a6c666dc5f18fffb36c42bfe0b37060787d3c119e085f062f85f7c3fbe0a7f0b3f87dfc11fe9d310effa7bc413b20c391def87cbb3de31fff41b887cbc3df23dd71def8776417b28be14ee0a00443f8a1eef0f3787cfc2b7e3b350eba87a4449ea154b0ea587c2c1916099b0f7583074103a1d550aaa832b42cda1d65060ab03c410f60c7b053d859edb6e20d3b0b9d822ec1576093b0bbd827ec3ff6098704338585c152e0c87060b8231c56aa46435c1887c94a785c0f1842882e94114a0aa504d28ad54b876177b0fbd823ec1a76173b045d8221c108e08270ac387cec2f0e0a672f9176dc610f60c7b053d834ec2e7608bb0f138309c3ece0c75045a87b0c10860802c1b8c7ffc180aa2710afe833f59da20add0f9f8219c18ce0a670b338799c1a76173b045d82aec3d76087b042382d1c194e1fe70b8b82eec1a8e08fb048b87e1c2d762b5523218c665dba208010fd88314c3ffee1d10adf82f342ac60b930f098204c12720d330ec293cac2f4a0ab90f10bb0043d8a08190460829242cc2309d18c6825342c6a3cc8d138fd1c48c861617048b8fd341a7608bb060387cec14ce319955d87d1c618a61fff65d882be43c3ebbb1049d82cec3e7616bb069d85cec11761ebb060382d1c134e1fe70f23823ec122e1e6715aab5ec5f7c21d9304b18598c15ba0d330eb4823141632c7e1068c75ec618a6156365808764c1a320c130f3c88103776331990eba9bb8caba633dad5d8cf76c1631cbb18fffa2f853b821f3f0adf82f3456c231991d94b0804142ea221055d8f76ce0fdedb18ba58576c61adcdb18b1ca7cc53362f9b162d8b26c42bbe0c3f4798716c614060cff47987e6c6140a0b9f0b2fa30c333631d8f0ba787b3d1861c9b1e8d88263c3a9e0acf7fe8746c618a69d316e58aaac51e621f5d065182a8c18660a33065b8243c2ffe160b05fe830143b261fe7060b834ec1176093b0bbd829ec63329ab18bba8c273d5630cf5184e6aac618a60b5d058185c0c2c661e33049b87fdc3dfe160b05fe8308c2eea45e2ee58c314d31628f310b81858cc3c6609370ffb85cbc3dfe3bdf0b0585dd43bb20bd90b77b7cc42cdd98b18629830cc14660cb70487832bc2ffe3bdf0b0585dd43bb20bd90af7855bc1586df31971a9ed333e631e4f0acf87efc12feffd0c798c7ec418a68c31050283414160a17050f828235c3aee098f0ec78227c193e159f0bcfa74c43abecd3105fe8bd84105e0c671def85cec3bb2bd318ac3882742edd9d318bf9857e517c2c9d0e698c582d8a620c0504178ef7c2eea0bd933df856bb8a63ced10b4faa4c50262ae31041787be58261a9318f258552c12161f0b0ba58576c13363f51176fb6a0382633b35127a604c62c4ac30105d887a7c11a20bcd396f6b8c62ac629cd0f94833d4b0fe0bcd0f4fac4042fdefc311a0482b74ec323199162c668c61002fc310ebc8d02416f215693b0c820c4118209b10b94823446a1a0cb8fe18c591c3c8e0d3b0b9d8301c167631991ea8630c7ffa20cc90ac785e3c3c9e094f05a7b3b44109eedd14c186e0c618a60bcd14e0660c7c3a2c9d106278573c179a160b0abaa00c43e1e0bfd0602b63046a118031b32f8ef7bffa3ebd10f16820dc13ee0a4f066f85b7c60ae169b04cd8242c3e161e0b0aa585bac71ea1ef90afc824bd40a20b7ef5e8c7ec418a6b2d1059685cb4115a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7a9053a879d42ceab829610ca70642fc209970babbd2a3843316510acb825dcdebe6fff6a546706610021fb10629827b5aad272e34214977dc180a0a05068282c142e0a1f05046b875dc131e089f0acf85e7ccf7ea3f10ad78c665bbe2176f0aecba7a4795229a9131eb67a5dbd2dbe9041682a3517d208e506728a5d413020cbd0b90823042e523b0d69008a733b7d309a70ed3834ec157608673c3f62fa63d3e9de90ba58242c3c960bb10ed885b4413021e310bf78784d34619de99ac5882a3dbd317b10f0585c2d5f523807048587c2d4c121e4b0465823c43b620a31162c85fbbb3d31f954474a87a3d3d30af96eb485fbc2c0e2c597e18822ec681216e71e6d687a610020a1d04f68f2a45352263d69748792c1216174b0ecdacba4151a0915068a820b4173a098104d38769c2dba0cc1069d82aec118208670f03b342415b9b2e9d304b8ba3a5d30bb157c8876c3c5d317b11054823c43c96094b0aa58242c16161f0b0f6587dac183615db0ead825ac446247d5206287fb42d5ad8e90b50a7fc3b1d30a1d04c085c544dfe161d0bd1623a613da1e0b068585c2c1116afa9048582c2c3e160c8b04338319c3c960ceb0b4d8592c2d5608cb05ed8286c1a76173b1fa88301c134e0ce70ac38b684105a1e23104e87aa4151a16430bb7888c42bb2dd6905d89437c3fda17f54eb482553bad30af94114675a62f621db17bf88268411e2e7f104c487d63aad31e61062aa25a5d2d2d969044f8567c2f3ed168ecb4dbd7d8cd27eb4f4b4c7ddc13ee17f768b4625a6140a1f570abb9bd7ba2d3e1690b74bd0a3c2d3be694f3485e5c2b6e098f27ff6f9a6105e0c575214679a610021fb10602884ed0cd2c66937ff8754416a217510fa898c6b8cd365072f6f619a63f620c5304f682c143e0a08d70ebb85d842ac2fa810f058342c2e16088b048582c2c3e160c8b0b0d85a6c139617ab046582f6c3b560a1b1fa8abea410ce0d3b04d3820b4151a223104338319c1a76173b060387f9c2b0e2da1104e87aa42ede8a2904d19db2c11c61e130bf78311415f21e39043c6bea667b61607045d85b9d6f533a7130f175ea737520a050bab825dc131e089f0acf85e7c3cbed2c8cdd4f8ea42ca209970adb855dc3eee09f70bfb8783da591e3a9c1d4820dc116ecec8c1d4c2874dffecda96ad482a743beeb1a90597736a62f621f010bb885cdd0791d5a9f0d4b66a416ee171f041f830bd555208e17554766a62f6289a9054087944141eabc8c4d4f46a58791f1a9d55487553635308e175a4746a610a60cd36fe4786a62dee0a4f066f879fc60ae092f0b4d8266c12161f0b0f058766c2dd6eca8db54c2ab416ca0bd505f585fac12160b0b0aed87a6c7ea235a2cd54cfd4555a1eaa9c5548287355530ceb1d448da8315530865063285953655394a90f1685f5c106e16f704fb8567c3cfe0ccd5654b52051e61eca9ab2fb014359530a750f3a859d5e9536f5f27ffb52a63cc28428ca54ec0a414ea16cd5c1487ec418a61e750b3aa3ca42e5a08ad061b857dd47e2cf290697830146332a0c916d085c65d452f801063385cec124e3bbb0bda73ca611c272e2c794c20043f620c537a1485ba4180aa0c97e14828141a0a0b050f8285d5c11ae09770ebb8263c113e179f0fe999efd47e215af18cc8b6842e32ea290fc985e4df00209a30471825f410ce0c670b33834ec2e760abb06738201c2b0e1ea70bf38229c3c46209d04fa8590c7aa23bbb0bb782ba42fde08930622857642e420861057c82a343a9af8490b36b58a41302176112e8758a610a60d0b0b858e82416161f0b041282a143c760bdb102e7a8a63fce0d3b04338f3eb145330bf0f068ec042d621eb12062878e43f7282299ea885fbbf8535df718bd879845f42c749069d822ec2c2eef00fa14dfad508521e61621482385485317b737af710a611c2082ec214dcb8c105ebe88dc14c22dc3c1e1e5f0abf879d42cea4fff323fafa23605308537be48334c2e6e08b70f078797c2afe0ccd6fe4d3ffc115e647f2670b3f2617b2ff8104b77df262f6216cd6e64b3b25a7920a810b40859443ca209770efbaaf24180abac8d5e4c2edc11c2762105ec91bfc3f6dd3c9d764a0f24132e17f761e4f0725d69183c98bd8aa72411020c810ff08204418220a1105b885d5c146e0a010680829c410ae08e1416492ffcbbfe09a505ecad80414ada9c9d0e4b2726143a08530b4e85b4c2f3e0b2f0470a5f8343938f3160e4d11fdb69217610ab0823842e1e0c2f04c06bb26180aeac8e764c20043f621e410bf082fc42b2e17970fab85b5c3c6eb4c955c46eb27d592165104bb93ffbd593e2c904cb856dc2aee1f770bfbb4b27b69292c9fd40bad23c593d4c90f30a3cc5059317b105b885d5d3001dcc98feb87bdc2c9e099f056f821fd9362b4c9eda4bea03a993c8c9526485e7c9ffda4c9c26485d5cdffd84c9dc6482814dffdb8c9eda49bffc131e089f7d40b26c39193097767a462326155a0b652350828347ea22b210b0d68326180e16070f03834ec11760abb043385b9c142e3c3ee7a4c55d5a7e217190abab4fc462f6d8c17c008b6838e931607060b8b685f0021718eda4c5c2c4e6e9f50f5a4c27358be1ab498fff858e418721f2ef9a4c24ec3e760d3b045d87f9c122e2abae1a4c7e0c1179834984008301c2b8e3cbb0b8c82c643daa16d50f338348414c22760eaa4c5c6416321f2953f0695263bc2b148e2a4c314c11aa15c705e385f1d32930d3b045d82aec2c2e16e7050b8faeb62935e5f0ae38771c178e17c70fe3834ec2e7608bb055d87aec3af61ffb0b2382f9c2c2e157b062387d1c2dce0a1704838788c5b4217190629a09241a661f730b798bfc42f261d930be687ce411720b791a4482ac304931fb106298274c3b0a16633b6587e4c2f9a1fcd0449859e43cf24f2b1cfd85e93489316e94424711262c72890965c47e1263c968121048582914146209ab05d58a15b10931ef953c47c1263ffe08cf0b058573b20930ccd7bc48e77b409316752496701263ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e155c470de617b2a448c1bcc782d5612170adebcc29d42f2a16750f3a858e4139acf292efb828bc3cc20bfd6cbc9cd1c162e71170f5d82bec56a9d979b8cf87d24b2ade979a8b3822949aedc9798629b49e4160617030b19878cc2c6e093705fb87fdc15fed6790efe82ff42e5eb1a9053a859d43cea09cd6794759e780920c2306738279c1a761ebb049d85dec3cf69ab10f308c6647162172f75a482735e4b1d2798bcabe1e324f317197c0082c6344f31ef91e7889feb04f30bd944247f1e615a215b0de3cc22842d621e8d04c085b041419cc798bf68e4c42c6208490ad887c85ca01e479869d85cec19ce1e171e2c7e1e72eb209cd783c761e610ce0a67069d822ec10f608fb4d587c1e78bb281390f30858e418a6b7b9065182a8c18660a33065b8243c195e0c053b6587f9d9ab20c16dbdcf1ee42ca2159704bb87bdd1901c7b98fd88314dab7280b90f1682cb42e5a08ad0feb830dc2bee164f04cf82b7c10fe157f059f834bc17fa0c05441cbea042e1617750f85ac74417b69aa90b5f756e63f620c53050283414160a17050f8285d5c11ae1d7704c78227c2b3e179f0f2f85a7c105e0bfd0602b22e414ea1e750b3a821544276587f05e699efdd3d2fa810bb0855857432ddf10f4f856bc3c160d0b0b858222c5b4217190bb7abea412160b0b0f858322c3d5217c90aec8219c2b161f2b0b3582c6c2d36178b0b558346c17b60a1b069d8fd442dea0ce70f118590d3172178d0ff6b782442be7190cc5ccc27c3eb20c454114722e7f502170b0bba87c2cb0fe0bdb05e68fd4555a21e9ec05cf5ce417fa2f611cf88315c10ce0a67069d822ec10f608fb755875ce610021fb1519cacce4180ae3390ea882d442ea21f5104cb87ddc13eeb539053a98c6b6673092f419c829d57cd1e339f09c9bffb467308b70f07a1a030673a1394e9c85f84132ecc80ce9ced4e418ae17b70bbabba259eb1f53985eda6aa36a73e5390fab855dcdffde539f09c9bffc2b6e17f7067bbea043c16170b0bba8242c3e16fbf10b4d8232c17b68e01057b784e62eeac668d09cc5b5c3eeef480c09cf58e419ae16d705bb8227c15be083f061f830bc1472af014798758e7747216510acb825dc3dee160f791c82edb7473b2390691822dc3c1e1e5f0abf822bde4730a3937ff6c8e70472f439050287d5c133ee5590fe7608e62fc209970bab87f5c3e6e08570602828e55e0282c8fa1cc7ec418a616395bec82cb42e5a08ad061b857dc3afe0b3f069782ff4180aeb49441cc29d547e2ba1918cc8b68467b6a03984008219c18ce0d3b0b9d8209c124e8fd90460829842f698fd98ff2832441669b7d98fd88314dabb20d05058287c1411ae1d7704c78567c2f3e095f0b4f820bdd6920bfd0602829d43cea587f05e699efd47e2ba196ef887a7c2b5e31996eb485dbd860215d95280a08a3abb3eb494aecc29d43cea16752efb71766143a08530b74b0764153a169d0569828dc3bee17f70bcf821fc19fe163964e482385d9b1c1d98bd8b9b643ee20a0505ab879dc2aee171f04cf8297c2cbe447f0b1cbb36565a1e6d9e56c87f5c3dee164f056f855fc11c2f3190bbaa2265d691cad9c66c87a043b2e17970f5b856dc131e0a4f066782b3c3f1e08e10b1cb3705d9b3eb89053a879d57d118cd9d44cb93642eae09770f2fac6a3c9b39f590b1c85dd411c217b1446c85a043ca2159705078583d579188d9bf5a8287410a6bf59406c8267411a61737712c60367d69208054d406fd661a461f3775a467d662ca209970f07ac6a39eb3310717b08219c4d8aeab0ebacc79d5523197598629877d58ab20d23065182a8c18660a330f9b832dc2c1e090f05678597c187e097f067f83335aab2b4c9053abfe253ab208e106576756617fa0c0533658764b9ab30d3b045d85dec14f69ab0eaace5164195ee559851ca95675e02eb48e2acf4c6417fa2f6104338299c1a7608bb043d8209c11f6ce59050282d5c3eae1e770abb8267c14be1fcf0666bb9653cb3f25975a47b9663cc216394d5873966143a08535e2c826742b3a1f53046985cdc116e0a0f0f078797c2afe08af0666b49643cc2163975587c96614ea1e757304749662c720cf5712cc7be59f92af8905e282094a619bc59e22c878b43fae1ef70b2782b7c10fe0d2f06668238528b3ea990b1282495cd11c4598bd8bbe64150216810b28879442aa21d710acb825dc3bee0bb70666a23242c7280590f30baac300b3bf99053aa4e637f33762105eca46643f6def998bd8bf66411020c810bf087f8410220c11050885dc4132e1757051b828041a020a71042b833342c72b31971cc829d43cea93998b3aafa23c733b6a92eff82f6523320a56feccc287410a6f9990b4e82b4c3c6e17f70bcf82cbc199a1639598c8775419eac5b175c4b3ca3f3338c9904ec82495c332092f0666b86a414ea1e7558ccc59d411c28428c8ccc33d4ce45e199850e83335ad320865063285b5c3eee089f0617a6ac43cc209555f80bec259131d699ce4c82f6411c2ea990bcb856dc131e088f15aa85dd4e659ea99f98caf2642eea72e36da4aaaa580a21d9b0bcd8242c3e16169b04658977b79331e7505b2bc6a33933082f062b85edc2e1ef898c64cf6264185e082f062b85edc125e170f0666858e5f133b3195780b3b43b13316cd784cb86a551331675644cc29d511331e7567947c2662c720a1d738caec64159216c90bcb856dc131eb3190af4828ac3c56090b0f8585d2c2bb6099b1fa887be52091e7198b6b87ddc113e9ab10f30a3423763308e13b2fbcc642eea84296da4aaaa55be1f3198b3a8f75b66331e614d5874c662c721fb10629acaa43e9aea190f1682cb42e5a08ad0feb830dc3dee15f70b278267c15be087f0abfb246411f20c05069782385b9929919bddfba46614eaa9198b3ab3ca3923309ed6e64829d42cea1e756794834bd47e231996df4820b57432171919ed8200410ce0c67069d85cec198e08270493a6864166a0c910460856542f69ba198603b2fc42c0d9a19b9e182003d433) (ReplayFast.packedGroup 6 0x9ff051ca4893ac4bba25050285d5c131e089f0acf85e7d3849ba258fffb48942fc209970feb858dc1a6e1f375912c28e5c789d2258ef0bad23244bac2504c78227c2f3e1e5f5ba28324c2fe69c25e3f8a9093d84b17831ed66b096dffe164f056f821fc2afe95450bf9acf15484b15f96212c5e55ab89842584138309c1a76173b0f138219c140e1dc718e86209613da093b059d85aec1a76173b0f5d8301c2b8e082704d382dec3d4e1e670b8c82c65378a0add6684875a412fa157d065882b542daa174d0f72830b3b78b098314c666f1613061f3d069a6af162e860bb4e5e2c581c11760a7b06286cf16192687f0e9e2c23e5758993c5c1bca4b23c78bb7e127ff832942d4a15a505d28940464aa0917058b822ec3d761f3b057daca43ab8b92c94ae2c782c2e16090b0f8585a6c19b60bdb6ce2e4e14132599c5850e82a75ba8a1ecd476282cbc1472b7e127ff832942d4a15a505d28940464aa0b1766d887aec3cc20afb755863b162c72db44fb62c7dd56d8bb9096cc4afe132d8b17490ae6beb142c721e756da27eb17e4720b2edd62c7ffc2bf20af90f7cb1d15ce8ad2c50f27bf51414fdd2c58fffad3143bfe1d5f0ae78343c17fe0ab70f1f87bfc161e177f0bffb95142f2a9144da62c7ffd098a09ff069b8203c2fbe8544c262c200418a6cef904e48572417921d8f04a785d3c3d9e168f0f87828e417fa0d1906038281c1a76173b0b238585c188ef7450699823154401f7458ec296bf36e8bcef90eaf75d161926b588cba2f3be41a1de7458fffa2d134e8bcef90f1f71d163ffe0cc90fa7b3be4139ddb458bca823851e61eb45dd228f245b211cb45f91c8215b168b158f042fb3be42abdd345840087ffc1282f785059b70d179df2093ec1a2fc8e4125dfd45e77c82dfb7a8bcef905ff775179df216fecea2c5fcd4c89ed45857aa35143cc2ba44c6a2f0de5b48a1d6edaa2c253c2cfe9545e77c85dfbca8bcef9051c82abb8a8bb9055ffc61516139a1e750bcabf115d6919945a3218585c162e0d3b0f5d821ec15f6eef8e8a2c29d4ff95914584e6879d5f88ad550e0a2c20043ffe09c90ae4877243f2e1d8f0ba78233c3d9e0c4f0ae7bc1243e1e0c0574c2699162b9ac244e322c55a450398645972c8214bf48b1ff91ddd6e917b88ab808ed22ea8147902d908f522c5d250b09aa4584298232c19961f0b0b45b2e145bda8b850fed89963848b1e754a22bf1162e92b8817d4077117b0f23c80ce22c2004163217196aa4855a42e522600da22c7a4d67120992ca22c79d51089e4458ba58232c1996090b0f8585a2c19b6179b0fed8264df70a1e92c422ec1146e42d308d822c28742e9608cb048587c2c19d6170b0bcd89adb7f0bf80914318f20410ce0d3b043da1e231f0bcef90f7f7de179df216b6dbc2fcc649521d785e77c85ffb2f0b16250492a9e16178a08255982b9a23f70b0a1d75c28214bb70b1fff69c2834dbd70b09e30b71a8e23970b16db0f4962e16143a179b5ff88b7b3a70bcef9055b64e172b121e92f1c2c324c2eeaf9855ec282e5d1e09bd85c78282004199209c90ae4826dc2b1e178f0f2782d3c2d9e0d190ba4b16163e1e85858bcab4c13f30b0c5306038581d32921e06f4c2c2a355e0ab185042762616acbe3dd6f8c2ebc14189db1858ba485b35610a1dfd0be6a62141a321f0f0f7c82bd5090a1e611e788782c1a16170b0445b6d2412160b0b0f858322c2c36169b04e585eac11960bdb0ed58286c7ea22231714287f9c73b6cc84f142c5ec43f26179304d18238c7de230bf04789031414622856e642c305c142e08bb055d829ec2dce17c70528b7e2412458485e1bc8323c130a17837dc466216180e1e07069d82aec2c2e0a1714246c217a60a1f0f05fe83464180e1607069d822ec2c2e16e76964bbc1614ea7346d782c2f35ee0a8f058ba4b3be3ee0b08010664827242b920bc905cb826dc2b1e178f0f2782d3c2d9e17494982877f417fad3050f876cc167412565ee982c7be58a099305f682858e41a321f0f4e828558d171209852c6f674179a0a0c8ef682c301df9f21e06e682f0de43cc21ef9628282bd517120a1718c088b438a0b09cd0470a6465d691b9058fffb3be41a6e080f0fa785f7c3fbe09cd48826c4163dca0975570464417b80ac205053ab7815569216e90feca0813bc0b1fff0402b9815e00a1f2f4102aa8153f122b611c58b4013cc0b1fff0f3a859d59e521f2f3771b7be5fbf22b6118cc6a81610ce0a670f33834ec11761ebb043d823ec2d769788e102c5e55d69182058fffa09e43cddbc0584ecabbe3b80b1e6147fcb60143ffe08e17d4087cbc2e160c050f85bd4e42b7e1d75377199b2dbdf23620ec02c7ffc14ea08e10f9783015f3f2fdf8f802c7ff47ca2373ae802d357d400a09a562c46801656c2ebf16b008868c4075bff98fff87cfc2d9af7f957fcc27655df28ff98470aad23eff308050fffb37e5dbf21f2f55fc833f42bfaf5f9056ebea05b6920a7537716afe707f20b7541a49bb8c1a76177b184e9574c14f64b01493c60fe7a592fdf9853a9bb8ccd9655d3493c7b7e63df208e150fc737e63cc2b9f97afcc7ffc2f2aced1053a859d43ceacf290f97be7e6ddc6def8dcfcc7ffd63f21f2f0bcabad2414ea31993771bcd2363f31ef950fc747e613c208c90fa4ab02343f317955e4cbcc6577128be0df7cc79f41729def9867e857f415b9eef985ba8c2735df3a44955a473be61002160b64bc87e942cca1e6504b282b5c3dae1777047b82e3c3e3e0c9f0b6f87b7c3bbe0bdf051f858fc3f02164104aeaf5e42c721775767c7f3e61a760abb0b0b8285d7061ecf9fdbc828bc17fa0c057fbcb1525d69209cd0f30bea043c16170b6da48242c3e16175f0b4d8232c17b63f51176f83074b9be0cad0461a1304b5ae1f49388b7fde63e9aef7952a4bea0589a1ef798f0585c2db692090b0f8585d7c2d3608cb05ed82f347ea22edf046f7ede7c6f2080558d4b15243f9a93790fa685d7c11bedb497490a89e326f317cd62a478de63bfa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b0f8585a2c2b7e0cdb05ed87e6c3d2609937dc2b4d5356ab1fff7d4090e9d3aca15bf69aac787dc7ca0add051ea4f9386ab1fff0effb55543e5e0c050eba9bb8dbdf28d54e6aac59d527898d55aae999dcc67b5b5559d04bea03aaabf9550eeab95563aeaa5558470bcc64e5c69ef0fcaac7f35328a9104ecaae29558e8a895578aa8337586898955846eb5e13e2abfe55677c9bffc155e17950eea833d502abb1996da27f956100209c90ae48573c109ec58578248301417faf185048cb8e14180e16070fe6834ec117616170b73bbc152592339d55687295615f284c4c52ac324dd8aa0cc905c782b3dc4ab0cb50bbabad14ff96170f0470b64943cea8428f62ac32d518a9ac558b3aa571513098c55dacaa2e558b0a177555ca87755d48a0caf0b17a9094bbee15f97d408782c2e160a8b544a8242c3e16168b0f178336c17b61f9b0f498264c11c6fb850be7877e5cf2a0ba5045282a9456aa463b0ec1932b3cf2b0c51388b821ec18f62501069d85cec4bb21f172c556ae57d48a0caf5b6262e5610021e6504b2833742c7e0a2f04fc85dd53a8add94fecaea25479e28388eecae9c5411debb150eec82ebd2e4a3cf122cf6d6562dd208010eea833d5f32a09c90ae4af853f32b080154ca8799412ca163f678a6a65618a6e3c5065187a8c2ba60bd3065fb65e4cee61795414a83145812a087b063d834ec2e76177b06838261c2b760c87534a85e0d7e29a695840087ec42ade0c990afcbbc541586209d2d2f9712c3c460cc50460820643fe21fe506488774416418295840082a94134a2b550bbd87dec19f615f9069d85cec157608470ac387c1c663a0ab90be8824a41182156f064c9712dde29a8958f0585c2c1516090b0f8585a2c19b60bdb0fcdad113812b0ca50b5285694f55dbf158b1182b0c1532edc0f78ac57bd5e2b15d9658a73c574e2a08ef5d8a82ebc2bb217950afcaac534e2b0ac374bc8b8d56a4a7b4cdd8ac5e0c3d225be335cb8adb3562b0baf658ac20042f6208530fffbe994195aa0e54f0a827242b921f970edb8253c119ec585067aaf8543cc2a4250b3aa7995f14a9d65408a82714190a0a85311b82eb41636171b048582c2c3f960aab0aed8252c15b61ed30ed8bf6943d258115850eaa05410a5be15aae987fe412319e158fffa58543dbe0bdf0fefa90952bb29e657d40658563f621fff650a85fc4126e0b37062b833d520ca1e614aeca6493942b1fff490a85cbc1a5ebee50f9764856143a08530fffa37942bfe0c0f0b3f823fc3e7e1ff953f287985324a31990b3a824ec3e768389069d822ed3cca9d650b7d823ec56aae015540ad1f9c3d2609930f9990d6c52ea0bdd4ff2780563f62088504e283214150a62370f44bff833fcb0a1d23f387a4c1326685b0f6e8e36c161608ab0b8d8937b4fcb1d75377199dccaba61fff4f32be295f50215bf4eb28787dc7ca0add0bf2a4f963e52c2a4f1f2c20043ad209950b89824642e5208c104588598486be32590edd637963f62a5e50ef887fdd7dc995e58f30abc053249a5e58629b8794160617030b198774c2fa60cf554f2e279593cb16755212627968bc61623065285a942b4ab8a4f0f2f739419ea0c536f72830cd7dcb9e65755277b963f620c5337ff85cb4115a0b3f0400a7995f14afa810ffc85afd3aca0c1f7f3282e9542ca5b9304338319c3cce0d3b0b9d87aec104e0bbb0b5da3f65407208c10458856542cc1dce58fd88314c3cc29925053aabc04115a1d7f059f8c66412760b3b0b5da0e241a76173b0f5d85afd3cca082705b38799d3aca5b93060fbf595b78a0adcd072c7ec418a61fff068282c142e0a08d70ebb8763c193e1f9f062f8257c105e169f067a87fe53ccaf8a57d4087a7d3aca17ef66b28c664167616bb0b9d87aec16ce1e672dc9bf59415ba176360b27f5962e861d6904ca9be4b3acb17b172229e80d6111cd658400bf994174aa1652dc98219c18ce1e67069d85cec3d760c0704238791c2d76f165065cb19141231f165840085ca4103208c10458855e342cbba194e22705963e521efd14e67f997978a2a592dc9a71133ccb08530f0585c2c12161f0b0b3582c6c2ab60cdb05ed9f17c13261f3370807e99610a68fa50aed8776c17b6090b058587c2c2cd60ceb0b4d8556c19b617ab04758326c11b6170b0ad5830743fda16750f498264c2ce6f8a50bd8828743eda1e450ec482c94150a08630f1c858743bba17e30fdc821a42e2a09810bb08255320cb08010fd887ffc12820d410b0882fc42fe20937059b832dd5a4a0c56c7d2e9295484a167576d285ec410a609c5054287b4c5a56176d0ff685a6c1336090b0f858782c3f960aab0aa585b6df5021e930ed885b8dfb4b0a730671830c41312ff00f6d2d1f9deb4a3a0904a2b2a93eb4b0a1d0429bea043d260993435287b4c2b46297504de856f4157acea50ff6b06943eda6317364b879143b621f59119d8792b834b089b064d8242c16161d6b067587d2ccdd22ee4e752c7a6c13360b0b0f8582dac2a9616eb05d896b245dc986a58429825142ce60b25126487fb3d54ba4257d40abc03954b1e0b06858e82412160b0b0f2285a6c19368ff0e152c2004cee655d3048c855a411820c910be882c84137615bb069d85cec2ef60c7b184e69297be4a98a504a2b6293f14bfa8141c46e296174a7aaeec52fea04b2cd98a58429a8294190a0a850f69983f415c61fed04cd88b243d25a0a58592986cc2cd6090b0ecdad113be4b0a1d0f0582a2c1216168b066d87e6cf8be309b0f4965c962f620a1d04298782c1a16170b0545b602412160b0b0f8585a2c2cd6169b0aad8336c19360bdb0fcd9f17c13261e9305ceace2419c657e104316b496f57ac668e692c2f643bb24ba2fa92d597d6f09b525b88b89403aa4b08670533834ec11760ce7048b8940471f5b925c912820bbb24b08e166d8664963cc2c124f492c7ffc2ca209770f7b82fdc101e160f71e264496180e298969f8684962aea7346e092c214c3ffed62506918234c19a61737045b8783c15fe) (ReplayFast.packedGroup 6 0x1dff5546aea3614eadb497d40825d5d691aa8d8eeaabfe5e5198a8d8470a2123e51b1795062987ffc13dacd5552aa87cbc180a6ee333659df2dbdf2464346aaaffe43cc2319975a48f2a44c7a093b059d87cec19760d3b0b9d822ec1576087b0b7d8301c108e09a70ac382d9c11f617070fc3820b456aa0a8d7486a64354c12a70d0ff489bc4132a0a1315a08764c2d861663069969c361a32a30d056ebcc3412161e4b05d88234412c61d934f4487ae3e61b17b10fd885d2c11e21e893b8668c363ffe09690eb487bbc3c3e09390622a94341216174b060d8766c4152223104a58a4859819a50d8f25859ac17620b250468822141971990dcf06a5833d21b17b10fd88782c2e16090b0f858792c11960bb1286f8234415a21fed0478832b480919e0d8ff4824a43ffe1e6f064c857643dde7efb046c658363ffe0d19590685d2c12161e4b05d8876c42da209810f188787c3ad2fbe159006c8362f621fb10fff882a412960b0b056589eb43cde0851068885a45bfe22068e606c28743ffe0cbd04be825a43ad20b9d0ec987bbc3c3e08e504d1bdfc4181a26ff4090857b413020a310ac89fdf3a01ba00d0ec78253d0019a00ddba2a5515001b15754ffa7ffd7ca8a9225055777fd6172edb84cffaf8fd5f7ea8f856dc2b3be52daa093f791c82abc3baa87f50b1cadb130feb163940aa7efd6100209c90ae482e5c2f1e0b4f0ba78573d8b0a0a3905fea44941a31e3f58f52a77d4172e178f05a78573c180ac584cefae3e15b70acef953a2a5b54127e1dd560fab8f14155de5f58fff8324d7dea0a03051b878dc2fee0b4f0bcf8777c10fe1f7f4b62ac894165e16397b62ba4653389c1f58bcab6d1411c2db88df7ac7ffde5ea0a755d7a85f84132e0b970bab82b5c3fae1637069bbc8e410ae86f58b1cbad15aeb1baf5cd7abf1d3b5eb9d4557ba66bd63ffe178f044f8577d3eea17def97ac287545ea086506328335d8ce9a2f5ec7aa0bd385eb1fff7e7a60bd769eaa424fe7ac235c3aee1d8f064f87e7d724a0c5ee67ac20041a820937513a6d3d63ffe17e104cb82e5c2eae0ad70feb858dd968a0d36ec7ac7ffc2dd2f4750bf08265c172e1757056b87f5c2c6e0d370b1c833d56d8a08e114f582f64bd459f758f3abbdd62c72bd74d7bac327c2aeabd74c7baf2f152e69f7758fff823741a461f370567830fc19fe15ff7e3ab5e1376eb16e90ef0a579336eb1ee50ee6b47e47162093b069d821ec194e088d046882ec513120bd913d6855bb7aeb0a1d5f3a87a04159216c90bcb856dc171e164f0afcadb15c2ea1e6171e285c3c3bd20a2b0f15824ac12161f0b06458576c13361edb7c84a10a5b389e175c52ab8f143beacfe1047085c3b7ceb0a1d5d3a87e9410ca0c650b6b87ddc15beb6c5433ab8f14185ecf296da2719d66d420a54c33ac59d5f6120a54dd3ae89d43dae1edf0bcabc9d4145e09f9486a7c9d62dd292750f30a09d324eb15f97e3aa88d344eb15f97e3aae1d304eb95d952127f1d7b012fa8117de881f43d260993145e8768c86b5f475ec04aa91479e22fbd10548792c121615db43229a2ab70eb1fb10629a9cd4165a172d0f96822b4186e15f704f882cfd4d6a1ee575da85ff43bc29fb50ffca20933f6bafb5069dbded35f6b0c070ae3be91415a9f7b58f138219d376a0add04c1834d4184e84250b9d8569415ceb7a8cddac22555789ebb58697ba6d59b6a38b11e48824ec2d760d3b0f5dbf6542b8e082706538799c2d7e08d5069a9a1fc4c61cdb58400b26d4790208670f33834ec3d7615c7041385aec19aa8fd9046085a555369e9b58ee6aa6d7fb2a16bee4dac2005fb2a16bf1168877342b8e1dc7187d9357c1a76173b049d85a9c10ce0c270553a3f64161a08c10b4a8c9c45f760ba5062869ad70d6a90d5069761ad62dd2acb518cc824ec16761f3b0b5d834ec2e7608bb0f5d8209c19ce15870b838799d0e120c992dc9adea418de0ca5545a6b2d7916a5b9304338319c14ce2a59069d85cec117608a504138561c2e0e8709064c831bd516b209d779a722d75e6a0c6f779a82b0c10ea1e270493834ec2e76087b06738319c18a20ba55bd47bcd75e2a0ceed79ac7a450e122b5f061382e942e76396ccb9ae500464b2093ad39af94d5566adb35721a879854ab1db35f59a85edd6d89eb358ef0b90d3566b08010fd88584412220c570aeba9095066a90650f30a5763066b1ee50bfea54d413061d836a928c07415ba08950fda8789dc8f20926ca9ad3e4c2e69e5358b74a68d5b26aac556692a5c95ea49d935c86a820043f620c531e40b662410ce0c6705338a18c1a76173b045d821ec194e1ea7048ba1e243aa20b510fa8833dc3dcae4350faa85d542e1afd950bd682bdc1a660b4d047987533346b3149486abf655246ab235067bb6423646bb105057bb6423246b15d771f882f5b446b1fff721a82d5c2aee158f0f8f82e7c10be165f067a87755c78ab6c50fe7aa465b689e435862987ffd3faa1d5d05ae85d74160617030b1b87fdc3a9e08ff0ee985f4d1f0a0c93067aa9094640e162305d2965bc2cea89e4cfeac20043f621fff736a82d042e821d5105a885d44132e15b706078243c19ea96d50eeaa909533aa15f964ea85ba42ffa5b9304338319c1a76173b04238791dd54a1e0b0b8582a2c12161f0b0b458336c17b61f9b0f498264c11c609a37dc2859dc17f20b790b9285ae333ab15f964ea87fe563a9c9d58bdb859d42f2acf28d8eac5ba42f2aeaa50f0585c2c151691256a928242c3e16168b066d82f6c3f361e9304c9bee15aa921676cb6af3be4161de6d58fffa935411020b97056b834dc3e6e0a016dc28324c19ea1dd571e2adb1410ae09f90470b335414ae1e910bc1ab354174a0aa55a448ad5359ab4c833cc17335617b2a0493f7f9787cc24268a11690b671349ab1fff6caa857fc3e9e08cf0fef87cfd86aa1795786aa235614eaa424f86ae835413f21dd5486af27959e52c424d06ac7ffc3e5e15f92ae99bb8ccee61ff90fffa355556aa1e0b0b8582a2d512a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f3046e8328c2d4608330619828cc196e090f0aff832fc2c72e6d50f30a8074195efd9505dfac0743baa1775486a6c07712da17f3517682bd536e9a01dc4b68324c2fe6a2ed5dba6ffb61002a72d44b6827242b921dc90edb85d3c3d9e084f0ae6857e42c72c5850b748775418a6a72d44b685fcdcdaaeb35067a87985cddac5ed0aec82a3c1586759f18ce8261c2b0e1d87069d85cec3d7643a7043d8339c2e2e1f7b0f0b82c9d7dda0c4ee2f6c314df5da0c4f477682b0ceb3e319d04c38561c3b0e0d3b0b9d87aec10f60ce70b8b87dec3c2e0b275f76c588cb1562b5506998214411da780cc776e9cb512da0c930bf9b2c54151de6ed864785e0c130a5f9f121a7ebb712da17f36f92be29335db157544b68324c2fe6a2ed54f27cbb712da0c930bf987b342aeac84cd176c7ffc3f4a0cdd056b85ddc171e1f1f0b6f8777c17be1fdf051f858fc2e92163944b68324c2fe61ecd6d7a7e3b62f621fff0b288794412a2159704db825dc2eee1ef705fb8203c2c1ef23905db858e512da17f37eb6bedb43baae9190ad88792c2a960b4b048587c2c2d1615db04cd8276db389fb6dc4b685fcc2b621e4b0aa582d2c12161f0b0b458576c133609db6ce2829d56d89c36dc4b685fcc59a9fd6d8ae6a25b37adb0c530f16824cc3fae1ef70b278253c133e0adf043f831fc2afe1d7f0ba4a25b4192617f30ae6858e5484ac245053aae9d312db1fff0ba4b9d15a68ac7456ffaad5143ffea72d783685ba43df29c6d04ff857fc101e0c0f04678317c2fbe1fdf053f87dfc11fe1f3f0effb71b5f8da1fcd62a29190c2c2e0917069d822ec2b8e1f3b0533a7e24716208f5101d7f1b6139a77bf72aa771b613b28a8cce36e2555a8da09b70bc78793c169e16cf42c2751b7ef9a97457ea2a5b557a8ab74553a2b75159df2093f0b1cbb515228a09cd60fa7c1b63ffee06d5dd6a5b54181de06d840087ffc139215c90ec785d3c119e1ecf0ae7bc1243e1e0bfd051c830141a320c070b03834ec117616170b73a8493775b1fff5396bdf35ee5a09ff0aff8203c18be17df0fef829fc3efe1f3f0eff87cbc180aab49679682735de5ac54505e6856fded5ac3550eba83384633266cb37719df2c12760b3b0f9d832edbdf20d3b0b9d822ec1576087b060382d1c2b0e09c70493823ec2e0e1f8715aa8558daf62b0ad049ca78345399f6add35682f14104a16255aaab0c034d5b1fff61aa875d43cc20ce118cc87754cd966ee33be5824ec16761f3b6f7c834ec2e7608bb043d8301c168e09c70493823ec56aa8cad057ca7cb3195b1fff4a5687c2c2a96df2cca56c7ffc12d61f1b04cdae2b44f5a1e6edc56e9cb57e5a1e4b048597b6c164a08450bd2ac2b618a615630ec28764c1a661f735f7c823cc18e9bf2d8fffb7cb762029f2debd88787bde5b46430eba9df2b9e5b1de104e6b0d53ee5bcef944aaadd15ca8a093f764069cb63bea16cd040087ffdd79a15f30ef982fcc2fe60bc5041285894124a0d2569a2b1d15bfeae7456716827242b9209b70edb8763c2f1e1e4f04a782d3c2e9e08cf0b6787b3c2b9e3a091fa88576c3bb6090b05858792c2c36169b04e5858e58b0aee2d060282ff41a320c070b03834ec117616170b73bbc13dc5b97857c16b05139c5b1fff7be6b58b5ba8a1f7eeb16ea0b5945a89554ba2b3be5fa8a96d55ea2a9d14127efff54b008a6a3945b1fff04ff857fc101e0c0f062f85f7c3fbe0a7f0b3f877fdb6923f517490b15142bb61ddb048582c2c2c36169b04e5a4b243ffe17cd0adfbe0b78602cc790ef6af1e5f8f260fcd416c7ffd005a09ff0aff8203c181e0c5f0bef87f7c2cfed7ccc016e25552e8acef94aa2a5b557a8aa7455ba2824fd0f99f7cd8fffa3e1411fdd7cd8fffa1f3414fe3a097d408a6a30f9bcef97ea2a9e15ca8ad14505577af362f6208530fffa7334140a1605048282d5c3eae1e770abb87a3c2b1e171f0f8f8267c3b3e0b9f042f8297c2cbe16710aa9b73342c7282cd37ff87f3c13f21dd574e687895b689e9cde8e68782c1216158b0f958296dad99d1cdab2fbdb3412161d9b602887bac13d60c8b0b4587b6c1a56099305f482e8ca421f6cd8515833ad2099d6cd850e87ffc3c160a8b132f8242c2d161f610ee5828ac19b61f9b0f888264c3d260ba305ce82a0c2b7a0b991e59827a3059b0a7537ffa1bd43f9ddccd8ba4b9d13399b17b1042987ffd8e9a1e2d0496834b42fae08370b7b827dc149e1e4f0acf8337c2dbe17bf0fdf829fc3cfe097f0ba4bf5143fda169b0f4d8266c12160b0b0f858782c1796154b0f15857e5068a0a1d1e78b2e15170a0bb10ade893f44ab1c74d8fffb413411f20a255d26827fc2bfe0d37059b8203c181e1f4f04678317c2fbe1fdf0b3f87dfc11fed7450effab5343df21f2ed6a6c7ffc2dd20af90f0fbe535751ac54d6f7caad24ddc5c54dd5a49574d3889f94d8f30be935d29a0a7569127a537780a0c530bca9df2cddc6319933659190c12760b3b0f9d834ec2e7608bb05a38269c2d2e08fb7df08ad543b26166304b1834cc15ba08c50b61994e42f49fa4d8f0cbd7e3749bea4d046e857e5af09ea4d8629bd13412661fd7061b87bdc2bee094f0f6f821fc18fe157f4aa2b4f14192609f90697828e5244a0a755eba7d137e09a884d0afcb4d143dfe1d5f049f82c3c2c72e3c51b4e761362f2e16d7045b833d599e9c84d8eeaaf5d3109b15f90ae77c13619261ef9652a741362e92e04cc826c985c17d1e04d8fffbae342ca2159704db825dc2eee1ef70efb82fdc101e160f4ba2b6e342dd20cf50b1cadb1411c2888905ec9eff43f6ddb8d85db828e5d249eb8d850e8214c3ffef77564c6826742b3a1f530b9b822dc3c1e16cf0f2f828fc2afe0aff048e87c7413febd4519fa8336c12161e0b5cc68d4f42c72ac252b2f822bb731b0a7554c6822bc79e2353cd4c6c28e4ff95c98d8fffb7a3419921d9704c78553c3a9e1f4f63a28324c3baa0cf577ba77a363ffee5f569a2b7fd5a01a0c0f04678317c2fbe1fdf0b3f87dfc11fe) (ReplayFast.packedGroup 5 0x112da15cd050e87ffd12dae2dd066482b242d921d970bcb87adc2b6e1e8f04c78293c2c9e1d4f0fa78333c159e15f969ae85c3d65ba16395176b895365bb1e251b908d0a413d1e2dd850e87ffd45da8f5d04328319419ae16d705bb87ddc2f1e171f044f8337c15be09df0aef85f7c107e0c3f6c6ebc8e4185dd8ddc4b68324c2fe609f9586e829d42e929f74d86ee25b42fe60a55067585bac3dd6090b0f858322c2e9615db04cd87b6c6e42d9c4c7aec7ffdc6ba0a0505ab87d5c3cee15770ac78267c173e085f052f8597c2f2ab35d0b74911fc2e929e58d9aec7f3da6bb0a3951769bffbc6bb1fff5eae827fc14fe1f7f482e6f576143a896d5176af5b562ba0a9d0501828dc3c6e1df70bfb82d3c2f3e0cff4b62a4e7545da17494ce2829d42ceacf290b1cb8f14165db15d850e8214d12da17f3512e82c8c11a6173705078594c3aa617490afc8775467ea0cdb056d85b6c13b6090b058587c2c2d161e0b0ba58226c2e36099b05a5bea0586da682b36cb859d43fda3a9d0fb6689762f620853482e824b41a5a17d7041b85bdc13ee1e4f0acf87efc12fe939d44b685fcd45da17490eea87fb42d36090b0f05a4b25f5020a750b3a9cb8c2c72e3c504976417712da17490afc87ffd4e5a896d0bf9a8bb5f1dae39d0bf08265c172e17570feb858dc1a6e1f370500a4e743baa163971e2b9b5419ea08570f30b335414ae17830f48a8bb48d79939dd176b1123c73bfc1d4b0eab6743ffe17950eeabb675243a1f2ef6cec5ba59139ad9d8629af5b52b3a1e33049b858e54239959dd2ce85ba5c239a59d8bca87755733a082f690e6e6763f62896d064985fcc1472f19d05f8b6133e33ba11d0fd88314d45da0d05058287c143aeec2f5053a879d5293a5b93794eb6a746332093b059d834ec2e7608870ac3bb094413a15af788e85dbbb53ba72d517687fe45b5a15af788ebd273e53ba72d517687fe5b93a2dad18cc856bc167615d90b9daf4c3b93ba72d517687fe45b5a15af0aecbd2762ede8f7505d2b77c3293b08670633834ec2e7608870ac3bb094413a15af0bb785765e239c89d8fffa9cb512da17f3517682cdc181e0c5f0b3f823fc3e7ec2455212829d55692e6d518cc9df2cddc6093b059d87cec1a76173b045d821ec110e09670ac3823ec2e0e2b55718e9fbed7a3a0851060c87a444f11e31d8fff87bbc1532f91d0aecba4737a3b0c5351769fbec10a21e91064c823642db21fe904b48270c15ba0d330bf285d8d8691f91d8fff879641532f11d748ec79bc12521e9104c287e63e23ba72d44b68324c2fe6cb14f08ec5e554c39a11d862985e554c3a1dd5470e82c0c2e061ff70ee985f4d35d98e1dc4b68324c2fe688d55d3a658763ffe1f976d0e698763baafa1d490e8315bf43b1fff550eb68763b1e094f5ff68233b543b1fff490e87cbc105e172f690ec58e5e5d9921dc4b685fcd21aa08e1053aa74c3f83b0c530fffa9cb512da))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| pos 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| pos 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 52] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| pos 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113)) (b1 : f 1 = true) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b52 : f 52 = false) (b71 : f 71 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b113 : f 113 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 25, 52, 65, 73, 97, 104, 142, 145, 152, 181, 193, 205, 207, 227] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| pos 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 16 ||| 2 ^ 25 ||| 2 ^ 52 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 104 ||| 2 ^ 142 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 227).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h52 : (2 ^ 52 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h104 : (2 ^ 104 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h16, h25, h52, h65, h73, h97, h104, h142, h145, h152, h181, h193, h205, h207, h227]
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
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b71 : CertH5.Sinz.extAssign p w 71 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
