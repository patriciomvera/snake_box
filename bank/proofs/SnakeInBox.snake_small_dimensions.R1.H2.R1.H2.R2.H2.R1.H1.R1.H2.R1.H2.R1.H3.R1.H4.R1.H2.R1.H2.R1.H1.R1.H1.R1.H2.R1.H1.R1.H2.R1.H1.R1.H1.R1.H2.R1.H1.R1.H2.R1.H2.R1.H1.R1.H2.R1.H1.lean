import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9329221763) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 90719172731011)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926082057) (.fork (leaf 79791760605864921497911300) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 15944059559941) (leaf 24740152582149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (leaf 42333143932933))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25840603766799) (leaf 25840603750407)))))) (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044522893318))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 88520417992845)))) (.fork (.fork (leaf 114909770817677) (leaf 120900256599710839184916616)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269)))))) (.fork (.fork (.fork (.fork (leaf 122108149311589196837830788) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 100615582834823)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 31337759285257)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 26)) (.fork (leaf 154) (leaf 2080612379))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))) (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125906229436549) (leaf 126945623585573977877397636))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875298439) (leaf 1384489))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702949702855835786) (leaf 59927477723173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 61026049810471)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 33538661720085)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 94300641405253634983526424) (leaf 136902151184567)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 12953575613) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559265)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (.fork (leaf 55530236715013) (leaf 46734412128261)) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 117111747289221) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 56629748359175) (leaf 98531217821735768226848834))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831))))) (.fork (.fork (.fork (leaf 118211393151111) (leaf 127008023044231)) (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 137826103698209809360273604)))))) (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 51132458639373) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 130306155323589) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 1744981)) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 134704470319301) (leaf 117112149942421)) (.fork (leaf 134704738771093) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804250415303) (leaf 135804116164807)))) (.fork (.fork (leaf 118211661586583) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 136903762043081) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 53332690051105) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (leaf 15369789603))) (.fork (.fork (leaf 15504007331) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147497805479605312215908520)) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (leaf 2007157)) (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 68727329300565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833403)) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4210951) (leaf 4276489))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4227385)) (.fork (leaf 4227389) (leaf 4243773))) (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4276551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4276569)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4292959) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4276599)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (leaf 4260223))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4538769))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4522393))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424101)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191)))) (.fork (.fork (leaf 4440517) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4506059) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4407783) (leaf 4424169))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (leaf 1204235))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214255627)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (leaf 1138747))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 942091) (leaf 1138803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (leaf 1335315))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 942099)))) (.fork (.fork (leaf 1204339) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 10201489432) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (leaf 942115)) (.fork (leaf 1335411) (.fork (leaf 94569274638376) (leaf 95668786282536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 11275231272)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124)))))) (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 11543666732)) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 14698266670) (.fork (leaf 11677884462) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12550848566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (leaf 12214558774))) (.fork (.fork (leaf 14698332214) (leaf 12214755382)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 942139) (.fork (leaf 1532019) (leaf 13422362691)))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 942147) (.fork (leaf 1597555) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 13422714952) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 13691150412) (leaf 942171)) (.fork (leaf 1794163) (.fork (leaf 37716295688) (leaf 37984780302)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 38119047188) (leaf 38656098346)) (.fork (leaf 38924746820) (leaf 39058980934))) (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39461732434) (.fork (leaf 39730249820) (leaf 39864483934))))) (.fork (.fork (.fork (leaf 39998783592) (leaf 40401535092)) (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046879)))) (.fork (.fork (leaf 5128809) (leaf 42149421623)) (.fork (leaf 5210739) (.fork (leaf 5227125) (leaf 42954826297)))))) (.fork (.fork (.fork (.fork (leaf 5292669) (leaf 5309055)) (.fork (leaf 5325441) (leaf 5374599))) (.fork (.fork (leaf 5390985) (leaf 5407371)) (.fork (leaf 5456529) (.fork (leaf 5472915) (leaf 5489301))))) (.fork (.fork (.fork (leaf 45505274433) (leaf 5554845)) (.fork (leaf 5571231) (.fork (leaf 5636775) (leaf 5653161)))) (.fork (.fork (leaf 5702213) (leaf 5718705)) (.fork (leaf 46981849669) (.fork (leaf 5735091) (leaf 47116083781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47518786119) (leaf 5800635)) (.fork (leaf 47653020231) (leaf 47787254343))) (.fork (.fork (leaf 47921488455) (leaf 5882565)) (.fork (leaf 48324190793) (.fork (leaf 5898951) (leaf 5915337))))) (.fork (.fork (.fork (leaf 5931723) (leaf 48995361355)) (.fork (leaf 49129595467) (.fork (leaf 49263829579) (leaf 5939787)))) (.fork (.fork (leaf 6062811) (leaf 6079197)) (.fork (leaf 49935000141) (.fork (leaf 6095583) (leaf 6144741)))))) (.fork (.fork (.fork (.fork (leaf 6161127) (leaf 6177513)) (.fork (leaf 6226671) (.fork (leaf 51277341265) (leaf 6259443)))) (.fork (.fork (leaf 6308601) (leaf 51814277715)) (.fork (leaf 6341373) (.fork (leaf 52485448277) (leaf 6406917))))) (.fork (.fork (.fork (leaf 6423303) (leaf 6349397)) (.fork (leaf 6488847) (.fork (leaf 6505233) (leaf 6570777)))) (.fork (.fork (leaf 6587163) (leaf 54633194075)) (.fork (leaf 6595163) (.fork (leaf 6677085) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ebb128449f26153a0de904ec826ec45920cdb041e82b1c4b930c950f714e7263ffe0d430b5d88b242eb60d470f414db26153a27c106ae8276475820d869164c3004157616bb06ad85d6c12b6087b07208224413d2310897a4c7d743f253749860082a746f120e4104ad8356c15761f4704ec87b644f820c7d1b444c52613c61fff06858322c13360dd9048987e0c1b71324984f187ffc12ea17750715834ac3da61fd3040d85e6c7f1308c30fc18244a6f130a0906f18224413d209d90b5d8fa242eb608250712821ec1a71298984ec87b64173227c09f44cbac415752e89869d8da426d130c950b7149a262eb60a869d44c256c3eb60adb06ad8236c2db61f4706e38211c5e112889974085cb43ed626a1044e4bc26153a0de31c508b0843f460ba30f718f4261aba2d09849182a4a6a130cdb05634942655220e409c84c39043fd20d5c9884c5c541171210986c3835727c130d5b0fa34b8262eb608c69b04c302413c61f6d04768e1c264130ae505f285b942d092c0986c98244a68130b3d0fa94902610020c9d0fff835f43efa0a5d0fb585bac3da60c330459820cc19a20ad106a08d7c63d420d8092f8c2c0c122539f18452830e253e33ac1053d4c7c61812089d046487fc25de30c0904f1835cc13363e9106c44cbc611aa1e749178c5b4c17a608330f6985f4c1866081b05cd85bac64213f7184968fd44113a0b6d1db8ccec43e392b7185728327413c61fff0ba28e9443da60c0b0fa58206c3eb2175905618330c3dba0cbd0b8187f6414ba0e15067582d4c6661247184968aac270e30d89048987dcc18661f9a9fd8cc68410012fb18bc187e0c4f630a5d07018244a57630d050fbc4cec6181209e306b98266c4ea20d8892d8c20042d421fa106c04c6c6120e175b05fd4fac61ab60e069758c8d046d2136b1840085e8415420d809558c302413c616d305e987b4c2fa60e6b0bb982e6c7ea2089d0f8e8bcc66ea20d889b98c28243e523b3186548352256630b53070a4ccc62fa60b9b04894f4c616da2d3186a98244a6a630d89045887fc272630801049687fc42fe20ab10538836026c63087b0bad85aea746316751c18838326463098d0426488c61cd61ed30fb58ab846ba124318be9859ca7063356106834a0c63d761ed89818c39ac16d61ed30fe987dac13360e1b19084af462fe217c90f8e48f4610063dd1846a87ab43ce935d1864e87ffc1ad60b6b0be987f4c1c160e1b1a684db46193a1fff055987acc2fa60c3307058246c69a317590fac82b0c19860cbd0f6e829727ea3092d0bb6822726ea30b6d13a8c2fb412253b518f598f94256a30801060487dac19d616eb0f6985f4c186608b30bb9820cc7ca30ad10b6887f8418223f609d28c2004193a16d30fb58266c64220a1b0be98382c3eb2175906b482da41b023791864c829724f230e6b05b587b4c3fa61f6b04cd8386c55c2321092c8c24b4113939918f4885ce43e7216a5070c4fa4619da09129748c28d41c1936918504822a415520d489548c27a413b132918fff82b0c19860d030b818c24249231ed30fb58266c64213091864e8278c3ffe17830fc189c4614ba3b118489833ac2fa60b9a9188c7db411393d1184b685c725a230c090572834a416520d889488c35cc2ee61f730f6985f4c1866081b067587e6c64230c9d04f187ffc15860cc3068185c0c50230a5d1808c2e0c12252011861485fb27fc30ac30fac8df86143627e18be98382a77c31ed3060587d6267c317211b0048f8615ca0d2504b4838543e960ccb0f6985f4c3ed60e0b1570835626dc32761050d49b86146a0a749d70c87043e952ae1864e87ffc16fa2fa09e70c374c2e552ce18735825ac3da60dd3071585cac12ea09f49fb0c362417220d809bb0c9a843ed527618be985a6a76c30e1b0fe982daa66c317d306b548d861ab20c210fac4b58616d61f1c9ab0c356c1bf5256198108d40272c316db04238d40262c30c011100828227cc316d306c04b9861bc62c210f7185b8c124617a305494898610020c9d044c87c6414ba0d811430c5bac60c30c3304194818611b60dc716104be8611fa0a5c9bd0c7b4c103527a1840082b942e520e150fa58332c3da617d30b698382c2eb231a184d0831841b013ea18fff87c0c5f8229009350c7b4c1cd53aa197a087d2a554317e905f488a861aba085907204b28615960ac30fe98386a7143095b0fad8356c11b61f4706e38dc86584216e29390cb0843dc53b218448834e256430c9d064587dac14ba0d3d0b9e836e24a431f6b04758a4863da60dd30735831ac5c4317ed0f8e4d8861b420a6106c04e8861c362a21870a8c8863fa60aca9110c352416a238c09610c378c15a60cd305494e08619d209f89410c3524604338010bc3480866f820c6a9fe0c356c1bb52fc19e60838e26f830dd3047549f0618020a9d04f4837a447830e4106ae82b6c2db6084692e0c376c73830d5b06c34a7062fa60c2a98e0c297443831ed30fb54fb061ba60b8a9760c20e418721f030b884eb061ab60aba9560c7ffc18720ac31e60c222c59830dd3060d4d30615ba0b629260cdd043ffd38c18504834ec14f60d490472821e25e831ed30fc54dd062f060cc306dc8206c3da60c8a91a0c356c1a753d41842c835725a830a9d0ffe837f41ab93941840083274176a0db51220822f41b020955052e4e90615ca0c9d052e87cf41ac60e6305a28388a48830c9d0fff85b4c10661ed30619820ac103616eb06da8330c158608bd0b6e829725b03258106614d60610360cc292c0c3274176a0db5072a88606117a0a5c9f40c36643db12e81864e87ffc12fa177d052e4aa06181209e30bd687eb42e392c8185728327414ba0cbd05ac85d64128a16e89f80c302413c60a1307098362276030c090477832bc1b1123018f69820aa7a0317db046d85fea6a030a9d05fe87bf41ab929018fff85c343e060ac29f00c7a3419aa1e749b00c7ffc3e1a0afd04da4a8062ffa09fd06ae48806192216910720835243eb63801846d85cea50030c090f4787e3c1b11) (ReplayFast.packedGroup 6 0x8b10f988288a532b0ba304694c6561a76358506ad85b541bf617070f4387d1c5109329585728391459293c958588837d2592b0801060482b94193a0da90bd4829dc15ee0d890432859c43e093b158fff89f1455c22ca0918ac318c2eca08f10fc24d45618020a9d04ec87b6417320d991c844f8561b0e36b906ad82b4c6a093a159bbc837ea542b0a09058a87d942eca3a0506a44d0563e321e7105424e0561ada2590940ac59c419093015857c88056189e2ce506ad87eec128e1f4714f28d404170e1f870bad8336c2df60b7b12724a79618021fff06a18ea2415c616e307208348c2e461f15044887a0c11712ce58f3d82bec49cb08f906c24e39611b6173b1b984c39664420e1a9072c378c2d8e0bc7193c4dd9656ca0a9c93b2c5c8c3dc53b65840885b4256cb095b056d8e31471420d5b0b6d8334c1b461f4704238f8e242cb1f2905048e9942e4635851d984e99614120c9506548949244cb0d690bb482a9258cb0c4506928385248cb0b71063182d9413321f85057d85bec1ab6175b055d82e1c794a284491d2c2aec1376278506ad8336c2e461ec7056389c82434b3b590fa34fa96154a0e149752c2824794a17870f94832a411b6173b06a44f29654020a9c9652c378c1b0e178706ad8236c3e8e0dc716108bc96764a0a929b92c7c6416320d649d92c2e8c19c52b259e12827d2664b3e8114c448c9673e20ae49e92c349c2d8a0aa69a92c2714156d25258f718a0641a912925861d824ec1ab616db0f6385b1c4e4126258572825a46f092a25840385b6c1b75222584c683932784b3ce1060d4b09613c6081b060d87b4c1ba6099b062d87e4c12252fc58f42823126f8b1fc3052e49f1618120ae504f182f142f8a0e149ee2c200415ea0ac104fa497163d8e0a929ce2c2004181208e10b70827d27d8b0a9d06c38291c1aba0d350b3e4ab161132171906b248b1611460ce29e62c33c410592cc5846687b8c5c121f069c62c378c12b61f5b06ad8236c3e8e0dc705498b08462092b4596108b1e41875234586318efe27a8b08c70bad87dea6a8b2c2106714951618120d110ba48e082628b08010fac83564184236458730836024c8b3fb10fac8adc43ed20aa49122cfec43eb13c4586008282414620e3104048305a508b09990f6c4c11610020ae5043283914750937858692830e24f0b0a9d055d8efe41ab61fa310844f61618fa0d5c96c2c244414713585854e834ec2e7608bb06ad8236c2db61f470bc382f1c6bf13a858b3885a14145209210b4c4f216193a0a5d0b7e87dac3da61eea9442c29d4143a17230f7182b8c15a61ecd04f68b412560b17871982c236c2e7636909e82c234c15252d058b9185d326a0b0d231282c7d1c3dc5390584ec8d8c41a713105869187b8a420b0d871b5c8356c15a61f470b714e8161bc60d3b045d8356c2db61f4705e38e4e43ec53805860082a743f52086904bb827dc15b21ec51dfcc2aec487209ba99fcc5f6c4c7208db05cc8a0c26bf30d5d16108d8e273f30a9d06ed85f6c1ab608db06c387b1c198e2e6106ae4abe62daa0d5c997cc39ac4ef2089c9e7cc91c459f33fb111184d3e618020a9d1f00879d42cea0d5d056a85cd41c81377986ad8321a4ef30c9d04f187ffc1bd6081b046185d74677135798fd1835724af30d3506ae4e5e6153a0de306fd87fec1ab60cdb06c387b1c158e0d5d193cc2a4c58420da30b714b1e61ab61ec69a3cc28241bc60c2507128383c71722be906cc87b6453e208789ddcc7df41afa0a5c99dcc364c110523b986008378c12b60c870f638390415260b350fb882e8c10592eb99dac82aea6d730de306c385e1c1ab608db0fa38371c58420a9305d185b8a717317db131c8e0a411b6085914184bce6153a0d3b0b9d88e641ab608db055d85e1c13b21ed906f48f50272730d2305494a4e6153a0a830fee85ce27c731ee3171cc5c8c1ab936398fd185b8a4c730a9d06ed85f6c1ab608db06c387aec55b20d5c921cc356c19b61ec705638dc824073099b05cd87b4c2fa60c0b05e98cf6257b316ed04294cf66193a084504e287b14198a0ac50b9b82c3c185e16cf1fd885d643eb208990fb48297255b30de904ec4cb6617560e6b186c4f36618360e1b06e987f4c2f560b6b186cc2bb42e3920d984d18258a7eb334c104414bd661036331913acc7b4c5de13b5986ad82bea56b3175115cc85a3440b20aa9182c8f964773216751f00838d46d913e598600837ec17f60d5b0bad8256c1776087b0720827a44c313459857287ffc3f060e6505dc4c1666f320a08902cc28243d220a911bccc7bbc3d5e0d489dccc2ab457330cef05578da4247330c01069d85cec1ab608db055d87d6c4a113199864e87ffc1c062f4905614da6613c6081b198c87b4c3eda099b04894f2665a221f1c964cc7ffc12063018924cc2b9413c61fff0f3c828543e3a0d5304218244c3fd60dd306cd4cc6610360e1b0f6987f4c1ae60b6b168882272523308ed19d84c4663ffe1f6d05818227476c21742930cc28241bc61f510b8a834e41c4a17d8960cc7d441a9d3419864a8da4411c628199f04834ea60331f7d05614806615ca1fff050a8b4447bd20cc29df4c23c417092be99af4832b46e9123e98f69831ca7bd337a106b94b7a64d421f1c9af4c300414120a9d06f1831b41cda0c9304f38335c2dee1e6f05f782c4c7c520abb0b5d826ec45920d5b0bad8336c1406095b05dd829ec1a0e1edb043d82b1c1c8209410448827a41ba20b0d0494832541a2a17150b54834e4196e17d919948e72416ba27c9041e830f42d1a0c2d047182f0419de0b3111548aea41b0616cd06864aea610020ae5064e87ffc11861743040a835f414ba1f6b0b7587b4c18660c73041982fc43fe2082106c048aa610020c9d0fff8206c14361ed30be985b4c3ed60c2b06c0829741b420d7d0bea836d266530a9d054182fd46d920bc105cc859e43f7a16e305a68238a7c530c01054e827643db227c104f4821f414fa0e4105ad85d6c160e0d0c9c14c30041bb617db06ad8236c12b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3b1b984f90e146a08749721c7b4c2da625b09321c32343ce93a43864e87ffc3dba0e030fac8c7d43da60c0a9221c2004193a09e306c98ae0c13520df70fac8244c49ea0c0a95c1c200418120a09064e8278c46fa175906058282c1c16090b0f698374c2fa61fd30b69835cc1a161f8b0bf58266c11160b8b04e582fac1ad61e73048985b0c3d8609c30ff38275c17ee17af0bb782fbc3d3a0d9d113e8c3f41402341506978318c153e17ff147e82d242eda08ed04648c7c413de1f5505fc827c41c3a0b2d05e782c8415de1e8d045182354146a0d1f064f8287c1c3e0dff04ef820fc3dfe0d3f057f832fc3efe09bf0fdf829fc12fe0d7f0bbf87c7c113e081d14108d40251fb377d05724c3f610020ae506c089df46efb337d1f8049df611da317d06b48220a66fb0a65042148df6193a0919065e87ae46cfa1f5910ee8302a62fb0c09047682b247f6a08829b3ec32741cd21edd1d9e8f1f444fb16a9055b4f1f610020c09199e8caf41b1208ed0464886f411060d6911de834846e4a09f111f48352a477b080106c085b4c13a61ed306e9831cc3f66286c90dec37ac17d61ed306e985ecc1a960a731e8e4caf610020d7305b985dcc3da60dd30be9831cc3f660b4b05e98dc941b0216c114364ecf6193a271104f14ccf618120ae507048219418520bc91fee8b0f4125a36dd1c7a87f9c13ae0bf70bd785dbc17de0d2f0662890f2587b17f111ca87c72487b0c2d049682cb415de0c631aee4ff7610021e990bf987fcc3da60dd306398274c13e216c106c04d776100217c105008db745dba2adc90eec7b4c2fd60842976eceb741be536dd857685eac75bb0dd31eda4ab7616ea2901180a85ba279bb0801060482b94193a09e3040d8306c14360e1b0f698374c2fa61fd30b6985ecc1ae617f3068585a2c1a961f6b0f8d8266c1b660cf306f982e2c139617ab058d859cc1c160c2b06d585a6c16d61f590bac8aa0413520e69048c881b47ada16a911168b3b4723a1fe704eb82fdc2f5e176f05f7836742fc60ab71e8e8382414ca0865061482f2472620aed0f4c834bc3e3a09f105ba85f0414020cc5061682cb41b620aef057c825a418c620149e8ec30241b12372504648a1b2723b080106048327413c609131778833b416da0c2905e487c74603a09f10b608d0761b620d810fb48de42503b2ced180ec200415ca0c9d04f18244c74a22ef106768264c16da0d930532821943ef229b5137685a741bba1e990b90826d4569926ed864e8297449aa1ebd0b5e826d472192ced8400830242e3a0c2906c48dc941b0216c1066087b226edb08010b6882b44198233d499b6c356c46db0d3b1b984f5b610020c09064e8278c110217e7070082c041a12088904898ab1414ba1edd0fb482774584a0b6d06d88a1b470db16a906934a1b613e2170504b8481b610020c0905728327413c6081305f18254c2ea609650732831942e3a1f1d061685aa4445a3e2d0fb08238415c20e270f938299c16ce09e7070082c041a120d270fd387a64125a0b2d0b4e82bb411ce0c6306628fa842d1a0a350b7482be459ca0d5b06fd8c4b62cea212d92b08da427c5b0c9d05ec8ff3414ba1ebd064c8fb347059222d8400830242fa21fd104f88205a705b0c0906c48c334119230549fe6c200418120c9d0b4e8377413ba1e9904b185c042e420d2106c48d8042eda08c904f887cb27d9b08010604828b41a5a09b50411827041b021f550be8820c411ea3ea105fc85ba2619b08010604836041b1217690bb68388c72192b4d98fa8b0941aca0b6d19fa8a2d26a9b0801060482b94193a09a91118829742e3a1f6b0475833ac2dd608ed0f698374c2fa60c3306058292c3e9616f30bb9820cc2eb20e1506c4889941b0209210690828a27b1b0801064e8206c14361ed30be987dac1c160a5d04d487d626d1b0c090572832743ffe090305618206c18360a1b070d87b4c1ba617d30fe9838ac1c96172b070582b2c12ea1f59070a837743ed21ef5066482a92721b09630f964a43610020ae5064e8278c3ffe0a5d0701823a41bba1f6904ee82b0c1b020e1b0f8c85c843fa636010565838542f260ca5198c87ac4444a33f5906c87cb247eb0ae504f187ffc19960a1b070a82e4c158531f5864e8278c3ed6099b048989f14762a0ccb0f6e85f4c79eb0e0b0fac4b3d6193a31c1159a493d63da6099a9c7ac327413c61fff11188aa0454ea0a5d048182b0c762a081b060d8286c3da60dd30be9838ac1336172b0705825d412261f590fb68377415e92a7584f187ffc3ed60ceb0f6985f4c3e96081b05cd89f144be20ac29fdac7ffc3eb20839070582f642fa60ab9050d8330a7b6b1feb1ada4b6d616e22eb49adac7ffc14160c1b176a4a6d610020db305c58eb527d6b0d2506fc4bad6192a0d151b98834ec1676173b06ad85d6c11b61f470b7d835ec416928b5860488f54766920b5863182e1419c608a3047c49cd62f7a0d5c9d9ac30a43e392b35857287ffc18161f4b06f58206c3eb20e15056187f6411052135868c822127c6b0a9d061d824ec1ab616db06c387b1c2d8e2c210b718b98410c60d5c9c1ac35cc52420b72981ac7c8c1ab9203596108ff563dc61723069189f5641ca0d5c9deac2c641b012bd5858c8a55267ab092106c048f563ffe0e6b06b582dac3da617d30fe985fac1c160e1b176ac5d6419861eb904214eb561bf20bf90b60826c245ab1ed30b694f3561052171c966ac2e846c8934d5922a82ed249ab080104e085ba251ab0dd304e94c3563da620d5843585fb27eab0dd3063585fb26eab173b046d85e1c794a2f3899aac2b9414160e0b06e985f4c1c960ccb1f524a55644ca0d8098aac8c541a9121558fff8232c1596365586e987f4c17d60e1b044182b0a44ab16c9070a4f15610560e6b0b5a891563eea089c9c2ac7be41549285586908360260ab097104f84815646c208009fcac7b4c1ae52f95852a836026f2b2ca51a8049e56113616a29dcac327477721ffe99cac2274472b33610b394f6561be21ff10722825c24b2b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d04922dc7ffc2e062324942dc36b4166d305b979c8da4240b70b9b18b94fe6e1c061fc30fc94de6e4b823ca493cdc327413c61fff05618330c1b260e030f498227414ba0d6b0f9e85f4c58353e9b918d8f26c10360e1b198c87b4c3fa608ed1e394f26e13c61fff05618330c12063e3305c18244c13360b9b0f6985f4c1a360a9b06758e902463709e30fff82f8c1606369905614e46e7eaa0d9a948dc327413c61f6b04cd8c5cc6422091306b58968c14a617d3056e8b06e2d360e629a0dc206c1c361ed30fe982dac7ee1201b864e8278c3ffe27730f8e88fac7ee12beb84d687ab42e6d23eb8f69820ac10360bb506da8330c1caa08bd06a98ecf27dd716ad055685cda6dd71fff044e8cc641cd6096b06b582b0c19861ed306e985f4c11561f6b04cd8272c3d560c2b04c682004193a09e30fff8960477560a5d05c18244c16061e930fc6831343d8217549b35c2004181217e10ba4836041c420df09e35c302413c60d53041485fb270d71ed304158206c1b6a0bb50661822f41caa3e329dd5c32742dba0add0fc648eae10020df10514836c414020c509cd5c2004181209e30fff8bcac17c60d93067682b0c18360a1b17ac8374c2fa617c906d9859cc18560df105da87b041b612f2b8400830245c56081b050d87b4c2fa617b319d8859cc18560e090464836d41be20b2104b84b8ae181209e30fff8330c76660d5304898266c1b361ed306e982eac18d60aed070485fb27f970c0105048210418820a310498834c410920c491aa58227412da0cad10e54a72e176a16dd05614872e15ca3d8b06a285d143d2e171712658f2941b0e0d5b0b838228c119924cb97a58228c6e960a0516108b1e42ef52f4b8f8a8dd2e11462cc493a5cb1cc13b13b4b854e8a49466970b230f9189f527a970ae506228a82a6a970c9d0fff839ac1ad60b6b181887b4c2fa61fd3044b87dac13360c2b070d82b0c1986304b0701829744d66338a9825c327413c61fff048982e0c7c6616dd05da8ce2e16ae2d8b1ec5c5aa4182d2d8b8572835142e8a1e970b8b85a941006250a9f45c266c54452e8b864e87ffc67861ed3040d82a6c15860cc305b18358c15ba1f3d1f194a22e117a0db49845c88c43e3a33c313998d30c3da63e131c7a4ac2e15ca09e304cd8c5241cca09129a85c7ba41009250b8572835142e8a1e970b8b87ba4100a1f7b0bad85aec13b12a0b9f1a8365a64171f4d046a87d5a781717070f838356c2eb61ec704638c02e584216e30f7185c8c416537f3846a83234146a1fb519f9ce854179923f3851e882ca7be70c0904f182b2419ea2f329cf9c278c17c626a298f9c23041b0121f386048e4c46a612ef386048278c3ffe089d0f8e82db42eda33b10f69822cc10360ad11fb98330a61e70d5d1079c2c8c6d713f7384148354c706a0d8893b9c7ffc1cd60d6b05b587b4c2fa61fd30fb5830ac1c362d8094b9c28f47b09317384f1822747a621f1c9739c206c1c3633190f6987f4c16da176d1e39c2dac76e12c738bf487e641ab92473846a8990a70e7080106048ad446b66321104cd82e6c3f361ed30be9830cc11660bd30fb98f9426b67080106048206c12361ed3061985b4c1ae63b509b59c8c041b6926b3864e8278c3ffe0ac3066182e0c117a091306da8364c18563361044e482ce153a3e151abc4bcce1b260aec9b99c21846be1273390118227276670c9d04f187ffc15860cc3164c82c0c7c660b83045e8244c49ea3c549f19c327413c60a5d1d9e87dac1aa62de89919c2a742d7608c7066c8d0ce3dc616e3063e8b8e2506709e30fff8ad0c75a625430f698f54c2da23e1305618330c12060b03067a8ecf41aa6171c94e9c240c1606281090e9c7ffc564a0ac29769c7ffc15863c250f7a4eb4e10020c090b69835cc4b6225430b6882b4476ca0a111fb04c34e3ed61ed304594fd4e1b1217930614838524ea709e304898220c13361ed306f54f54e10360a1b0f6985f4c2da60e0b0fac8ddb42eb13e538541835725ca70de30f638309c7a093a5391fa8814a54a70a350646821d244a70c0905728386c79b21fd3056582dac4d260e149029c302415ca0ccb0fd5835ac1c2a171d0b6482bb2472709e316888ea4c6b2709e304898e64e18120ae504f182d4c1aa60e15196c89a4e2d92171c9d49c2f8c1b26266311fa48a4e14a21f209e49c206c14361ed30be985b4c1c160c2b14314824e18120ae5064e8278c3ffe0ac3066187b7474861f5906a982d4c1c16171d0be982bb4199622549f09c32743ffe0c0b040d8e84e2eb20cbd06614c84e15ca09e30fff82f8c3fc62ce305618206c18360a1b0f698374c2fa616d306b985fcc2d160d4b045587dac3e36099b06d9833cc1be61eab0705830ac1b56169b168887d642eb2290d0b728a07259c70ae5064e8278c3ffe0e0305c98364c14ba1f6b0475833ac2dd61ed306e985f4c186608f3060587d2c16961773041987d642eb22d111b31cb3b41c2926639f9185c7274c709e30fff8855440c6088313e282e0c1bd624f504894a18e628a33a30bac4818e193a1fff052e8f6343ed60ac30f698a50a67470801064e823a41bba33e106c04968e3ffe096b1b2a82daa63470dd305f58220a7d4721651a808e3942f0d26a3860482b9413c61fff06c985e4c15860e1b17ac87f4c15960b6b1d9a838527e47201106044bc8e5a222f5906b982dcc15861ed306e98364c1cd60c6b1291c5fb41a39392385768244c1aa60d1c9091c2ed41b6a172104e0836024c472cd504004e88e1ba617aa9511c302415ca09e30fff8244c67620d530ba985b2474420cc29011c278c3ffe33c30f698206c7d860d9305614cf0e13360c0904f1822743e3a34c304898cb0c5de131c39118839847e853ec3864e87ffc1bd6081b054d8fd64158532c386148264c47ea276105b14d30e13c61fff06a98394c198636e106b14fd0e10020e6b111887b4c17423e6095a1c39ac5c86223091a1cd4042ce93d4386a98210a5a870aed0f6982eaa4a8708b310e08db4252870deb04414c50e2eb6) (ReplayFast.packedGroup 6 0x1f4706ad834ec3cf60afb06a4823e477d1254f850482a7415c616e30b918b0841aba358504e3834d41a92175b053a823c4150e094d0fe64913e6aee169306768fa3c409f3fb11fc7c5b4c13a60bd3041987b4c1ba617d3061987d2c1cd6081b063585dcc173616eb15708d75a7d1f0c010504888c42e3a0ded1c478ac3c1c620d3106cb8318c4e1e17cc9c47c3004153a0d950bca820bc18c60dcd1387c321c482e0a869587c300453ee0b8104338f8547816365706318f83c1ab61f471b444f83e153a0de3050e879ec15f61ec70613823e415262c210fb285b8c11a62ce505c28231c10fa175b06ae820ec130e17230b6a821c4199a0acd04e6827b43d1a1fb494fbcf8546cae2cf71d7b8356c3e8e3f7705714ebde14120d3b197bc352447721ed513704b3de416634f78b6a89b8249ef0ae30fa38356c3d8e2c2117294fdde153a17231059835741a6a20e5053a85b6c129a168706e64d5de15ca09e304898266c17361ed30be98302c1b161f4b068d82f4c3d160e151fd887de4672e0bf90fb48208a50ef0ae50f9882c9417f209f10582838524f6f0cef04018223a576f0c631e528361c11460d5b165282b4c3e8e0ce294dbcfcdc120931b7860082824153a0d950bca87d9c12ae0acf04178228c18c60ae30fa38356c1a760c8706a4823c43f993f378fd8839025e6f0c8315ec4dcde105e233705174ecde153a1f2318794ccde3d9e23379b2b891ca7a6f0c01054e87ea410d20c7711a285b62626f0c2b05da484de134a08529f1bc28241a760afb06a485d943f092a3786028f51415c522378fd8828642e2a09049a1bc32743ffe08c3069e82b0a606f30d5040d480de10020d810b748348412b127d784ba85bd277af0ae504f18244c10460c650fbc82fe26baf1fff05618330c47262cd7047685c727daf09e3044e87c7419da2d309d6bc5cb45d02279b174548b5e2d922b3117784b35e13c60d530bf64935e42ae0ae49c6bc200418120ae504f187ffc11921f310fa485cc44b2a171d070a836042ea637250489825643f2617030b744855e1c8a0d450fa74b95e1ab60c469b2bc37ec3ff60d5b066d87b1c158e300a9e2bc200418120ae504f185b942f260913057682fb45e2e0dc91f4b827c2772f1fff044682b42672f095915d8827e27b2f0ae50b388219413e20e150b7c832c444c21f049f4bcea5c3df20cb119ea82562752f08010fff836c4154a0a010b6087c0c5b0a0c510b5c8230a612f0ae304168dde43e8d2f17840082b9413c60e15051485e4c14e216710489836043d4622650fa98256461221e989f0bc364c67612e17860482b442da2366b05648ce52642f0dc905c88c7cc1be12c17857d85bec482f0d5b0bad87d1c138e3720900bc2bdc4c0d3fe798938be9c66ce0e6b04b5835ac16d61ed306e985f4c3fa616d305e587dac1b661673061585acc15a216d117b388b9c14ee3b949173c200418120ae506c48ec1c1b922c3d06f88351411820db097b3c200418120b09175387c046cd533678400830243e3a089d18b382c245d4e1f0111034c59e181209e31933829dc19120c131dca8fd5411d5326786048362410520ad10459832cc15661ed306e985f4c2f663f2697d3c7ffc1ae60b730f698374c11660bab07358206c18d60ad10b6887c74113a3df31e358230a5d4f0c0907048bc9c3e3a089d056485b4411660cb3055987b4c1ba617d30bd9835cc7e4f0bcb10234bc9e18120ae50735835ac16d61ed30be987f4c2f6616730b5985b442e923d949893c200418120ae5064e8b11c13520da905d4829dc1a021f0111a3839ac12d60d6b05b587b4c1ba617d30fe985ecc1ae61f8b05e587c6c13360a5b06998222c2ce60c2b0b5982b442da226c70704822c47b2926c7860482b9413c61fff06c48ca5410521fc906e487a8c587a0c3505f287ad410aa1f11122d830e412260b430fa948d1e181209e30f8e8fd447ee21ed3045982b4410520d8905b98e0d41ba60d530ba985ccc15160db907284b11e181209e3110383224182625211dca4811e1b6609cb0b39830ac650d27879dca87dac11d60ceb14ed87b4c1ba617d304d9831cc3d96082b073587ecc2f96177305cd822747c0e328784008302415ca3b070704823b4119231f106f88391412e20a01059087d543d693b0784008302415ca0d890be485fc41be20d4506d8828043d820c350f5a4f81e181209e31fa88bcc24c0f166f04778aa046ec23b949103c2004181209e30fff89024772a1f6b0475833ac2dd62b510f698374c2fa60c33045982eac1cd60deb040d831ac3fd61773041985b4461f60e09041482e442f221f1d0b8e83604145a3df31db282bb411860be304214c3ee181209e30fff8362415920a110b8e8f1ac2fda08c305f18220a5af70b0f04878ee524af70c8d153d4e5ee146a1fb494bdc2db44035317b8bf88c7c42f920d88973dc2b943ffe0d7915b88c22a54f70a35193dc23543f69227b86468f1ee146a1674963dc8aec1539347b860082a7477763e3b161082b4c3d8e36b906ad82aec4bb53bbb860082a743e8e23db05634f6ee3ea20dd096ddc2a74192a3731069d85cec1ab608db055d87d1c2f0e09d90f6c85b8c52e61ee2915dc32546e620d3b0b9d822ec1ab608db0b6d87d1c2f0e27da979dc7d6c40c2383a939dc3004153a099506ca87d9c12ae08af0437835bc50b60a7519b6837ea42772c211d1d4f8ee3dc620f3131d4d8ee1ab62504931dcef6c15393a3b86f185b8c3dc60ba3059182a4a587716e305d187e8c7a11383b854e8256c15b60d5b0b6d87d1c108e27db99a587b8a77b716e30f7187e8c606923db86ad8336c1b0e09bb12edc276455421ed894edc7dac19d61ed30be9839ac2ee63c98936dc7a5c788a0c3b049d8356c2db60d871da54d36e193a0d3d1a044e36e193a175d066e830e241b724730f574fd6e10020c9d0fff826a417520d0117604cd6e2e061f9291adc200418120c9d0b4087a042fa21fd1052e82fc447d21f6a972dc378c192a0d151b9882cec1176175b0b6d8289c178e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ae1044f8adc419fe098f06ec82dfc183e08df0b6f8377c187e68610f57881643e720c9505418d5e42dc56861850e82dd411da0d7504f685c7c2cfe0975043f8247c2d1a0dbf059f82afc1a3d7ba1850482b941bc60cad39e09af04f04217451c178fe3c7f62223132109128487820c25051287f3c18c6287f06fd96a841ab60c730f3982bec3da61fd306c287dac12160919157085d62b5430dfb0ffd8356c19b60afb056382e1415c60c710451827c43e620cceaa50c386c79ba2a20a250c28241bc6086d0636829b41cda0be70b6b85e241626092f06319dc829e43172312bc5dc8613c61fff2b1082f8c19da171d269082c0c61aa53218fff8206c158608c315709b48640422cd6a690c7ffc1a861eef0f468c1fc11aa0dfb05fd8356c2eb60d3b048387c1c1a8e1ff50bfa8b41440b20982ab10c302474de4b010b8e823242d9208ed0f7791e0460fe1ed306fd831cc1ab609f10643831c42f996421867782abc87817821bde09c08419de4821855797b02e0434fc121e082f9c2dae09f706b78e1fc125d4fc184b38215c12ee08af1c3f87f3af783088f070790f02d78316770b7b90f02e78317af05f790f02c7830be3107f50f0615ca09e3145f8204c18a60be31bff9a004d382174520e05670614b634dab4e0d1b041cd61ed30b698b3e483835ec11e9f90b02bd830c2f058787ddc10de0ce705ab933028d833f512ea09130411da171d06f69e304711e42c1ae6087adcd9815cc19e9b9b3066cae287ea660c318c751221051dfc8d4fa89835f413c60c30bc161e1f7704378339c16ae376511d28f85450bd5f41b3a085c3c3d6e0d0f1b2b8c1face8338c51f0a8f4fc7a6e23a51b2b8f02c75be219f142f8c1fc145d5d41860482b943ffe3f8f1fd892c042e3a096d046485b2411da47810f698362c3e96081b068d8e64c1c2a0cc304618ab8411fa0a03067582bac2fa61fd305cd8262c77ae31b7131799102d8830c010504828c41a62320ab220c378caf023737199b8318c11460ae30fa38231c1ab6175b0f6387f1c15262c21109b55e0619ce0b57374051e062fe61f6b15708adc4c7027381912985e94cb01638184f187ffc198645810fc182d4c17061e9913d05960679ba2252a2c0c327413c61fff066182b0c16a63a63102987b742fa60e0b102a5ba0618020ae50fff831cc1b161f4b040d8346c732609f1070a8330c55c208fd0475833ac15d60dd30be987f4c3f660b9b04c5825c477ae17c118db898bc75123c0b072091c042d9e1f6f045187ec413aa0acca380cccdc3daa08a30fd882b3296030801060482b9413c61fff0ba98354ccc021ed30639827cc18161f4b040d8385419861f49059287c9455c208fd04f8823ac406e0dd3050087ecc12e1660184008302415ca1fff0bd987dac55c20cc3050d8386c2fa61fd30b398382c15961759070a87d2413e20d2104b85a0063d5208a7048b835dc2eee3657183f8c6546d2137ff840082b94193a1fff0b9687d1441fe1ea904d4836a4114e091706bb834043e0208770bbb8b3fc19fa0d591a618382c66c21f1c967fc5adc677e089d103f823b460fe08f6907fc302415ca09e31abf87c74113a2e8b0ba985b245d023ae1070a4d5fe13c61fff0735835ac16d61ed30be987f4c3ed6169b070d8ba041ac60a5306614f1fe3ffe0cfd1c178813c5cf5387f903f8a1fe2d1a3c7a983fc7a3465e1207f86fd8201c1ab616db04ad8361c1b76353e99dfc39ac1ad61ed30be985ecc1c66167304b885d842fe121bf93cd8244a7d7f086b166b4bafe3d1a08d50f3a8eafe5d620dfa955fc2b9413c6172d0fa28bd64113a3ad706768ec42517f0a631b1f87f9c13ae0bf70bb782bbc1a5e0c6310828d95c523d3d3f86008cf7c1539353f860082a74727f09d90f6c87e642f3239089f1fc34ec15f631549b1fc300415ca0a9d1f0a8df7c3d52086905348329c1a2e0c7706318a0bc3f6e0d451e9b8847a6fbf0c01054e8b27c63be33df84ca8365410de082f053a8318c1bf624390ffd4c77e751223a51b2b8f02c433e3f5f1d6fc300414120a9d0518834c416ae0d970f6c87e641aba17230b6a833327ebf0c0105728a17c185e09d90f6c8d1ec1cd224d70fa787cc4164a365f1a0c882cc2daa1fe91d77829d26cbf0dc3192f87fe47d82096a992fc370c1a463f770ffc837b41b1627590b8e4a17e153a0c63150a8ae7c15c6172306ae87e643db12b9f850487d1c1ab60d3b0f3d82bec1a9208f105c28eeec11f1219f8600828243dc209e106738219c3db21f991cfc8f27e2d1a0dd0964fc2b94613e371f04538bc7c2d4d309f8572835dc1a1e2f1f8ba28847a6e3f0ae51b2b8b47c423e174506a285c5c625d2d1f848b821dc2eee0c63148fc953c623f2eb10fa34847e18020a09050e8bf3c4c5e0d8d18db897bc14620d310b8b82d5c3d2e0d971e058fe3c11460c631fd883334119a0ae31d3782354118e16930bad8261c13d925ef98978fe3c7f6222311d3785a4c19da171d06f68abba75df08a107204abbe75123e151b2b8a3bc41de0c6310598d3dc185d28ef8bd38a7dc2d9d20ef85048378c11460ae30fa38356c1a761ec70549895bc185e0867197b495be5f5e1f650673893dc18860a9d06ae85b542d1a397a9d37c278c3ffe091304cd82e6c3da617d3040d833ac55c23e1305618e90c76792faf85048a854575e274f0b674aebe18020a09054e8228c15c61f4704638356c2eb60d3b057d87b1c3ef61fc706a48b08411e2231514578c25c11420a7d0720888dc1ab928af86f187ffc1bda0c1d0b8e82a4c12da0ced17788269410a61ed305018206c686e0ac3047e8ecf2625f080f060785a9c11460c631a0c498be18020a9d0434829a4194e0d170fdb831dc18c6282e9c17cf3e47ea1282f950a8228c1b0a21a505714bf3e18020ae5054e82be43e620b251f67821a414d20ca7068b831dc18c62a15160b836127d9f0a091e67830bc19ce0b5706318a854769e36889e67c28241b1a244f060785c5c2d4e0d0f06318f8546cae2a1513a7c953c769f) (ReplayFast.packedGroup 6 0x53c925e48200c2d6d4bc9857285d141ab153c98fff8302c1c161ed30be9821ac1ad60a1b0b8e9972659ae0cc2a2e4c7a34115a59c9846a8d4041b0e0d5b06fd8f90ac3932b0516a050726195a0a09057282a74fe9208450ba2839144f6e48c934648200c3dfa0bfd06078383c3d6e0d0f06ae8361c170e17870fc38356c2eb608db066d9ac22d19308030b8b52326100616a6b864ce0bc7f1e3fb111189c422fe930a9d040187bf417fa7349070787adc1a1e17170b538223c96932b0506ae5cd26705e3f8f1fd8888c456e2710936c4915243dde16e70fab9ec228a930a09054e8378c3d1a7a492324821b41cda09f706b78213c1aba08d50f488361c7d621ff4a324d8124ad117a49860082824153a08410620828c41c620d3106ae823541b0e0b8706ad85d6c2e0e0a8736208333412da17630b8e837b42f996049860082824153a17810fc087b841bc20b8104d3835741b0e0d5b065d87eec73227289044a85a0c1c3208a316525b62614120a9d06f187ffc104a0e2504bb822bc131e1eaf06ae87a441b0e0d5b0fdd834e4dd131f3907348280c7fc15689860082a74f6121e8d3a84826541b2a7488b944c2b943ffe0d390b9c82494122a0a032a5082b0ae9130c01054e87ffc172a0d8f0f4891c241ab60e070ffa8203412da0a030b8e82b0c10367b110f6992c0441a94709aec882822f6130a6f3a8456c263d1a6908b584c7d1c2df6173b06e382dec1a922c210bb2823c441694d099f1f82822ea13168d051a9c42492120cf7046a9a426757e0874a484ceafc6259710984769ce442e3a4b010bf68e3d49162086aa704c2254e41176098f4882a0c101966098f6285ada8c131ec504475e8262e2e16a704478383cad61720985729ee841c8a5ff105fb85ebc2ede0bef057795026115a6cc0b204c7dc4166a3097053a85b5441654809860082a7413b21ed906f4827a445415ff1865699ac4fd626db1060082a74c7e2099506ca822bc10de0d6f29f8df64414e963f185048378ca5e25e710636839b417ce16d704fb87c4c19de088f34f8c2a743ffe0d430b468a1fc146a0dfb04038356c2db6095b06838361c168e0dbb06068d4543db2087d04a154bc618020a0905728378c104a0a2504b38215c12ee0aaf070785a3450fe0dfb05fd85fec3ff6080706ad85d6c11b60cdb0b6d8256c1b0e1f7b0bed82b1c1b7635152308827643db20e4f048c87e941c2a1f4b0b6587b4c18660b330645821ac2ed663b10bdc8364410a20dd10be0837041c815e71a73890e443eed4e7186c6919c4f4e26cc105ab519c6d9820ce6bd38c2b94193a09e30fff95ac4161e3a891f0a88e9468f6351504ec85b3c1a9e0e690f9882c943f4a0e150fa58232c159616cb0f698374c3fa60c33043582e2c16360e1b0bb587fe4c7620cc3046185d743d260822b1d8c7ffc3f062cd7177885c72db6309e30b96946c41cd6357f0f698bbc45eb21f6b04cd8a224437d51b184f185cb4c7822abebf58c229c122e16770b7b85ddcad633abf143f59ac6e5621ea90b3b835dc2dee6cc10bbb5cac6705e3f8f1fd8888c4b7226b910fbb821bc19de0ce705ab82abc75123e1520589c2c291631ed31f095c2c62fde46310f4f85a7a81630801060083274153a1fff05ea87cd4116a0d5d072082d7412820d811130879c4f2622ae1052e9ec44198617831f0987b4c14660b3311495e4c63ed608eb067587b4c1ba617d30639827cc18161f4b068d8216c16960b9b1c6b827c28c630c01060482b9413c61fff2b68823b4e722171d1570823f41bda1f6b0475833ac15d61ed306e985f4c3fa60c7304f98302c1656081b20888212c18d6092b04c585b9419921f49059287c9459ae17ed04ba827c42ef216cf05c7880dc11860e530b7a831c411460941050182214426a1f95184b8390412322c19105983284183209db172b838f2ada30801060087ffc3ede0a8d068f9614455c208fd05be87dac11d60ceb057587b4c1ba617d30fe9831cc13e60c0b06c587d2c3d960d1b042d85ccc169617cb05cd8262c15560b550fea8e35c131a0e1f04f8879c41b02085104a09bc441c82287706a885b3c3fde08a306cf8327c2f3e0bff062f827fc12be16ff0baf823fc19be0b7f0b6f879fc1bbe0c7f051f85efc2e7e16bf055f87cfc177e0e3f058f85f7c17be1edf050f82b7c1a9a1f5f040f8357c14be1f9eac28c7ffcf6220cc306c193e441ab61f4715cc8d614192a2764a7c8c28241a760d0706a4820742ea2090cadc8c5cb478fd6b91b68898e4297230c8d193d5ce4611da42910b8e58e46cb224391943f9f646c9220de2aec8c34ec1a0e0d490ba882074141965918604828241bc6086d0636829b41cda0be70b6b85e2416264d21047685c7485222ae10fb587b4c18e641110fa4827c418e20a3519f98a1fa852309e30fff9ec4415860cc305818354c74dd649186fd87fec1ab60cdb0f6382b1c584216e30f719024617463938bf88c7ed49e420cccb788c2b9410460a23065285da4672e0e14bd88c2004143617d3070585d64448a08990f8c8f63411d20d80b688c28241bc60949041283094144a0e2504b38215c12ee08af05c485c4cb821411185728278c3ffe1f4b070a85d4c74de0b0329905184615ca0a9d059287c94199e098f04518301415c60c191abc5704610020c01057282a743ffe17ef143f85a7c1bf60bfb0ffd87a7c1ab6175b066d8267c12b609db069d829ec180e0c8706c3820ec10f61f7b04c382b1c173e085f072f82d7c9cc21ed30639823cc13e60c0b0fa587b2c10360d1b042d9c58455c208fd05be823ac19d60dd30be985ccc169617cb05cd8e35c13e20c710f3883604106a0941072082cd41c3e5f610476838442e3a1ec906f682c943e4a082d06678263c3f4608a30602830641ab95f618f5782d543d1a08d5050f8347c3d7e08bf049f87f7c3dbe0adf0faf8357c14be085106a887fbc19420d9f048c87e7c12b2081f0734821c492c308a306025c5863ffe17590661824641a320d83063c8393a9cc30a9d0685838ac3ed6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadb1cb08bceacc0b0c9d0fff89f143e960ccb056587b4c2fa61fd30fb58c7d41c160e1b1d0982972e80b3ea30657940144f8a1f4b066587b4c2fa616d3302c5401615ca0a4516da85f3afff36d2112c057fe615ca407939fc838dc2e8a27c50fa58332c3da617d30b699b262e7f30ae526fc85d14128a0b27061b8228ccbf14df99118822748af21f1cb2fcc2b943ffe0d8d37bc839ac1ad60b6b111889e443da617d30fe982514148a1fd70fb58266c1c160e1b061b828dc2d4a0cc306318360cfef217373d9c932e43e8e08c70bd88356c2eb60d870fbd8d404120a0e69060c82d6412323ec4bfbcc3274f8727938b7bcc2b94113a1f1d04b6837b48af2094505229c5e4186e0a370b9b8318cdaf20a1b13f0995e2daf309e30fff82b0c1b262e2ab2bcc2aa4a371457984f187ffc73e63a6f33ec8cec2e2f30c01050482b94128a0a45061b828dc18c67b390fa38231c158e0d5b0bad8336c12b60d3b06438361c3e0e1ffb1a809b1e6f0f20acd0bd887ec41a92640907205e1e618020a9d0b6a87b541aba0e41065a8f31280f30ae5045b8aa042e8a2230a7dcc302415ca0b090b8482d24c07208450ba282514148a3fcb0656964e42d520a37061b82f5c126e0b37065b82c9c937179b986c387b1c6a022720a4dcc318c114651b9860082824192a1715067187d1c118e0d5b0bad8256c1a760c87268487dec1a9209190478838a416b2082d073482284536d4cb9860082824f6721f4704638356c2eb6095b069d8321c9a121f7b06a48246411e20b59073482074105a0b350b8a8a6daf6730ce3057182b4c6f294b39864a8dcc450320ce2b19cc5db46dd5433986678228c17620a050bbd8356c15f66539863182dc417097939935982972b2731fff06058382c3da617d304cd835ac14363ed706615b8e63ece2db504175d8e618020a9d0fd4829a4194e09770fdb8228c17620e0519b685dea84737c59184b5f0e6193a1fff06b582dac2fa61fd306158386c53957839864e87ffc7c660a5d06618de843ed5603984f187ffc4462089d0f8e833b47d163a6f33ecc7b4c1aa63580bdecc327413c61f9d042e87b0c13860a13070987f9c3dae09d705fb85ebc2ede0bef0f4e836742fc6081335749916484b252d9061695b64edb216ad318c82adaedb346d9057255b6615ca7ad9236cc5d14e5b17ad9a56c85ab4a1b20ab6a56cde664e5b316ad055b54b668ab274d9042282714f1b23524b66cc2d2411a24068ba6cc2b94a2b25259055b9e366a1b20b49318c82344165a4068a86cc200418120ae506c4835cc2ee671e90f6985f4c566a0c7306058292c3e96081b05e98a4043eb21759070a88994154a0d810f7c8348413e16559863193aa28ab30c0907049396415ca5e593f2c945662e8a0a45312c82adafcb37999113e57966108a79991a9253966a4b20ab705969eea2ccb30ae50fff85e942dca3cdd06618910c158552598578889f2c4b32db5069750966e8b2227cbe2ccd404146a0b871344820b2e8b30b613dd45516616924068b22cc2b9494325059042285d14156e16ad2f74541669f32227cb02cc382c18561f590bac8848c10014f99860482bc4a1320e093ccc8fec416c216d304e982bbc3da60dd30556839ac10961f1d06148a0541a5e287f06628d95af3330801060482b943ffe4969344c87b4c2da617eb364c85f4c12960ccb06b58286c1c2a1f1d066185f24108617f10f3987f4c12161f5915ea85d62d93308010b398382c3fe217f10fac85d642d822854b44cc302418e60e6b15e85426615ca7619318c8fc041ae671e90f69831cc18160a4b0fa58206c566a1ff10fac8385452023854b18cc2004f23217d305e9859cc1c161ff10bf885d642e622854bc8cc302415ca1fff0665835ac1436089d066182b0c2d920e150bd28910aec330c091fd88258416c20bd30be985dccd3d14a198400830b4cbd208451a9282b14198a09c5059682f3c1a5e67e92bf48fc041ae60b730bb987b4c1ba617d306058212c17a63415112285da41b0157e98468927a2cfd30ae50432859c4502a1f8b042587b4c1ba60c73060587d2c13a60e151fd8889143df209f0b2f4c8594156e0b2d366082bbad3d30d8924f4c2d249c1171e986b987b4c18161f59195e85d62bdd30ae50ba282514156e2c7b05e759ba63dc616e305d18b4246b096ae9a7348323a95d32ea516dd5cba6187639c1054e830ec1c76093b14928356c19b616db0f63826ec2d8e2c2104ec87b6452e616e2a874c300455420a9ca074c200414420c34afb4c20043e821f54a7b4cdccc1001776985568bcec68f56769854e8ac147d1209d9163987b6296d333050fad5cda61cd60d6b0f6985f4c2da60d730b39887ca9ad30c3506da5d5a6155a56b0aab4c7b4c1ba60e6b040d831accb921f1ca4b4c302418520bc9161e585a66c420800a0b4c20042fe20bb505908be529cd31ec531345d9a6560a3ca5054e832546d220d3b06ad82aec3e8e34330f6c589a6195a7c68a134c366410f17c69854e832546d220d3b059d85cec1ab6175b046d87d1c2f0e3ca50b718c8cc47e61ee2a034d38243cfa5ba90ff38275c17ee17af0bb782fbcf753212d057756ea6c0521f770437833bc19ce0b57055785ddccb521f6f22d482b942e8a70c8b2d4d66a48b530b0f3cd4cac14794959a98572839642e8a382f1fc78fec456e20b8f0f4882a34ea514ea9854e8378c3ffe0d43069d82cec2e7608bb06ad85d6c11b616db072387d1c2df60d7b05e38b08419c608a30bee8348c11f20c03054985ef43eca0d84b054c2a743ffe0d43064a834546d220d3b059d85cec1ab6175b046d8391c3e8e16fb06bd8338c114617dd047c8300c2f7a0d84ba94c2a741bc61fff06a18ba241ab60ddb0fdd8391c1ba20c95068a85c546d220b3b0f9d822ec2eb60cdb0b6d8289c2f760bc70fa885f6452721f39060185a0c1b7a09bd05499d0a63fda08d2aa14c2a741bc60dbd04de82ef419c6090d0691940a63fda0a92b014c2004193a41c90f54826a41b520d7722e4823dc11da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ab59a808a1fad56b0ae50fff82994c96a3a6f1b4687e0c1986081b1ec687b4c2e322b0ab25ac278c17c623f51c7a85f4c2e320e0b0bac542d618160e0b0f6985f4cdf8a3a52b79acac146a022ebebb9ac22546d220aa90b9d8236c2f0e3501175f8c652e66b3b3d05a98b3d2c66b0c01054e829043f5208690634829a4194e0d1704bb8397412ba0895361a524d615ca1fff0639829cc2ce61e730f698374c2fa61fd30b6987dac1be60e4b06658286c47ea090b070a8330c3eb2226513228b202d86b0ae5276a87edc128a16a92c1a510d612d278550fac560d61bc61fff06a182f5c165a2b710fbb826dc1a2a17151b48834ec16761f3b06ad85d6c19b61fbb04a3859ec160e174705039ca2416721e9104e887b443d060d75043c8344c12862e90b4eac7ffc1ae61f730f69830cc10361f9b06619b29415854ed586f185aa417ae0b2d15b887ddc136e08a30b52830142ef61f7b047d8356c2eb608db060387b1c118e0c7b04138b08419c60ba305499d6541aea0a350b4691c24beab0a91069c5bd561812321305b6822647c26171d0bac87b4c1c160d730be99bf141b116355860482b941c120b49348a821142e8a09450522939528aab0d3b0b9d822ec1ab608db0b6d87d1c2f0e0bc7372a5f956170e09c7372acd40442754e55a02a9e1548caa66558b54832da8cab5a55068b9dc52b4ab3d8b312a85aa4186e08a3212a589562d520b36a12ad7154f8ab16a9049b571562d520b27061b91154146d545586c088b54103544558631946e2f0ab0c0b070587b4c2fa61f6b04cd8286c64214055a0ca8f62cee2a7b95051b87f3c10ce1f4f045195c52f72b0a0906f190e54104a0c25051290ce4126d43958b5482c9c186e08a3063195652eb2b1683368a55656192a311f06715165618020a9d060c820641aba0e410bb8829647c6d4195860082824153a0de30436829b417ce16d704fb835bc196e0dcf04978213c114616a505d8823342e0e1f0704438356c2eb616db04ad82bec1b0e08c7067d824141832081906ae8390410c60d71052c97412ee2b763905eb55c562d1e1f4f0b5282ec446da0d5b0bbd8281419f238e506bd50c561ab67d158fa38325419c56d1586f18b08457b20a92aa8acbac43f756515864e8220c14ba21c106f55a45618120ae504f187ffc44622543207282bc4b82a171d0bb685b2419da08ed3fd28e9bc19860b5305c18385459ea08cb1d118824ab82b0c0905728327413c61fff070e9bb9417c60d53072985d4c1986081b060d8286c1c361ed306e985f4c3fa616d3045587dac74a20df30f5582c6c1c160c2b06d585a6c1596098d0fac85d641c2a0b250fa4987941c5a71e506ee827741c9971e5926a8308c1c9961e5864e9d194b0ca3c930f965bb96193a1fff1d378c84c7c261ed30b69835cc1a96086b04cd9d39419860cbd0bac8382c2fa60ccb20525d39618360a1b070d8374c2fa61fd306798382c15961f593fb285d6281cb0d8d27b25fd9615ca09e335328244a9ecb0ae504f187ffcf54a17d305e9821cc2ce60bf304058382c2f160dcb0615836ac19d6171b0b4d87d642eb2376d2bd282b0c10360c1b070d87b4c1ba61fd306b98352c13363a51067982b2cff4a171d253282f8cd4cb0ca51b315299615ca0c9d04f18244c1ca61753070a82c94c8ca746584b1827741c456465ac328f24c80d21f2cac32c327414ba24d50f5e82264136a4b010f965fe9618120e1d0b64833b411da7380abd2c200418120c9d04f187ffc3dba0a5d0b5e8f84c197a1719064c822643da60cc306c0835cc1a160e2b1d288306c198209c10b608374c19e6172b05f59da941b2616c91f165da9615ca1ec9065289f5c11057aa58fff8332c14d60a1b05cd8330c158647c5365287b4c81496ca5864e8278c18163e130fac87b74a14a0be305a98354c6a9a3a62a852c278c59c60912a052d7c9459ae171caf92c302415ca22d704f15dc9610020c090572832743ffe09a906d485ea415ee1f0104ce82d6418160a0b070587b4c1ba617d30599835cc15e6099b05c585eac16360ab306b58286c19860ac32be285aa41bae1745049682cb4d44a0e09366c5a896181209e30fff83624f04a6fc529e285bc42e3a0d93048982d4c3f060c5105145e09613c66fc50b8e8364c15da091304118a40416a617f919aa5bf16181233b1061488fd2af8b172d33e2c5aa41bad47c585728278c3ffe17030f928acc4122553c5860485b44772e3df31e6a5771610020c9d3762826a41b520a77057b82d64b38b593926825a7161cd6081b20825c7161ae617730f6985f4c10360ceb30825bb169f727ac504228271480f26ac526fc5eb16ae0a0cad3e625ab1615ca09e30ff18304c1c6e174533025f316bf0a64c505d687bdc1b5e096f3e8259316918a0dc50f3b85cbc135e4e04a462c282415ca0a9d06f1937e4128a0a4524a2831b414da09f706b78373c125e0c6305b885f34190e0a870b438356c2eb616db0fa382e1c3df60c95068a8338c4c761f850f9189cd2928b0c01054e87ffc1a8674450520821a414d20977072e825743f6e0c7721c28318c16e21785057d85bec1ab6175b072387d1c138e0c03109d5d11614120de33d8283094144a0ccf0fe7994e418c60afb06ad87d1c192a22c4afc2d01e4970a7b853d8282b943cee638505eb5ee1615ca0dc531c2824da970b0ae504d7832dcc70b174526fc50e1614120ae506f19fa14175a0c6d0536827dc135e4df90522824bc18c60b710be68321cfe0a0a86bf42c300415ca0a9d2e42821a414d20ca70f3b825dc3dee4df90522831dc18c60b710bc28c50c2df55c85850482b941bc67d0506e283094144a0daf26fc829143f9e0c63329c82bec2df67f0586ad85d6c3e8e0b871a808da22ae0b1f97056b8ff2c9bf17b0585729f4142e5e096f26fc85d14148a6e39059b5f4162d525ff8ae82c338c162a1f84a682c278c3ffe0c0b070587b4c2fa60d6b050d822743e3a3e17056158416bc0a4105844e9b5e43e395e058735893d4fef14e0587339d012ec0b) (ReplayFast.packedGroup 6 0x17d30619835ac12e67d9cb02ec20041a821f410f7a57e763da66898b7cec988cef394f9d8f568dd92ef3b1fff0f8699e7615fa701ca3cec206c14360e1b0f6985f4c3fa60d730b3982dacfb3b481d0f8e576763db250e904ec536761cd673690f6985b4c7f61459d8f858222c3da60dd30b69835cc14e6469cb0cec362414ca0e14bf4ec206c14361ed30be985b4c1ae61673234ecfec443e57a9d8fff87d0c1036771d050d5ca761812529d870495162c53b0ddb1c5c9f2761ab60d871e525b2763d5a6f34a64ec200418120c9d05408238419c20a5d186983342913b0c9d0b378aa04c13b3761052e5027618121f6d04768ecf417da0d88bb8ec7b4c2fa616d3238ecfec4d9317b1d8fff87c34c3920caea58ecda44e63b0c01054e834ec2e760d5b046d82aec3eb617871c9f55476193a1f6b15908930414b9591db0b49a4762d520e36a48ecd8ec1a75711d857283914188a0e370467978761b5a2c7ab70ec2aec50894e1d8572920741c8a0d451cd551876843a1ffebd0ec278c3ffe279b148d8244c12060b833c1c508761cd60b6b0f6987f4c1c360cc3148d82b0ac83b0c9d0fff89dcc3e3a386b19d85207662f60c08b80ec3964a03b0c0904f197714185a63ed04c4837141cce1f97053b879dc135e1fe306099ab14cc0a0845280258fb615ca772538f682eb41bce0ad70f7b836bc55024079111882714148a2db507175c7b614120de331aa936b410da0c6d0536839b4192616d704fb835bc975a0cb704e28302415ca1fff23368373c128a443511189a7541b124b4d0f77915b4145a0cef39b6824bc10ca6f551d3782fb48e9a0cc306c183234146a0c0d068382c1c1ab6175b06fd82e1c4685736d85b88318c2f9a0a870b4385d6c2db6097b0f7d823e41a2a6538a2b6c20041812778d0b8e830a417da50b51d3787d642eb2321311fa85da4193217d305e9836028cdb0af92e36824bc16e208a305d8823343e0e175b051d82022b8db0c09057282914446255b534ea8362410ca4b4d20368c84cdeaa0899285a85d6280db0801064e87ffc66aa1f590bac822643e3220630f6e823a4a8aa0ac2a5d6c302415ca174515b8888c4d3aa0d8925a6909329b5b0ae5319a94734108a0be50ba282514148a7dcd05ba85aa4182e0b37049b82c9c146e0c3706318228c18120a092896994b4a15a7d1506ad8256c1a760d870f6383524584209c9067183624118e29110bad87f5c3ef616a522ca82412a15b1ea5218a830041bc6095b064387b1c58420ce3046385d6c3ef609fb0f83824141cd24a2d0feb8206418320e4106ea822d419e25a2d0566594b6f6721f4705638356c19b60d870ffd96ad2a25b1fb10bd89c73418020a093b02828d48aaa0e4106a4833c4103a4238ad16c7bb4a052082ca516c20043ffe7855148087c0c55820b59040d8306c3da60dd30b698342c11160bd9049c82c6412220d80a816c376c2fb60d5b046d87b1c198e3544a7e6cf364492232d8abe6c327413c62fb10fff5ef3619e20c590fc25af3615f616fb06ad85d6c3e8e7e54a1e6c318c93997dcd8b548305c166e0937059387cdc146e0c3705468318cc0ea49cd84519c736c1523418a8e6c200418120c9d04f1888c4ab6a69d506c49d6d49c9a4b4d212693d3417c6630d0b8e830a447ea17d305e982ecc1c160c2b0655826ac1b560ceb064d85a6c3eb21759148687af419320d8104e08d804de9b16a90b9b53d3674de0bed0b8e83634ef19474d850d9ea342fa61f691e7a52d3615ca0c9d04f19753471ea0be32e7a5753610020c9d0fff85a747c261ed30b69838ac12ea5d8d057287ffc1c3a630d1d3782594f51a6e4d85c18330a9c9b0c01054e91434132a0d950fb38255c115e624d14199c634c4a9624dad84829ba849b0801060483274125a778d0b8e82fb42f920c291d37942d4926a23f50fac85d6413e217d30b6082f4c17660ceb1a0e5de3615ca0c9d0fff83874c61a3a6f1e6c8259419860ac3285a8e98c3dba1f58aec6c5c7467626fc5058185f4c43a60e0b0fac85d6419820c9906c05c63615ca0c9d0fff9d2341c3a630d1d37825946d1a7a8d066182e0ce9e97a8d864e87ffc10360a1b1ec687b4c2fa60b83052d8382c3ea616bd0bac5d23610020c090fff85c7417da17c906148e9bc71ea4935058188fd47c2609f1056185f4c3da60c1b0705838ac1ba61f5904ba834cc2d820b1110e958c3615ca09e3368687ffaba1b7d9125c85b43617c60d930bc99996474420ac2a286c300414120de3227a9a034184a0e2504b38215c2d1a6ab5072787d44b81a0a7b0b3d8356c2eb60ddb06fd82d6c170e0dd1044883904126a2342ae06c7ffc14f2087906c182464198637e10bac5e0362d1a0a3524845a036f3ea168d37fa5c0361bb617db06ad8236c1b0e17fb11a15bfd6112a0a353b9a8300414120a310718834c48bea350106c382e1c1ab6175b0b8382a1c3f9a0bcd0bb1837b47a2208cca2facd95c2ce979f58600828243ffe1ee104f0837842d1a6ab505d3834542e2a0895051a96bd41ab61fbb37449ca22b5eb0a9d053d8361c14f2350105218d95c55f21fb4ae7ac259417da368d3a7ac29746a9a3be10fb5513d618020a0921ba828c41a6208490fab87a34c6ea08d505729cdd4f6ea0ac5066287a5cc76a0d96bdbac2a746cae3e151e059fc42e6eb0bfd0f7e9e922c6eb092d1ec550dd618020a09333a82f84149216e70f4682354d2ea0c95044a9c5d2d2eb0bfd0f7e98122e2eb0a9d1f0a8d95c3f6a0d3506ae85c8cec121ee317048241acceb0a0906f19dcd4104a0e250f5787a4490ea307f05fd87fec192a08950bad8336c10f60ac70f9c85b8c15061fa336c4521d617fa1efd36c4541d63d1a60759b48834ec2e760d5b046d837ec3eb6178729da59ed61bb617db06ad8236c12b60d870bfd94ed66a0234f8b1dac2194a16a1f590bac87da42ed22260badac5aa4dd6955b584f187ffcf0aa3a510fac87b4c16d2081b1f098330c158629010b819ccd2dd6b0d8f0feb8269c131e089705969dcd4171d))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b7068785c5c2d4e090f04478203c181e0c01050492e8c161e0c630556884147142455504519f64478160ae30fa38356c190e6c78b131d918c3d52097705bb827dc97461f7705568f4dac8c70a09303183924114e176725d18339c155a697cb031c28241bc679a3041283094144a08570b3b87cbc115e1fcf06679ce8c974765233b515ce8e155e0c6305568228c546e0ae30fa38356c12b60afb06c3943a41b0979a384689228c894651a32f5195a8aa3470917072b8ff2cb2ba0b56af51c5bdc3cde0cef3b51daa8cb54556a3865699a8e75124cc11a3d8935ab547595d1cd55aa8e3ffe341b1fb88e0547ea20cc30f69824cc3e16082b197c9b3747eb6595ca251c7ffc152a0d772691821ba91470ab52f9192b0cba065d23055693302be470c010504831041c62093106248365c3d2e0a9d05568318cd79a3bf9108289d2c2f097d23b69183022ba477769126b5b48e1c1257e8a691d65741986341b1cd55948e10020c9d3f118bbcc5f4e39ab0f80826742f3a2ea719335f88e3ffe0d7d0fbe99b729c470c9d0fff839ac1ad60b6b0f6985f4c3fa61f6b0615827ac1c360cc30461879f42eba642305ce9b3742df96423a01187aa4114e09170b3b835dc2dee16b7258e821da80470c01064e82a74b2ba0a5d049e9030cc7861fa906538345c12ee09f70f5b8fa2413b163c3860082824c58669c30718834c41b2e0aad0631828d450fe3a150fe65a70ecd860e0f06878223c101e0c0f05568318c50fe3b370ffd8d424f67166c3b561822bcf5871fcf05568e1fad58752c32561c35bc155a3d3ea961d740cead162c38600828243f021ee104f0829241c9208670b4682ab473f20dd0ac61c200418122e171dcb85b44642e0d88a061c21bc3eee0aaf05ab833bc19ce2d7b0b6799da4185d7b43abf483622b687479d243e92ff4908643430fd79840a86876d430f5482ddcdf056d43857287ffcf4861e7d0661835e4828608a7048b859dc1aee16f730e49310a82876f83054a85d9c1cae1f2f0f3798724121d6643903f9190e115a287ebd21d290c2cee1f2f37c15290e84861767072b879bcead14243b7c18229c122e16f73ab45310e10020ae5064e87ffc13520da90b5b835e412b1484386058382c12161ed30be987f4c1ae6645cb7c1c3004153a5403264190e0c3f5208690f5b87b1410060aad143f8a89411b14383857283274153a1fff32418259c10ae08af070787b1410060aad143f837ec3ff6080706ad8336c2db6095b06c382b1c1b76480904ec8d454131e0e4f04bc8ca441186175d1e42824f41aba0a3d12e45320e193a09e3230187ffac907488306b78343cb10708033441c2ab49df94883ae8197c0c2e2e68c9055687b14d9815f03b38185a9c9e07168d3b81c28d4155a4908b381c200cf60547038b6a88a82f6070c0105049d5a43dc209e10b4682ab4146a700d06e85740e14120de30636839b417ce16d70f898223c8c1227b705569a7c2e20733f906e85440e3d5a2ebeb081c21bc3eee1777055782d5c19de0ce72a019980ee8060b0ea301d100c1cd61ed30fb58266c5d026efd0ba182d8c15ba1e93052e82a8c12257403865697bf2a8076afd32fe8a76a88070c09044e87c741bda5003070490bf2a00709e32bfe9207418e61ed30fb58bbc41ca66efcabfec278c2ee638350be98394c19d66efca5fec2a6c7f2a785ca9fec278c1cd60d6b0f6985f4c1336169b04898394c1ac565fd857287ffc1af26afd111887dac19d61ed30be9831cc2ee6481caf7ec7b14ecd16efd97408358a9dfb0c01054e826541b2a08af068787b14a7e16afd857287ffc1cb20d7915709407285fb0c09050482b9413c60de30fff8272492d268990be487b4c2fe233b10b3985a4c2fa60ccb06b58227412da1f6d0bc98364c1c2a17430f3c825e41af21e7d06569d5f49afa0a6d073682f9c9a420ceea6beda5f4bcf9757d8600828241c620d310fab8dfcc16ad697d8600828242f021f81052485a9c3d8a4670af3ed69f412ee08af07078263c1c9e1ec50fa88d1e2b4fb0c01054e9f1f4d8fa099506ca9893410dd7c7d8fbb8bafc19ed6c7daa3e87b14ee6a0b0eaa3ed61f4161e170f3c3ec28d4ba19587dbab48c16c171d487d84009eaf41ae60b730bb987b4c1ba617d3063987b2c10560e6b344c87ecc109617cb05e987fc42fe26cdd044e87c748b7a595d26dec2ed41b6a1ec10590836028b7b0801064e8278c1b5217a9068087c04133a179d061a87ad42f1a1f551b0485d4c1ca646bd8442825c2f57b0801064e9b174d9ba5add0f54836a4175208a7048b859dc1aee16f7068087c04133a179d361e904f4a17a7f3d0b5b542f615ca1fff06bc99e72fe7b1ec52b9e9dcf4aaba481cbb9ed957418e5573d86da87ad43cfa753d240e87fc42fe20e6b0f98831c43da617b7064587e2cebba4ddcba9ec31cc14e616730f698374c2fa609cb06b5822747ee208ed0faa504f618120d89344c85f243da617f105e58cec414e61673061a8374c2fa61eb504e5835ac113a3f710fb687d52d87b1fff0f8e8b0f41cd60d6b063887b4c2fa60c8b0fc582f2c2ce61ff126b4879f415fa16b7330483024ebba5ddd06c48ca5493ba496906e4821dc15f61fb906ad9b8741b6d5ddd8f9885edc9bbb0cad1a3d5d77616b6175b0b7d927743e6217b706568bcea93bb0c0906c48ca5492d20dc9043b87ee41b6e0c6305b2826643f0966dd857287ffc16f23fe6ad6ec32743ffe64dd2cae87c74176a0db50ba185b748eb96cdd8400832742d2a1e950f5a5937615ca0c9d04f187ffcb2ba0bb506da8330c2e8609790b6e91d74113a481d0fba8364c63460a72a3aec20041cd6096b06b59cda43da60dd30be985b4c139616730ff8905a43d821f54aaaec39accabb1ed305e5830d2f2bb715d2caec7ffc3efa0d7d13c35c576193a09e305da836d4117a7a5d06a98210c2fd61ed30639839ac90397a5d8400832743e3a29db161e839ac14ba0b210f69825547cc16c5d8615828ac2fa61fd3322ec35ac3ce67d9cbc2ec5a6c3d36) (ReplayFast.packedGroup 6 0x2ae0a7e5ca89460fd77cb86e8835447cb167cb85048212418921ec5055690e4297970de30656926cc16ea4efd0f629d5a41126464334f8837ec1aea0d5b06035e72e18120ae50fff85d1455c208fd05be87dac11d60ceb0b7587b4c1ba617d30619826cc18e60c0b0f858292c3e960bab040d85ccc2de61ff3044d8396c2ee60b9b0419838541b123fb11e2b5a32e165a7992a465d1d2ccd160b8f067782d5c10de1f7705578339cee971ec52ba5c32b47512714aa3a5d852c185a4b4b25459e82296970e593dd99a5f43d8a4efd21c88215c12ee098f143f9552e1bf6080706ad85b6c12b60d8706dd92022e29723a51f0a92022c2970c9d04f187ffc3e3a6a9304898266c1b360b9b0bcd87b4c1ba617d30fe98292c3e9616ab040d82a2c18d60cab0b858330c15860dd906c18c244120616dd056e9862c1cb2080105728f1ac7e467bb33e9182634ff6609b924d98293412320b31055885ac41b020aa5061083854108a3fcb0f6c85aec2eb61f7b3ab4828241bc6082505128263c6a160cceb0c5d2a2c2e1e0e0f0f5b8343c2e2e16a704479b272cd174a8b058751a2e10064a8b13db82ab4e5154a8b9fd894072e51768c924648383c3d6e0d0f3c065722e18120ae504f187ffcb616450b0f3e8ca441036341b0f698266c12261f8307329ec2c2e5a0e1d2b8594a7479b1570b8fff823b43e0652d2bd85d984cd3c55b0b85969e64ccf262911194887c7410360a1b1a0d87b4c2fa616d30b399942ec2d24e1ca285c2b943ffe69d324599a14cfa46737306b69e82c3e8a3e9b067e85df4df2630910b72994ccd3c57a0b84008302415ca0c9d04f187ffcabe633b10f69832b41656081b04618ca44686e32490fc18c2446c120913046e823f414ca17c906cd82e6c3dea7bb306e985f4c1222697d04258226c17a60d810b51983ccb666482136f98383c87216df38504997cc10924390aaf9dd14ca5a565f384008302415ca0c9d04f187ffc67621ed30656826cc18e60d8b05958206c118632911a1b87e0c612236090489823743eba0cdd053285f241b360b9b0f7a8374c2fa6091104258226c17a61e8b06c085a8cc1e64efd2fb9583ce15ca0e45054c85a12bee70ae50fbc9edcccee60d451f5a59dce1b625b7305f85edce12ee3d36adb9d2dcccc861fcea5b9d3304ba45737386048327413c61fff24d98d06c118632911a1b8360c3f063091048985df411ba08fd0fae8337413360d9b05cd87e6c3da60dd30be9830cc12661f0b0b55839ac1096089b0655833ac3ee61f1d0b51826341b120a4d0be482ac42d621711051c824e4197232092d999eecc976643b33fd9c3004141209e105f08339c2d1a0a3505568e8c2f76709f706b79740c19dd4bb3860082824108208493a9950eceab66097704578383cf5860aaebad9c2ab450fd55b3bab48b5ec185e16cf043787ddcced149b3bf5982bb43e3a17ab06e9825aafd672d4319d857ace15ca097704578383c155e1eaf0f5687a3411aa1e7506fd8201c40fe0d5b0b6d87f3c12b60d8706dd839143f4a09d90f6c83854a1d20d250667522ce18120ae504f187ffc1a06309134f1994cc14ca0e65048987e6c18661f733da156cce198a1ec5060752cce14120de30536839b42dae17890589833bc3d5a4d20ba99c5c5cbe460b56b299c3274c0667e330f8e8a76c1cd63031052e87b4cb3826c32bf19c7ffcac66291106619aa4c5eb15633840083274d8666a9305b985dcc1ba617d30b9982a2c19d60a5d0b9e9c0cad8670801064e8278c12263b3d06cd85cf41ba6173305459c0ce2f7250338fe082142c0670c09064e8278c1c127dd30f69839ac10361f1d1948820a417da09131d9e8366c2e7a0dd3054585ee2fba70c9d04f187dac13360a5b19d88297412261f1d1a6d8c0c2d3a70c9d04f187ffc2e5a092d070e9f48ce8a652d3068187c0c65b24fcd0f6987dac13360a5b052e8d36c122552d384008302415ca09e30fff9a54c3da616d306b982bcc19160e2b0f8d8266c14b60d89048987e0c11861f53060d8286c79b20dd30be98222c2e56167304ba9554c1b921f9106c082444c0ba1ef504e087b0412720be504f85554e193a0a290bdc859c42d7a1ea2b4a9c2004193a09e30fff82cac103632d9046182b0c64921f8318488d824122608dd06cd82e6c3dea0dd30be9824442de60bd306c0829c43f220a28ba29c2b9414ca0e651b048bbc43da632d8b429c278c3ffe1f4b056587b4c3fa6099b070d8fe22df270c09057298674b3262910b3c9c278c1cd60b6b0f6987f4c13360e1b36498244ac7270e6b06b582dac3da617d30fe985b4c2ce616b31b589630af32772932cae5664e15ca1fff06b985dcc3da617d30f8587d2c1cd6081b06758385475ae08c31a1b82ae471b63c84b549c302417da7b42b949cee5450c26168b149c302415ca09e306768fd4ad9270ae50fff879e43f060cc2b249c7eec10f60d5b0bad8256c1b0e16bb24045424e6eaa3690b049c2b943ffe0979122d57c4e15ca09e30fff82f8c14a60cc30ba1825e411055b1386048327413c61fff0b698274c17a61ed306e985f4c10560e6b06f58206c2f96177305cd822743e3a174306c98244c17da0d8904768220c2d3a16dd2b09d03a42d696613857282a743ffe0cc3040d8286c1c3633190f6985f4c3fa616d3061582dac3e3a4f632af185d1487c67be304fe85ff4efc661690f548229c122e167706bb85bdc969177e38400832742d2a1e950b5a5ef8e4f6e0a9d0401827f42ffa0b57043796d8a87c716b706878243cc2d20cad32f182c3aabc739f31f455978e7f621eb70b8785a34b39169e3857287ffcb6860845040a82f942e8a1f4506a2839149c46089d0f8e825b41bda4d630f3e8330c10360a1b0f6985f4c17960c2b39b189edc195a5f63070787adc1a1e080f060782c3c6a0208a306318361c7c127b38afb1c200ca3467762a7b1c7db452317763854e8200c13fa17fd225196d8e3eee0aaf067392d22e6c70801064e836d4d9ba4ba30f8085e7418694d63b1318383c3d6e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4407043782e3c3eee0aaf101c9424a880f468b0f6292f2c12ee4390a403d15ec6062089d0f8e825b445e25d7b3ebd9edec1cb256fb35fd96fec10065dfaadfdd232419cd6bfbb9fd92feec4560ce6b9fddeeccbbf64dfb04bb822bccdf55dfb843787ddccdf54dfb860082a7493f666fb04ca8365414de0a8d2add527ee18020a9d0fd4821a419ee0ad90546836ec2db6080711e855beef0f60a08b37ddeeccd1f60aaf0f628200ceb660ae506fd8201c40fe0d5b0b6d87f3c12b60d8706dd839146a2a39f322858393ad1f7477b0f628ac14794a0ae525b48fa246a7e351506178353c1c8a39f32e4551dee10067568bdbdd4ceccb760e0f0b878223c2d4e17170f5b955eafaf736b11c39575eec2d2297b36bc9236ce0b5557b858787a34ee05457ba75d9f9ec82f6533b0b5385fdc2e2e1eb7219d505ee1cb25a7abf3dc3004153a099506ca87d9c12ae08af06b79f6ec14dd5a7ba53d8269ca0f54a7b860082a74c8f61fa90634833dc3eee08030f6287a442e2a3904b23dc2824af76787b8424961ee18920b5734649b26ae0f733f91edd541ee109e098f044b85e3c136e0b8f30e49440aef7716a90feb55eee18020a9d22dd826541b2a1f6706bb822bc1ade0a6f312a9f6ee9d76086f0f46996ec100655bb9d5f831d2cb77533b0687516ee18020a09219d87b8413c208a70b739ccec9d760ce7239d94cec2d4d4ebb8fff9886ce97661690b6982f4cb6261ed30be9839ac1036765b05cd822747dae0ac30701926cae97748db3b2d9c16c3da61f6b3082562ee153a0dd106ed85f6c1ab608db06838361c3d763ca50f6c898e410fa0a7d070651cee3d1a0dd10bed8236c2ff623d0b99dc5aa4164d533ba545891c4cbb5433b864e85aa4a9367b5b0b4e9dd6c1b1a66db271d87abc155e0c8d0f5687a44827665db0707504ee3d8a08031c5c9df2c41b54e3b85048378cebb60e59311d821b44f6e4b32b51dc30241c120b492dd49f48ac4771fff2e1d9c0ec19855c3b840d8386c66321ed30fe9832b416d67be30f8e951f4108a55e2b81dc7ffc15860e0327ed99e4cf7c60cad2f3e53f6e13c6089d0f8e926cc1aa63ed706cd82e6c3f360dd30be9830cc3fd60bd30fb98210cf7c648cabaedd976c111e76dab2edc2b943ffe40ab0ba29feac3da617d30fa5839ac10360b9b044e8330ca0563592bb6dc2c3cd93a170eb36dc278c3ffe48db30b485b4c13a60bd3041996c4c3da60dd30be9830cc1cd6081b0ff582e6c2dd61f1d056195f347a8548dbbe1c9c714113a1f1d36bc9387448620a1ab7adc39ac7f2a6392bbadc24dc196e1f373a4d9d56af6b70c9d332d9d96c3da616d30fb58266c14ba6e5b2cad832dc3e6e755b8beb97714e636173715f5941d2b2b74a8b0b878223c151a7e5b382d985a44d657e5bb34582ab4c0e96e5b849b92a2c1c1d765b87358206ca4b5665b872c96e6c126e1eaf0f6287a446eaa625aa92dda66c1139625b8546832743ffe629d06e887d441aa20e4f23cd9c16c1986699b0bc1982741139705b84008206c143622a90f6985f4c14020a610fb5830ac728269e2a3cdc2abc10062b58adcdd066c113a1f1d204d9a66c10360a1b0f6985f4c2da60d732af1859cc108a5093065b9942cf765699b84f187ffc15860cc306c99dc6a83370c9d0fff839ac16d61ed30fe987dac1c360a5d066185e0ce9361eef05a791824c5371e91054687d44c53a0dd0b64dc7ab4db554c9bb0b4836d2e9371ec528495526e10020c9d04d4836a42cee16f706eb92f242d6e660928495026e3ffe2e7305b682b0c1986771b93a995c6e13c60be306a98968c3e395b1b840087f0418a14b1b840197432e6377deb318d54c6e7d1208d8b18dc278c3ffe6f9d0b6982f4cb6261ed30be9839ac10360b9b044e8fb5c15860d9324d95446e2ef22fc4b08dc206c1c361ed30fe98f1cadc3765c90fff5386e193a1fff0b55837ac10360ac3044182b742dba0a4cb90dc35b4b036089cb10dcaac4c2d2541abe0dc327413c629d30fff5306e18767c9d39745506e145a63eb13b9977aaf0373ca51a8a5606e193a09e30fff839ac16d61ed30fe987dac13360e1b05618a74c198557eb8fff8227466320e6b05618330c3da61f6b04cd9e872c7d70d6d198c8eccafbd70e592375577ae193a1fff0f8e8227416da176d320e8cec43da6082b06f58206c15860cc304418c5cc2d3a16dd06cd85ad41ba617cb207451baea03a0a2d37ce85b4c17a65b130f6985f4c1cd6205abe75c3004153a72ab37d59e3ac132a0d951d5f829d2f1d70ae50fff8bafc15ce09ef0637823dc2e1e16af0bab85bbc1af26e6b313582b94125216a90f9b85d14ff5640ab0be987b4c2ee60b9b24b585a4c2d1a64ab06fd87feced560d5b066d82b1cf371496b85728278c12266a9310298cb6412ca49e8b735c2b94108a626b233585ca4f4d5466bad359e9ae138a1f36ad35c2bc4198a0ac50517909ac3d9d626b8586952aa84d740ab0f6987d2cff5617d30bb982e6ce53a446b860482b9413c60d890432838542e4a091335498cb62ff570bd3067597caadf570c0105048310414620d310fab8235460fe0bfb0bad87c1cd8820ccd0b7682254ed555dab84528cd6adb570c0105049caacad5675690f628310414620d310fab8235460fe0bfb0bad87c1cd8820ccd0b769daae2e463978ab55c3004153a1fa90434833dc9f960ad8a555c382493d172ab8600828243dc209e10b7387a3460fe3d0106e85d2ae2d1a54ab9d5f992ae18020a9d0f3a859d43daa16d5071a824d4478160ab84c185fd2815716d30fb597cae55c24a8ab795c7c741bda502b060482b94c456442b042b825dc115e0e0f0f57832b444f61ec506fd8201c40fe0d5b0b6d87f3c12b60d8706dd839143f4a48090f6c8e7cc1c2a098f048c9664c3e960acb06c487b4c3fa617c90fc587c6c1c3616851a1b85a8ac4570c01050487b8417c216e70f46823547ba231b10ffa510ae96660cad3abe9c0ac90571ec521c85c0ae5d7e170ea815c2b942e8a54031cf98fec450c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9b1c91518de76667c370fb5833ac3da617d30fa5839ac17363592be1bc327413c61fff2feb8244c64220b5306a982e0cae3620530f8e85b742fa65e050fe59ff5e18565612afebc302413360d9b0f698374c17560e6b063587c74113a771705765cf5e2d5277bb059b82f5c182e45baaeebc2a4c174a6686a6ebc294c3e7a3b3caaebd36f4100165d7864e829743eaa08bd0b5a5a75e13c6089d0f8e8264c1ca60912a0ebdb174f2ba69e2af6bc278c3ffe0be306c98210c2e8566d78400830242fa21fd105f88205a95af0abb0b5d8356c2eb64567043d83694bea96cd7842a85ad299af08010ba083504107164d7861a85ad289af0c01054e87ea410d20a69063b82edc16e20b6504c28bae411b16f578572832743ffe70572aab8205419860ac3230e95fac52365deb0f698340c10560a9b1f1987cf4117a5e56aaabd395c3e3a29db0735825ac1ad61ed306e985f4c13360beb0b4d9d15abcaf16b505c68398a9caf4657044e835aca62e53fca32bc327413c60b6d0bb68cec43da6082b054d82d8c1ac617c305c68394cd0ad745784f19bbf416c60bc30be197c4c122568579d9e82af42d6970578400835b410aa089d0735825ac1ad61ed306e985f4c2da608ab0f55830ac131a084d0b5a82ed416820a2106c05f65e12ea0af4aecbd6a1c3ffd6d978f629e6a4ae95759784008302415ca0bd10be887f44124e0e170bcb8295c19ae16a9040b82cb41be20bf105b0821141a8a0e45058b85a5c132e2bb733515ca5ec92e45c705e88249c1c2e1797052b8335c1aae212d3a555925e2e6e0b27060b82f5c166e57c6a44bc2c0c3eda21d2a84bc206c1c361ed30fe9821ac15963f23070a5dc5e1c122cd6ab8bc7ffc1106651513a982fac170673c6a58bc2b94bb561ffea98bc5f4c1786169b05b15f45e963a0a0eae8bc2274813a1f1ca68bc2b943ffe097906bc85fda8a2f0b6d0bb68244c12ca0d88a48bc26b45b69711785728278c12d26067281382f6418ca609304895d85e3ffe1f0d2cb39be7463867986ad0bc2b9410ca167105145c85e18020a9d0fd4821a418d20a69070b879dc16ee1ef705fb98f9c135a0ae505eb85ca4894e0aad0fbb5805e10020ae504f185d643eb217f1063987b4c2da60af304cd8244c12ca0e1505148899467a963e78fff9c59c125208950b5482f5c8b8e44a70b8687ddcf0fa0cf6acf3c24b4fd3a73672c73820049dce3fb1112285d641ad23bd4a773c2b94193a09e30fff85b4c17a608330f6985f4c18661f4b042d82e6c2dd60e1507328244c16da17030fa187e4c2f0637c4ac73c2b94193a09e30fff822949ace0d59112285c6417a608330be9830cc173616eb0489829743f060d033d4e5cd9e1816090b0f6987f4c2da60d730f3991a729acf1fff05b487f6461221f42a2b3c28241a762220acb3c7ffc3e1a48673ef55c59e15ca41670b949971a82cf406732e35f99e10020ae504f187ffc12d20d25070a87d2c11960ccb0f698374c2fa616d3044582e2c16360e0b0fac881541b020b4106a087fe412721e9306818208a90cf1fff0f8688bc4df396067ab5382b9280cf0ae50fff9171c2e8a170d067b82254192a0d150b8a8da441a760b3b06ad85d6c3f76177b0b3d85bec834e0bb722d3826dc3d220d38a2d3dfa9cd14e0c7738d385d8c1b0971a7863183614434a0ce2a0d3c7d4410f17ea78572824941a4a49610fdb5da9eaa2a0d38ab53c7e941a3223e0a353c2b9455c217452a0185bac60c23fb0a953db86c3e3962a786ed8e704ce4d7ca78fff87c3415fa0a0f064785adc3e1e68caa253c7ffc3e1a0b61285e5a29e15ca0d190fd289e82a14f0a9d15828da44192a0d3b045d8356c2db61f471fea59c9e153a0ddb0bed87f6c1ab608db0b6d87b1c198e2034a193dd09c3dc57d27844a9889aba4f16e30f7187e8c5c717527857282a741bc60c950b8a9f1a46d222b05069d82cec1176655906ad85d6c2db60c2f0fa385f1c160e0bc70fd28b064a8520d5d0b918bcdc5e496227864a8da441a76358506ad85c8c4a09742786919daaaa84f1fff057e9109ee806090ebc13c32b4474958278596834dc904f09ad16dd5c09e195a7668a813cb19415c96027860482b9413c60c2904b285c743eda0912abe3df154cf8f6655278151f1ea0660800bde3c361c1ab60e0704a3982aae78f2cc1066154f1e1aa20a0cb1e3d9ba41bc543c7864e8278c3ffe0a5d1d9e99f643ed555c78b46992aacb8f16a905eb5171e15e24b07061682cb42e5a092d2b4383964d4767bb328a382dd4b0367ac704bb87ddc1006482abd63c2b941bc61ec5310391d1c10ae08af044982abc1006464306fd8201c40fe0d5b0b6d87f3c12b60c0706c3836ec90120d751a8a8263cd3e20e4f06f687e942e3a1f6d2b8551d1ee28e4391057287ffc16ae086f1d4488e94cd46574b26ee8f854171e16cf1a8a8a4043e060d2506a78386c64426f92b8a3d211c15395147b22387b14dc8e5bfb04019d91adc8f697d33239d91e155e78470fb75991e9dfa6c9b042b9de1c41b60dfb04038356c2db6095b06c3836ec6a2a0e4f19488c394bd6564478fbb8200cad557847854e87b14ff0e4847840185ff413fa0b57043792d22ff0f63873ec88c1fc16ae7668bbc3c259c10ae0977045787abc131e0aaf0f628200caa96257ab1c3c3004153a0d95258d821badb0f09e30fff8cec412260a5305c18c112f30f16d304e982f4c3da60dd30be987d2c10360c6b0bb982e6c15862393066155a1ee90e7b06b343c378c15260d233aca56a1e2da60bd3041987b4c2fa60c33040d82e6c2dd60ac33e0d8330ae90f0ae50fff902ac2e8a7fab254587b4c2fa608330fa5839ac10361773053582e6c18660ac3066185bacf8362392bd83c223c161e728b3d0452c1e13c61fff2ce29201cb036721b118d822743e3a08ed06f69846c198629011d998354c195a091305cd85f4c17a60ceb350392a2cdcb6668b0b538343c2e2e1eb73dd99dcd2d40f0e593dd99081cb80e6207adfd9a5f2840f0b57346499f2ab80f) (ReplayFast.packedGroup 6 0x17d30b69859cc185661690ff89575c2fe1789f857287ffc1af2749b05075c27e15ca0c9d0fff9f4bc3cf2097906bc82de4142a09e50bf29807c2d3a631f053385e5c2d52621f049b58c7e9a3e0aa7058b85aa4c43e17d6a68fc5aa4c23e711f348f9887c166e0c172f0f5a47e1c4e0b672f0f5c47e17a20a572f0f5847e3e4e0e17310f82f5abc3f1ec5250f9987c3fae0b2728495987ed43e621f0fb09687ea1261ea6b50fc249ca03d4a1f84f38335c196e621fbab787b4c1cd6081b044e9107c493269e32d89985a2883f09e305f197b5cbfde1feb146a985a2a03f50930f8b5807ee75e169322b798fbabfdf0801060492fbc3fa21f09336b8b0f42fda0c730f69821aa97df41d73ab797e74706963ef86f19bbbc111e0e0f0b879345c3fee0a8d0f4887d441ba20ddb06ad87b1c184e2c210549833941c861fed14ca5bbbe18026faf3e778210418821f57044b82a5c3d8a0a8d0f4887d44e0f6379b06e85f3bea9de0977045787abce15e098eaa77c3004153a7f6f31b787ea418d209f704db833dc3d2217153b535fdbe18020a9d06ca82e541ade0a6f06c78253c151a1e910fa882aa41ba23fc1238458dbe3d8a5d6f284992ebabadf084f0f7798a6c169d756f8b69835ccc2d241d6a2b7c200418120c9d0fff87db462320b03044e839ac12d60d6b0f698374c2fa616d30b4587e2c3ed60d3306f982e2c2e560b1b062d830ac14ba39c50fc9822f43e7a0cbd06da85ad4d9ae2ce1052a8288c1622090912a2836043ef208210b425bebe18020a090bc087e043dc209e105f085b9c815e09a6a5d7d1a3c151d73afad5785aa4db5e0a670bcb91abc126d6dafbcd787d843e4e0b6704f394cdc3d4d79afa4d782c5c8d5e17d6a4d7d7abc124e0e17052b8335cdb2e1f16af57d1abc196e0b37059387f5c17ae6d96a357c278c855e1ffead57c2f441c4e16a904f187ffc182e42afb257985a417a65b130be98f8cc17363010b257c3274d3c641d71f19822f46d660d72b857c393c3d8a629ab057d135c3d6d40af8f6282a34b1755f2f8b5497bf42fad4f2f8400836043eaa17d50b5a51cbe3ec20e270f938299c16ce09e706d382a9c3d8a468ebe97c2004181209e30fff9563c19466ccf0440823842dc20e01058083424111247cf35179fd3c1986081b070d87b4c3fa6099b05b58244c1ca66e0eb517c327413c61fff05f196bdce85e0cc30f9e82974839e08eaba17c327410360c1b050d8386c3da60dd30be987f4c10d61f6b04e5830ac16d60a5d055e85ad43eaa0b6d129151f3e193a09e30fff85a74859e79cf05f18380c15860c1b070d8374c3fa60c5b05b59d83ccb1e5ef6bce7c278c3ffe7ecf06618294c12260d9b20e7c374c4f297ecf84f18206c18360e1b0f698374c3fa6099b0bd582dac12260e53068e82bb41caa798ea167c7ffc12060c5517695b33e10020c0905729f13c17a217d10418830c4124e1797066b9bd3c2e5216a9040b5fd3e193a4dd704f15bd3e193a09e30fff9e53c15860cc31d998294c3e7a7d4f070185c0c14ba21c13b2d5f53e13c61fff04898ecf413360d030f699386cbfad794f84f18206c18360a1b070d87b4c1ba617d30fe98266c1716167305b59a75ccdae1f1d04e28394c1226760f05fc826b42d2e08a3259c5f13eef1e584f040d8386c66321ed30fe98e7cc7d162d60ac27c32743ffe0ac306618eccc3e7a528f18188340c2e0643c70f8e5de3e15ca0c9d04f187ffc1a522d11100c85dcc3ee60a530f9e85f4c18662f59067587e6c4f620ac2aac7c3634911d658f8fff82db47f35798f840d8286c3da617d305e5830acc9ad618f8fff8c2441986081b0f698322c10d634590bf659a3e606225a2a347cac147d124b693c0d5aa3e48ca1fcea547cac14794a6768a947d67148b8e73d6a147c327413c61fff0415830ac3da617d30fb58266c14360a5d37268244a911f080106048278c3ffe5d7705f185a4cbdee0bd10be887f4410620927070b85e5c14ae0cd7048087c249fee7ff705618206c18360a1b070d87b4c1ba617d30fe987e2c10d60b8b0b3982dacc01e0b5d3b079383cdc1f09290f8e5383e1bda7a0ebb07c2b9413c61fe50bc982272f41f09e33c078264c123a0bf9336b85a5c138a09ad04518b1ec153a2ca506ae87e8c137a2e5abc07c2b94113a172906f29eedc102d500fa48b8265ac01f63f70fb68948affef1fff070182c0cc7ed4ff784f187ffc10560c2b0f6985f4c1ad60a1b05619ebdc1b260d1cb1fbc278c3ffe092932fb87c74113a0d93181b82b0acbef1fff0735825ac16d61ed306e987f4c3ed609cb070d9975c19855ef785728278c3ffe6af7069485ca470da2f22bd7bc21acdc355af7a44b87ffad5ef72f72c0d88c42e5ef6cf722e38e7ccb38a73d7181882272d9ef0801060487ffc1c0208893dbb87c741cd6096b06b582dac3da60dd30be987f4c3ed609cb06158386c15860cc307019975af6ef6b77186a839aad6ef0ae504f187ffc113a0d930bc99425c15855d7786048278caa6e081b060d8286c1c361ed306e985f4c3fa617b306b987e2c3ed6099b052d836cc1be6088b072585cac2f561673061582b2c16d609133c3b9d1dc12521f1d044e82bb41a123e8aba3bc302412120aed049482272f0ef08010604942dce76e0bd10fe8820c4124e0e170bcb8335c125209e30f8e99b5c2ea67bb784e2826b4190a2db504cb5cede866e0801060482b94193a09e30fff87d8411c20ae10b708389c3e4e0a6705b38279c1c020b01068482224738a1ef5062a82974170668b70f8e85d4c1c2a386d2e5b82b9414720d250574836c416c21ff0ae5bc32743d4e0aa5399b836d43fe217f10f5e85be48d7968b7857283794123a1f52a85bc7ffc3e0663370fb08389c3e4e0a6705b38279c3d4e0929044e87dd4176a386d399bc2d84a66f6d97055358cdeda6e433796888cc647d161f1cb69bc24a4cdae09ad3acb554de3ffe0ac30661824a48c6d5937ab8b8c84413361ed30f65820accbad413784f187dac19d61ed30be982eac1cd6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d2306c4ae30414ba175d046e9f65b05830ae5064e87ffc16063437052e9963c11ba0ca504528f25369830aad6460753061bf6080706ad85b6c12b60d8706dd8d45371830ae504b28d36b31831ffb066d82b1c864dc8c1a7ceb030311830dfb0ffd8356c19b61ec705638b084864dc0c1860082a74f04e3e1557a087b643daa4702d7a0c3004153a78271f0a827643db253f1069a822847211c74186048278c1b8a0bc50be287f141cce0a770f3b82cbc175ef6410f62b75043cfa08030657a1204165a2ea5071b77507ca820caf46a082cb4904e0e36c6a0e1204772a1f6b0f6987d2dcc81e541857287ffc155a3a893e8b85f3ce23a2dbb071b85ca41c2a1f4b046587b4c1ba6088b3c138f854ae9609d90f6c8d4543d1e0e69048c8293c18720d032a8e7d9063ffe1f0d3d8e9d5a4195de64185729f45c2f9e09290b54838541c8a0e36cd20c302415cae441069482ca42e529b814a20bb1041b120bd104938385c2f2e0cd7040b87b14904dec418fb08389c3e4e0a6704f38f494904e0d26ca20ec1041811e44186048278c113a1f1d5ac085db416da31731d9e85d4c17da9b814820ac10616ce0a5706c4641061812ef8106c487d841c4e1f2705338279c993acb80f7c0c200418120bd10be887f44124e0e170bcb8335d97021ec55dc0b6e04102dbb8186b0837c3b70316ad16dd66e0618120aa7058b83623970308010604b0e0419c20ae105dc87b148d1e0da6e1c0c200418120d890b80821443d8a468f1f448325c3db209190bdc6d60610020c0904f1baa05530208e105708342415da760f06c9838e51901a981860482b9413c6de81048485b2419da68cb1d9e832b42ea60e150422b9a03bd0309e3057682f8c181217ed0f849a32cc52608450656b9a06f8aa625532e399954e6765f2f136d8f52c7889ea81860487ffc11da1f6d1f198ecf411860bed0f81a32041b120bd104938385c2f2e0a57066b87c5cee960b16c640c7d841c4e1f27053382d9c13ce0aa73ba587a9b09030801060482b94d2be0845040a830543dca0be56200822043ec208e1067082b842dc216890f448389c3e4e0a6705b38279c1c020b01068482224193a1fff628085a74859e8301658082dadea021fd30b6e8386c1585cb0184f1822743e3aa2010fff82b0c19860e0316a18fafb060309e30fff83955ea021f1d3cc78330c62e60d531c8d7d4061cd60d6b3e1c87b4c2fa60bcb3feb7140615ca09e30fffb7005f4020e6b04b5835ac16d6668f181887b4c1ba617d30fe9822ac3ed6099b06d987aac18560e1b04c69fde4cbee0ac306619a66caf9a1e93062691cbc3de209450f587e80615ca089d0f8ebc80416da618f06d391a3d9801f2018fffb88041586f40106617880613c6a201860d8374c2f560aed05f18c0dbb8030ae51f5087a9cdb2ecc01855385d1470d9f40184f19bffc1b26089d06b58a704cbedc40185729dffc17a20927070b85e5c14ae0cd760008205c2e8a0e4506a282c5c132e4a8f0b4b7000615ca5fff05229403abfff4fff058b5bffe826e5936a7ffcba94904d77ff864e87ffcb87e65ff1540922741cd60d6b05b587b4c2fa61fd30b69830ac1c360cc3045e9326cef3d65ff860487ffc977e4aff06e28399c3f2e1e770b97826bc19124eff2d7f9be729dff0ae505079a4741c8a17cf3cd49f45ab5ff16d32ab48274a95ff080105728327413c61fff22e39defc90ce22f1181893da4113a1f1d2d3f82b0c19863b332c278ca441b260d531f19822f4197a428f048985ad413360d9b05cd87d043da60dd30be98360418961ecb042587a2c10425f6937ab9446c188a3d8b34bf9895492fd697fb05782f5a92ff417f0707824dcd51e0e4ea0bfdd9fc2d4e0867059389194174d767fb32a919fcccff16a90beb519fe2d52468f041b569fe18120c9d040d8306c14362e730f698374c2fa60b3306858322c3ed64f6304458272c18560a5d2fb493cbc2d6a1ebd266b822f417b217b9041491f1aef7f528f1d999606c103633190f8e87b4c8ebd4bbfb75f976fca51e581b044e9e77c3e395dbf86048327413c61fff0584832243fc60c13355f82b0c198654bf285f8fafc3da6082b07358d352dd7f0c0904f19dcfc16120c890ff18304cf97e6abf840d8386c3da61fd3043582dac5c417cbf864e87ffc19862901285f952fe3e3a0e6b06b587b4c2fa61f6b06158a22c14b950bf906a87b4c10560bab073582274fff20aecbb9fc278c3ffe22f11c398c0c4113a1f1d3e9f82b0cdaf20d93319c99072fa7f0801064e8278c10360c1b050d8b9cc3da60dd30be982ccc1a160c8b0fb593d8c111609cb0615829749e5e0db505da822f43d7a17d504e082b041272083906c982f64c06608510bdc570fe18120c9d04f187ffc2d3a49df3e1c8aa04113a1f1d39ef8340cfd3e0ac30fe28206c18360a1b1ad987b4c1ba617d327b1834cc11160c2b226f82ed2e7bf0c09064e8278c3ffe79df06448304c606e0ac30b6e82ed461aa082abcefd506c8ebe1ed334e25277e3ffe70df068182b0c10360c1b050d8386c3da60dd30be987f4c2da60bcb06998222c18560b6b27b48aa04113a1f1d2c8e83024193a4f63207485ad489bf0ddd04aa824e415921710a46fd171cc4a970dfbdaf8206c1c361ed30fe985b4c16d62a81044e87c74b23a475fa7b194a3af6bf0c9d0fff82b0c593216dd32af94a3cb23a16d304e987b4c1ba6082b0be59584acabf2a81073587b4c2da64f9eb4afc302415ca09e30fff8298caf3e0bad0bd687eb43dce0de7046b82b5c3dee0daf04b785c2415120d1d0735835ac16d61ed30be987f4c2da60d730fb5830ac1c36505f04bc835e45002749b0f875417e193a1fff066193e7c1b6a7c3910c053e7ec2d2779f8b54822daaf3f0c0905728278c3ffe709f06e282f142f8a0c67073382e5c3f2e1e770b97826bc19120c133d4f825e412520e150fa585b2c3da60c330bb5883543e397e9f864e87ffc1a060ac315608286c1bba17d3189b5ea7e3d1e789f348e82b942e520e150fa58332c3da6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2d069382c9c102e0dd7069b838dc182e0cb705eba6a442fae0d79590882bf4ec2e084504a282914186e43cd051b66a461cb2f290f548c2bdc2cde26076788822dbe5230ae50fffa8245d9220e670fcb85cbc135ec7410f62825e4a1261e8ef648c200415ca1fff5c488320415021f61071382d9c13ce99210f62825e4b43db891c7d0ba244152aff10f448c2b943ffe84814c90835f43efa081553b088d6c102da091859682c9c166e9260ff88c5d9c18ae0e570f37bdc43de2344a742906bc4698363c44e788c2cb509018f118be99feabee23bb114b88824a578c197118fff82c342e1a1f0d0637bf6843f5dbb11f588834dc165acb10f588c5b151622cb11e7d087ebb16232ea52c137cc469e061faed988eb685a6237027058764c4618020ae5054e82a54132a0d950fb38295c12ae08af06b7b54451a231729312a7d44610de0803139d7544738220c2d710883965722289116c88829bb72230b2d312a7644610de1e8d312a82b9542221ffec488c2b943ffeb211043785a34c4aaa11185789171cff5617452055879f455c208fd3e9185f4c3da61fb5047585bacfb2217730665831cc1ba60c330562833152882084b041982b3c105e3fb11ecb6c8463ffe0afd2ecb9be73c423c21105789895384230b3722e39a32c3cfa4efd04376704790220e594c909237c3cfa941106b79a20c10dd9411f390a3983c8230c01050487e043dc209e107248339cb7f608ad31538f27b90231fff53f0879f5cfc28da141f08ab8416fa08fd0fb5833ac3da617d3073585dcc113a5d1704b68f62c97f662552599af183cfc3992143f069f87090245c74df061f862d4e0d0f0b8b8223d50c19be1b99d989551cc23d8b33e362f861412094904b38215c115efde10707a3684f8a983e1fe3087ffbfbc30e590f62a6484155e08033e2a82bc48b8e0aad437087abc18120ae504f18c1fc1bf608076a608356c2db60e4f04ad8361c1b769c210667881fc90121fcf04c787e94a04e0d250fa585b2c3da60c333e91835cc2ed60d890f8e8227417da33b104b68364cde5586e1e0e09571c1bf608076a608356c2db60e4f04ad8361c1b7608d12404b5084131e089d0fb69142bf9c30a9d06fd87fec1ab60cdb06c382b1cba4d8ce1860082a743f52086906538345c12ee09f74fb08396532421f7732e39171c3cfa0ad9055d826ec1ab60cdb0f6382b1c3d8a2c2105568e0143dc6409106f167d863ffe1eb746d082f5c138a72170f3e82bf43eee0dad21c869d8618020ae5054e87ffc3cf2097906bcaf5843f52086906348329c1a2e097749b0c27dc176e1eb704db92b5c3d8a08d8deb0c5aa56ac20d6f068782cdda4c2588304377d5863d1a55badab0c28241bc6a6616f30820941c4a08570707824dc131e0e4f693082abc3d8a0c0104018d1e4c926332504a882aec1ab6095b0720827a47641de61d130a4985a4c28e610f62bd9831cc30b5741307d98610067bb3064a82ab53182287ed330c300414121ee104f085a9c164e0ba704d3b498419ce089504018cfe4793dd261b465a120324c30c17065b9d00b44c317170447a518304c30cef5e307f18615fa8480de30c2b943ffe74034a308243c1af2b46156d087ebb68c309e3783087ffb28c31fff7c30a1204d1960afd333f7e18615ca1fff5430835e5d0c3ada105876a1875b420b0f46d09bd33e0c354273bf1820ac18561ed30be98266c1ad60a1b0f8e8227415860cc306a98b0239f430ab5739063e86100209810f548229c142e09170b3bb1e861aee87a18b7bb76842d6e1ec5064a8da441a76173b045d8356c11b616db0fa385e1c178e3ca5065698f1bfb4361c90f62b9883bb4367c5225393c0c2eedada185569dcd39b4316a9069b636868d4e45c6fad0c79f4e955b5a1864a924746d2195a18572824b49b3a9d210be985dcc2e960a6b05cdb4c859d42ab216590626863d5a88c11ee86c68615ca09e30692825a4e22e2625070a8916c1072cea104898f7cc2ea60b1ce750c302413c6d321058e85d4c18520d64f350c302415ca09e3045287c9412260d8905f6859c4b42e5b1b300b62a8618120ae504f187ffc2f5a1fad0f738235c15ee166f06f787c3c1af2c8a11a808361c2f0e0d5b046d837ec2e76c4a11b98822db89430ae50b94a6284815626a11540662863ffe170d6b1085bbb91430ae56f90a3c84161a16a9045b85ca501420c2d7d906028796420b1d1bb08ab83be430ae50ba282514116e5e1d04e763c8612522a81073587b4c8156779ef390c39643d8a08033dd9ad303f64388c132556ec86153a1fff06a19ef1c1ab9ab2186328fc8b96430ae50b94a748466c20b1ce990c302415ca451704f168c866d220dd1059d8c5842eb616fb3de66748617a6471cf690c361c1ab60dfb6b1063486153a09e904c882b6411720b991f2969486757ed620e290d775c1bc585218596a6483f243509305c76e486185a3eeb4c90c7ffd09021e7d06be87df4772a1f6b0475833ac3da60dd30be9831cc3e161f4b05d5839ac103617330545831ac2ee60b9b4d207588611aa08ad1529798861802da21054e7188618020a9d056a833544781da21958292da47d12b2210f6c82b5419aa22a0d910c3004153a2b0525b48fa2413b23abf063a838d4126a3908ce10c37ec100e0d5b0b6d8256c1b0e0dbb2ece7508610020c0904f1839ac12d60d6b05b59bd6c3da60dd30be987f4c2da60b3306b982bcc2fe61f8b071587dac13360a5b0699836cc2e560c5b0b398386d17820d815ce08244cd5264aab04008302415ca0d8904b2829c414521fc10fc88b0f41a8a23aac5e0c200418120c9d04f187ffd4b82091335499f48c1b12b8c1052e85d7411ba08c30fc1825d4db0e1ef5302e82304b6e61ff0d2e0c7ffc3eda0b0304ba8f71373830ae5064e87ffc3eda0b031a1b8297411ba1f5d18cc837d4962e0ca50588707065ce60d6d1c0a839ac12d66f5b0f698374c1ae60e2b045587dac13360a5b069985cac3d560c5b4d6082ac41aaa3230cd60c3024193a09e341608244cd526) (ReplayFast.packedGroup 6 0xae5055b85d141c8a0d450647834bc951e0bcee3f8c2b9537e20af10ba2bdbc566219bf1e5f8ab685ade2a6f0e5f8eb68547618bf1849485aa55b4208951b48834ec2e760d5b046d82aec3eb6178766f885f9dede208e6e6f8c2b94193a09e30fffb7bc43e1af6f13dec87e743d8609c30f6b82adc3cfa7ca7398e8dd54bb3a468f0f6c834bc189e0bcf0ba7824643f4a08851d509409bbde308ef0577832bc2eee1faf51d89980bede31fff0f86b2e43ade31fff698887c357241a6f1d01882c3c121e0b1755d86ebc618020ae5054e82a54132a0d9505b38295c1aee172f04b785dbd1a221fff7db8b54452b62170d5290829bbd9e30c01054e87aa43f5208690f938329c1c2e0d170f3b82ddc13ee87710f5bbfdc541e20a630fff9c85c3cfae0f10b86833dc3d5a787cf078e3744cb8da0f18fff87ddc15fa7216ffb8c7ffc108a8f710fbb87c3415fab2113b0b63dc7cee28ce104e282f5c2e5a9ad0f3b8c7ffc2e1aa521067b61dc63d8a531afdb8c300415ca0a9d0fff879e412f20d7951b887ea410d20c6906538345d26c1a37186008282532e20c4105e887e241c4e09170fcb8395c2e2e95715ab8c7b14155aa030cab8c7ffc16ae1f0d45c8a9d8415e216c50616bb74332e3b171073385cbc135e0a0f3a4d87a3b62e3f2515f3882a541ace17670f378243d2e228e50df38c30041412b2710fc087d843dc209e1049385a9c174e09a70f62ba9c42d520b270531a374410060b0d38817a9c63ffe0ce70f86a2e4415e2733ad938f09c416ce09e705539d26c3d4dc2718fff8298da8e21ec504e291825bba20b170687a6d442e1a1f0d3b6d751c618020a9d0fffa01c4132a0d95052b835bc1a1e9071055a8200deac20a6f0b86a3745ea220b36c838c7ffc10de1f0d0b54a6a4300e31fff7bd88335c111ee7d167d0af744185a1f0d53b07dec75b4297b1280f82c5b2f631fff7dd882c3c3e1a8dd1333f7eec63ffee7d17c90830b43e1afdd0d5d8c7ffc3e1afdd10b54a464367631fff05579f1543e1aef10d1d8c2b943ffe0e5906bc832b43ffecdb10533b54c411cdcdb18fffa56c58b6217976a988355b2b631fff043787c352621c5b1857287ffd1a6244a70ba28339c19de0aaf0531a374411a20b0d0b8687dbd25620b8f0f488ac14153a50a7064a834546d225515069d82cec3e7608bb06ad85d6c19b616db06ed85f1c144e17bb05e3837458a421f510bec8a4e41aba09bd06de9d0a32563a2b10f3e9429b45630ae504f18378d1e62092d39b3916749b3a59e74ad0a748458320d4f0be987ccc2ee61ef305858252c2e960ccb0fd582e6c17b20e1558d0822943e4ae6a10b678244c76020c2f06298272418c60b6551908376ca05a0d5b0591897131e63ad310b678228c153a1fff06a1832542e2a36915ad0834ec2e7608bb06ad8236c2db6177b072387d1c2f8e0d7b05e38338c1b7a0c030fee82f7492c26d150bd1833e35a637e673a939429b1a637c550fff9bd35aa631f0d0b54a2e43ca630a090fff82ad5e462d231058685c35e2620c490faba26851263ed211a807c4c614120de356d0821b418da0e6d058987bbccf6a0c01259987bf417fa350106c382e1c108e0d5b0bad85b6c1c0e0b07056daa8c43d220c915d90839042f6a53c6d518c37443fea0d5163107c8c6175a0ad74550748c7e4a20a09761882f4418920e270fcba3744788a2b455a187b0c75b4209e7066b826bd1ba26654da18c2824153a0de305e8831241c4e09170fcb82b5d1ba23c45061d824ec1ab616db06c387b1c2d8e3501161d9e6e340630a09072cb9f4417a2084907138245c3f2e0ad70531adf451ba2edd0dbe8c7ffc2e1a1f0d632879f4767a20dc5053385e5c2cee0daf0531aaf451ba27c54d5e8c7ffc3e1a0aaf0401af94367a3cfa10fffaf7443e1acb9105789995495d1fdd1d3b0a64837ba30cef3813777463d8a09c50beb7b74614120c49578885c5b1ba30c09057287ffc15e29b51072c835e42e8a9ad104bb87cbc115e8be122539feac815645c71570830b4125a0aaf0be987b4c3cfa16eb0bb98332c12561f2b06b582e6c13660c733e91830cc1b1208331fd882345bea21eaf183f83254112afce0cd68c30259722c75146d09feac815645c71570830b4125a17d30f69879f42dd617730665824ac3e560d6b05cd826cc18e67d2306198362410663fb10468b7d4561a209f70fbb833dcf0fa0ac5066287edc88d60c76d868c28241bc693114068821b417ce4b32c068df3ac19ce0b573e9377d4618120ae5301383854f396171d05f685f2474de09f10b92a97041b61c751854a85d9c1cae0b770f37bcc4336a39e5171a882a542ece0e5705bb87cbc3cdea651048778d4762a286510616ab5443d6e16a70b8b8223c1a1ee860d6a8c7b15aaa209f70fbb8200c8721d551c2a88339c16ae0cef0437b4c430aa30c0105048200d52a20c4106249b30352a37bb334beb9c84f766da50d8a8c25dc115e0e0f055787b141006ba510616af94650fede51864abf3833ca3cb910596b76443e5eba50c728c2a542ece0e5705bb87cbc3cdea651dd88b41438ca3587b05046194764a2a76146706e9474ec28be0ed28c3004153a099506ca821bc100653f0f928c5c9d1f41b251fe2887d841c4e0b675128c279d5b4208e6c128f3e84154dfc51860482b943ffec051072c835e52622d051642887c24102e1745336b831cc2ce61ed30be9821ac3ed60d6b050d8ab84a54dc851c6d082c9c182e0cb75430741462ece0c57072b879bd78c1c051cfc882a542ece0e570f379109b3f23d79153b082f44124e0a57058bb3e841aadd791c988bae450f2216a70f62b90430f239b910f628200cf7665408cdc8c2c5d44c1eb9186738355d1cc1cb91855aa2e47d522919166c8b7645352217d7048785adc162e0aa70507b4983bb231ea90f93879dc16eee890e6c8c2b943ffe0d797cc887aa43e4e0e170f3b82ddd1b420bd6fcc8f2644152a1767072b82cbc3cdeb460e4c8e0f842e4e08a7050b8245d8f419191857287ffc185a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc2507128259c10ae097704578256c14f64269072065a27f5121ef705fba58241252ecf0fd44c30041412a4890fc087d843dc209e107248249c114e0e6706f387f9c14c6bc890494a3744e675bc898fff82c342e1a1f0d0b738339dc912350106c38356c1bb60dd0f244c22551341a489fc448255c1adebaf0fc44f422413ae0bef530482b943ffe097906bc8313ce9360c8ee844c2b943ffe16a97784835e4142a96097b7882b5d981208eef784c2b943ffe8b090f86b5c254e120cb6eb84c2b954c120c175384c5ca414c6db0905abad5c55611db09f584833bd4c11eb09e7d0aac26155a0895729862c261252f6f17f04ab4243dce08d7056b859bc11de2a81045bb3e841ad68f110f876b4271a120e2751286342614c6ce0972848315c165eae08f284c2b9512120b97071b832bd9f420a0f205585d143da61f4b13e26242764a20c2d50848335c1aaef5a1394b684271ba21737065bab683fc13080104c085c9c142e091743d06b8271ba20d36e704c2f441c4e1f97056ba3744182d9609857282855f6e1a609857287ffd17e20845060a87b9417ca8c090f738235c15ee166f06f7ab68411de1f0d15408805c1cd6c4010f69830b42da66f9d2f7e87c3b9813cfa10f876302615caf80905d785aa5ede20e37065785d159f420a0efc04c2b94193ad009062e8359c18ae0b6f7b888243c2e8acda0e804c2b953fe217e76ff8bdbc41a4e08e70ba2a0943bfe30af11c3667fc75fe2f25163f86bfc62d52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xff890f3c825e41af20a15402482bc54492bd61059685cb5c6a1a249850482b941bc61fff4b448209412ee08af7fc4879e412f20d7907278263c1c1e0b0d0b8687c343d5e0aaf0fa887a441ba20ddb05ed85f6c1ab6175b046d8361d8312087b0f5d8b5051a418049be2aa5a23ff1308954b448371414ce17970b3b87cbc1b5e17af0494acec41412968904a48371414ce09670bcb8215c2cee09770f97822bc1b5e17af7cc4a0e241c1ea03106168298dfbc18389d6c4a5a2412ce085704bb822bcaf8dad898fffa5a241b8a0a670bcb859dc3e5e0daf0bd79171c19fa8dd0fcc4c7ffd2d120b0d0b8687abd6312968904bb822bd1261b189cb44825dc115e3dd10f56b794383130c0105048378d2d12) (ReplayFast.packedGroup 0 0x57287ffd2d120dc5053385e5c2cee09770f97836bc2f5e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 80 ||| pos 88 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 80 ||| pos 88 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.holeEC 3 (by decide)), (sz.holeEC 7 (by decide))⟩, ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩⟩, ⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 17 (by decide)), (sz.holeEC 20 (by decide))⟩, ⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scIncC 3 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 4 1 (by decide))⟩, ⟨(sz.scPropC 4 2 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩, ⟨⟨(sz.scPropC 5 1 (by decide)), (sz.scPropC 5 2 (by decide))⟩, ⟨(sz.scPropC 6 0 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 7 1 (by decide)), (sz.scPropC 7 1 (by decide))⟩, ⟨(sz.scPropC 7 2 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 9 (by decide)), (sz.scPropC 9 1 (by decide))⟩, ⟨(sz.scIncC 9 2 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scIncC 9 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scIncC 10 1 (by decide)), (sz.scPropC 10 1 (by decide))⟩, ⟨(sz.scIncC 10 2 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩, ⟨⟨(sz.scIncC 10 4 (by decide)), (sz.scPropC 11 1 (by decide))⟩, ⟨(sz.scIncC 11 2 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 11 4 (by decide)), (sz.scIncC 12 2 (by decide))⟩, ⟨(sz.scIncC 12 3 (by decide)), ⟨(sz.scIncC 12 4 (by decide)), (sz.scCapC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 2 (by decide)), (sz.scPropC 13 3 (by decide))⟩, ⟨(sz.scIncC 13 4 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scPropC 14 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩, ⟨(sz.scPropC 15 2 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 2 (by decide)), (sz.scIncC 16 3 (by decide))⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scIncC 17 3 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 4 (by decide)), (sz.scCapC 17 (by decide))⟩, ⟨(sz.scPropC 18 3 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scPropC 19 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 4 (by decide)), (sz.scIncC 20 4 (by decide))⟩, ⟨(sz.scCapC 20 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 80 ||| pos 88 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b80 : f 80 = true) (b88 : f 88 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b121 : f 121 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 128, 136, 145, 161, 176, 193, 207, 213, 215, 234, 242, 249] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 80 ||| pos 88 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 78 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 161 ||| 2 ^ 176 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 242 ||| 2 ^ 249).testBit k = false
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h161 : (2 ^ 161 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h242 : (2 ^ 242 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h78, h86, h97, h106, h128, h136, h145, h161, h176, h193, h207, h213, h215, h234, h242, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 161/2=80 by decide, show 161%2=1 by decide] at ek; simp [b80] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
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
  have b80 : CertH5.Sinz.extAssign p w 80 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (15, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 15 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b64 b68 b72 b80 b88 b96 b103 b106 b107 b117 b121 b124
