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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9329221763) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 90719172731011)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926082057) (.fork (leaf 79791760605864921497911300) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 15944059559941) (leaf 24740152582149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (leaf 42333143932933))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25840603766799) (leaf 25840603750407)))))) (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044522893318))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 88520417992845)))) (.fork (.fork (leaf 114909770817677) (leaf 120900256599710839184916616)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269)))))) (.fork (.fork (.fork (.fork (leaf 122108149311589196837830788) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 100615582834823)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 31337759285257)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 26)) (.fork (leaf 154) (leaf 2080612379))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))) (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125906229436549) (leaf 126945623585573977877397636))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875298439) (leaf 1384489))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702949702855835786) (leaf 59927477723173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 61026049810471)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 33538661720085)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 94300641405253634983526424) (leaf 136902151184567)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 12953575613) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559265)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (.fork (leaf 55530236715013) (leaf 46734412128261)) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 117111747289221) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 56629748359175) (leaf 98531217821735768226848834))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831))))) (.fork (.fork (.fork (leaf 118211393151111) (leaf 127008023044231)) (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 137826103698209809360273604)))))) (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 51132458639373) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 130306155323589) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 1744981)) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 134704470319301) (leaf 117112149942421)) (.fork (leaf 134704738771093) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804250415303) (leaf 135804116164807)))) (.fork (.fork (leaf 118211661586583) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 136903762043081) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 53332690051105) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (leaf 15369789603))) (.fork (.fork (leaf 15504007331) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147497805479605312215908520)) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (leaf 2007157)) (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 68727329300565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833403)) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4210951) (leaf 4276489))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4227385)) (.fork (leaf 4227389) (leaf 4243773))) (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4276551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4276569)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4292959) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4276599)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (leaf 4260223))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4538769))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4522393))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424101)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191)))) (.fork (.fork (leaf 4440517) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4506059) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4407783) (leaf 4424169))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (leaf 1204235))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214255627)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (leaf 1138747))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 942091) (leaf 1138803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (leaf 1335315))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 942099)))) (.fork (.fork (leaf 1204339) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 10201489432) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (leaf 942115)) (.fork (leaf 1335411) (.fork (leaf 94569274638376) (leaf 95668786282536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 11275231272)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124)))))) (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 11543666732)) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 14698266670) (.fork (leaf 11677884462) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12550848566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (leaf 12214558774))) (.fork (.fork (leaf 14698332214) (leaf 12214755382)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 942139) (.fork (leaf 1532019) (leaf 13422362691)))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 942147) (.fork (leaf 1597555) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 13422714952) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 13691150412) (leaf 942171)) (.fork (leaf 1794163) (.fork (leaf 37716295688) (leaf 37984780302)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 38119047188) (leaf 38656098346)) (.fork (leaf 38924746820) (leaf 39058980934))) (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39461732434) (.fork (leaf 39730249820) (leaf 39864483934))))) (.fork (.fork (.fork (leaf 39998783592) (leaf 40401535092)) (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046879)))) (.fork (.fork (leaf 5128809) (leaf 42149421623)) (.fork (leaf 5210739) (.fork (leaf 5227125) (leaf 42954826297)))))) (.fork (.fork (.fork (.fork (leaf 5292669) (leaf 5309055)) (.fork (leaf 5325441) (leaf 5374599))) (.fork (.fork (leaf 5390985) (leaf 5407371)) (.fork (leaf 5456529) (.fork (leaf 5472915) (leaf 5489301))))) (.fork (.fork (.fork (leaf 45505274433) (leaf 5554845)) (.fork (leaf 5571231) (.fork (leaf 5636775) (leaf 5653161)))) (.fork (.fork (leaf 5702213) (leaf 5718705)) (.fork (leaf 46981849669) (.fork (leaf 5735091) (leaf 47116083781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47518786119) (leaf 5800635)) (.fork (leaf 47653020231) (leaf 47787254343))) (.fork (.fork (leaf 47921488455) (leaf 5882565)) (.fork (leaf 48324190793) (.fork (leaf 5898951) (leaf 5915337))))) (.fork (.fork (.fork (leaf 5931723) (leaf 48995361355)) (.fork (leaf 49129595467) (.fork (leaf 49263829579) (leaf 5939787)))) (.fork (.fork (leaf 6062811) (leaf 6079197)) (.fork (leaf 49935000141) (.fork (leaf 6095583) (leaf 6144741)))))) (.fork (.fork (.fork (.fork (leaf 6161127) (leaf 6177513)) (.fork (leaf 6226671) (.fork (leaf 51277341265) (leaf 6259443)))) (.fork (.fork (leaf 6308601) (leaf 51814277715)) (.fork (leaf 6341373) (.fork (leaf 52485448277) (leaf 6406917))))) (.fork (.fork (.fork (leaf 6423303) (leaf 6349397)) (.fork (leaf 6488847) (.fork (leaf 6505233) (leaf 6570777)))) (.fork (.fork (leaf 6587163) (leaf 54633194075)) (.fork (leaf 6595163) (.fork (leaf 6677085) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xa748fff645a214740e640e9e077301dd01e9e07ad07af123fd13ce04f4027a815089200847a249110d790b4c0b4e8ac70482429d218f51ffec8b4429001dd00f5048ff44f3813d009ea079343c621e0d0b0c0b0e058783d5d0f5488af044b811750dba86de46df21b541b5c06d80386923050de00dd7082b42589547c8b482a4122d10a3a0732074f03b981e9e07ad07af012908dcc8482645a212500a3a0732039a03a780ea00ee603ba03d3c0f5007ad07af1233c91c007836301216840c650f7e91b448b4439a01d400ee807a871f50fff645a214740e640e9e077303d3c0f5a0f5e1c74217e62ec43ffd91688586058703d5d918cc8b443ba01ea2324522d10ee807a808bba2d5e29ec10050904863d645a214840a46073403a801dd00f5006d4037909640209d22bd1dee077e241a012923cdc10050904c892440f821bc10ee043c024981c900e500733039e839fc0c64489e025211761b99c3ffd0b0c0b0e0587839d90e72c893480aa1c350daa06dd08bb05488591488f43aa01ed63d7522150eb807be2419214e91ffe84f4027a81e456c961e260a748fff44ab121ed09ea0542241a31edc0eb448190f71053a47ffb21a1161e487564390769829d320c90e82894e0319121b50eacc75690d5486b03dcc832a17c816a80a91194e094847b7241f921691cee075803ad03d980f70902a43b430be40d6ac4781e1f48584391c5228319120e490a6875103d3483a829d321210e9c076343d4b0be40f04b5404517032dc1a5e51f28a4c85a1242121d640eaac2d774a745d8076721da616d4100108180e4e03a101d12178517603b2c11780e460e9f03ad117603a0c14e90a851dbe0a748fff63f4214400a820a77029f120611cee075803bd03d980f7a42da03dc22c3c20549d000359b0045196e05a1065b0b9f45fbc3c3e85f23c3e0a74c80f43d7025588f6e076343d4a28b885f21e0a0a7485c96402a17440e6a075103db111dc0f088a2e85b3053a63fe239f88ffa47b70392a1ce1145d148208f45b0e8ff445278fe30956029d21da9145c0513028a81e250f4abc540f3d053a63f6211e8145c47b788cd47e9216d11ed63d950b6a3714129012ac42da02a4044b50dca8dce436a81b600dd40daf070f11f651cfc47b70e71053a42e4a18f11ffec7bd458791edd4dee8b9f061b818701d6e076a45f38e53d5c66155d17370f160136e87a543c8a1e791e5c84c4052f814212156e40a0f7007ba03d483bb81ebe46e260330fff4587c4e987ffb1195161f093a8c04078643c201d1a375410050a7485ca42a5015300a9a073603a901dd41e9c07b407b7111601ffec76f222ab1b51161c42520f65040142e52255c12be04b0072781ca40e860745077381dd80ef84770076bb1dfc8f04863207ffae84d17ce4783458701de516aebe1e8bb0e3a61ffe8eef42fd3a1387ffa14408ef00eef4587817e8884ce86e8ee64398428e01d79169d16b21ffe8b0e21290779851bb6328200a14e90b948fff44f3813d009ea476244af812c00962072903a2c3648200a12098e988411022f0247c0e460744074f81d4c1d1cc754451b816aa30143ffd0eac8b0f227430dc908f40a3602d0c5dba3a321ccc1e9c07ac03c12d92c78bd149c8e7c854a039a839b81ece0784623a45388200a12098e4c881f0437821dc08780724072b21cb90e588a372395a25580e4c863222ec218000b0cc08e1ffe87394587913a108f4dcce8e428736039e01ca96c96395e1ffe8632238aa28dc0a38241822eea1d180f0a456c458702c3db6dc10050b948fff6380215300a9a075203da81e158e08856a030010d5c0f648b0e22ec1115c3b343ffd0f608b0f04ab44ac87ffb1bdd0eb2078862f9b0be48bbc85a10587c372a16d11bd17c041d1a1ffec6ef03c322c3c8bb0fe661ffec5f36127a1684161f177e1ffe8b0f22efa255a26243ffd0f54aa8f4587c47b829d23ffd09a604f502d483ffd8db28732232a873887ffb1b508da28e9e232a875587ffa1ec1161f11920a748fff632c2e520145c073903dc81ea80c6445d8422c01618161c0f6f635201e39112e141a02e52e5090a9205450896aa8a80dca86e646e7a1ba10daa0dae036c836d80dba0e3e0391037780e3c045d6128a22bc137c139202eaa17b00bda942e8d448be77285053a431e218f58cf085a41cd98b9a05cd839e6216a10971260c0795465f0333c19dc0cf7034301a501a5c069906af81b3809bc05436163014a0149e42b3079b21911203687a14328812700c620536213121b755a0486d503131474a32d03cd90c5005ca47ffa18540a920a8e0896b0b590dca8dce437421b540db00db606f701c4c1c5e0e3e037a81c780c7285ed0300a2efc0bbc21a45516a317827cce67d7256e50a551e0fff565ea2c3c12ad13a209048fff42b51189c8c4a858605871191d09220eaf61643096c80ac12090c7ac2da42d8016c40b66064607bbaade40802b33445fb817f8202a870d438721c410daa0dae06db01c0c0e0c06da23152225c0892426e4209a2b79c794117515fe8455846305ae03ad42a8a293812098c36845e024881c8c1d3e45d80a23a516a30b50b690e78075903d61176154cc12090b94863d422f012440e460744074f81d688bb014474370a1b910daa0db60386838dc1c6c10150dc3276782412134c8be6845e024801c8c0e880e9f03ad018c88bec45d88bb70fff458702c3e298d17990a3a0732074f03b980f5a063222f511761547c3ffd161e07aa4300453ea17c83ffd8bbc8b0f2274a11e85532975286e509320f72e40e146e051c1d7d04824248911e8747412050a748fff423d115b109a604f50517116b10ee80f4f03d410fa17290357f5aa02e3a121d485a102d201ea9197c0cb705f3835d919dc069903520353c0d6a06ce0336019c4625e06610246a1980237e045822be83d5d3f82854902a4439f8240b13a48ae242d85abfad50171d090ea42d081690197c0cb705f3835d919dc069903520353c0d6a06ce0336019c4625e06610246a1980237e045822be916190ef80eef43bcabe1d0a340519076fad6203b8c12090c7ac46422c0216c00e7cccd26b9e073903ab392f8240a14e9720205435a7382e390b7c093e0f65a11f1149c41d208db054a073701d4c0eec0f6788cf453c22b1a15281cdc075303bb03d3c1ece45320f0945462298216848ab40ed7072b03a380f10078586170a3722aaa1df01dde860044e14550039c81d580f7207b088cb04014241218008a9484110248a0cd99bb8be9484e6b3778a5b077403d401e0d0f548a370300114b90b421fc242a4c39fa274a169889ba0f4f8a5d054a073701d4c0eec0f4f07b3911ba282cde182415149986e50e6286e50fa2080285ca42a6015340f60860047e50e4e85f1451f443781c8c0e6c073c216d0738a17c872a8240a14e91ffec5014269813d488c845052284a243c0e808a2e1d6ca19c519cc8cb7065f01ac01ade06b50361043a9ca950b600e4c074103b4c30a873701d440ea60f67863d44fc42a5039b80ea60f67721144f561b9211780e48075203a330be43aad119089d6c4f0472b228de209d13b1146e060019bba40a83a34322839c81d5619c415a8895644c4226c9137489580ebe43c203b580e8c072a03c1432584ab8393c1dce07768917053a47ffa13d4899e8957072781d0c1dce0776216c075ea264a15281cdc075303d303d9e18b50f811c9c072803a101d12178c14e91ffe85a102d301c940e4c074003ae81d940ec6074103b481d7889580ebe427a910980bf43a1b4288014500a240761567807628269c4a783bd03d98381844790ed1053a47ffb120889368733074f83d380f584171451b813d064843c5e0800853a47ffb12390812040a043781c8c0e6c073c2126228dc09e8f85a85f0448b42a5447f829d23ffd8120c24c42fa82fbc0a8043724dac074082d301c980ecd0c921cdc075103a983d9e23bce5221284d830a23c169a048432f9abfd11b888e804a4863d0fff42c302c38161e07b1616f8f5fa23581d950b4d11a6146c4468217c8f5f8a573906981e0f5fa16d0e40c3c3410050a7485ca42a5015300a9a0e6f03a901d500f5007b5222aa2539548c1ec10c006e72883885a12211a134c889c4448222687b282d32a9183d822c5c5522853a62210fff829d23ffd884c07b0458b0aa4508f438e85abfa28b86a808be70875217e0625e0cbe065b82b7d0d708d765137a33b80d320671032e819840a340519208a21a400cc0079a43d0246fce9bc3ffd0bf43a6e5cfb4421423d2a9183b32e3a1698a0be717ee07b0a204a134c84983ec445f3910510f6a30450f6142738671040142412207c10ee043c024981ce56fec05a81ca89f2787ffb0fc917ce43f3616c10f8021d485f602fc035bd0d728cb7065f01acc19dc05c85d17016d0346e37f415488ccd218f509321f85024071d10fb21cac0785074701e221854dccc552243384d1bb8f98241212500e68075003d410f7c0f06c2d8551f431f1fff04d3051b909300f5486001547a11e871d085aa21d803d5d0902853a431e27f050dfa870060ca81b541b6c0793436a01c340dda421c03cca7f0048080f3f43c62297c720485250697a34d9196e06611897819d41adc048d45c7a17210b7c11b942da01935a9ed070471d486fd4380306540daa0db603c9a1b500e1a06ed022c09010842a078c42e422dbda14417290dfa8dff436a81b640e1a071a725d040142e52257c0960072903a281dd00ef8437c4269909301ddeb8e95c7422f9c09b486ea437621b540db20e37038d028dc210c05aa0a01a31dd448018f61ffe8ed7616c01d790a383a1345f3817e81dde85ad44e10401429d217291ffe89e7027a013d486bc895f0258012c40e52074503ba01df00edc8ed743b62eb50146e136212ac435643da81e150eccc325182307b0858bb76a8241218f58664433d42900148c0ea0078343b221e310f26c32503d5228dc0802860009e2ac92429328454037521b540da80413425e109ba19130c91864a4338451bc33783ab432083000cddc0a9205aa20c61fc28200a120910ee043c072b21c990e5c872c619281ce50a90060009fc9f279a62c09083a081da5805c3a380f110c520f730c7a0bf502420a748fff580590c510f0884f5218b10b687afc18f1860e3ffe1ffec30f60482d3140bf4fe660a748fff6185213d485b41e1a85b40786616c2cbd9c850c7ed0d4086a1465b832f80d9806b5036102e3d0b90861a430ca1954903415aa139c100108180957039401d080e880ee603ba83bd885ba0ed6451b81524225a86e546e721ba10daa06d806db038bc1c3c071e0a53816a5c78c9384146f08ce51f2b948181e0eee82d52b3b84ab07659cac38e885f3b54b82a48b890896c14e90b482e6c212e232f819dc0d2e035901b3884ca42b96135426985ab906208bbc14e90c788525025a0e88c291885434da201381857206444cfb832b82e3412050c78c26502e3232b8094214d60902853a431e214a0149e06444246a16f811cc3a165b1b3a018240a14e90c788fff45af02d7c1cee075803bd03d980f7a0f0f427a90a25202a870d470f21b540db006fd06e710a44233a1da20a74894e21460d501215840aa1ffe8b0e211a8f76829d309f484f0858604ab01da1129c428042d0c26fa134a171921ba43aa0a748a2e028a01da15c3c1e720948102a4359a32dc6a80f9ee09a60a3703000cdde0cb50621aa4c17291ffe86151c7b85d58298989f829d2253884b890d90b8d0481429d2e8a031e444b508ba86e64868a36b81becb3de0cbcb8e20e1a86d5037ec23582e5212f0089804da427421338ca7c7eae11acebb831ec169a1264c9083c74168435de8fff604822f9c0bea0bef0a9da35bd0d7086b9465b81974197c06710687834bc0d5c06b30360033380d1406b1067701b3a096415600b50652a0802c22d0b95040142e5215680ab241e2283425b4091790899136e855a02ac90a88200a1729283425b40917813713f56057142b181590909c1bf50e0086d506db01b500e1a06ed5cdd04004240a18f10d6686b4435aa1ad96d7a0cb7032e832f8197e0cb60333019d40cf40cfe068f81a8c1ade06cc0369019940cda0d4e0368833980d8641e80206b07380c88b2551aaa010010902853a4246a14d008e404a2441f8227c2f0c8515357104004240a17250c788fff60e90191164aa312f0246b06380ba48bae02ec01861183e05741c3682bdd5d02041819db08ff87ffa2dbc0c0c057428ef053a42e4a3ffd16de06060ec2817490bb00baf0998a15f574680529088d19ce02da8540d0d6686b45b5e832dc0cba0675035181aa01ade06cc0369019941a9c0d570368906b108d405552313048142e4a18f183400644592a8c4bc091ac18e02e922eb80bb0e9be0a7485c947ffa18183b0a05d25e34a17600a5205282a4f05aa831306fd438021b541b6c06d4038681bb4a8ac14e90a686d961bfe86d9038d3930973e4181837ea37fd0daa06d9071b81c68210ce4c2080285ca5c838543c82f489b7455bb0388200a1729720e150f026e226dd47e48565021412138240a18f10a3a051e051f028fc0e660772077381e980f5c4137051b9057517ce060003d4b02410b4c14ae0ec7415303d4b05610b4c39040ec740904a9da35bd196e0d2f8267053a47ffa16a824563a2f079f2b88c376c076344a70150d1a5e8698465b819740d1039070a878d2e809b889b74a8a83c5d096604c403c9213850c0ab8aa1ffe8b0f171b896ac3d4c14e9745e0f3e4252025580a8685130ec70481429d3044d094a04a604a7103b18228411b0246a11780e480743074f01d640e808a377209086f03918393c0e64073c0a4b8e410392d0418240c12050c7885c845c7b035916dc05b60ce885e6d195c05be2076304110e6c0752091b0481607d8123510de0723072781cc80e782e4c81d304004240a1178117c08bf039201d0c1d3c07592074a28dc81dc40ed0e81043508fb0b56376d0481439501d18246c10010902c0e1421c810e809dc0a371e2c072d820021205091a880e0228028dc78b0122f03a4a26dd0988277a08008481431e302ac81948438021d012140b74bc1b03268138e04c412050a74863c605ea1210126c05b91a6285e6d0b520cae02a1a1442059c18f10b74863e0240a2df9121e34c51928a14400b522a8f15488e3a4553237331e9f26db134ae511e09028fff42dc02dbc331e179b430c216f8181e40980246a11780e480743074f01d480eb20e8f5a5d8746843781c8c1c9e0732039b01cf00e54b4bb1caf04004240a14e97d4a851002a00150414ee053e2008a102010de0438021c810e810ec0916048b81c8c1c9e0732039b01cf0080604060242812200b928fff6028a2e5879a040602034a1ad980ae8cbf05db01b0c30d418f10b908b8f601103ffd0c348619430186158fd7c18f11ffe8553202b82e3d78ce06194ce8a1954d89c1acd0d6aa70f465b832f80d3cebfe0a74863c47ffb0074805e86b3435a21ad50d6cbc5948c0832dc0cba0cbe065f81aa01ade06cc03368355c0d4206c302c609efd77d2861a430cad99459f40c9702c8af4e111ee051411af053a42e422e3d804e85b61e3081cb578b100661ffec023030d3005c30cc18f10d82865d06af016e90c7c76060a7490af072bae9b40e548a2e2d87063c5ffea19340b9086b548393be9829d2ffed08bc072403a183a780ea40759200081d01145c0513028a81d190e98bc541d2d053a5fff21449e014fff03a34ec81d93452b9c82417251ffebf0e1ff4a40a95c8886b3435aa1ad9196e0cbe065f832d80d4206c3030ca17a06c98f9ee09028fff5fba2ff510a3a0733074f83b9c1e9c07ac02448ff717facb9f60a7487825712a144c1e7ca567745f0cb652d5065c8200214e90b92863c47ffae3a07ef6b98408f4046044b7805c845c7afe580c3486194ccd8f2182252064d032a8663d0bd005e91e280191115ac86cc4366a1b39105e0cb7032e832f8081a8691069b81a401a2e042012df2eaf46c4485110d1b8fe945522fe927a821d7a7f40878343b22f1543c9cfe6d1cac87304393253103974aa647f3009561d7d09561e2c07608240a17250d8086c1436126738196e065d065f019980d0a068906b78c6f00d10069c0350817494b7c3d3c456b22f5c759885e8026f227790940e3e278a4999b5b0301b0126328b8f465bbeb89fae8fdb878a4b60602e42fb9c5c7c12050b92863c47ffa121809120c7f03208fd540c3486195fa52fd093f5e8cb7035001accab2c12050c78bf3b42430122418fe06411fa7a1b010d868cb7065f81ac00d6c423a0b928fff430ca40487e840b8f4359a1ad5196e0cbe06b781a843444174a2ac08cb7035001ab80d6605c853ff85ba831e23ffd23d019c308c081721171ebf2f030d29eb50c9a27315c13040042e4a18f10d8086c1436126738196e065d065f019980d0a068906b78c6f00d10069c0350817497a78856d42b7217a017ae0abe020e0106809c884e04326813796602045013bd048142e4a18f11ffe8b961f7209c3c205405c845c7afbcd0c0a3e5f430d228fc0d8086c14361266d4196e065d065f0c6f00cca068803508fb202b7412050b92863c47ffafb9d091206410ec081869176c056e4ab086a09b050fae1196ea3961ffebec34302818690d8086c1436121b0d196e065d065f032fc196c069e033281a200d4206b612de040a80b908b8f5713012050b92b1bc12e002b590bba05540272212684474e3a1548cfadd0d8086c3465b832fc196c06b6081501721171eae2618de3c5282e4a3ffd0c34932605db0faa478a4ae26465b21971196e065d0350034f990d440a90d668cb7065b3e7c8240a14e90c788fff43190f9e90b5c0b5e05af839dc0e7a075803ad03bdc0f5a07b40487012280b8a86b3435aa1ad9196e0cbe065f832d80cea0d6f035081b0c7d0484f4027a840096c963c3e0b928fff430caf9f00adaa70f206125a104ab07688240a14e90c788fff5f21a14740a3c0a3e039881ccc0e9c0e9f077383d380f58048903208f95d09e804a402a1a34bd1a6c8cb70330835b82ac02e3e0b928fff43028186920d486c242ee832f8ec8c3c5d7c8e2e25429d225380a868d2f434ca32dc197c0cb6067301a844b4208ff5d7508fe829d23ffd09ea364b0f05053a42e4a3ffd7a5e89e7027a013d409ec0542029e029f87c028b961f18a1cc81d3c09561f0887649f1601ca80e8c09561f088ebe84ab0f8847c463e251f0881d980e82f87a0e4607367c3d045e03a93e1e872781d0c7c221d7a146e3e141f0c83afd0e4cc90a7c2a3e1144378c90872bc1c91f0141cf00eb207695ed5a32dc0d6606c002e42f820264831e5591b25a1831e218f875bcbdfe46bfa55892d0cc908747cf5cd192c3da87be304004240af7d1117e090f1d6ca5e1916fc8671465b86b09d702f6ad5cfc560e0c7abddd03c401e0c1e1cba2c477fa1628112e08af022ea1b750daa0e370390842180c948539030982dfca99410057afa3dcf4208010441d5e874843a5228dc0b14089704578de0d367a11767b94877403d403d5d7a861e32080285ca5edf8f6c512be04b103be01db10ef288970547395b8200a17290a9a054e03da81ec90f1a879442c50225c115e04aa022ea41fd21c428dc7b5c32427ae9079047bbad9443cb432d80cea25a175c104004240a17251ffe8b6f0988a18180b9086b3435a21ad5196e065d065f032d81a2c0d1f06b7819940cfa068e06a701b180da206a102e9251cc193e85e805e7817a40ada8ad65d66843990aa4062242232121028a8840d44f7a108050b410050904881e040f821dc0878043e073b2f5003964f1603c54f55812ac3d6d439903a787ab01d927ace886f072781cd80e783b321caf3d6403a30f56075f4f5790e48074303a901d6474da3a3e7ab0076903b301c981d7e875e74db063c5ea80fff822f01c8c12ac063c47ffa1d057a92a5a1432f2c8d9197c198f4367110182e4ac79575c0998f42f4066b433ac1e4d146ed94675903b5e146e058a6e8d095617ef0ebe820021035155e0abe15ad086f03918393c0e640736039e01cb50e548a3778b104004240a18f11ffebc6a43148f33508100438043b0100c080c048502440f3e07a2a3cbf030ca1b010d868cb7065f81b300d6c06444329bc1d82e4a18f11ffe863e1deb0f42c0c328bcf02e92f38035c417250d8086c1436121b0d196e065d065f032fc0d600d6f034e01a840d6c05d242f502b59155e85b6312905c9431e23ffd172c3cd01e73a18f80c06061a4360a1b0d0cba0cbf036881ad878363c6977bd063c47ffaf37c0c328652032221b350cba54f20c7886c04360a1b0d196e065d065f81b301abc06b603222194c0b8a85ba42a9bc6787ffa18100aa265ba08008481429d2f23d08bc08be0230011840e480e9e03ac8f2f5129c09560e8105c95d76063c82e4a18f11ffebca7030d218653336065205e78f2bd0c060c0e02e9241c1b4dc18f11ffe86444bcda1b310c0a0cb71b0e3afe831e21b010d8286c24361a32dc0cba0cbe065f81b300d1c0ce6035b0eb9475b28b8f428e0194c0c88bc1b027f016b01d2c86284e693c7b1e4321b010d869319465b832fc33e61a2f21ad05c947ffa18690c32999b05e78f1492302060506070e3c05c7c14e90b92863c47ffa1294222c93004677233bd0ca40bcf065f0198426bc06b906cf846f030d41635e2243ffd0b6c6cfe0d8086c2465b832f80d3c06a175930fff4890818650d808cb7034481ac0268a2dfa230262d22834122f12da36078a620f3f8a0d0529d2dcca39871d0ebce0b92863c47ffa1a810d428cb7065f035bc0d9806c202e92b274322410010902863c47ffaeeb90c7c0c961def21178117c08bf023001c900e860e9e03a901d640808090f1dfe0effc0c3486c04360a1b090d868cb7032e832f8197e0d1f035801a3819cc06b61e00a175878363c1c02520b8f82debc17829d218f114fe0c9e0b91063c5e03a19300b8804fe1d6ca3a590a3805ac031406f190b9494a602eaa317c0bd86d3a0a7485c844a7014f476ee1d0274481d3277e28b6f31290fff430181819df8c18f11ffe86a04350a32dc197c06b503610186977ae064d0b8b063c47ffa129077d20b8f42e4219343b02186a1ffe86b3435a21ad9196e065d065f835bc0d3806c31d748619829d218f11ffebbd54252825382d86627a0d60d87674883ffe77a6b60622313bcd1c74067cc51cc3af348c085c88200212051ffe840302440eedc171e86b3435a21ad50d6c8cb7032e832f8197e0d6f034e01a840d86061a430ca180dd74ceed52ac21ace0a74863c47ffa17210c9a0c9e1d21061a8240a18f1765486c04360a1b090d868cb7032e832f8197e0cde033a8347c1ade06cc0369019b40cfa06880349835381abc0ce6035081a680d6c06445dc38ee2c09480b8f42e4216e9090a68be0902848402dd012902e4410010902bb421db9a1178117e0460039201d0c1d3c07590252018f1171ebad94657014700b5805090adb074c9d98210010902853a42e4a18f11ffe886f021c010e810ec0723072781cc80e6c073c020181018090a04880a39a2bdd0aa205d243070ed14171e8cae02a1a5b0d769c853a4271214940974846d021b08ff82e4a395d0a54bb3302b6a23fd11fc8bd704fb2f58829d214f40b8832be1ffe8c0f1d98a21bc0e460e4f039901cd80e780e5742520172115de056e4b61a10d874da1caa765a1116098ca68bc5c7c129075b285ac74d70fff430d218650948ec62747491094366232dc1a6e06a075d3063c46b7a1ae5196e0cbe035701acc0d9c624e33363b0f46b7a1ae5196e0cbe069781acc0d9c64d60b92863c47ffaebf80c889109032b019540c1c363a4ca022e3d176c0cbe140f234fc0d42c86a090286cc4366a32dc0cba06ae035981ac4171e85c85d1d85ba84ab0dded0ecc075e03a0b7688325214b9c2cc1948179e5e6e5ed810020b9285d24557817a056b418f10b908b8f43260194c3224ba345d4ec7960c788fff431f019340c2030ba08008481445f022fc08fc1d020dd48dd6436a836b8735086f00296aabe82a80ad68200220b8082a13820ac22b5a080285ca44af812c00964077143b7211d80a6c050c49d704d8829d217251ffeba831d55215000c32861a570c0d7e93624b5ee465b818140d4006ca0cc7a2f3c0bd0ea7a75380b8f4db901acd0d6886b5465b81974197c06cc035f03659d45c2b590b1c18ce753005c8435aae8c97f9417250c7885b605b7046e5196e06a00365018d90c6a8c3e02c70194dd42c18f15fba8636430f030f8647c19122f3685ea15ad040042da815400b9086b3435a21ad5196e065d065f032d80d500d570350816300b208ad642b721058084410360ae815ea70ac3ffe146e2567697504004240a14e908bc08be045f81c900e860e9e03a901d6412ac074042d3011f508fc84360288014540a260746474b21d313b74c5667492b8e8422f01c900e860e9e03a901d640eaa96906a970ece439301d040ebc076671f5060605b79970836021b0d196e0cbf035801a68313e150e0906759a1ffe86085514a65710d7c860e71e7053a5ab70fff865f018781b2c18da5c681e0a0b90ae40171f053a47ffa13d009ea3bfa0b6c0b6e0322214d0246c16b0adb414e90c7884b41cc08e40909bc05311920864487ffa2c3c734c2e7d4c38b867829d214c011cc128a080285ca44af812c0096204b203a183b9c0eec0ef703bf0e7c50b58053a43af22538729005aa1ddf0400429d218f1135c89af447f219c5196e0cb6033d01b300c88853402a1a1289299055e61ffeb9a302520152012ac075e5c742e520161c0eef57c3877982d20b97c736639c602002e770237e144844d7212d4abdc14e90b92863c47ffa32d90cbc8660465b832f80cc20d2f036801b381aec05434299819110b6c0c0e0617a327d183c51f60a7485c9431e23ffd0a5039ac026aa5121131c065e4330232f80cc206ce06bb019110ba48c1f0302ae578340a1a11196e0cbf065b019d419ceb9621ffe84b604df84484617c12090dca42221ffe8b0f1cc235ef829d2e681129ce3a67300e3a60800853a431e23ffd0968052502a1a34bd0d308699465b81974197c0cb6034401a380d8c068304d7a5500081a8416020a827fd09c88c970302862087ffa2c3c23d0b9f672b414ea0a748fff5c74228b8161c077942a4015240a8a0a8e0896a1b950dcc86d506d70377c1bdc0de606fb0e5800edcb96803b62225c272ce57c728a07715cb1a31b8286c18c40a1a94b00c7308af09e1053a42920149443483b7e5454139614be04c521f1053a4875228b860148d76486091bf9b0e8b8f836ea41cdc9cc3ffd161e05fa03c101e241dac0f0f698b0fff4587810d97a1414e9098a0a5f217905ca4a0d044b50a9206e5437421b541b6c0e2f2aff05ca436ea36f91b7e86d5036c036d81c6e07192b01390b18ef054872230c76463ba317c9c7414e90b94863d42a482a384b1e112d4a0d01b950dcc86e8535481b541b5c0db603d0a38bc1c7c0706038f0297c260c250a02eaa31383b3c527a0a92112d4372a50d50daa0c4e282906256ab70fff42fd0c02c3c2416a4a5c416980eca85ac376d05a94b3714c60a750481429d218f10942053405c722dbc3224aa3c5532c0f2660410020e1a86d5038181c51aa0c419830cc11542c14976431ec17250c788fff42e925e6d4df235be162cd52612ac1d7a08f4383442d081698169c05a41c2d2134c6e2a33771c51215d86c0c38d743ba03bbd0c00d4120a74863d451b8e0447170875003d4019200f548600184c21bf50e009fc0036a836d81e7e86d4038081c340dda240402ba854540f18a3e543c9a16f414be0b8e45b7b43a9c51889c00a748fff43ab01ec0245614b818ac8d2e85dd8150f03c723cd92a2a10124607814940f2a86c34844b27d9c4205ca9c44828dc713ab7f60300389b97d28e2640f5438871edf2fdc1b26a1d4070f69b60437ea1c010daa0db6036a01c340dda151503c9a44a529c2cd7a1dde86006ab505ca451b8e1fd0c000bfe02fe01d580f6092d270e2226f0fe081d592cdc1cd00ea0077403d403d5d0f1887aa451b8180069546f52080285ca42a68d8d03d8418f11ffe91b90322219480c1c5106196c865c432f232dc0cba0cbe069781b000d620cee036701869327018667096e0de0c7a864a4312aa6b865b219790cc08cb7065f019840d8006ce06bb018696c1e18660a748fff5aa0228b86afeb454465b832f80cc08d2f035981b0019dc06b20367019840c34861946bb0d83cc9c41e200f0cb453482f063c47ffaa3987008b6061b0986c600b908b8f42dc016f46c42061948090666c0caa05a9032221b39197c065e035c8e05468a8369d1a2ca39580f0a0e8e076b8cddd59dc134c66ee38101c072dfd97d2c1d59498ad3e6701007b003c723bbc0f54138064853458051b8d3d10ee889c26f50918102e422e3d0b6811e81bd70debc6f6e84d31bed0dfd56fec06006fdd24c40e7337f35a88873999bb8dfb96fd8877403d437d983d803bbdbecc10050b94b7e41beca15300a9a07b242c5376a8200a172912be04b003bca13690b1406ed46db01c008bc4de1c2414cddc6f8a87aa451b8180066d6853a437ea1c013f8006d506db03cfd0da8070d03768144c2a2a19f31a1407939bdc028dc283414a7029d296d0245e1f950a8a81e850f2a85130cf9b44e830025ab9b990dda40f060f0e43c4039581d1c0ed76f5511ad338725a10de909eb56d88da0e0f0c8b176077375c1bcf8de806e640e56077f23a381daedcc209a6de5a080285ca42a6015341cde075403d401ed46ede1eca6f28072c6f05040142e52de2512be04b103bca3bbd0c000a37044b82a38a09c12096ef48490024881d59498ad93627f26ede0f20078c03a403c790ed8078e5270b02284ab0ebf8200a17296ed0854c02a6839bc0eea07a803da81ec95522b75c03d822c5c6ed286000fd585719b9907858200a12096e608877021e01ca01cecb7335bae01ce56e7037321cad0fff5b088dd2d4b428cb6432f2c8d9196e0cbe035981b006d3686ce02e4275bc0c34860366c936c41b4dada0c196e0d6f504305ca422ea1b751b7c86d5036c01c140e1a0dd70a53826dd271885f002f90583858b811751b7c86d806ff117884ab07269a2a24711b74c172512ac364a1b5ba2e586d76858d1b6c8dc711eae87aa42c482d5c112e37201b748783851b81800274634fb36c10482431eadbad09a6371142d8076f199a412050906049612bb312f87ffadc386e0618660d8086c3498ca32dc197e05a9035b0c7dc171eaf8a428831ea87ffa18690c0636fc593c8c7dc0b52be7a0c7885c845c7acd910caa1d6f4366a1b391b3e865d065f019841afe065e06778184163eed3126dd207886db7053a47ffad501145c357f465b832f81a5e06b3036001b380b9086195a81193583c32b934787418f11ffeb6c452d0a32d90cb8865e43302c8d9196e065d065f019840d6606c006bf81b381aec0b8f430d2b3e8c2bc9c3c51c605c845c7a9eb55c3891840d8506b34a9fb27183b201da41d9eb64b6d5705c95b4c8da6d196e0cb606b781b300ba4b69d1b5301da41d9e8ebe54772d8cc1d9c9afa57053454078721e200b14369f5b4189684cd64d1650b54ae060ec8b4540f0706b30360369282698d9d90ec88f57451b8225c2abada466cca17220b1405c947ffab94408ba88af022a81e4d6cf0b683030cad994183c2e410b910400436021b0925508cb7065f0100808640d6f03508414d8f2c1ea90c004d6a6cc005c845c7ad9006cca86c04361232dc197c0cb6033a8c7a919cc0510192121da56852cdde0c788fff430d218650c9ad8ee0b928fff4359a1ad9196e0cbf06b781b0c0ba48619460f0d92d1eee8796520c0225c0b1408af1728845d85abb56d92d0856d851bb242820021725095804ad077303bd80ebaa4f4076b2906592143ffd339c05b6030d2186532b8863c431f0195431682e3e0800883f08a30600585d35ef6c63122f09b1063c47ffab9f5196c865e591b232dc197c06b3036001b380b909d6f030d219359b2427b8a3f41b010d868cb7065f99c792748fff82e4a3ffd1aac06bd0360018690c1085da05db059282da8d8182e4446a84b42d82a0b92863c4cb90fff8370ab93d2e9c16886be219dc6bdd14a72a2b05c9431e23ffd0d6686b6465b832fc1ade06cc03618186932e418661ffe85c8498c81acd0c348619465b835bc0d98b85e0b6a1319333704d36bb105c947ffa2e3d0b9085b605b70b82523728cb7035001af40d80061a430ca182133a28b9605db01b3515ac865d069f25c09701216885cfa8cb6432f2c8d9196e0cbe03599b408200a17296aa6357d1ae3a15300a9a1fab0ae5053a47ffa7eb80e7407bc03d881de01e1c8f56075703dd809ea359d1ac8814e9094809560767a28b86afeb540465f032dc19dc06ce1ad223258162c3549437ea37fd6ab606d5036c81c693b3c14e90c788644592a8650126d285344bc9053a42880d6446b30894e6b2f3596028e0ecf823d014640a3407a25ac80f3782c3354a9aa0232dc1a5e357f465f033b80d9c2e530240a14e90c78848d42980150d149c0644592a9369832f01ae5a9f41005090484110231011941d5e85580fe0a1bf91b5c0e0f1046a166516ec05486ab7052836b3040142412d54c6ab425ab451b8104408c404650757a15603f8286fe46d70383c411a859945bb031389e9c10050b94895f025801de569f8136a0906979208028482443b810f01cec8b170fe0a405c22ec2c583f56040142e522b9d15cc8ab7055b0158c0ac841e20c182bfa196c0d6f0875345485c7a16f46a040481429d2d4446a10875003ba01ea00f068f5742d486f21146e06fd438027f000daa0db6079fa1b500e1a06ed02898297c480809b74cf9a150d0f1884c41933034bd0d34848d465b832fc127c0d1f06c781b0c142c9d8518ad04014241221dc087c0e76458b8156022ee91b115ff333402d48beac6a068a3744e11fae1e1d053a45170c02933e691bf486110ea8a451fc1822ea11549a7c120909200491051b816a9138418f50b52336442bb0bf70146e25ab43240c26147ca86fd42baa1b54380c12050a748fff4517043a90bf005f606b7a1ae10d728d76465b81974197c06610336019c40d020d0f0349034bc0d5c06c00667033d819fe06c80369833b80d9c066002a1a1235237e751e0b4cc99e6970345943c721ee40eac07b0077781ea80e720a3702d4848ada51cd2850b4234b41a2a241782698cddc5f4a0a3717ee089c10ea0077403c627f090dfa8700436a836d80da8070d0376a4048a5c0543d202417250c788fff45c7ac9540c8886cc4366a1b391b3c8cb7032e832f8197e06920697835580d80068a035881aa41a1c0619430d213740c1a1121430202ed80bb434614269810010a749ac70c4f8cddc625e058c19bf813b166c8859242620119808d408d60206a14a8084205434288069fc136e8dd646d7037bc4b568482431ea14800a44078c4d0a87999a2a03c390f060ed703c283a381cac07885c9b34540f0d06001a2a076f00b54d14e237eb80a498a24c403c183b5c0f0ab01e0902853a431e23ffd686c342845f3844a50d809b05065b81b300c888c1f02998d0dd169c05c31a1d0b9489b3c3ffd0b700c0f65a5321963cb05a619338c9e42224112945c7a1b010d849b05065b832f8196c0ce612d0ae1c829d23ffd65ca334419428c4bc676685b51a0ba28bc365e85f905f70c9f522420a761994b1e58200212050a7485c9431e23ffd67d491b9465b816a40d4c06c0030c244a53b0a1249060f84485241a864442ec017e00a64093e0366a1b3915eeb377032e832f808882fa5034801b200cbc040d462b0cf04666c210459f681e0d1384120967d2849044e1328b65a504004240a14e90b92863c47ffa46e5196e05a90336019c40d1a06a603600186122529d85060f84485241a864442ec02ebc0bb20532049f01b350d9c8af7432e832f8088806900364019781a2e040d462b0cf045fb8cefa0a74851302650a16829d227bc676e33b9428a95af82368ced823f41dd0ecbcced161323cfe4198c4ba090285c9431e23ffd66c89b05030c244a53b0a060d060f844850c888bee02ec017e0175e05d9036621b350d9c8d9f465b81974197c066103320343c1aac06b3034801b200d5206b9067782e3d18ac058c0246a1649127c046a046b0223809c484e4427484824666c337719ba0cdc108028482421e010f80e728b1602b1016a88c5c1df00f6a302e0f7304014241210400920ccae66d4877403d401e0d61ae1eaa0b547f0a4b561bd643d0a3cd90f600eef4b73335f02dd22e3d1abc865d0d6918562373053a43ba01ea00f0687aa47aba2d5c162e05580573a1bf50e009fc0036a836d81e7e86d4038681bb40a260a5f026e226dd0a86a5c2029287998240a14e90c788fff43028448463cab3294299014cc0c888d9f4330833bd85bc1464146e1e060904863d42d9016cc1d6c091e032301ee516ae84b21d1cb13e0ead05c959808cc7c171e9b720359a46050ba48cb71073330d87ffacc6822240619592a935e820021725661ab255433b233b90cba0cbe066701a280d7205d245e733038200217250c7886444bcda1b35179c065d066701a2813bc883f08a1048142e4a18f1090632ef465b81acc0d800b8f4894a12800b7c06444bcda1b35179c065d034509de82e4a18f11ade06cc0369046e40ba4864445c7a6d948c0c17250c788fff45a7016900b86312f19458cb490c0a0c0f09b4ab3f1196e0d6f036601b480ba49b650c8904004240a14e90c788fff5952a32dc196c0675033d01a240d460d8f036601b48091a8644460f81861195e86c1436124d9d0cba0cbe03440353819cc0574195521274113e040d42220ba0415ee841c041b813910a7c11f20b9284a244ef2239817ac315e080085c9431e23ffd0d4c06c009b4a18610c349249060f84485241a864442ec01b350d9c8af7432e832f808880cf6032f0103508e4089f0945053a4299014cc241a11ee465b9369831e23ffd1a5e869a465b832fc0d9806c3247f0481429d2b98564cc444a0c7886b3435b232dc197e06cc03618c93432241acd0d6a86b6465b832f8197e0cb6067303358235ac31a64a6ba9a0a748fff433aa33b9196e0cbe0687834bc0d6606c0035c8150d3ad606184ec2813a836c6509e090285be616f153b486125a18240a14e90c7885b932bf053a47ffa279c183e18661bbe86f0436a836b80da8070d06eb24048aae912d829d23ffd09e86d120a74863c47ffa18f80ca406194617213d0304412050b92863c47ffa32d90cb8865e465b81974197c06a0035981af40d800d3e067701b380b908b8f4617219340c8885be0246a16e00c108b9605db0970056b414e90b948fff430ca1b010d8486c3498ca32dc197c0cbf065b01a840d6c0b8f58de0c7a9145c31f058fba17f017fc31fb12d0a255c0e500744077301dd41dec92d2080085c9454b02a5c56b476f00b94860002fe02ff80eac07b0636d0ed603c281e104b4205a918f487868cf99a2f88df83b5c1e1c8b1649cd053a47ffac2d90a200540029f028b8145e051502898c4700b908b8f42da016f463588be7030ca1b010d848cb7065f01a780d4231b30ede016a4637c0783076b81e140f00878143c3240550c5006310386a483d39bc180062c4c6ee16de4c4a0b94860002fe02ff862900eef03d501ce525a410010b92856d57668c5d1101e0b9e0ac3319103c183b5c1dac07850747039580f08078803c021e050802848258ba01e190c6205aa0a080428c5550062811378681c0c748e2f436a81c253c6cc62512ae077403bb01df062e80eef42d51d9782412c6050926072807370c5d00e7285aa5f4b0482431eac59d0a400521029101d401dcc0f4f03d403cfd0f32b1735894b15b83d5218c40b5406280ec5218e91c5e86d5036a01be80e1a25c20a1b045818a20c52062c4315e62b5074403a9869fd5d4c1d5a1dec0f6703dcac5558ab416a4245620cc0de29d6497531ab387ffa6c1423be950308af81865196e0664068781a8027d2aecd0dafaea687ffa15280eea312c0f61056a189f0c350605c312e42d520cc8200a1209082204630232012440e9a8e9742e5216a80c622cf509fd8504034b8287a625a12064b767592090697ea5d4c06194d829ab3820021725623e19ee0e5f06acd101e05cc05cf072b8e64c3ffd0bea0bef5db305c947ffa1acd0d6a86b6465b832f8197e0d6f035081af00d860619430c22f9c175c310942e70bb345fb4c40112ae072803a203b980eea0ef6076b2b8d03b8410050b9285ca5753017490bc830c05878a257c0e52074503ba01df01dae922f09b9040142412c34461ca8463023281d350b54063102b107f092a162cfe61b2078303c281e200f00878142d5018c43f849d9b06ffa485539bcc3550f500f3f42d51fc3986921ed40b547e5e605c96ae08028482440f821dc08780492024981cc1162c05aa09f9845d8200212053a1c1d3b445b27424246c1ec01dde07aa03ab01ee40e721bd6479b296e43d0c97e8246cb9e05f082ff418420c2c01ebec086615a895703bb307d829d23ffd612e8be7030ca13d46140872803a203b980eea0ef61270b08c983ea15281cdc075307a783d9c49c21e123f8005a83f853094477303d3d83ecc2411cdc075307b3a5ab983ea1ca00e880ef64b570400429d217251ffe84ac025683b5909ea13520d0286834342232dc197c0cbf033aae898200a17296014304c18382257c09600ed7451b818000b541fc24a4504d8829d217250b948fff5824a1cd00ea007a803c1a28dc0c0005aa0fe121bf51bfe8700436a81b641b6c06d4038681c680dda2404026e254540f188793427a044a50c308bae0a13a17900baa85e224e905c9431e2c0607ffcc1110f6a07854300016a97ee4c0b8607c8e8e5262816a8146e833660720e56058b015880b5490920c00c0de156c42a20802848252d5a21dc08780b1602d501588580611760904863d42d8816cc0e7c0eb6064781e2148301dbc02d523e589fc845d85ab9fae83d803bbc1ddc07aa03ab01ee40e72300a18058786980421acd196e0d6f0366040b85fba8c2e431b21768192e05d24315064482d4afde97eaabfa4db9412050b908b8f42de8c0090906bf420c78affa1702219c5196e0d6f08f72194d7eec18f119dc9583465f0194c0d72bf760d94953f5d0f063c4359a1ad5196e0cbe0366036580c8886530c6b053a47ffa13d45faa918806b7a1ae5196e0cbe0338833b9702428dd2cdc40b831ac10050b94854c02a681ea00f0a8a3747e5053a47ffa134c09ea10ea5c0504814241214e90c78863d47ffa12704b482645449f032dc11fc91b9467323258197c0699035a817210b680b6f064f019340a868c2e44f3813d009ea0be702d48beac5f5885b202d981cf842581ee65f4abe7a080284824231811941d5e99fd0ead0401424122078103e0492072b228dd1cc4be590ee807a803c1a1e310f268a37045793c58200a17295f1e2f8d42a60153459221ec21dde9fae0ef32f8a451b8acec3c34be180f0c8f0e42b12c2e92d586d043c7410015eae8675433b233b9196e065d065f019c41a6e06a003598991419be0690069f0197811fe88fe576681721171eaf681753015b90ada88370213040d8200217250c7884ad04af01014101e05cc05cf0158415ae8b1e0557a4835195c0653028404748200217255d1a2ecd176b2255c095a04ae039401d101dcc0775077b01014101e05cc05cf0bc355e40af42179f8ed6829d23ffd09eab9e6146e2f3a579d8baa97024baa4338c15b515ae8be717958b81111fe88fe4359a233c08e20cb7076f21a241a3e2eeb5dd90671433923399196e065d065f01a700d6a05c848ef816e0557c1205091aa645449f032dc11fc869e08dca19c919cc8561032e832f815ae869c035a8172123be0b6f155f0fff45c7a5e190d6686b54238832dc197c0689068f81a7819cc08ff52d622f9c0bf40ed6520c812055dd62eee0246a54a45dc8a5a4024e81dc10df489df036a8b8743b6c233c1dbc85a9378b06d646d7037d85dc888cf076f216a4dcf41205091a952912d2012740ee089df03b6a18c40a6c04cc143f053a47ffa13d8e7fc17251ffeaec9175302e3d0adc856d461722ed975c410010b928a96054b8ad7829d217250c788fff5753015b90ada86194617213d0176c2eb802e42b81115de064d0c588672820021acd0d6886b552d9832dc0cba0cbe065b01a7019cc08ff52d0020dc557c1acd196e069e0ac32ea347ffa2fbc0bea70f20b92863c42b7215b50bd02e97432a818411afc8cb7033881acd702410010b928b8f4db905e190d6685d24213032dc0aa8433e0d4286a2465f032fc0d6a0ce75cdf0d9646cba32f80cc206b5033a2e6f820021054105e2bde196e99163118b9ee16ae53761ffe8b0f02fd2e03836021b090d868cb7065f032fc0cea0ce6035b0b8105c7c26dd4b8413720d66a5b3465b832d88dfc343d0d108cb7032e832d80cea06725cb1048d42990543836021b09196e0cbe065b019d419cc11bf33e10fff4617a1b015c761b0a090284834d1506dd49d1a1b540e1a529e16aeacf60800848142e4a10280870043902e92658422cc17251ecc102a486e85d28240a2dbc0b70179b42df048d865b832f8196c11bf4c9b0fff4587893843d4c44b5080285ca4372a37390daa06d80375036bc1c3c7e4e0b928d6f084d041902e94968412ac1d8e371a1b960a748513028881d8d0f3085ad378d06ea2885053a57022144c0a2a6ace5c203ffe0c788fff4d9e06c490c888604030727078359a1ad9196e0cbf0361818653624186a0b928fff4cee02e3d358646e637a2120609a60481431e2a3b90b422df14246014740e660e9f03b903b9c0f580c7f03208a355503285105005053a549d8b78d0b5c073d03ad03bdc0f5a102a53c0246210a3805120adb07a38241218f555622d6c42d8016c40b6405b3032483ad80ef807b516ba01da50a380481429d23ffd5b30079d428a0ac2023102ae50246ab2d01eeeada842d101ee55b6607a442980aaf43d9685be165c018650c1a058902b1016050e0a8706436a836b80dfa070e30b10476031882cf90e148e1646d7036d80de80df7027c01515394c10010902ac7b05c7212840b7c2b420f65a26bd135c99094afc225b809920cbe032f040d827d0b6380f4884760314011b80b308e0f46d701b88240412050a74851208c40ada855ca048d42980b2d05b009909555e81320568426ba080085c947ffa5564135e89ae42640263c31808bb7025c0aa2830d412050a748a2e08ed0462055ca048d565a2c90829d2acc459c48510029f028b80a2805121677a15d812ac074103b301d900e4c076243b0a18c40c50048142412b4885a522d421517a1b540da806e50386838dc092a9086024e018e5091a87184889036b81d7e8def052b0a9a02824295c54600401431ea1b500e120e370843018e50e308dae06f781bf01c1e050442598b4501d7e84c002608104d0aba0568023c8b4582cd49cdd1c5e871a436a81b640e1a0dff56ad08df046f0b38d08028482540d8158855500413424aa11e40b809c4216ee25020b41040047ffaaa1c20248c0f0835213590d8086c1465b81974196c068503440137909c884c60222040d836ea36f90daa06d8071b81c64a2ac4d9c22484da60b92863c48df0fff823c8134450fc1be91bec86d506d7038bd54fc18c5672425580e82076603b201c981d9e876243b0a16280c622b81031409504982c1001090285c9431e2462056d42ae50246aadad59382cb416480b2f10c7c2c3105c7212842bf08cbe032f019b80d0606a1035481ab00d5a06b9036483658135e89ae4b0922f5c0992040d420e0403412ac3b3a3d9685be05c72163563dc1b0958ae8cbe04b795e7829d217250c78acae0af1a18f95e7410010b928fff45cb0643d196e0cb60351815d058dc853a47ffa170c58621ecb429a0b15c0c1c1866080285ca5614215300a9a0e6f03aa01ea0592299821631aa91921b07b28200212050b9285a4163d82e390b7c093e025087b2d56842b240afc226bd135c847c465f020d80cbc066e035c9705829d217251ffe85c3161887b2d26ce0534030ca1869568418cb45db89af85c7246e551fa8606065f065c10d0609af44d721064099210360a7485c947ffab12d0b862c310f65a14d02c5a2c57030ca18395e5c17251ffe86c04361258dd196e0cbe030701b480d060caf45eb09ae8200212051ffe8b8e42df024f809421ecb4af1aac900c0c15f84c87a11f10c348cbe065b81b050d0606a3032e826bd0ae80665041b01118cb8414e90c78ac2d1fff226f44e9063e0326832784d32108b0c3504014241218f55790ac0542908148c0e680750058b0ad540f2688af160721bc91bcc86d506d701b740dfa06d60387011750890041342b2185887ffa13c909e0860d02620186521fa26ba162c056248492be7058b2bfd836ea36f90daa06d80386837f8c2c415200ac42b3b4200a120908c4046302328afa1202a870d438721b541b5c0e0e038502cfd0b3c8c6e02de8445c2cc475345734100509048fff443b810f0087a0b1615aa81cb90a8a0a8e02a40158857ac86d506ef89175229c17290de4070d0279240540c241d4d09f50adf829a016f82c5a05d24b2a843ec6b7c10050904abb042310119409200eaf458b8aec40ab0053a55d98aedd0a340519074baadc43a6c17293a9a150f0d03a23f82ff02fdd24bc1690d1bc10050904ab99421f012481cec8b1702ac0ae940a920548574705fe05fba48182e52543c3a9a0adf42b281755189c241b463ba4838382412090c7aab3b42900148c1eae889715c207f050dfc8dff42a4815201b5c06d9037801c68139e8c7643050317d236c17f817ee91b6162e112d4372a37390daa06d8037e836bc1c3cadca0dba8dbe436a81b600da8070d06ff040549f2c14c0568409af44d7225bc12dc432212acad760c788fff55438452d135e8cb7025b01b00321e0619430d24048181cacce0f1a0ebf439601e300e9005a6159d878e880a9fc2829d23ffd0a642b490f65a58b4183e06194360258dd196e098e3435063c431f057e12bc68cbe04c701a0c4d741a050d068cb7065f0a3f4ca5c5068202a7eba0a90112d4255037390db00e1e080a87eb8a98c5e6d0cac579a080285ca42090257c096004b1025901ca40e8a077402e9817500a90ac360a748fff4338a19c919cc8ce7465b81974197c0cbf065b035bc0cfa0693034c81b082bf0068402a1a1865135e94c80a261026829d2ab701dbe851404ab2b06825a0aa1c4d7c18f51ffe861503af2169823b40eef43b621514151c112d4372a1b991b9e86d506d701b641bbe071406f301c181c5c07021229a1399112e045c045b8305d0aea04f003228185089743ffd0cea8cef465b819840d800d9f030caa53430d418f512ac075e42d3047681dde876c4314029580a028dee46f7a1be10daa0dae036c01c041c6e0718037881c80210c063943170192954d6057502b102c584870844a09cb04814c84a16d80990190f45c7226b9196e0683433a832f851fa12360902853a424181258544a85100517014500a24aa720dca8dce437421b540db00db60717838780e3caa760e1c071c080a9b9095402aa1c553089560ed32a9643a2aa3b8d1b8aa4412ac076143142a9084ab07669547225583b2425580e4c0761554407628206a55a0360418c53b141a050d068cb7065f035bc0d9806c222132a600d1b8a8ec54ee0762479f81cc01e5e862854750482431eaa9c10a400521029109cc03b2425580e4c07614314018c553543059516c15243e2218e6080285ca4260813000baa8413447701348ec7c1005090485ca431ea16c00b64073e075b01df00f6a076943cea1e910f208628052b011b80b308e0e4707a1c210daa0dae06db01b500df4070d038c01be40a0884c102600175508268630023a8134941749c6c3af43c591e5e8a56023705b610daa0dee0281213e529c61bd60daa0e2f02a48639831ea421826f4192a235c377e0b92860842e9241c035ec12050a74863c47ffa462030a829c0423d0a838171c8b6e049b016e40b70297f0f65a18650cac060e02a1a57990d30988b32410481429d217250c788fff42e18a7750c7c06550329832b80c3286c04360a1b090d868cb7032e832f8197e0cb60354035bc2296067d06ab81b180d0606a10356836580d34058c04d7a26b90a86852604978a7850b4629e342ee817702c9c55900c42164e0b92a98b14c32649c5a7c17251ffe9ecb4c84a643d196e0cb6033a81a540d6006cc14e5818650bd209ae4341a32f80d32a5020d8286c24361a1974197c0cbf033c81a0c0d3409af54df89ae82c6a9bc829d218f1532a19120a74863c47ffaa55d197c065e0338033980cfc06800341834780d3a06a1035681ae41b1c0d9604d7a26b92dba297a030d21b010d8286c3465b81974197e0675034a81b3022960679034d0a5fc171ca994431f014a4c66c14e90b92863c43222194c195c054342930a6250c6885dc0c4729864c93896005a7c17250ba4956405eb813200ad82034169f048142e1824d80b7205b840e704004240a17250c788fff45db8174917ac190f42f482638099204c8065b81865081a8675034281a8c229606c1420c81070106c065d033c835380d7c295b4326824d8b47c14e9126e85290ebe060887ffa1a640d6406c20367018650c34a8f814a6a32dd4a0417250c7886810c87826bd176e2942431f019580caa16553197063c4c730644949f075985c7412050a749d680c7904004240a14e90b928fff4256012b412bc077a04078173009ac8681434121a0d196e065d065f019980cea067a036601a381abc06c6033501ad40d840619430d2a3e812ac075d4517016900b4c29154241a6cd8240a18f11ffe848d5483aa3f451e408f605c7219340c888656060f81144251418f151fa0b8e4326816e90c88862008090195813fc5566090291b9425095f885a7025583aec14e90c788fff46070293c23341912090288b64e9da67dcab3c10010b92a8dd4256012b40ee4077a026b29c9941641acc0d80a0820cea8cee465b832f80d8006b95043277c146ba14400a382780146aa7ec941d016a5467c14e90c788c7f032081d8d145ca06650fca8c942d703bdc0f5a07b4505f28c4428e83b9c1e9c07ac50390482429d217290c7aa7ec428a01448514885b102d901df00f6a079d43d2218c408ec0b3e4384a1c291c2c86d506d7036d81c5e070e06fb815240a8a06394dc62287d189e5672080285ca47ffa1854511684120258012c80ee805d302ea03b7d0ee2a8700318811d8143c86fa46fb21b541b5c0713071781c700c026e420904863d541ba14840a440799479fa9ca50c6206fa436a838bc0a9251a24f002874143b8a0dd0a748ee71438875e829d2147450e21d920a7487ac03b4a28b93f6412090a74863d542fa16b80b6205b203be01eb04fd8851203d2218c408ec0b3e4384aa0fc385410050a7485ca5427212c009640729077381dd01dee27ec428901dc50c620476050f261446fb412090a74863d5417a14740a42052203d689fb10a240f3f431889ca50df48df6436a836b81c5e070e080a922d874f81d6834fe9fb20a74a82f47a701ed04fd88a2e028909c743b3425593ff418e50a8c287e0c788fff4340a1a0d196e0cbe035a81b080b908b8f4e87861a940f017214f5a2e3e0d6695e44f7f0733501706da48699b9e82e4a3ffd28f88d2f434ca1a69196e0cbe065f835bc2be2068303618642c2e9462bc0f52a8020a3e234bd0d328cb7065f032d9340c14e90a2415b61e7d212d2069053a53c009fcd0ec68a2e0a3e234bd0d328cb7065f032d9326c14e94fd88a2e028a01c980ec286284fd3118802e429ea05c7c14e91ffe858d13dea1acd0d6a86b648c4244f0196e0cbe065f814500a240ebf46b781b300d0606c303b0a1d8914ac06194318818344f7e0ece539ba9d311c5e8718446f01b541b5c070d06f7840540a0884b3026081359098851be0b92a70f4e4f053a42e422e3d0b6805bd13d4214500a2427a303b0a1d891d9c863113d6a1b0921f89ea60c788fff430d21934d47412a93b1418f11ffe99f30f65a9be48dcc10050904853a428a014480ec28762431889cdd1c5e8718438d21b541b5c06d9036a01b940e12070d0707837fc202a278702cd2237811be0495520484138200a1729156c0ab702eaa104d0ad2519e0a7487684815228b88c4412050a7484860487012584e0285100517014500a241a7f02d489c9812ac076243b0a1d780ec8076603b481c993b241c341c6e101521390631031401005090485490547018e51c5e8718436a836b80da806e50384890b11bde04954262011e0094604d642d0212cc085076ca08028482539ba38bd0e3086d506d701b500dca07091216237bc092a84c4023c01359096605c002d021598151c76ca0c72863a432d153d82a484675260418e616dc6bb60f3286280237014091bdc86d5037d018c408ec143a3358174a1ffe86814341a32dc197c06cc035a81b083ade18661cde15b60f41040142e52257c0964072903ba03b7d0c50046e0281a5b646f749a3ce90c17251ffe86b5435b232f8197e06a103619a7282e4a3ffd331e05d2430ca42f46b7c18f11ffe918802e422e3d0b721a2f4f65a32dc0caa40d60b92863c45cf81740186e061c03210190c1cfe0eb703ae01df81ebc0f6e03df02e5c0b9a0c7e0320097554d12a6901369216844db4a6db05ab098c43b549b6029d414e94dae8a2e4da726d405ab09b083b54999c16ac1daa4d5026cb4288014704d8e5256092c04584b01053a535109a480ed4a6c2424b098c508b005a64b0104004240a14e9091a867546772978c196e0cbe0acd219c40d020692069781b000cbc101204d7a26b90a8694c802952103513ee042508f906314ab90481424189a700a74a69e134fa28b80a2426910ed526672f91051013339495934901da90b4c95de0a748fff452f029d82ece06194c22061a823d17c88adb07a5934597c8880aa15880e1c922c0b4104364aef04964b01053a530a09a090a200a2e03b522d592ef499f0be441a0c0d4209af44d7262402004120508f4264242418999d237e8436065b219710f748cb7032e816a80d66069005c7a12842a0407a54fe121464ea6c10010902853a47ffa96904c8a8cb7065b035f84c9a8cbe034a01a640d6a06c202a1a2e3d0c32893e0308223f919ce8cbf0342026bd2af426ba08008ce60341823fd11fc89af44d7220d8aa1412050ce206b322f5053a530d898c4203e867552f1832dc0ce206810349034bc0d80159a447fa26bd0a8690122a8704005313a32f80cbc0ce60341823fd11fc89ae446715428240a14e91ffe8699035a81b080b908619430d224d80a868a5e3089048148dfa10d0086c065e465f033b92f2c10010b4225e94288052550a340519028e016980f3c87a552fc897e8203e8675433b233b9196e065d065f01a040d20065e0a828512112dc103608b097920a7485300473054091a3e8690465b819740ce206810697819700a8691bf0a24227dc23e453400ed485a6106687ba8246a125920e419d5196e068104d7a5ea44d7414e9145c051403b526f183cf431dd18ec862e090b143592ce07898a571bb68370a41cc0b9486e14371a1b91292486d5036c836d81c6e06ec071b0421809b889b74ce90c768200a42a82e541001084415860800882f155f199d080105aa0dcf1bc582e525068245e04dc4ce309b78a0c8daf8359a1ad5196e0cbe065b019d419cc67c20ac215b60b548d6a196e065d035981b000d6224e9171f0481425081278bc3442342004100111fc856e4213153e851ba5918a0d0529c0b9485490896a1b950daa06ea0717866144dbc16a52c7c1334278417290a92112d4372a1b991b9c86d506d701b601c5e0e1e0a53831d9331299f818ef241c45f3895d91cfe075c03bf03d781edc07be0b4807ba928083bbc0f6007b9039c81d580f540eee12b483dbd4ad0853a451724c392b301e192834529e0a7484d3051707a0c3c7e11bf08ed01e39112e058a4a5705ca431ea3ffd0c2a06e54373237390dd086d506d701b601b6c07130717837d80dea071e0843018e50c500bbe0312813e00c02864a45ef029bc286c17291ffe861502a481514225a86e54373237390daa0dae036c01c4c1c5e0df6037a818e50c500bbe027c0180517bc14360b94863d47ffa1854245c86d5036e8377c0e26045d42a481514151c112d43732373d0dd08dae036c836d80e440dde038f022bc137c139204e7a1805182c05ed02f60192916fe19620b94863d42f6817b00bdc063942c22189416fe192a080085c952702255c095804ad03ba893a00ef085b81279093d00c003b5a0a748a2e09ab0fff4340a1a0d196e0cbe035801ad40d840b8e4eb30619858b816a00ab010154386a1b540dfa613e2834415a0b520482429d21729497e851005170144c3b7824c412628180017ee05fe03c0a1e0c1dae078502eaa1c350e1c8e1e470fa1b541b5c06d8036ca43583000e8e83000e568f41878fc237e1188484705ca430002fdc0bfc24b303c183b5c0f0a0e8e072b01e20283417563d061e3f08df8462023b424231236892a01eee0e760757a4378241217290c7a8b17124b892610b6005b303be01ed40f2085d542ac0225c0e1a91af15ff248148b504014241217290820041102310118c08ca05d542ac01c350e1c86d506d7038380e14208d42cca16d018dc0b8e42de8b3e8200a12090b94881e040f821dc087a040e0396217550e1a86d503748377c2266a45342a40305809868628294d048242e5218f51ffe8520029181dd00f50078c47aba1755112e070d436a8377c09ca89cf42598180887fc10050b94a437458b890ad0a98054d4897053a47ffa1395139c852402a2018084294186a080285ca47ffa15380f1a8897121c21b540e060aff42c0216d00c040b8e430d21b01446e0cb7101a15609137048283d9242b858ba4258717837d81b9c071d037b01255210c0a6e023c15a08fc78482858b015884846242443bca15603f5615c23f565a460b70227305c7280d016fc95e351a206b082a42413844b818282c0428dc76b428dc3c443a381cac078803c1a35a829d285dd0a2623fe43bf03d781edc07be03dd216a1066c23bc0acc1d2142b922ad8cd0410050b9484dc44dba12f4097842a20b52235911af88db4080285ca51f8a15300a9a07a803d821ed444de15ca0904863d51e908e790b6205b3039f03ad80ef80c8f03dca1e210b948fff430a82c583f848562037ea1c010daa0db6036a01c140e1a07160376816052a2a09b742f806148200a12090a74863d4290014880e68075003ba01ea90f068b160fe121bf50dfc8dfe46ffa1c010daa0dae036c01b641b6c06d40386837bc1b7c071a037685454443004dc44dba1e4d09880a5f02a1a34bd1a6c8cb70330819980d1206b006b708dc413bc844d022821175107c041d0827239c51380eef82c688e60472ea0cd0ead20cd0e73053a42e4a18f11ffea35a03c3248ac2a1e14b80de28545409b88f3643caa12cc119e0526052f8150d1a5e8698434d234d9196e065d065f819840d60068e036301b0c1adc09ff51b8818650c308bae064b862087ffa307c3acc11ee171d063c45a708d890d669fd5065b847b826bc0d6f036604888fd8418f1169c20f13f55072803a203b981dec0eee4fd59fc291a9a255c1dcc0775077b0833477747a0c3c7e11bf08c4089d844ea0eef03d801ee40e72075603d5048ac2a1e234046870cb7321f0f7e518c03e5c7cb41001080285c942e523ffd0abc0acf02b401755082685d6020a01035219008e71193843a80ba4a237030ca3078321e8cb7033101998c94435bd0d7086b9465b81974197c0671033e01a041a5e06c5036801a580d9c1d6308f904014240a14e90c788fff516d216e044e68b8e4875217e00b7a0d6f435c21ae50d748cb7032e832f8197e0671033e01a040d4c06c0111021a400d6206a40346029d80932092f02930293c3acc0b7e42ba011f113dc0f3643c7276010c308653057b211c40c5004140301014212b200a9f0e90a104d098813060cd0210a5098206dc4ea705e38200210051ffe8f6f42c501f15450c90ea42fc017d81ade86b8435ca1ae9196e065d065f032fc0ce2067c034081a341a5e0d37036281b40199c0696069f01b380d1806aa02ab02afc3ac6058c03e1a11f111ce040d422801050447a04134ee1011541e6c8f7f431401f350f928f9e43ff01f450ff807d447fb03eb90ff007d943fb03ed91fce07dd43f881f891fbc0fce47eb01fa91f9e07ee03f181f191f7c07de07db81f090fb4059507d781f010faa07d21f3f0fff511b818650c1a227c436a838bc2674943542a494dc824121b940e0a049542e0022b82c242d38fe3c88b5138c1624de4c16e044a02e3a44d21fc25124863d837281c14092a88ae02e005828240a12090c7a85b002d8816c80b66073e075b024780c8c212c42dc02e3944a090ea46b7a32dc0ce222204497811f108e205620cfc9fc2831e23ffd446e061a430ca18180caa7b2e0dfa8dff436a81b641c6e071a0843031d918ee862e27270adf509e0599829d218810c44852904b7074e42a1c10010d848cbe0341826b9289084c804c7858dd097010360904863d424a014800a420522029181cd00ea0077403d401238191c883a0a74863c47ffa34bc0a868cae0f65a1819099414e90b948526052781e650f1886280280a18e909824f5608008401429d217291ffe8f7e4fe123e590dfa86fe46ffa3e5d0daa0dae036c81f310da806dc037281bc80e020709038681b800de00def038601c680f9c87d043e9a1f5943388cb70338819e00cf806810697834dc0d8006c503680868d21d485f802fb01ae10d72865d065f033380d2c0d3e03670758c08f884710473810350ac004140209a15980f86a1be42dc0110c171c893742de81498149e05a043cca1e3118be06280280a13042eac3d5d0aac0b1702ac01f090f8a8fd703f401f901f7e0fb703ed03ebc0faa07d20228011541efe842943e6a13101f3e04d443e0212cc08e086280a030fff44d721865098804c50306813c43c9c17290d0a06a306b7843a80f9091da03fc81e3109ba07f603e0a1f611f6c87dd43f0a86141eae934004e7a15240c1413d518ed05c202bb016e00aea05bc07c723f980ae807f003e222c580fda07e643f507c58241214e90c7a85a91079883d4420e8a2e0f41878fc237e11881084a852041e08521029103cfd0c621fc2437ea85590daa06714673a1be8196e0cbf0286a35bc0d0804c4087509ae837ea37fd0daa06d9037d01c680a1c863a4238818a008f888cf0f3306c34bb3908a8241218f50b6005b102d9016cc0e7c0eb6048f019180f48863142770c4e27a9063c47ffa84690c7c05b905c7284b10c0c156107ffa1b000c348618487524200eb343ffd0c2a0f77458b87f050ab006fd437f21b541b5c06e503820383c0e2a0aff457f250582680183209029ecb501a02e390930093602dc03ddd40f09fc1465b81bf50ce206d5023e21c2408e22cfa0f7207aa41e120f7508181ee40f54837a41f820f0439f03ad80ef807b50fe187a4839a01d400ee807a80fe18f3f83c401e0d07843b981dec83c21ebc07be41e1063e3fc1053a431e27e890c800651031f07ff4400a20e5451720e083691b65906c21acd196e0cb609f3083793f2e83420f428786477781ec00e7207564199115f1057083210b700b8e42de8831d3c4620ce076ba0cd8ecb87534fe1418c42456141009fd9f95905f01e850f0c8eef03d801ce40eac14dd0a5c0543cfa1482e41e1c8ed703c287534fe0c518c2a1e1f970ecb852e03a9a1a070fb587cc03e841fc10f450481429d23ffd3c7e11bf101a02e390b680498049b016e040f08cb70346834bc0d8006c50c998150d0c3286184875217e00c0406b9435d232f8197e06ce0346075ec3b621e8c4113040142412118808ca68260c7aa07a4ecea76650c620628031d238bd0e3086d506d7038dc1c7e064a48431d90839c81d5902ec33f81ade10ea08ed081c532908a5e40d3063c47ffa186540d00c1f032b01838132e42f22ece65220b92863c47ffa18650c3486560c65a6501176e0cbe034195408200a14e91ffe86710346834bc0d8006c50c99811f10a8686194875217e00d7086b9435d21974197c0cbf066f81b380d1804744ebd820f83b621e8c09158681c0826a038079b23dbd0c5008df02ae059a8ecca2adc0c5008df0b3504004240a14e90c788fff46570195440328cb70338819f00d020d2f03600150d0c32892f02930293c21d485f8023e21ae13b00865d02010337c23a410010902853a47ffa33781ade10ea030ca1b090d868cbe065f833980d06069a04d72150d125e047c4212847484ab81ca00e8807750777275343f821531225b0400429d217251ffe8b4e051787f8112ae04ac025681ca00e88077502028203c0ee08eee4ff3217e409aa98650341a43645c7c3b593f7205c84fe0016e03f821de20902853a431e27f54171e85c84d17232b8126c102e48758543831e23ffd0d6686b5435b232dc197c0cbf06b7836580d86102e031aa194830cc3ffd0bf21e830f201bce8fe002c58de3c2c5c8f4c1bf50e0086d506db01b500e1a06ed3f2b06b3435aa32dc197c0cde03318339808e8086e11fd1b3c0c8906b03acd0b1702ac02b9d235c1bf60a74863c45a7028bc26bc05c84eb5a16e488dc18c83f1a8e7f03ae01df81edc07ba43d2a18c428201d4d3e2504014fbc85ca8200a172909b889b744cf82678909c1b940df455460802853a42e52543c3efa89570258012c80e52074503b8a18c43d040edf428a8765cf88410050b949f264fb8a15300a9a07b043d0215c90c6206fd49c20dff8915852e03a9a1a070f9807d7d0802848242e52118808ca075643a6a26dd133e05d5462702ad82ccc10050a749f4203d0a1371136e9bc50259875901e5e88cf029307d34260a99a0455b025fc3dd615ca0c3a1f4944ffa41bc35a418740c4a1ddf44ffa16f40d1a935c171d05ca4318854283e74063a462701755133e26de09048e2f436a81b941bce06fa024aa11e00a1c9bbb09f104014241221dc087807394398226dd133e13f3058b045d829d27c843e3a87280f8f0e56829d21dd40f0a8a2e3e21053a4ea687c583e208a2e028a83a38f48c1d100ee08eee431887951235c38be0802848242e1079f83d18058d0ed887bd108c40465074721d591d2e874d4d03878fc0c50063108df816650b30863a4f65a15600e308c9606d701c302de47a453c7e11bf08c407b2d192c05b905c7216f4f75410a0209c48ac2a1e1d4d0f7127b810c6219a04ef287a1872f077c879b412090c7a8628031d238bd0daa06e5071b819293da807a143981de98f5f229bc0e729de44308817290baa8ab6058b1bd3831e23ffd0c8886cc4367232dc197c06c0035c843a8321e061a4c25979b8241254283d741e5c1e6d04014241217290c50063a4717a1c610daa0dae037281be81c6e0def071f81255210c04780a8c27a883a42842802f90104d3b1017560c7a8fff42de81704171c864a42da016e423dc852c0328232dc0c0406c00ec2818690bf05e6e0f008781472b018a00c624c16080285ca4258012c80e520745076fa1dc50c627a0a27ce457e2a1406280286a52c031d410050a7485ca427d0233c0a4c1e6f4258012c80e52074503b8a18c42a141d060a1b04824f3381e850e7207560318854283cb648b60904858d0f2201e051d1c0e5603c2818c42a1e1d4d0a85079511c5e86d503728379c0df40495427c12fb8241217290c748c764627042190baa9435038e21594092a8dae02b9211e00e140594167f1dd5464b016e43c5e91bf465b219710cbc8660465b81974197c0661069781acc0d8006b1067701b381aec10ea3aeb0401424124620171c85bd0f118786908c6046503a6a18c43c382cfa080285ca42a682a780f40863102cea1c253a081c2a08029df2420701cc12a1e1a070ea6818c43c1e86d50717922d82e5218f50b840de7037d038dc0e4204f803252421814de0c76432c253990a1c871842f8036b80baa86e0038603138156c047002cca16690b3805bc458b8adf8a87875343bcc1deb436a838bc3bbe18ea090486e5024aa4ee1156e43b233408ab621d9063a4717a1b541c6e1086329d05ca4627066800baa85650a70215c91b6c0594070b059d829d218f10c8886cc4367232dc197c06810346834bc0d8a065e068b8150d237e09ef0e9ca13f912de18820a7488cf0293013f908f885060a8707b94300078883188529d0e1a8628036a852990cb40e2f0c731d9f0a0904014241217290a9a0a9e073781d500f3487a04314018c40c748e2f436a81b940e120495423c0b3f846f84138304937a83d0076603d141729189e67861e6e9d4d3389040142e52257c096007714a2c09b68350856e82960650824121b940df4049545370a1f8280a515c31d4237c09840a8e0a0905c947ffa18610bca186a2ac21b020800840d44bb0109426a415d057b414e90c7886444310014c413de13fa1ffe861a430ca64e13acc05b8171d063c42e422e3d0b72465a169c102e0d9e1a2e849b046688f7418f10caa2dfa3aa014ea08008481429d218f11ffe84980467824bc119c153405c72150d081a8cae0a4e8191109a88c9f46070976828981454797c1b54388c1bf51bfe86d5036c838dc0e34680608008481429d218f114ec0c9e0322216e90b7c1d1e424e874bc23e43ffd0b10116a09a891ba09f9053a4473014c008f8854344fb011a42190283e3a5689f70234855e426a410011ffe846d429521008106c0c0f0a1b2114513ac18620c7485a049ee8e2f8200214e90c78854342512327808e408e603222103518ae14c80657a13512242265e0c9a46e60902845a445b26b35093454e6093a044e0cf8847d837d237d90daa0dae071781c7084ec1de8e0647244397c1cd94359a1ad10d6a86b6465b81974197c0cbf065b01a781ade066d067301a8419ac045a445b2737839d087722a7704004240a14e9091a9c1b024e85e1908fa8515020c046d820021205090c1cae44079acd820021205171e85c84e68a1218395c880f38110481431e273250ee404890320854ed2abe1ae20902848d4250011690cd086694335232dc0cba0cbe066f1c9f87ffa19d50cec8cb7032e819a00d5c06b3036001ac408b488b645c7a172133ee1ac70c310481424187278171e85c8424d022d90cd086694335232dc0cba0cbe066f019d40d3c71020902853a4359a1ad50d6c8cb7065f032fc19bc0ce6066b022d9125c54de08008481429d21725388c84ac0256812b80ee404050407871610d6686b4435aa1ad9196e065d065f032fc19bc0675068f81a781b1e06cc0369019940d100ce603508335808b488b64e362120c08d054de0902853a431e23ffd091a95290250024fc093a0c570bc3215840a7c0ad742a80223d368804e1432221858657c12050c788b8f48af8477d196e0668022d21280091a86764ac1a19740caa0cae066701a2809da114e0902863c4e04212240c8210942a77066d034e033980d4270a62a768d6f435c21ae536e48cb7032e832f80cd80671069b81a800d660cdf069f033b80d9c05c84e07810010902853a4e0da120c0b70049808f8a11f50a260474420101098155e2b5e08008481429d21235127c08fe423ea145408da8402041b8158456bc12050c78915f233d0f6603dc240a921ba54ee08008481431e23ffd2408953b46b7a1ae10d728d7648ad032dc0cba0cbe0330819a00d5c06b3035e81b000d620d7f067701980116c9be1424181280089c089e05c7a2e39081a85a20cfb8536c0b748618431f06108240a18f11ffe848d424d01108171c9ac705bf218610c7c18220f0c87842a7705893795056215bf05b6360108fe48f8824f8246c14e91ffe84f508ed1a2182b10156056fc16240ac42b9a3750172a080285ca4ddd86e3d210c865a071ba4eb40daa06ea36e9040142e5238bd36f01c6a115e11760b94854908cea1b951b9c86d5036c01ba81c5e0e1e026e226dd18ec99d218ef054908cea1b951b9c86e8436a81b601b6c0e2f070f1b7c86d7a4300dc1c10050b94854c02a6839bc0ea807a803d821ed4368405724b6c86fd88431b8b863ba6780dc641b54a0a46dec2e5418f518ec8c77431701898325431d90c5c0c5f242f05ca436a21b690daa0db6071781c4034b231de18ec8c77462f9581836a81b640e1a06ec026e242a84dbc35bd0d728cb7065f01acc19dc4c9e1d2e94474370a1b910daa0db603869a5b82e4a1794902c1725175c05d909c319c41eaf040042e4a3ffd095804ae0202906e86070c9f8200212050b928816040b822f8117e05d2423f24be06b7c18f50a92054508cea1b990dd08dae06db01c880e3c505e1ffe8c0e293105ad0ecd139e225b06ce33a30603061f8c9f883a14a782e4a18f11ffe861a430ca19340c060c9702e4217490d6a8bcf065f1b068d8c06c9d0d8086c3498ca32dc197e05b8338f063c47ffa18690c3286040cc7a18380c8886cc4367232dc197c06c5036501ae4825c18f11ffe863e030304cb430d4557c366c17250c788d6f03660674522120644435aa62d10ca40cbe02ed03658319c1b010d868cb7065f81ad88efc17250c788fff4cee02e3d35f0477e0b580b571d9d0cb7035001b000adc856d430ca154c0bd006552f370b5602d50ece87ffa1721263206b3435a21ad50c348619465b81974197c06a806b781b300d380d57035081630080085c9431e23ffd20681abb02e9218380c888606064b82c7d0b228837155d04004240a21f8125c040d4211847d8240a18f10caa04a016fd0cb7035001b000ada856e430ca17a00aa6663e0b928bb602ed0b1f8200211f50944846d420104518200212050c788fff4d4f218f80c9a05b9030d21b050d84935e432e832f8127c066d067301a8408fa856e441b846d820021205351c86c04361232dc197c0cde08dca33980d420483024c015b508fa842608e90481431e23ffd0c32999b032a819110d9886cd465b819740d5c06b102dd2120c5bf410050904841002088118808c8046502480124434aa05c842da016a4d38415b9176c186a0a749a37428a828b81d2e8e8e4d322529d0e1a86d50707018a02cc469780c501a5d428124219278c37ba151e062828cd19c609b905ca4a4921898189e55f20a748511341505c947ffa1acd0d6a86b648c0832dc197c0cbf03a4235bc0d9806a10361818690c329a41430181749335868e60b92863c47ffa19110c1c198f45db015b80eac9a3604ab0741829d21454145c0e974747229580c0068520d98622a0b928fff4c3ca32dc0d8006ca030d218650c6c863542ed02f3ccc7c17a02b6c4620171e98794cce26194196e190f2bc7053a431e21b3024a285330c8909770a01053a428a828b81d2e8e8e44bb814011bde8dae06eb04dc8ac7874d8597a1560757c38391c1e86d506d7038dc0e301086063b231dd189c66820ab0058902b102b7d2a16167a0bc466820902863c424d015e4ccf418f10c7c62b20830103609029193232b0481431e23ffd0b908b8f42db02db823728cb7033401b0008b499df0c3305d5431313ad8250019542b0612361ffe86b3435aa1ad9196e0cbe065f835bc0d4206c3206d05e2286f063c42e42465c5c7c1b010d869319465b832fc0b6c0b6e035b11db84bf0267c2eac1560c26410010902915a0cda844250d9886ce46cfa32dc197c066103340197819de453e08008481436021b11196e0661065b019d48adc40602b6c17250c788fff430d218650c1c05e80322215b50c9a06a1486c85c882e52543c9eac19342dd410c08fac62002e4417250c788fff430d21865264c06060cc7a18380bd006444af2154782e4a18f10ba4979b46b7a195497b417291bac0718026ca31dd18ec85f1271d063c47ffa616832d69854065b8655c116c990f030d218650c08060602bc85e6d0caa2e3a0c08060622050fff4a4d061a87ffa1869290e2bde08008481465b019d423681854045b2116929b6044221bf0d6f465b86688246a32780942150e0c788644430421b31196e1af60d8086c2465b832f8196c068304d7a5b744d7418282eac18f51c6e0721282f15f83281056202c485708240a14e90d869367465f81a680d6c192c0a870481429d21a641abe06b502a1a2e39126c16ea0c7891160c95818f10c888481429d218f10cac065502a1a4da5126c2e3a0c7c064d0c6615f88229084f836021b09196e0cbe065b01a0c0d42630a0902853a42e4a18f11ffe861a430ca2edc309689af432a819580d068b8e465f016e90d3255220b928fff434081b00135c85e90c33053a431e23ffd0c7c0c7f0c73018690d8086c14361232dc0cba0cbe065b019d419fc0d16034a81aa01ade0d8f0366019b40cf2067d06ab81a0c0d4206ad06cb04458135e89ae4b09229d8b81414e90b92863c47ffa180c0c9c064d02e9235bd0d7086b946bb232dc0cba0cbe0330819e00d020d2f034b033b80cc009af44d7244582dcc150e313e2e3a0c788fff4aa8063010c10947c030701af52bc8191228a298b9135d05c947ffa17492c6e0d6f430d232dcc29410010b9284b802ee843e4206c3ffd0d68954d0d6d065d035f06088a682405529c6387a0902853a431e23ffd0c9a0c9e030d21b0d26bc8cbf034d01ad82b36150e22001206222c935e033aa19d90c348cb7032e819340d6606b105bf05c582dd019110caa17160adc856d442701070206c5598200419746af412050a74863c47ffa1911237286550657024d8211618660c788fff4c3ca32dc0d80186f4326861a8366012050c7885c845c7a61940c88986923dd11884219985f82e4a3ffd0d7a06c0036504d7c30d412840c9815f8486e0636831e23ffd0caa0653030ca43b431ac10010d669188465b810b8867c1acd309c4622202a2b9a0caa18420b748cb70d5d06684838116d835e860886d701b988cec15882b8432dc196c46d20b122b9e0b928fff45db8180c135e95f1465b86818200217250c78864d0c1d212b00efa09af432225790340c10010902848242e4a18f12fb009ae4340a1a090d068684465b81974197c0cbf065b019d40d0a0d1f06bf01b300d10068e034e01af80d6a0ce70322230d8186e061c073f81d700efc0f5e07b701ef8172e05cd0be425f850804150503d2a18c40f948ffe0bf12125816dc05b8024c047c50f788aaf027f011f10b8605a603cf210980f748b170314015600ac407c543e4a1f090f8687fd03ee21f811fee07e543fd01fa51fde07ec47efa1fc90fe887f507f703e3d0f9085c0084110158bee853a8200214e9081a97dc0bec901f82dc05f45096a18220a6418420b9284c402f48275c2f9a09af4bb806818240a16e0093415bf0c1105c9425982edc2f3697c704ab076a8200212052f3217a90246a16e0093017b00304212d42f7084250a4ea11f125f01a560800840d465b21971196e065d03388337cb6141af50d7c8cb7032e833780d2a06722e2f0400433aa19d919dc8cb7032e832f80ce20cdf034b01978293a040d441b16c282e4a447031e412050a748483029801284093c177f4bc3216902eda95e3473f81d700efc0f5e07b701ef80f4a85192f0908fe4a9c0b8f82d0816900b4c07ba4318977582002265d19fc8cff465b819740ce2065c023e220d8206c1001107c04020bb6a5db8bb5432dc1afc18422ed619f60b748d5e432e95b782bb040482a0225da08008481429d217250c7886c04360a1b090d868cb7032e832f8197e0cb6066f019d419fc0685068b01a541ade0d8f0366019b40cf2067d034701a701abc06c6067301a0c0d4206ad06cb01ad8135e89ae4815012b0096604c40b6005b5c12ac16880b7325c4d1cfe075c03bf03d781edc07be02e6831f80ed497174241814c80a6004a1024f0464c0b74899743d2a2e3d08f88576041f010080a3205a102d3011b50f7484fa025a018c4a8041205091a949d024c16c28200212050b92863c4322247b90b7205b6025081278171e9701423e220d808da840d44b7913d8b73210010a7485c9431e21911229611ee42dc819300b6c064d0299014c013de15b20b7622e580bba09974427015b0b2d417250ba4956405eb82f580ad8584e0800848145c721284091a949d0206a20d8083224de080088b6422d21064abcc1b540dca46760800848142e4a18f108100e7e020181018090a04880322251a80ba48bb704b781770290c85b6023685b0812ac1c9608f88a0e08e904004240a14e90b92863c4320018f80ca80cae029a014cc0a620b8e45c7a168412ac16880b47a21bc0870043a03918393c0e640736039e0100c080c04850392a397d132e85a402d302e580b748738431881464215e0b1602b1025d909f414e6436a81bf415cc90d4225b05c9426f059fc0ba48bd70264859bcb41c1001090288be045f811f03a041205091a9661424c15418200212050b928b9602ee81770132e8634040702138084a048d480682db80930047c169f04004240a16880b4a056c431001070081a8aaf445f011800af010af027f0976820021205081a848d44b702db80c46584e2be29486429aa16d82bf2568a08008481429d217250958118802e922e391ade86b8435ca35d90b700cb7032e832f80cc206810349034bc19ec0cee0330026b90a86848d4a6401035084804250945040042e4a1b010d848cb7065f035bc0d0605d2425609af8240a14e90b928fff4302018690d8086c1436121b0d196e065d065f032fc0d46069306a701a0c0d34057404d7a150d0bba096f057ba1264295418d05a7c10010a7485c9431e23ffd0ba48603025c0177412de05dc030d210350d86898f0427032fc201a069a02a1a32780a521319446b8522026c02d3e0a74863c47ffa1a640d8405434327061a82e4a18f11ade06cc0322251f12a36869945db832f80d0626be0b9290712b350cb70d9905c9431e23ffd2310102a0ae5017490c08061a4a8d81b010d8286c2465b81974197c06a30366035380d0605740322226bd16de05dd0af5063c47ffa35bd0d728cb7065f034bc0d8006ce0a3e047d030d43ffd135e84e04341a1379197c04ea0361061986bf95b5823b15ae87ffa1a080d8255ba0800866d0347156b829284fd82a481514233a86e54373237390daa0dae036c038bc1bec06f52b4104814abc159b8318814390c72862809f10bde0bab04a1171f053a47ffa1a041a5e06bd0360026bd0a86861a44df86088262850882e521b850dc886d506db01c341c6e0e360843031d9219c06300bab067548490676862785d58843031dd189c06250a7005d58263040d826315528212040d87ffa1acd0d6a86b6465b832f8197e0d7e034181b0c135c861944eb8610827ea13f9106c11b2196e32da09402e3a085c51362a8815ba0800841c12ed065d0cb90cb703580b7e832e81ac45bf437390db00e1e0a53939e829d21a090d06865d065f01a4c0d3252be299010362a3012561ffe8698434d21974197e06be03618182030d424d82a1c1a800d660ad6457785c884fb852a8212840d823a047c886c0400865b867582a9040d8a53101583640c5682e4a4eec7ffc172121b2339a08fa88ff4289847482340233c311418b832c41b95286a86d5055b01bf41c1c0e1707179422829d2144ca93411182bec10010902853a42e4a12b412bc077203bd012350a6008e6141f0fff4a3e243a8853418c414dc0478143f040142e521371136e84ce026692138386a4eb50daa065a282b13dd0dfb048242a3029bc14dc140b092b098f0473850a82da913484730509827d01e4529cc86d506ef81c501c5e14f2480aa1c391c3e8dae036c837d80dec539208028fff430a848ac0c748c764209a1894189c0a8f02240305c2744379c0df404f80a1b06d806e7119d884486c3831ea38d80e3c4f2629b4172a189c31de088022da0da886da4a31a428d0daa0db6032c818b41c5e0710271f094f02412532d189c14352337048242a4812a4a4a412d412dc14aa0a2205250a8704760318814d809980a1f437d237d90daa0dae037501c38294e510a0dd486ec4a1e21b540db20c4e071b81c6884e44d6c717c14a82a1c1209294e8e1e44a7812a40db00dce092b100a0b95063d4386a38790daa06d8071781c74210c149b0c95098f02630535831706398a43857c8817923288f9853a8392a28d8395414703b5431dd260412560dc286e4436a836d81c6e0e362139053a425a143d8380236d8376c16302c9c439c360c18f10d8086c1465b819740d9806d1064f8644850b8518861f85d28240a14e90c78851e051f05438200215e9083415f21c6e192a08008481421c021d82be417290e1a071202eaa15945f341320131c14d60c5018e608f216820b308c7749070e0f831ea1b511b5e86d5036c038bc0e3a064a48431411884324f18370c18c49fdc1c611b5c37be210c18e609028445049710838200226bd09aa84210219840d88df826bd23b4096f0a5511bf135f040142412118808c604800e8304cc136f0400429d214c00a2650ae0a4a13860b9486ea49fda1b5418be48420be217560888138a0b9486e546e721ba10daa06d806db038bc1c3c071e27eb08e6050b212890848265a0b9285d245fb235bd196e35de0ae485c20627031dd0c74865a059b816f0a0b438790db00dce225b06580c950c4e165d062507178c77826e24634272c189463bc1c35275a86d5032d038bc63b418f50dca86e8436a836d81c5e071e09c98c6f8200a172912be04b003ba01df009b48a37037524e10376436f9271886d80267118282eaa42189c6c17290dba8dbe436a81b600e1a0e37038c843382eac2ad82eac1acc27b81722238811bf2311040142e52403c15ce8ae642eaa1568159c104e0daa1c260b92863c47ffa1af40d80061845d713b9862f85d582b285d582e5218f50dfa8dff436a81b640e1a0e37038d017550c94908603168c76836a8e378241218f50a42052303c1a4e8c25f484cd04dba47c827842fbc0bea174a0c9a18220802863d436a01c241c6e041343252159811de062e0b41135b0dd5063d4386a38790daa06d8071781c74210c064a43170c7686df24e31250686d80268118282e521b951b9c9338436a81b600dd40e1e026e226dd097a415e0c4a192a0b94860a05df89ce863ba31382eac317c63b417290dba8dbe436a81b600e1a0dd709b505d5836a81b641c6e071a213b06cc4367232dc197c0681032f137985bb065082e4a14400a380a37028c814681d9c878643d0a3cd9237e09ae44d7a132012de174a097a13720d5c06b326c306c14361a1974197e0d5e035b016e85c7418b031a4419430441b0126328cb723dd06d50df508ae099d22c58268004aa09a0a4d3c26760ae648078158c936c10050dfa86fe436a836b80da806ee03780104d09784c320a748fff460f814cc27744cf424141209112e044a07bb83d5c24ac16a80f7207aa225b04014372a37390daa06d80375036bc90a417251ffe8603092f061a831e21b0126328cb705b781b30322444585c7c3ffd0c084c060a74863c47ffa279c0a840b8f432a818410c888d7f432e86cd836021b0d196e0cbf033a81ad8222c17220b7046e61ffe8b6f03030172121b630ba0904863d445782a3809ca8523137d08af0f2b05490896a18e1241e1b9617de186a0a748fff42a10445925ee186608f0143a25ea05a924bb0cb70ce310bd0ceb10ac171f04014241217290c7a85b102d9819240e780759077b03d9c0f7c06460947a1ba91bac86ec493421b541b5c06d9030101b500ddc06f20382836dc0de0071a0209a1050089004bc022ea16180948054902a282a3812ac04e543b4a26f92532127342eb049f10bc005e1058b016840c70841e43dca1198255012ba430682cd82c2c10010a7485c947ffa1861185c854002fa817491ade8d76465b819840ce20660023f223fd08401036080085c947ffa1b010d848cb7065f032d81ade06a10206a1749085a05f5055f056d82e5218280afc126d420f2133813cc8bdf063b2165831c410050b9484dc44dba41f1097805f002f90104d0dac8dae038305858200a1b751b7c86d5036c01b501bae48520b9484bd026e21bb124d086d902f001c680a9231de1ffe861506eb249a11b5c0715182f05ca483e0175509b8906b0e1b04014375237590daa0dae036a01bc008268448025e121185d78c9f8200a1729247a0413436a21b540dd40e2f026e226dd20f885f1245b063c47ffa1a140d1206cc026e81911183e13b60c788fff42ba22bb80d4686a5465b832fc0d800d9e030c2307c322412090c7a8448025e013711bac922f46d7014800a4606f009cb04dc44dba133883e446b837541b94896c152463b436b838541b511b5e86da436a81b601b6c0e2f038e81c4090f440b9169c0d6f485605c882e5218f521469086062f818b818ee85d54312064a836c871a889504138209a25fc2eac2a3827441c342eac1b54717c36b838c412050c788b6f02dc11c3829d214f814ec285a0c9a19120bcc32be080085c947ffa17d417de05d246b7a35d9196e066103340198008b2845a420a8215c206c1818322414a0270c41ac379412050b90849811ff0481431e219d40d98112f091b055815cf0cb6432f21981196e0cbe033081b000d9c0d76221305a408af817210b6c11b9171f053a42e4a18f11ffe8a2e08a5a32dc0d020d2f0360026bd135c861a430ca2edc0bd20c0e04df817490a8686b9432b119982d211aa8246a191119de86611b3f10b108010c1e060f817490c0619120a0a27be0902863c433a81b3022b8123608008856042f840d8382236b837f41b54381c4160896c100110bc042a081b0481431e232d90cbc8cb7065f01acc19dc06ce08af81721171e915d091b048244a7812a424ac19582a1c32f80d9c19120b6c06550c89048d423408ff82002169011fe88fe4235011c8206c1bc11b5c375a15cc91830b07058c0b2106b3465b835bc21d445d6197c339a21aa1c161bae26de0d6686b6465b832fc1ade06cc03619109847f224f85c7c18000ab00b5715cf05c947ffa1ad50d6c8cbe065f81a0c0d8645960b928fff43352335d197c0661034181b10135c89af430d218650bd20bb70ba505a405b705c882db016f83224335c8a7c100109028d6f435ca35d9196e0cbe0330819a019dc0660022d222d910fe044121bf040042e4a32d81ade06cc0884a1b09197c068304d7a26b9096a04b60206a13242e941acd0d6c8cb7065f835bc0d9806c30875110982d205c8844b82739139e8a56098705b90c8905620b0704824254012a824ac12f026e43ffd0c348619430283038890c32dc1ade06cc221305c9431e23ffd183c0c1f02e9219110d728cbe0d9d0b6f0b9105b4171d0481429d21294094c12360cea8cee4677a32dc197c0661036001ae41b3e05c9431e23ffd0c3486194302830380ba4860e0c8904a116fd061a44d7a1b09197c1a0e196e0681135f084e201b053a4292812d00a868d2f434ca32dc197c0d6f0341843a826ac4370361415882b9441c0697c17251ffe85f6217d065d1a9d06b3435a232dc0cba06a306a7015d02be41235089c1036215835be197c365a0d868cbf0d6d0cbe0d6b04d5421089af835b0b8f836a86fd8840901586db01c4080ac10052010120a196c10360c7a9086063ba31d90c480c5e0c95040042e4a1320131e05d24206a35d90cc219820db0071d210d05f80ba50cb70d810400429d225380a868d2f434ca32dc197c0cb60341826b908580431081b0fff4607841f8809432dc359c4178697c25f8097c05d542680413834d21869197e1b0e0da88daf436a81b601c5e071d08430c7688430c77822404e582e4a1a241ade05d242f282f38276c35bd0d708cb7032e81acc0d620b7e171f042d0219040d8361a150d197e1a6a092a845620c7063d432d01964325412e427e412552006387a20fa1ac60daa1b7620ce138e0cba1ae2080285ca425e012f4082685d5436d236d838841b750daa1c36197c1a860ba48cb71adf065d0d1d04e04270a303c44741b5437543ffd09c2861a434421974360c176831b441747ffc12090dca06f2024aa14e0278432dc68fc30780c3284ed4360232dc344c1b54372c13402eac172917fe05fd0bab040042e4a15b90ada904402f4010350aa8174a0a7485c942e922f3c0c6a8633428b062382e4a3ffd196c8660465b819840d4006c006bb015b50c32861a42f402ed82e9440d030cc1b0030cc17250adc856d42a9817a02e9413344dbc17251ffe85f405f705d28240a18f116bc0b5f171d053a42e4a17490bd204d644d7214504bb412050c7886420321848d8240a1ee00f521236196e1a821b7c86d81bfd05ca42ff02fdc2eac3ffd161c0c0f0c350b1702ac8ae787ffa2c3c0bf415b217fc05fc0bab0449044b0104d092a8daf436c0dce8240a3c5c1e3e1236

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 14649 18744 == pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 80 ||| pos 88 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 80 ||| pos 88 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 14649 18744 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (15, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 15 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b64 b68 b72 b80 b88 b96 b103 b106 b107 b117 b121 b124
