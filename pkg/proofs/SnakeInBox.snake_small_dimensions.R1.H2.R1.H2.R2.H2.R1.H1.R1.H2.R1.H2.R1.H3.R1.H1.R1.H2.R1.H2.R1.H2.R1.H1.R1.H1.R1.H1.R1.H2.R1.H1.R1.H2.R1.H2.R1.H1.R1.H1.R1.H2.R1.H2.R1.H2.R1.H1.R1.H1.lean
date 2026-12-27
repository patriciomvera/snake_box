import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 4496334851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 118480929112868742923075716)) (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 112710479093893) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 113810124955783) (.fork (leaf 120294539230241169366663302) (leaf 1187857)))))) (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 122109329903209914249134212))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (leaf 100615985488007))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 26) (leaf 154))) (.fork (.fork (leaf 2080612379) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 10671579275) (leaf 12550660251))) (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 121506840682651)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186381)) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 86441664369572614550765582) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 100616656707719) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128104447402149) (.fork (leaf 101716168319113) (leaf 128105521160357))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 33538124898317) (leaf 33538124849165)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 25841409253391) (leaf 34637770743823)) (.fork (leaf 34637770711055) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 1450033) (leaf 35737416622097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751766697) (leaf 132504104607917))) (.fork (.fork (leaf 132504104607913) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 64325524299827) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 1531963)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 8657575999)))) (.fork (.fork (leaf 8657575997) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 1630279) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 57729259987013) (leaf 48933703852101))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 119310502125765)) (.fork (leaf 119310502125705) (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 120410416455883) (leaf 113813212455051))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 121509793849541) (.fork (leaf 121509793849485) (leaf 121509793800333)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 131405532717199))))) (.fork (.fork (.fork (leaf 131406606491847) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 101553901350691461298487368)) (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 132506252353743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (leaf 132506252353737))) (.fork (.fork (leaf 64327135158341) (leaf 64327672045637)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (leaf 66526426882121))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 136904298930377)) (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397276985583665217688) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 138003542139035) (leaf 138003676356763))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418591)) (.fork (leaf 105785658228184424664121374) (leaf 140202833862863))) (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699514015) (.fork (leaf 123710025212121) (leaf 123710025212065)))))) (.fork (.fork (.fork (.fork (leaf 123710025179297) (leaf 123709890961569)) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969867424))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (leaf 15369789603))) (.fork (.fork (leaf 16309346531) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 127008828350631)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))))) (.fork (.fork (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567723)) (.fork (leaf 138004750229731) (.fork (leaf 110016824881924623630630988) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 140203907735759)))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 141303419363561)) (.fork (leaf 132507192074417) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205941) (leaf 139104664461493)) (.fork (leaf 151125025727869210456654004) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162455) (leaf 113039213253971786519593014)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)) (.fork (leaf 136905775554745) (leaf 136905775456441))) (.fork (.fork (leaf 136905775325369) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (leaf 8523849851))) (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607285))))) (.fork (.fork (.fork (leaf 70926889607277) (leaf 70926889607261)) (.fork (leaf 68727732084845) (leaf 68727732019293))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825007) (leaf 69827243729007))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4276487) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4227353) (leaf 4260121))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4292907)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4227409) (leaf 4260177)))) (.fork (.fork (leaf 4292945) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227421) (leaf 4243805))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4211047) (leaf 4227433))) (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (leaf 4227445))) (.fork (.fork (leaf 4243829) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292991) (leaf 4407683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4530727) (leaf 4563499)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779))) (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4407731)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (leaf 4424129)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (leaf 4407755))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4440541)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4473317) (leaf 4407791))) (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (leaf 4522491))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (leaf 1138755))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))))) (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 745483) (leaf 1794059))) (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (leaf 1204259))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))))) (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (leaf 1990675))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (leaf 1335363))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))))) (.fork (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 942115))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096)))))) (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (leaf 11275165736))) (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 14698250284))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (leaf 131952938975276))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 112162266251316))) (.fork (.fork (leaf 113261777895476) (leaf 12080341044)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))))) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 16107044923) (leaf 16107659376)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (leaf 1990843))) (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))))) (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (.fork (leaf 113263388508236) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (leaf 136353267253326))) (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176)))))) (.fork (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (.fork (leaf 136354475212896) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f7186448ddc61a1a277195608edc613b62b7186ed8cdc617b6237184158f5c618562d7187158d5c63f9625718b5d8e5c610f62971847d8c5c616f621718b758f9c61a822e719ce88d9c660e226718f7c8e9c62ff22a718be28c9c6184a227196388f1c63dda08029638c5d3468e30a431238c5b8c70e30b231438c2eb410c530719cd885d3240e30c011fd8c5d345f631fab1bd8c31ac4f63082b1dd8c38ac57630ceb19d8c276c47630a2b1ed8c25345b630d411ad8c2c944b6339d11cd8c7eb4113129b186008c6c61ce221b19e988fac671622eb195608dac6191226b18fd58eac610d62ab186358cac6105622b186158f2c61c562cb186758d2c619b624b185158ecc271630c011458c276c61630bdb1058c20ac7e630e2b1798c7f2c6e6308db1398c5bac76630e991598c3264666339d11198c37041a813d3187388b4c62e9a35318f7c894c62ff2393185928a4c62f8a31318612884c6129a3e3184ed8b8c61bb6363185ed898c610563a3186158a8c61c5632318fe5888c63f563c31846d8b0c62d763431843d890c611f6383186b58a0c616f630318b75880c619123fd186868bf46185a37d1860089f462e9a3bd185218af4643a233d186a088f4673a23dd1854c8b74618da35d18431897466e220b229ce8c300453a308a118e8c2a8413a921d186008fb4610d22ed18b88895026da30c011368c238466813ad186008ab461ce232d1852188b463f223cd198f08b346558234d194f089346588238d191088a346133a30d1851e883461a763f518b9d8bd4610563751871589d4615563b518fd58ad461a36335186cd88d462d763d51843d8b54611f635518b95895462dd63951842d8a5462f76315191c888546149a3e5184a68b9462fea3651848689946104a3a5185928a946191232518591889462dc63c51874c8b1461932345184688914619a2385184c08a1463f0230518bbc8814615c23f9193c88be462e2a379185ca833524f23174d1dc8c5fb45723080319c8c31b41085239186008f6461ce22d918ba68d646148625918fc88e6464e22299187268c6462fea219184868fa4619122e9185918da46130226918fc08ea462f222a9184ea8ca46712222918ff28f2462fda2c919e888d2462dc624918be283a6271230cf51448c279461230b151048c3a647e231ef91788c5f146e2308030b7149c4618023b1185928ac461d323311864c88c461b823d1186008b4461ce235118fc8894466c223911854a8a446191231118fc0884462f223e1185708b846162a09d49b08c30044c231f911d08c335454231ed51908c26842f21221186008f0461ce22c1185218d04612d2241197708e0462fea281184068c0462dce2011866a8ff863daa2fe184d08df8677c233c093f0c2d841b3d3be186008af861a7633e1859d88f8610563de186158b7863f9635e186ad897861a8239e18fb28215253c33bc1046d4c7862fb621e184958fb863e7633c09770c267479c136e18be889b863f7a3ae186388ab862e0632e185a988b8613260cca9e70c300459c30e711a70c28f449c30d3b1c70c2cec51c3173b1870c7cec41c3082b1fb0c30ac5ec30e2b1bb0c24ac4ec30aab1db0c7dac56c30d9b19b0c236c46c3087b1eb0c23ec5ac323c11ab0c32ac4ac30e1b1cb0c226c52c30d5b18b0c30ec42c30cbb1f30c5bac5cc3085b1b30c3a6c4cc317db1d30c7d4454c30cd11930c2b9c44c309811e30c7e0458c30bf11a30cbe8448c3174d1c30c7e4450c317911830c275440c31fed0ff24fe862e260db297d0c290c6f4317ff13d0ccc847743094d15d0c29346743082511d0c38947b430b2516d0c24346b430b2312d0c318c734316e314d0c5df463430b6510d0c5c547d430c951750c23946d4317a11350c346475430e6d1550c2ee465430a751150c2df479430ca71650c5ff4694317d11250c3a9c71430c711450c32c461430a531050c344c7e4317b31790c7fcc6e43090b1390c2de4764317b51590c351415193321852188c863f223d218bc88b48613aa352184f289486162a3921868a8a48617d231218f7c8848613323e2185d48b8863f52362186488988612aa3a2186268a886121a32218591888861c8a3c21866282a92584308691a10c326448433cc107364e0862e9a28218f6a8c08619aa202185c88ff062fda1fe497e0c7b546f830cd513e0c2e443fc93bc184158af061a7633c184ce828f247830e711ee0c7eac5b830c891ae0c26744b8316c91ce0c343453830a3d18e0c393443831f3b1f60c24ac2fb52ec18fd58db06105626c1869d830f275830e8d05914ab062d9232c186868393245831fe50b6a4f3062ff230c09660c3004698309991260c2a9471831ec11460c313412a930c186fc82df2418317b11fa0c344c14a52f4186f187b0a6e830c0113a0c326476830e9915a0c370466831f6106a048d06190616f49ea0c5fe42de92d41868985eca6a830a7d0b7a495061532394184e08252252830c0118a0c5d3442831f911f20c7f245c8308291b20c36044c8308411d20c2b8415312a41848682c8a64830ba91120c29b478830c9104aa4b1061802344187388910610223841850887b5250830e711820c7ffc40831f871fc0c2d9c19112f8187388de063e5e278186238ee063ece0c8895c0c267467030e9d05db48e0610023d8185ff8b606186e3581870f832024b0316dd06774e60666023c0094c0c2ffc63031fff10c0c38e47d0309391740c33dc6d0316b71340c3964750308591540c34a42eb93281853d8a402450308011e40c29c4590317ff1a40c275c49030aaf1c40c2fbc5103093f17804c206136a208185da8fc0612c60a8c9780c27c46e030c811380c234c760308930f894ac0615fa082c9980c34ec46031f3b1e80c20ac5a03092b1a80c7eac4a03087b1c80c5f6c52030e711880c290c4203094d1f00c35345c03090d1b00c34344c030b231d00c363419112a018fe58c80610562201869d8f006133a0e3c9600c200468030a711200c244c700317531400c320460031fcf1000c5bbc13e1) (ReplayFast.packedGroup 6 0x34798600891e65c72387998b48a1e6133a3079851e881e61a763fb9859d8bee62e7637b98f9d89ee610563bb986158aee61c5633b9849588ee63f963db985558b6e62d7635b98ff5896e61c3639b9861d8a6e6197631b98b75886e62f763eb9874d8bae61a8236b9933489ae613323ab985528aae62f4232b99b6888ae63d823cb984e08b2e6178234b98626892e6125e38b98bac8a2e6177230b98736882e62eea3f39857b8bce6111e37398b5e89ce616fa3b3984428ace62fa233398fc188ce618e23d3985298b4e61ca635398689894e62e2639398b598a4e61b6631398f5c884e616723e39853c8300a5c73099d1b1cc28f44c730c991d1cc5cec54730e2b0b754c8e61c9a223985268f0e6164a2c3984ce8e0e2687309910f90490e67f420e529c1cc28f450730d3b181cc2cec4073173b1fecc7cec5fb3082b1becc30ac4fb30e2b1decc24ac57b31fcb19ecc32ac47b30d5b1eecc5cac5bb316eb1aecc3a6c53b125d9874c8e7661b820c9894ecc5d3463b31f9110eccbb647db3086919204bb663f2236d9864c89b6613323ad998b48ab666da232d9857088b663eca2cc09e6cc300459b30bff1a6cceb4449b31ec71c6cc305c51b30abf186cc9a2441b324691faccc5a45eb32ae91bacc98644eb30d411daccf86456b3266919acc21a446b31f651eacc85645ab31ef91aacc2c944ab30e4d1cacc276c52b3082b18acc7dac17d1215987388f9665e322e599bcc8d96648b2265986448e96655822a5984ed8c96617b6225984158f1661c562c5986cd8d1662dd62f98922cc7eac70b3086b142cc20ac60b30c2b102cc33ac7f330b9b17ccc95a413313799860089e661ce23b998ba68ae6617fe3399840e88e662f3a3d9985d68b666173a3599842f896663dfe39999a0c8a666191231998fd58866610d63e9984158ba6618563699850d89a6612b63a9984ed8aa6619f6329984aa88a661c9a3c9985268b2662f8234998412892661c4a38998fda8a2662dc63099863c8826616c23f198bbe8dfc25e330e711b8ccc8644e332b19160c4ec6618560d5a958cc290c66331fab118cc39ac7a33082b168cc34ac6a3309db128cc35ec7233097b148cc393462330b23108cc38945c913e1987388b86615563619994483aaa4c330e711d0cc7f2c54332ee905154c8661ce222198fb28f06640322c1986448d066558224198b888e0661bb6281986158c0661ab60954900cc30047fd31fab17f4c20ac6fd30ceb13f4c256c77d3368904cc4afa6148633e98fd588fa61cd63de984158b7a61a5635e984ed897a61af639e984bd8a7a61c9a31e98591887a61c4a3ee9853e8218a5dd3082b1b74c38ac4dd309db1d74c31ac69112ae986008cba61ce222e986868f3a6121a2ce986448d3a63f5624e984358e3a618d628e984158c3a6185620e987158fda619d62f69841d8dda61176276987558eda617362b6985158cda64cd2236986a08f5a610d22d699cb48d5a66cd2256984708a5a272d3179d14b4c7e445cd131698600885a617423e698750827525cd31fe51c784d9a664d209989334c5d3474d31f911534c7fb471e1326986fc889a62ff23c69848c8b1a616fa34698fb2839b248d30c011c34c39c450d30a431834c872440d329b11fd4cd4a45f530d0d1bd4c24344f530c891dd4c7eac5753086b19d4c31ac47530e6b1ed4c20ac5b530c2b1ad4c38ac4b530d2b1cd4c33ac53531f9b18d4c2b6c4353083b1f54c22ec5d531ebb1b54c33ec4d530a2b1d54c25ec55530b231954c82a445530d411e54c92a459530a991a54c3084584124a986008e2a611c228a986e08c2a67a820c989054ce7447e530e991794c7be46e5317f91394c5f14765316e31594c200c665317e51194c5bd47a530cd51694c2e543e2935298600894a61ce2392991148a4a6191231298fd5884a618d63e2984158b8a61c5636298675898a613b63a2985158a8a61c9a322985928ecc2445316c91e14cab04585309db1a14c376c48530bdb1c14ce2c45053082b1814c30ac40530e2b1fe4c7be45f9317f91be4c5f144f930c251de4c7f2c579316bb19e4c21ec479308fb1ee4c35ac5b930b7b1ae4c5bac4b930c011ce4c5d3453930a4318e4c30b457a121c986008fb262e9a2ec9840e8db26491226c993248eb261a1a2ac995608cb2613b622c986ed8f32617b62cc984158d326185624c987158e3263f9628c98b5d8c32610f620c9847d8fd261ab62f4985bd8dd262dd6274996a48ed263f5a2b4994c48cd26113223499ce8835027a930a5306384b526148635498f7c895262ff239498be28a526184a31499b24885262dc63e4985918b92650e2174c9b24cf1c42e99264987388e92619122a498fd58c92610562249856d8b12278930b61042f4b1262f3a344985ce85bd248930c431c24c244c50931f131824c344c409308931fc4c2d2c5f131ecb1bc4c5c0c4f1309bd0f614ee2614a62b8984a98ce261a26238984498f62612262d8986298d6264702258986888214273130cb104384a626180231898ba6886263f5a3e898bd68ba26113236898f60825524d130e711d44c236c55130cdb1944c20ac45130c2b1e44c276c5913086b1a44cab041911248986008e2261ce228898ba68c2261486208985ff8fc2651e22f0992f88dc264fe2270986448ec263f562b0984358cc261cd6230984158f42618562d0986958d42619d62509850d8e42613b62909867d8c42612f6210985268f826129a2e0984868d826104a260987128e82616462a098b718c8262efa22098bce8f0263f5a2c0985ce8d026175a2409842f8e026113228098f7f8c02616c22009847a8ffc613822ff1863c8dfc66dc2084e93f8c5d3477e30d0d15f8cab0467e3171111f8c376c7be30c2b16f8c356c6be317ad04aa497c6180239f187388a7c6164a31f18612887c6129a3ef184ed8bbc61bb636f1841589bc618563af18fd58abc61ad632f186ad88bc619123cf186868b3c62e2234f184a4893c6104209549c78c5e4413a928f186008c3c61ce220f18ba68fdc640e2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc889a9ac21841901253594208e4d6161a0b22949ac36441bb131359c8a884d61d363e3584958b8d63e760e3c9b1ac32244c6b0d0d06a64e8d610f62a358415834ea646b1feb111ac30ac16753c35863b8b0d62e3a0d9e9a1ac36dc486b171d0bb74e0d611c60a3c941ac38ac10b5303586158376a406b08011feac2d345fab0ead1beac22a44fab082d1deac320457ab1f6d19eac35b447ab099105ec4f756169a2dd5850e8d7561a3a082c92eac200473ab0a7114eac310c63ab1fff10eac2c2c7dab1f0b176ac344c6dab0893136ac25cc75ab0df3156ac7b2c65ab3d95116ac27d479ab0bf5166ac21dc69ab1735126ac22d471ab171d146ac347461ab0cc106b248356754a1eca9faac2c2c5eab088b1baac344c4eab0a931daac26cc56ab1eb319aac2ce42d712355868982c2a7aab17b316aac344c1365355585a689556183a3955848e820b252ab080118aac29c442ab0c431f2ac5d145cab16c51b2ac7d144cab3b851d2ac27c454ab1ec3192ac264444ab0cd91e2ac283458ab0b111a2ac320448ab08591c2ac23042f11285585388c1561886205586e28fe561d0a2f9584c28de5613e227958f618ee561b222b9587318ce5610a223958bcc837627b2b306506214b6561056087a9acac20044b2b0b4d1ccac3074532b091d18cac3184432b09611f4ac20b45d2b0c811b4ac322c4d2b099307494ea561a760e3c954ac5cec652b16f5114ac38ac2db53c95864883152592b24951b724d2561b220850924ac5bac712b0e2b144ac5cec1c7930958738882563f563f1586448bc561a1a3715871e89c566fca08549d8ac3204562b091104f84cc567bca0c00918acf08416453d1584008b45614e2351586f08945617c208509c8ac39c4522b0a43188ac2414422b0d0505524f8561ce22e1585218d856191226158fd58e8561cd62a1584158c8561a56221584ed8f0561a762c1584bd8d0561c9a241584868e056164628158bee8c0563dba1fb6900ac24347fcb0e3d17f2c39546fcb3b19059d49f961b223be586408af9615ca33e5855887c8247cb0d9104f84f79613322de5874c8d7962f5222e492f2c200473cb0a7114f2c254463cb0d5110f2c5d447dcb0bb51772c2854196936e5860089b962e9a3ae584148ab96112e32e5849c8326245cb09e906a04f3961afa08629672c266469cb3c85064c49396112e38e5849c8a50251cb0a431872c7eac41cb0e6b1fb2c20ac5ecb0d2b1bb2c276c4ecb097b1db2c393456cb081305914cd961886236584898f5963e262d6591528d5961a26256584498e59611fa2a6494b2c39c462cb0ceb10b2c5bac7ccb082b1732c38ac6ccb1fab1332c2f6c69113a6586948386254cb0b4b1932c7b2c44cb1ec31e32c378c7d492c6585bc8d1961af224658f628e1961a7228658fde82c0a60cb09e317a048196132227a49fd2c2d345f4b1f0b1bd2c7d2c5d4927a585ff8ee961a662ba585598ce9614962f2491d2c2a2c15d93da584008b696169a35a58f8989696146639a58f858a696190231a5870c886963e52082c9f52c26f411052ea5995285c0a6d4b0c2b1352c5dac19913aa584168aa9611261f0a9952c2ef4105922a584898f29648922ca586898d29613c624a585a587c0a714b090d1452c3934614b08551052cec641bb53f258b8e828625e4b3b851b92c36644e4b16d91d92c2764564b1f45066e4cc9614862325843d8f49611f62c849692c5c4c1a1535258600894962f42392584708a4961782312593e28849614863e2598f08b896147a3625872689896129a3a25869d8a896167632258b9d88896121a3c2584158b0961856342587158909610f63825847d8a096187630258b6d8809616463fc585628bf162dc637c591a0839b24f8b0bff1de2c5b1c578b0c3719e2c5ebc478b0e1f1ee2c32fc5b8b085f1ae2c5dd4728925c58f908e7161a260b9294e2c30ac3fd531c584008871614e23ec585a68bb16188636c59ec289b16770a3ac584388ab1618e232c5844988b1616423cc584e88b31611e634c58f85893163e9638c584f88a316105a30c5866988316183a3f4584c98bd16122a374584e589d16166a3b458b818ad16110633458fbe8bd02468b08011ea2c32045a8b09131aa2c344c4a8b0a5317424e5161002294597428c51614a6214586898f91612262e4585c98d9161902264584c88e91615ca3c449522c2534648b2c450fc148916488a0e6c9e22c22c43e412c4585ed8d1161c5617ba9222c290c708b083b1422c30ec608b082b1022c30ac7f0b087b17c2c2eec6f0b0b2313c2c5ff417053b8585388ae1618a63385846988612470b0b1104f84f61614e22d8585298d61612a6258586898e616112629858ba98c61618a6218584f88fa16162208509742c20046d0b0a711342c31c4750b08711542c2744650b0bd11142c22c45e013c85865083502590b16e305914d2161802248587388e2161486288585ff8c21679b220858ffc8fc16120a2f0586828dc16160a27058b828ec16110e2b0586d38cc162f4e23058fcb8f4163f5e2d0585378d4163fe2250585e18e4163f86290598f08c41653c22105991c8f81666f22e058f7c8d8161bf226058bfc8e816164a2a0586a78c816111e220586b78f016129a2c058be88d0163f7a24058fba8e0166ef228059d7c8c016133a2005851e8ffe66bf22ff9869d8dfe6167627f998b48efe610562bf986158cfe63f9623f9861d8f7e619762df99634835026bf30a3d12fcc34ec73f3173b14fcc20ac63f30e2b10fcc7f2c7df316eb177cc5b6c6df30a99137ccdb442de93af985148abe63e3232f986dc88be6147a3cf984428b3e61a7634f9859d893e615ee38f984158a3e6185630f98555883e63fd63f798bac8bde62f2a36109bbcc36cc4ef317131dbcc394c56f30cb10bd84cde668f223799b3c8f5e6133a2d7986008d5e6147a2579869d8e5e62e76297984158c5e61c5621798fe58f9e62dd62e79999883a626cf30c01133ccc5a474f30b19153cc28f464f30d3b113cc20ac78f31fcb163cc21a41a81) (ReplayFast.packedGroup 6 0x94d10eec35347dbb1f83176ec7d8c6dbb0b23136ec29ec75bb0e2b1b3a4ab76148632dd843d88b7616463cdd960685f7259bb0a431a6ec9d7449bb094d1c6ec353451bb0ba3186ec210c41bb0dbb1faec20ac5ebb1fab1baec38ec5e59275d85ed8ed761c562b5d8bdd8cd7614fa084291aec20047abb0a7116aec310c6abb2c2d12aecf8b472bb089314aec314c62bb0ab310aec39cc7cbb1ecb172ecf6546cbb0e3d132ec8e7474bb171d152ecd67464bb1723112ec7b0c78bb1f45162ec371468bb0e85122ec27c470bb0d91142ec214460bb0d11102ec5e647f3b1f9917cec5b646f3b0e1913cec2da4773b083315cec3204673b0d13048948e763ffe3d9d871c8b676679a0df69acec310c4b3b0a431ccec7ffc533b0e3d18cec38e4433b0df71f4ecb0b45d3b3e2d1b4ec224c4d3b0bd31d4ec39cc553b1ecb194ecf654453b095f1e4ecb474593b0b231a4ec318c493b1edd1c4ec3a34513b1ec3184ec2534413b09851f8ec276c5e3b0dc51b8ec20ac4e3b17451d8ec396c563b08db198ecee14463b09951e8ec2a443da92d1d85388d47610f6251d84bd8e4761056291d86958c47613b6211d87358f876129a2e1d84468d876131a261d94208e87615122a1d84f88c8762e8a221d86c88f0762e621748960ec24e41c79341d8400890761616381d8f858a0761916301d86898807611263fed84c98bfb614a637ed874989fb610e23bed86408afb61c4233ed86988ee1247db1fff1ef6c25b45bdb206d1af6c5c8c4bdb366d1cf6ccad453db0df718f6c20e443db1fff1f76cb6b45ddb1fff1b76c93b44ddb1edf1d76cbab455db0dbb1976c5eec45db082b1e76c38ac59db1fab1a76c2f6c58d924ed86b08e3b6679a28ed8b8e8c3b611ea20ed86218fdb6599a2f6d98668ddb61126276d86298edb615662b6d87398cdb63d96236d9eca8f5b63d862d6d8fa28d5b650aa256d8f818e5b61696296d84658c5b61a26216d85498f9b616162e6d87198f4b26cdb1fff1336c34ec74db1f3b1536c20ac64db092b1136c7eac78db17db1636c253468db0d4d1236c2c3470db28411436c263412bd306d9a2285cea40db0a431fd6c7ffc5f5b39ad1bd6c34ec4f5b1f3b1dd6c20ac575b092b19d6c21ec475b17db1ed6ca6b416452dad8bdb8d6b6127225ad90d6828f2735b21ad0bee4a6b6129a31ad87468257a435b1fff1f56c5b7412bd2ead8ba68dab6148626ad8fc18eab610862aad85fe8cab61bda22ad8bee8f2b61a762cad8f9d8d2b6105624ad84958e2b610f628ad8bed8c2b6164620ad85d1835327e5b097d04214bcb61486372d84e189cb6161a3b2d94208acb6781a17dc9996c301c465b0e3914964f4b6169a2d2d870c8d4b61432252d86948e4b62ed2082c9496c2d94625b0e3d1096cdf9414a93e2d84008b8b63e26362d8519898b63e163a2d96668a8b67baa322d870c888b614323c2d84948af32585b08011a16c5d4c485b08d31c16cc334505b3b4d1816c344c405b08931fe6c28745f9b09291be6c20cc4f9b1f131de6c2864579b0ce906404cf367b9a23cd84498a7327b9b0a3316e6c7c2c6b9b2ccd12e6cf754739b1769050c4a73618a631cd84698873613e63ecd90a68bb361b2236cd862989b361ce63acd84f98ab363d9632cd9dc288b367b2a3ccd8ba28de32599b0b4d1a66c28cc499b1f0b1c66cf754519b3a6504164c336169a20cd84698fd36769a2f4d84498dd361a52274d8f85820b2769b175315a6c234c669b0d1311a6c224c7a9b083316a6c7c2c6a9b3dd5070c495361c52394d8b5c8a5361032314d86b482ce2429b0a711f26c2ffc5c9b17ff1b26c7ffc4c9b09f11d26c2c4459e92a4d85918c9363dba08d69126c344c10653c4d840a85c52589b39f505214d1363dba244d85918e13610f6284d9b9a8c1361056204d84c68fe3613b6094c97c6c26841991378d853889e3617fe3b8d8bff8ae363ffe338d86e288e361d0a3d8d9b7a827c25b1b0d491dc24d6361bfe258d8b8e8297a731b0c0714c6c2e147369318d91c283962431b08910bac4fa3610022e8d85388da361886268d85ff8ea363ffe2a8d90468ca3610a2228d84ac8f2361b222c8d84c88d2362eba248d87518e23613e2288d86408c236106217889046c20047e1b0a711786c2c446e1b0d111386c9f9413e13b0d84008ac361cc235349986c3a34461b1edd1e86c884447212d0d8ba68d4361486250d9dda8e436185a290d8bee8c436581a210d85918f83610f62e0d863d8d8366e6a260d84158e83618562a0d84ed8c8361276220d84a68f036131a09dc9606c290c681b08e31206c5d8c5489380d84868a0361c7a300d859d8803618563ff586558bfd61ab637f585bd89fd62e9a3bf58fc88afd610d233f5863688fd614da3df585d48b7d610c635f584aa897d6148a0c909cfac253453eb0d4d18fac263443eb0e8d1f7ac24345deb373505914dbd61baa26f586c88314275eb0bff157ac5ffc65eb1fff117ac7e4c79eb16f3167ac375414a134f58715893d618d638f585ed8ca0251eb171306194c3d6100220f585a68fdd61c3a2f75858e8ddd62ec2277584168edd616162b7586458cdd61a26237584c98f5d63f262d7584198d5d61666257587498e5d61032297585b48c5d61902217586888f9d610a22e75846c821626ceb174d133ac290c74eb085b153ac5eec64eb0843113ac7e0c78eb0ba3163ac7d8c68eb0b23123ac31ec70eb0c2b143ac24ec60eb17dd103ac37b47f6b09dd17dac21b46f6b08d50b8a49ed63eba29349ddac5cec576b330119dac38ac476b17bb165a4f6d617fe2db58fd78d6d615ee25b5871c8c4d2736b0c0114dac39c4636b0bff10dac7f847d6b0c11175ac7b1c6d6b0c07135ac38e4756b0e3d155acc8d42eb132b5871c838f2456b3e350bed4f2d62eca1714965ac5d34696b0a43125ac22f4716b084306ff4a2d62e9a30b58521882d616ba17dc9f9ac38e415ed2f358415836ea6e6b0e71139ac21ec766b097b159ac20ac666b0d2b119ac276c7a6b0e6b1b1a4b4d61a1a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x295385498c54e1326215385858f94e15962e5387198d94e199626539eca8e94e14322a538f818c94e1106225384768ca9278a72e851629c5cc410e1345385298914e62da0d529c29c2a4c50a70e33050c4c14e7b2a1f029029c2d347f270b4b17c9c232c6f270d1313c9c2a4c77270b0b15c9c38cc5199339385a688e4e18863d9384198b64e1c66359386898964e1526399385858a64e1596319384658864e105a3e939eca8ba4e3d8636938f5e8220a4d2708931d49c220c55271ecb1eca4ca4e4cc60e4c9149c2e1415493c9391be8b24e62fa34938fff8924e103a389390a18a24e133a30939f8985eda4127082b19924fc4e3ffe2f13854e8dc4e3dbe271385218ec4e3ffe2b13861c8cc4e43c6231387128f44e3e4a2d139cbe8d44e3f56251385358e44e1cd6291384158c44e1256211386958f84e2fd62e13869d8d84e1af6261385f58e84e12f62a1384af8c84e5826221385918f04e3dba0c3c9609c30f46827174d1209c7ffc70270b991409c7eb460272e491009c35647fc70c0d17f1c37dc6fc73e2d13f1c940c77c7089315f1c5d1467c70d9111f1c314c7bc70ab316f1c39cc6bc71ecb12f1c9ed473c7085114f1cf65463c7179906e24878e3ffe3ee39a218bb8e5d8636e384af89b8e1ce23ae385218ab8e3ffe32e3935188b8e131a3ce387468b38e72c634e385918938e10f638e3873d8a38e12f630e384158838e12563f6386958bd8e2fd6376384ed89d8e17d63b6387358ad8e1a9a3363942088d8e14923d6387248b58e173235638bac8958e7b7a0df69cb1ce68c52c7326318b1c20ac42c71fab1f31c21ec5cc72b831b31c35344cc70ddb1d31c30ac54c70b7b17244c98e2e9a22638fff8f18e2fd62c6384ed8d18e1a9a246385868e18e5082286385358c18e1cd6206384958fe8e1a562fa385f58de8e12f627a38fd68ee8e17322ba386ac8ce8e1bee23a39f168f68e72da2da384498d68e3d9625a39eca88d0a73470a4314d1c7e8c63470a4510d1c35347d4728411751c276c6d47082b0fd549a8e14e23aa385218aa8e17fe32a38fff88a8e129a3ca384ed8b28e1bb634a38fed8928e105638a386158a28e1a5630a38fd58828e1bd63f23860d8bc8e10f637238ff589c8e1c363b2385bd8ac8e133633238f9688c8e187a3d238f6e8b48e164635238b918948e504639238f828a48e188a31238fc28848e148a3e2386fb8b88e1d1e362394208988e585a3a239f168a88e1c52322386a48888e11263c2384f88b08e3e6634238fc58908e162238238bae8256250470aa51811c9f0c4047257d17244ff0e2e9a2fc38b768df0e13da0cd493e1c5d3477871fff15e1c3524678708c511e1c2e647b871f3916e1c7eb46b870bad12e1cb92473870d5914e1c5ee463870c0d10e1c37dc7d872d8307474bb0e3ffe36c3871c89b0e17ba3ac386fb8ab0e7c5a32c384af88b0e11263cc38f658b30e7b2a34c39ede8930e72da38c391a18a30e129a30c384ed8830e10563f4385558bd0e1cb63743846d89d0e132a3b438f6a8ad0e6c22334385488b63246870c431ea1c290c5a870e8d1aa1c2c8c4a8717231ca1c39d452871ec318a1c23f43e0521438fff8f90e1a4a2e4385928d90e184a264395218e90e153a1ede9521c7ffc64873c431121c26742f6d3c43861c8ce0a5887091306404d10e3ffe2443869d8e10e3e76284384158c10e125620438fd58fe0e10f62f838bed8de0e129a278386a68ee0e12be2b839fde8290a6707174d11c1c7eb47b070bad17414b60e14e2358396168960e7c5a398384428a60e13e2318384498860e16223e8386188980a5d070a431b41c7ffc4d0708f51d41caaf455070c3d1941c7d7445072afd1e41c5c8c59073a031a41c303449070b0d1c41cc20c5107082b1e014c20e3ffe20838fd58fc0e1bd62f0394208dc0e1a92270392818ec0e1bee2b0384af8cc0e131a230385cc8f40e129a2d0386ac8d40e538a0dda9281c29c472072c2d1481cf8b4620709f11081c224c7c0709d11701c3a146c070b111301c7b4c2f113a0386a68a80e10c6320386ed8880e18560b7a9e01c310c58071fff1a01c5fac480709db1c01c253450070d4d1801c22344007357d1ffec29ac5ffb33651bfec24ac4ffb0beb1dfec2e6457fb0d5919fec37dc47fb2c2d1efecf8b45bfb08931afec314c4bfb1ed31cfec7ccc53fb0ab318fec39cc43fb1ecb1f7ec5f2c5dfb29551b7ec7b0c4dfb3d951d7eca15416c52afd85218cbf63ffe22fd84af8f3f63dba2cfd85918d3f610f624fd873d8e3f67b7a28fd84158c3f6125620fd86fb8fdf62fd62f7d85f58cdf26efb082b13bec30ac76fb0deb15bec7fac66fb0b9906ac48df63ffe3d7d854f8b5f61d3a317c9abec7ffc48d9257d85868a10272fb0ac914bec5b245081317d953e885f615923e7d8b648b9f63e4a367d9420899f63f563a7d84158ea5254fb2ebd193ec34946f79227d85298f1f616a62c7d86898d1f61326247d85658e1f61996287d9eca8220a60fb0be506a0481f611660bd89fdec26345f7b0e8d129a4def63ffe27bd95de8eef64cda0e3c95decc6f41c7933bd8bba88ef62fa20c709edecb0b45b7b3e2d1adecb4744b7b089305e94e6f67b2a0dc494dec344c3fe531bd8521886f63ffe37ac9f5ec2d84153d2ebd85218daf63ffe26bd91f68eaf6797a2abd869d8caf63e7622bd9b368eeb2797b1fff165ecb074697b17b7125ec30e4717b32b5145ec37dc617b0d61105ec8d747e7b1edf179ecb3746e7b2ddd139ecccf4153d3b3d870e8acf6163a082c999ec290c467b2d3d1e9ec20ac65b92d3d85a68d4f61486253d8fff8e4f613b6293d86dd8c4f6129a213d8fc18f8f610862e3d8bbe8d8f63ec6263d8b5e8e8f616462a3d8bee8c8f618f6223d8fae8f0f618562c3d8f5d8d0f61806243d8f968e0f612fa283d853c8c0f61d1e203d84428ff761c522fdd987a8df767eaa27dd870c8ef76105a2bdd84198cf762ed223dd86728f7761a2623a496eec290c6bbb2add12eec20ac73bb09db14eec36ec63bb) (ReplayFast.packedGroup 6 0x2d9b851a8d66e5356259b9c4d8e66e14be299b98d58c66e6da2219b84708fa6e3f962e9b84158da6e1356269b850d8ea6e3e362a9b84ed8ca6e1a76229b86a68f26e656a2c9b87248d26e1c8a249b8718821e271370c01144dc39c461371f91104dc30547e373fab178dc85ac6e370c99138dc328476372e1b158dc20ac66370b2b118dc286c7a371f1b168dc276c6a370d3b128dc3534723732b5148dc392462370e45108dc21e47c3709c105704b86e1802361b87388986e3f963a1b8bd58a86e3f56321b8fb58886e1a363c1b872d8b06e1a82341b85a08906e3d82381b85e08a06e73d6301b841c8806e1a1e3feb84228bfae656a37eb864489fae16763beb8f9d8afae185633eb849588fae1ab63deb8bed8b7ae14aa35eb84a6897ae131a0d949cf5c39c453d70a3f18f5c95ac43d70dff1f75c23d45dd72ceb1b75c21144dd732b51d75c322455d71f3b1975c263445d7092b1e75c5f6c12992ceb86878d3ae100224eb85f48e3ae11f228eb84988c3ae10e220eb85298fdae12a62f6b86898ddae1126276b84898edae15962b6b87398cdae1902236b9eca8f5ae13222d6b86e28d5ae2e8a3d8492b5ca91472d7098d14b5c26c462d708f905f4485ae18023e6b87388b9ae15d6366b8b75899ae18563a6b87158a9ae1b56326b870d889ae11363c6b85ed8b1ae2e76346b86a6891ae656a386b87248a1ae1c8a306b843c881ae13820e309fd5c39c45f5709991bd5c33ac4f5716eb1dd5c20ac57570e2b19d5c7eac47570bdb1ed5c25345b570d4d1ad5c39244b570c891cd5c2634147d29ab8bd08c6ae492a099890d5c2d8414bd3eab8bff8baae3ffe36ab9a4589aae76963aab8ba38aaae13ce32ab8baf88aae18023cab85218b2ae2ffe34ab9d15892ae3f4638ab92958a2ae17be30ab8bea882ae54023f2b924a8bcae1c7a372b864c89cae16763b2b86508acae1856332b86a088cae1ab63d2b8f608b4ae178209549a95c2f041cd9252b8bff8e4ae1332292b94b989252625717ff1095c5ff47c570acf1715c25d47311362b861a898ae16c20b9e9d15c5ffc54570bdf1915c300444570e711e15c5f5458572a011a15c925448570e3d1c15c3264505709991815c2cec40570ca11fe5c30ac5f970d411be5c356c4f971edb1de5c7b0457970bc119e5cc72c12a923cb8bff8f72e10f62dcb84158d72e1b7625cb84218e72e12fa29cb99de82e3a63970e490f864872e18023ecb95008bb2e492a36cb871e89b2e19323acb84cc8ab2e1a7632cb859d88b2e19423ccb84158b32e185634cb86a08932e1cb638cb86ad8a32e3d8230cb85e08832e1b2a0a549fa5c30d45e972a011ba5c92544e9736d104cc4ed2e14862b4b8fff8cd2e7496234b8fc38f52e146a2d4b91458d52e1c7a254b869d8e52e3e76294b84158c52e1256214b843d8f92e2fb62e4b85918d92e129a264b87468311a74970c011525c39c464971f911125cb22c78970a351625c9254689728951225c3264709709991425c38ac609739811025c32847f17172b17c5c26046f170bf113c5c2b847717228b15c5c38f467170a4311c5c7e447b170d3b16c5c2cec6b171f3b12c5c20ac73170c2b14c5c24ac63170e5b10c5c21ec7d170cab1745c5f6c6d170b231345c32447517094d1545c3a3465170d95149648a2e121a3c8b915a8353259171fff1a394d22e188a248b9bf98e22e7fe6288b86008c22e1ce2208b8fff8fc2e6ce62f0b8fff8dc2e68e6270b86008ec2e2e9a2b0b8fc88cc2e146a230b924a8f42e512a2d0b871e8d42e7302250b864c8e42e1332290b87158c42e1a76210b859d8f82e13022e0b8fc08d82e3fda260b85f68e82e2e562a0b842d8c82e1056220b86158f02e15c22c0b98f08d02e1bd6240b8ff58e02e2e2a280b86a68c02e1732200b8fca82d627fe717ff17f9c7ffc57e537f38bff89fce3ffe3bf398b98afce2e8e33f384f388fce7de6175e9ef9c294c5be70b531af9c344c4be709931cf9c2c2c53e70acb18f9c332c43e7355518294fbce18022ef393b98dbce3fba26f3869d8ebce16762af38b9d8cbce105622f386158f3ce1c562cf38fe58d3ce1bd624f38ff58e3ce2dd628f3864c8c3ce133220f386508fdce1a822f738f608ddce17320b5893b9c290c76e717ff15b9cd5cc66e7082b11b9c21ec7ae70b2316b9c7b7417bd35738bff895ce1a763973871e8a5ce2faa0bde98b9c300442e70e711f39c7ffc5ce73c731b39c7f844ce70c111d39c7e1c54e70a351939c2d6444e73235195a4f1ce3ffe2c7393d98d1ce1abe24738faf8e1ce15be28738bc38c1ce1ace207385ab8fece1a5e2fb38fb78dece7a662ebc93d9c300477670a4315d9c7e4467670a3511d9c92547b6732b516d9ca2546b67398112d9c266473670d3b14d9c7cec63670e2b10d9c26047d671f811759c20ac6d67092b1359c5cac7567179b1559c216c65670ae11159c21ec796717db1659c2c8c6967094d1259c2d9471670e8d1e264a2ce14f630b38715828aa41670ca105f44fcce3efa1ec29799c2314508137338b9187b0a4e670e8504f84ecce3ffe2b3397198ccce3f6a23339e498f4ce3faa095e9699c2b04190135338400894ce169a393385948a4ce2e5231338640884ce19d2082c9f19cecf416992e338fff8d8ce54662633976987b7a74670dbd04414a8ce47a622329919c36b4105922339e298f0ce14a62c3386a98d0ce1a26243385498e0ce1226283385858c0ce1c662033850c8ff4e1c322fd384008df4e169a27d38bb48ef4e16d22bd384168cf4e3e520c8091e9c2d347ba7081d16e9ca74c6ba70b1d12e9c387473a726d304164a74e3ffe31d3854f8874e1c6a3ed3867a8c5f25da723531b69cf7544da70b0b1d69c344c55a70a531e294cb4e15460e589169cf14c79a70b531669cc34c69a709931269c378c71a709bd1469c332c110530d386218834e14a63f5385a98bd4e1a26375384c989d4e15963b5386658ad4e7b2a294299a9c2a4c1c65235385a68f54e78a62d5385298d54e1aa6255385a98e54e1a26)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e178bed8b85e125636178f9d8985e656a3a1786878a85e7b9a321796168885e2ed23c1784498b05e143234178f698905e3e66381787398a05e3d96301784198805e7b2a3fe786898bf9e1b8a37e784898a5524fcf0dbb1df3c5eec57cf082b19f3c38ac47cf1fab1ef3c2f6c44cd2de78fff8d79e11be25e78b6f8deca73cf174d14f3c290c63cf0a3510f3c919c7dcf277b1773c32f46dcf23671373ce39c75cf1f831573c36ec65cf17bb1173c20ac79cf0e2b1673c7eac69cf0bdb1273c899c147d38e786ff8a39e147e30e795b38839e1a763f678f9d8bd9e10563767849589d9e3f563b678bed8899a56cf32b519b3cf59c1a1d236795ed85dda7acf358d16b3cb3346acf205312b3c224c72cf0e7314b3c7b2c62cf282710b3cf6547ccf0b0b1733c37146ccf0d131333c5d1474cf08331533cee1464cf0ad91f924899e1ce23c6786a68b19e129a346787248c21a48cf0e711c33ca2d450cf0d3b1833c7cec40cf082b1fd3c24ac5f4f1fab1bd3c5f6c4f4f0d4d1dd3c2534574f0e4919d3c3224474f098d0fef4f69e1ce22da785218d69e2ffe25a78fff8e69e2fea29a78ffa8c69e1a7e21a785af8fa9e146a2ea7915a839326d4f0c2d0ba649a9e6aaa3aa79eca8aa9e2f7a08829953c290c454f16dd1e53c28f4594f0d3b1a53c20ac494f08db1c53c21ec514f3ac116204c29e10560d1a9053ca7347e4f32b50f934bc9e11622c009b93c20044e4f0b0b1d93c322c564f0d131993c264c464f0a531e93c3a4c5a4f08711a93c22c41901252786678e49e7312292786588c49e14a6212794de836d27c4f0d6104db4b89e1002362786408989e12263a278f898a89e1d26322786898889e11263c2784c98b09e18e6342785a58909e3d96382786458a09e169a302786218809e7baa3fc79eca8bf1e105a37c7844189f1e3e063bc786e28af1e3d7a33c786b187b0a478f09ad070c4f71e1b5a091496e3c294c6b8f345312e3c344c738f0b0b1f194a71e3f7a31c78be88871e18e23ec7921c87ae25d8f1fbd1b63c5f444d8f0cb51d63c31c4558f0bf31963c5c4c1ca522c784008f31e169a2cc78b808d31e138e24c78fe38e31e7a2a28c78fc98c31e18a620c786898fd1e11262f4785858dd1e159627478fa58ed1e105a2b479eea8cd1e7b2a234785de8220a7a8f081916a3c20cc6a8f0e3312a3c344c728f0a9314a3c5d4c628f0d5310a3c21c47c8f0c711723c5cc4450d364786b28991e1c1a17349d23c2da419012a4785298c91e16a6224786898f11e13262c4785858d11e1596244786658e11e7baa30529423c3004608f0a431023c7e447f0f0c4517c3c7e8c6f0f0a4513c3c38f4770f0d3b15c3c2cec670f1f3b11c3c20ac7b0f0c2b16c3c24ac6b0f1fab12c3c396c730f0cab14c3c356c630f17db10c3cb21c7d0f0d951743c80546d0f08551343c7f0419213a878b9d8aa1e506a1f149943c31c4450f09d104f84f21e10560dea9643c39c4690f0a431243c7e8c710f0a451443c3934610f098d06444821e3ffe3f0784a38bc1e15ce370786af89c1e6f763b078b6e8277a560f26fb06234cc1e731a0e069183c7fec7a0f2f3b1b2d4b41e600e35078fff8941e7c0e390785ab8a41e146a310791458841e4df61f569f03c7ffc5c0f22071b03cdfec4c0f0adf1d03c28d4540f228b1903c9bec187d22078fff8f01e1a5e2c07851a8d01e45162407937d85cba700f0dd91403c224c156530078fff8801e18ce3ffb8fb78bfee4b0237ba9bfdc30044ff70e711dfdc7ffc57f73b7b19fdcc3ec47f70e511efdc23445bf70cd11afdc2bec4bf70b671cfdc28d453f721bb18fdca25443f717171f7dc38ac5df7171b1b7dc31d4627526fb85218ebee2dba2afb851e8cbee1a7622fb8f9d8f3ee10562cfb84958d3ee10f624fb8bed8e3ee164628fb87468253261f71fff107dcddec7ef7178717bdc359c6f65377b851a89dee66020e3c9dbdc5d3456f717a119bdcc9ec46f72c7b1ebdc2fb45af70d6112bd4d5ee1c6a0a9e92bdc7ffc72f72fbb14bdc28d462f724f510bdc92547cf70e2b173dc3a646cf70a2b133dc216c74f735bb153dc2d84176d327b86b0889ee164e3c7b9e9d8d96a58f71fff1a3dcdeec48f717871c3dc359c50f72ebd183dc38d440f70a9f1fddc5d845f772bdb0bdb4deee146a27bb9980828f2777708a106a04aeee2ffe33bb869488eee2e523dbb84078b6ee170a0b8e9addc30d44b770c011cddc32545377089518ddc5d9460f921bb8ba68faee14862ebb915d8daee108626bb8fc18eaee2f462abb86f68caee17fa303a915dce2542f753cbb8ba68b2ee18da34bb871e892ee60da08429c5dcdb44517734db1ba04c2ee712a085a905dc2b3c7e77094506e24bcee1ce2373b8fff89cee7a763b3b95ed8acee3f0e333b8bf88e4ea467717d106dc4f4ee1ce22d3b8fff8d4ee16ce253b85f88e4ee146a293b91458ff6a62770b4d109dcf14c7c770a53171dc2d4c6c770d13131dc264c74770b0b151dc2b2c64770ccb111dc20b478773d95161dc2ef468770b03121dc5df470771efd141dc23e41d4d303b8591880ee746a0a3c9fedc2ea45fb71fa91bedc39144fb70e3d1dedc88d411352bdb8fff8cf6e4bb623db86af8f76e3ebe2ddb856f8d76e2dbe287292edc28d473b73b5b1cc04a76e752a31db84158876e3f963edb8fd58bb6e1c7636db924a89b6e1d323adb9a6d8ab6e10b632db871588b6e17b63cdb8b9d8b36e41b60a3c9a6dc300449b708951c6dc325451b70ba1186dc5d941a8120db87388fd6e129a2f5b86a68dd6e1c92275b9e068322276b70e3d15adc39c466b70d3b11adc7cec7ab7082b16adc24ac6ab71fab12adc5f6c7b55395b85658a56e2da6315b8b998856e1ce63e5b94aa8e6f25cb73a7d0fe54d96e1ce2265b8ba68e96e14862a5b8bff8c96e3ffe225b9f558f16e127a2c5b845e8d16e197a245b855e8e16e1b8e285b8be38c16e1c2e205b868b8fe6e126e2f9b86378de6e163e279b8f5f8ee6e2efe2b9b84968ce6e1b86239b873f8f66e2dbe) (ReplayFast.packedGroup 6 0x2c9498f7c300443df174d1f77c5e945ddf1fa51b77c38f44ddf173b1d77c38ac55df085b1977c7c54776d22ef84868dc5279df24951677c2d8471dd34ef9b578290a49df0d5b1e674e3be565e28ef97378c3be170e20ef933e8fdbe795e2f6f91678ddbe1332276f9c068edbe1c7a2b6f85218cdbe1a76236f8f9d8f5be10562d6f84958d5be10f6256f874d8e5be1646296f85528c5be158a216f86718f9be15c623c09737c92bc6cdf3a6f1337c35843ff53a6f87388a9be1486326f933e889be795e3c6f85b28b1be1c7a346f869d891be1676386f8b9d8a1be3e76306f8415881be18563faf87158bebe125637af872d89ebe10f63baf86ad8aebe10b633af874d88ebe2fb63daf8f8a8b6be154a35af90d7896be121a39af86868a6be164631af856283222435f08551f57c39345d5f0d5506ca4dabe1a7626af8f9d8eabe10562aaf84958cabe10f622af874d88c52795f0e711657c2b24695f16c90644492be540238af97978a2be589e30af85b2882be750e0e3c9f97ca0d42e752f2f86008dcbe1ce2272f8ff08ecbe1422292c9597c3004665f0e711197c38947a5f312f1697ca4bc6a5f1fe11297c2844725f292d05c34a4be508e37ce9897c2004425f0b4d1f17c310c5c5f0bff1b17c34f44c5f0b3d1d17c3334545f1ecd1917c317c445f0d611e17c33d4585f0a611a17c7e84485f09ff1c17c3204505f09131817c344c405f0e8b1fe7c2d2c5f9f0c9d0b814df3e479e0e3c93e7c3004779f1f1515e7c2054679f0da117c648f3e14863dcf869d8b73e167635cf8b9d8973e105639cf86158a73e1c5631cf8fe58873e10f63ecf86ad8bb3e10b636cf859189b3e3e5a3acf86318ab3e419e32cf9e6788b3e1ac20bb69e67c39c4599f174d1a67c2664499f3fdb1c67c29b4519f0e491867c312412a920cf867a8fd3e16ca2f4f8f8a8dd3e589e274f95a78ed3e1ac21f7695a7c3584669f080111a7c310c7a9f0bff16a7c29846a9f1fa112a7c3204729f336514a7c244c629f1f1310a7c344c7c9f08931727c3a2c6c9f0b4b1327c7b2c749f0c9d1527cf654649f1ec31127c2bf4789f09bd05814b13e1802344f9ba08913e7e96384f84348a13e17420d409827c3004409f0e711fc7c7ffc5f1f08d11bc7c33444f1f09091dc7c2e9c571f0b6719c7c2b9c471f17e71ec7c245c5b1f09811ac7c7e044b1f0bf11cc7c9254531f1fd918c7cb23c431f17a11f47c35845d1f0b271b47c26644d1f0e3d1d47c2cec551f0c2b1947c32ac451f0d5b1e47c2dec521d2c8f90078d23e12ce248f871e8e23e3f22288f869d8c23e1676208f8b9d8fc3e10562f0f86158dc3e1c56270f868d8ec3e19562b0f86ad8cc3e16f6230f8b958f43e3e5a2d0f9f078d43e164e250f94878e43e15c209989487c290c621f3fdb1087c7e8c4fe93e0f85a68b83e78a6360f85298983e1aa63a0f86898a83e1526320f85858883e1c663c0f84168b03e7c66340f850c8903e12d2380f84748a03e2ef20ea69807c280c2de9200f860a8ffde19ea2ff78b8b8dfde78a627f785298efde12a62bf785a98cfde1a2623f784498f7de13262df785858d7de159625f787398e7de199629f79eca8c7de414e21f7937b8fbde164e2ef795238dbde15fa2826937bc34ec75ef0b3b157bc20ac65ef0c2b117bc346c79ef0c3b167bcc4ec69ef0afd127bc2d9471ef0b03147bc5af461ef1fbd107bc39b47eef1fa906534bdde1ce23777852189dde3ffe3b77999b8adde5c6e3377860088dde72ee3d7786208b5de148235778563895de6b6e23069cbbc5d3452ef0a4318bbcd9dc42ef0b2d1f3bc208c5cef35b711b34d9de180226778ba68e9de7e6e2a77925b8c9de576e22779cdb8f1de2f4a2c778fd28d1de143e247799808e1de512a2877995a8c1de1c5620778f7b8fede10b62fb7841c8dede2e2a27b7949b8eede16c2176e95dbc3004676f174d11dbc7f247b6f249516dbcdb946b6f0c3912dbc3584526d39b793bd8a6de516a31b7869d886de2e763eb784158bade1c5636b78fe589ade2dd63ab7842d8aade3fb232b7949b88ade16c23cb786b08b2de3f3e34b79c5d825da496f1fff1c5bc357c516f0adf185bc34bc416f08ef174b4fcde3ffe2f37851a8dcde1abe2737856f8ecde1a5e2b3784778b79a666f1fff119bc29747a6f0cc7169bc5f9c6a6f177f129bcddec3ebd393792ab8235a526f0e71189bc290c426f1fff1f1bcef5c5c6f0b671b1bc7f9c4c6f0d171d1bc2fc4546f0c09191bc28d4446f228b1e1bc38f4586f0d3b1a1bc7cec486f082b1c1bc24ac506f1fab181bc21ec406f17db1febc2c8c5faf094d1bebc3a345f0127d785b285c5277af0a4315ebc7ffc67af35d711ebc7e1c7baf0ac716ebc5f1c7a9535d78fff8975e61ae39d7966b8a75e6dae31d79d6b8875e146a3ed786af8bb5e15be2de69b6bc24f44daf1ebf1bab4eb5e3ffe2ad7926b8cb5e1abe22d7846f8f35e15be2ebc966bc27bc69af171f1bab4935e4ef638d78b9f8a35e3efe3956986bc7ffc41af0d2f1fabc36bc5eaf0c6f1bbd4dd5e3ffe27579cab8ed5e11de2b57850f8cd5e3e3e2357851a8f55e45162d579bdd8d55e15de25579a268290a72af1fff14abcea5c62af3e5710abc28d46af53e578ba68b95e148636578fff8995e14ea3a5790cb8a95e197a3257855e8895e10463c578b6f8b15e46ce3457934b8915e60ae3857995a8a15e679a0d0e982bc39c440af0d3b1fcbc7cec5f2f082b1bcbc24ac4f2f1fab1dcbc346c572f17db19cbc3534472f094d1ecbc39245b2f0c891acbc7d244b2f08f91ccbcf14c532f0bcf18cbc7bf4548d2197974b8fa5e48ce277a974bc7ffc6d2f08df175e49a5e776a0e3c9d4bc3054552f2de7194bc28d4452f24671e4bc9dec592f23671a4bce25c492f30971cf34e25e1c3a2897978b8c25e147e209793f38fc5e16ea2cb4978bc28fc6e2f27e7138bcb2d4762f3e17158bc899c662f1fab118bc20ac7a2f0afd168bc34ec6a2f32b5128bc343c722f3dcd148bce5b4622f0893108bcaa4c3e05)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ac1869d92b06167672c18b9d94b063e7662c1841590b0618567cc187159730612566cc1872d933061ab674c185bd9530610b664c18bed9130610c678c18526963062e9a68c18436923064fae70c1975782152a1830c153fa058306147a40c1983687e0afe831f912fa0c7d9cde83554127a0db504ee83090d2ba0c8a2cce830e3d23a0c2c94f6830b3b2da0c5cecd6830c2b25a0c38ace6830cab29a0c356cc6830b7b21a0c5cacfa830ae12ea0c9fd413316d41852193506164675419d3e821eaaa831edd32a0c3a3475a1454185219e50665f60e3caca0d4104d2830b2524a0c5fe4e2831ef928a0c37e4c283277b20a0c7c1cfc8309472f20c2f1cdc8308272720c341cec830e072b20c7dd4cc831fbd2320c5f44f4830c712d20c7bf4d4830a532520c2d4ce4830d132920c264cc4830acb2120c332cf8833d9505815710698826c419e578b55a98830a433a20c7eaca8830e6b3220c20ac88830d2b3c20c34ecb083097b3420c28f490830b233820c7b7415dd5041924a98106f7024041af409fe064ef65f8186009be061ce24f818ff09de0614225781874099e062f027d80a3c0d560453997b81860096e061ce26b819df792e063fc27381850894e061d0263818bc090e06bd027d81a2c08e4babb0329cd36c0c35d49b0308933ac0c254c731155819e299960611260952a2c0c7e44f3030c152cc0c2b84d303099924c0c5d34e3030e3d28c0c2cecc3030c2b20c0c356cfd030a6d052a57a06712a172ab740c20049d030b4d3b40c5e84ad034f013340c3a948d0309a53d40c3694b5030ba53540c3a1c95030c673940c395ca50324953140cefbc8503277b3e40c7ed4b9033e273640ca804990364813a40ca2bca9030b6105b7592062ff244818f7c9e2061bf25881844f9a206169e488186479c2063f7a50818be8982063dfa408186589fc06196a5f0185da9bc06537a0df2a780d3004ee030ba72b80c2b9cce0309172380c9254f60352012d80c7ed4d6036d012580c5fa4e6034d012980c5fe4c6030df92180c5c5cfa030ca72e80c2d84757d6d0186b082c9a9a0309993a80c28a4aa0308013280c2d848a030a613c80c7e84b20309673480c320492030cf53880c244ca20317173080c344c820309b337005f8063e0a5e0185e28c13adc031fa92700c2ea4ec030ca72b00c7c9ccc0308852300c7ef446757a018ba6968063fda6a0185f692806112a72019f97828f2a40328953100c38ac8403085b3e00c2d84b80309673600c2d9419294c01967f9d00616c237feaa00c3004c803174d2200c5e94f00309872c00c5dbcd0030c952400c7e6ce003085b2800c20acc0030e2b2000c7eac7fff3caf127a4bffe77de277a9bffcb7fc4fff0ac91dffc5b2457ff0e7119ffcf7fc47ff267d06444f7fe5e5e0b8696ffc30046bff0e7112ffcd4bc4ef539ff9aca8a7fe7b2a31ff9152887fe11063eff85a68bbfe188636ff84de89bfe177a3cfe9d7fc2d3455ff0c43197fc9a9c45ff0dbd1e7fcfccc10592cff8fda8d3fe723e24ff91af8e3fe2fd228ff86fc8c3fe2ff220ff8f7c8fdfe7afe2f7f85b08ddfe14e2277f9f3f8edfe1ae22b7f8fb88cdfe3e1e237f94bf8253a7aff0a7116bfc2dc46aff08f112bfc333c72ff0d8f14bfc298462ff1fa110bfcb0fc58013e7f84008b9fe1886367f96df899fe189e3a7f8b878a9fe1c9e327f8530889fe3f423c7f941f8b1fe1902347f8b91891fe3dfa387f86588a1fe1626307f8f89881fe19263fbf8b898befe112637bf854989efe3f663bbf8f658aefe3d6633bf8f6188efe1a723dbf85a2825e25b7f08011adfce6fc4b7f2a3f06e74e6fe100229bf85308c6fe3f4221bf86408fafe12262ebf86898dafe14a626bf926f8eafe3f7a2abf84008cafe14e222bf85a68f2fe18862cbf85ff8d2fe2ffe24bf8fff8e2fe14c228bf8fd08c2fe2fa220bf86408fcfe12262f3f8f898dcfe1a26273f84498ecfe13662b3f86f98ccfe1416233f87458f4fe16962d3f8f658d4fe7b2a253f85818e4fe1106293f85b68c4fe193a213f85568f8fe1d5a2e3f855a8d8fe1b72263f84d18e8fe17120e0c951fc2984647f1fa1111fc3204787f0913161fc5f44687f0cb11060490fe16ca383f85d4839b2507f0801181fc2d34407f0c431fefc2ffc5fbf0a611befc7e844fbf0c811defc244c57bf1f1319efc344c47bf08931eefc294c5bbf0e8b1aefc2d2c4bbf1ecb1cefc937c53bf36df18efc34f443bf0b3d1f6fc33345dbf1ecd17e74db7e74fa3ade936fc7bf450c93adf86218ab7e148632df843d88b7e16463cdf86318b37e3d8634df906f8937e2f9e38df87278a37e196230df8be885ec241bf3d951fafc26f45ebf0b4d1bafc2ffc4ebf0b031dafc220c56bf0b6d19afc7cb41939235f84008f57e169a2d5f9f0f8d57e1ac2255f843b8e57e16ee295f85b08c57e459e215f98cf8f97e19ea2e5f8fbb8d97e14c2265f8fd08e97e11fa2a5f84f18c97e1902225f91528f17e12262c5f85898d17e1926245f87498e17e1a26285f8b898c17e1526205f84c98fe7e16962f9f8fd98de7e3d66279f86458ee7e16062b9f8fde8ce7e177a239f865b8f67e1a722d9f84168d67e2df2259f8fb68e67e156e299f85a2839e2633f080110cfc2d347d3f22cf174fc33d46d3f1f77134fc2984753f1fa1154fccd3c653f0c81114fc2ef4793f0913164fc7c4c693f0c93124fccd94713f0d13144fc224c613f0a93104fc3ab47e3f09b3178fc2d2c6e3f1ecb138fc7acc763f3d95158fc2c0c663f1efd118fc2ce47a3f0ab7168fc5be46a3f0cb7128fc5f441371391f920f8a47e3e0e311f924a8847e5c3e3e1f86b085ada5c3f09991b0fce0344c3f0e3d1d0fc34ec543f3c1f190fc20ac443f1fab1e574f07e16762c1f95b78d07e185624ee920fcc07c7bdd381f8ff08a07e14222014980fc251c403f16d71ff7c27bc5fdf24951bf7c35844fdf2bef043b4efbe4cfa3cae95f7ca80467df0b6111f7ca2bc133d3def86008b7be2e9a35ef98f7897be79de39ef8fe48a7be1ac2) (ReplayFast.packedGroup 6 0x6f51848b93d463f02775185f895d461812675184b391d46bd027b51924a96d466d4e6b51b1a892d46ea827351859194d463dba1f66b1a8c290c86a30a3d3ea8c34ecbaa3173b36a8c7cec9aa3082b3aa8c38acaaa3092b32a8c2aac8aa31fab3ca8c366cb2a308db34a8c5aec92a3087b38a8c23eca2a316db30a8c3a6c82a317db3f28c2c8cbca31f2d3728d19449ca317c53b28c5bd4aca309833328cdf5cdf21465185a69e946d0a25a51ac289a946ff224a518fec9c9462dea52518bfe989461d4e42519cc49f14614a65c5186a99b1461a264c5185499d1463ece54519986991461616445187199e146e3420b26ac28df804154968518521921463f2270518571941462f2260518ff29014613aa1f66bfc8c2094bf23084d37c8c28f49f232a3519925de46121a5791bd0899e46492a4791871e9ee461a765b91859d9ae462e764b9184159ce4618565391871598e463f56439185bd9f6462e565d918b6d9b646eb227990a6c8cb3c4180175918600956462e9a65918bd29164610ca22eebcc8d2644b3230c6734c8cf2bcdd214991b0c89c646174e51919e5797a42c3235e9120c8cf2bcfd230917234857a469d226e91942399a429d2356913b48c3094cd215691bf0099a466a820862a348c3004f523174d2d48c7e44d5230e252548c2c94e5233caf2948c218cc5230ae72148c2604f9231f812e48c259cd92316bd2648c35f4e9230c6d2a48c29f4c9230ae12248c329cf12317172c48c2664d1230b272448ccef4e123171d113e5424618026091873890246ea427f11b50897c462e466f11848693c4645167711871e95c46159267118b6491c461c4a7b11869d96c4616766b118b9d92c463e767311841594c4618566311871590c4612567d118fd5974461cb66d1186ad9344616f67511842d954462fb66511843191446149a7911bd08964461912691184a092446174e7111857394446122e6111859390446b1827e1184b3978461afa6e11853e93846194e76118b8b9584616ea661199de918462e3a30d2bd08c3004b423381f07385a846f0224a1185929f042e4230c012908c5d34c42317a52108c7e942e297c1187389704688226c1193bd9304617e274118604950464cfa6411a2a08be028823454106235e0469022581184c39a04614ce5c40a408daf84e0230bfb2808c249cc0237fe12008ce4dc6f757fe1852197f86795e6fe18fd593f861cd677e1841595f861a5667e1869d91f8612f67be19526828f2b7c332b5054b5af86bd024be1a9309cf8612da53e1b76098f86bec243e1860a9f786f5c25de1b0f09b7864ef64de186009d7861ce255e18ff099786142245e18f839e7861d0e59e184a39a786178e49e18ffd9c786104e51e1a3708ccb2c3c30e2520f0cefbcfdc31f072f70c3a1cddc309472770c2f1cedc31ffb2b70c209ccdc339b52370c30e467997ae1860096b861ce26ae1846892b8619a272e185d394b8618ce62e1857390b86122e7ce184c0973863f026ce18593933862e2e74e18ba6953863f2264e1944a913861c5678e18b8d9638610b668e18670923863eea70e1844a94386f40260e19e29903862fda7f61bf608a91abec30a4337b0da5849ec30b233bb0c21ecaec3097b33b0c20ac8ec30d2b3db0c326cb6c309db35b0c34ec96c30e6b39b0c28f4a6c316dd31b0c311c86c31f673eb0c39c4bac3796136b0cdcd49ac3094d3ab0c2324aac30aa532b0c821c8ac31f0516835e586159259618b648be02d2c30add24b0c28f4e2c30d3b28b0c20acc2c31fab20b0c23ecfcc346612f30d9984dcc30ac92730c5b24ecc33bef2b30cca9c5f01666195838cc028cc30e713d30c2fc4b4c30c093530de28494c32f813930c20944df5526185a6989862e9a426185219f186ce425c61944a9b1861c564c618bdd9d1864cfa54618f96991861c7a4461869d9e186167658618f9d9a1861056486186159c18612565061846d9818610f64061847d9fe861ab65fa1874d9be862fb64fa185919de869d4257a1a55099e86108647a18fc19ee862ffa5ba184369ae8683424ba19df79ce86174e53a1863398e8615ce43a1848b9f686164e5da184b39b6861d4e4da1861c9d6862eea55a19e299968614a645a186a99e6861a2659a185499a686161649a187199c686105a51a19f199868611d20a18a0d0c3004fd430e712f50c7f84dd430a11052a53a86148676a184a695a8615c666a1855291a863e0a7aa197bb96a861d0e6aa186338cc0295430c013950c39c4a5430ac93150c5b24854308253e50de284b9433bef3650c7f8499430a113a50c3954a9431f8d3250cbe0489431edd16205e286174e58a186339a28615ce48a1848b9c286164e50a18b8b9828612ce40a1847a9fc863ece5f2187469bc863dba4f218b719dc862efa572195238f14ace4338952390c3004f6431f912d90c5e6cd643085b2590c99f4e6430b652990c9f5cc6430c952190c2a84fa4375c12e90c3384da430e812690c2604795d75218600954861ce26521aca0914861c82792184a0964863ea269218668924861212712184c0944863f02612185f89048618127e21924a9788614866e21a8609388612ce7621b360958866d4e6621aae091886f0427a21871e968861a766a218b9d92886105672218715948861b366221843d9088610b67c218bdd9708616466c2193eb930863f0674218fb1950862ec664219d688205288430be9064c5e086148658218fc89a0861c7a4821869d9c086167650218b9d980861056402186159ff061c565fc186cd9bf061cb64fc1843d9df06195657c1870d99f06187647c1865d9ef0610b65bc185919af064fae4bc1bae09cf061c4a53c1aee098f06192243c194969f706aa820d94aee0c90fcdb830ba926e0c2ee416f975c1a2a082052ab8317f932e0c37e48b8328953ce0c38acb383085b34e0c28ec93830abb38e0c2df4a3830b6530e0c39b483831719064a5fb063dfa5ec1867c83a9add830a432760d3504ed830add2b60c2ff4c18166c1848691b0645167ac1871e96b061c4a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71498b7c94526170a61498552905262eb27e49846292022bc930a533724c354c9c930d133b24c2a4cac9309133324c2c2c8c930e333d24cf75440655a499cc49a92619624a498f7e93022e4930b4d2924c310cc4933c532124c294cf8930e532e24c2d4cd8930d132624c5c4ce89309932a24c5accc8930b0b2224c2b2cf0930db32c24c332cd093082d2424cf654e09357892824c7bf4c09308fd2024c2ce4ff13170f2fc4c7b0cdf131fbd27c4c5f44ef130a850f5c55e26169a67898f8191e26195a0b02bdc4c2004b7130b4d35c4c269497130ba534445ce261b9e538984a298e26169a438986219f626167a5d898f9e9b6261b9e4d89b6048f14aeb133d952ac4c344c1595658993e7832228b130b4d3cc4c310cb313087734c4c2ddc93131f7738c4c26dca31316b730c4cf14c83130a533f44c2d4cbd130d133744c264c9d130b0b3b44c2b2cad130ccb3344cc93c105946898ba69ea26ef225a89a4689aa26185a7c88a544c87fc3e057289850c94a261c32628985b490a2612520c80be44c2004b9130b4d3644c290c991367093a44c3694a9130ba53244c3a1c891375413c44ddfc4b113708905915a226113e488997638323ae1130cef2844db7c4c113177d2044c5bd4fe1317fd2f84c2d3cde1339892784c32c4ee130a532b84ca6f417696709860091c262e9a7b09852196c26fc126b098fd292c2610ca7309ac8493502a613349504f858c262ea6430984699f42619a65d0986899b42611264d0984c99d426169655098f8599426139645099aaa8a1f2f213208d04285642615de69098f6e924261d1a7109851e9442619aa6109869d90426105608dabf04c29c4bc130c433704c290c9c1358093b04c3014ac130a053304c7c1c8c1375413d04ddfc4b4130b233504cc03c9413096f3904c5cbca4136df13104c5df4841317fd3e04c253cb81339893604c32c498130a533a04cb50412f1540984589902617a2440986898b002f0131edd0b97560268fe27008b404c29a416b14809844883222e01377f10b7a5402670a608cab004cf8b4801308931dc25ffc614865ff184ed9bfc61a764ff19c1a83932efe338950b6d55fc618ca0e6cb3f8caa54147947f185389efc618865bf185219afc68be24bf186fa9cfc617ea53f184a398fc6ea8243f185919f7c6abe25df184ef9b7c61d1a4df1b7389d7c6158a44d0aaf8c5df4cbe317fd1293517c6148679f1a5b8967c6170e69f1862f927c6ea8271f19df7947c6164661f1874f907c61ce27ef185a697bc63dba6ef1874693bc6147a76f1a26895bc61a7666f1859d91bc63e767af186f896bc6158a6af1841592bc6185672f1849594bc6dce262f186cd90bc611b67cf1861d973c61d366cf18bed933c6130674f18641953c62ffa64f19c10913c61c9a78f18552963c63e9e68f185ca923c63e5a70f18736943c6731260f18514903c67fb67f71852997dc61aa66f7185db93dc61a267771854995dc618726771858591dc61c667b71841696dc610326b718fb68386296e30a4339b8dd9c4a6e317c531b8c2fe486e317f93eb8c260cbae34d4136b8db9c49ae31fb73ab8c30e4aae30c3f32b8c263c8ae33c533cb8c294cb2e30d5334b8c344c92e30a9338b8c244ca2e30b0b30b8c38cc82e33e333f38c2864bce33533070c5b9c63dba4e7187469be42ece30b4d2b38c310ccce30a432338c5ffcf4e340712d38c2cf4d4e3173d2538c2f1ce4e30b432938dd504c4e30b232138c30fcf8e31edd2e38c3a34d8e344d12638c3524e8e30ac52a38dbe44c8e317fd2238c373cf0e30cb12c38ce624d0e30a532438c344ce0e31ff32838c242cc0e30a8d06da501c614867fb1b81897ec6147a6fb1869d93ec6167677b18b9d95ec63e7667b1841591ec618567bb1871596ec612566bb18fd592ec61b3673b1846d94ec610f663b1847d90ec63fd67db18bdd976c62fb66db18591936c618c675b18fec956c6a26265b18f96916c6966279b19e29966c6169a69b18621926c614a671b18729946c61a2661b18b89906c612267eb18ba997ac63fe66eb1848593ac6161676b1856595ac62da666b1841691ac63d867ab1867296ac6f9626ab1860092ac61ce272b1840894ac6142262b18bc090ac645820c46be58c5d34b9630a433658cf2bc996358b13a58c7d8ca9630e8d3258c2e0c89631fb73c58c31b4439558b184009a2c614e248b18bff9c2c61c9a50b1a268982c6181a40b186a49fcc6158a5f3184f89bcc6151a4f318b719dcc613a2573186c299cc62f12473184889ecc62efa5b3186409acc6116217b4a598c2004e6630b4d2998cf14cc6630a532198c354cfa630d132e98c2a4cda6309132698c2c2cea630e332a98c33ccca633e332298c20b4f2630e192c98c2864d2630ce52498c33a4e2632d33048a544c6180261318738904c62e9a7e318fe4978c618526e3185fd938c6108276319e57958c63fca6631846b918c678a67a318746968c655826a318726928c613aa7231866a948c6191262318548908c62f2a7c3186a4970c67b0a6c3185ac82a5a98633c533a18c294ca8630d533218c344c88630a933c18c244cb0630b0b3418c38cc90633e3310195c0c614865031baa0980c6164640318f6e9ff462ec65fd186719bf4611c64fd186239df4677de57d1a26899f461a924dd0a3e8c2004f7a30a532de8cf614d7a30d1325e8c2644588573d1974294f46468a63d184c88f61287a308013ee8c7c4cbba3179336e8c7c8419014dd18ba69d7461c7a55d1869d99746167645d18b9d9e7463e7659d184159a746185649d187159c746125651d1872d987461ab641d18bdd9fb461d365ed18bed9bb461b2a4ed185c19db46154a56d1872699b4610da46d184be9eb463e0a5ad186069ab4614aa4ad187089cb4614e252d184c798b462fa242d19e299f34614a65cd187299b3461a264cd18b899d3462ea654d18b69993462f1209f0a268c39c4f1a3267d2c68c3224d1a322b5156052346180270d1873894346148660d187209034612827f51848497d4618ce) (ReplayFast.packedGroup 6 0x17f5222cc7fd4f0b30a4d2c2cc5f6cd0b3092b242cc7cece0b332b5282cccf343fed605987389016614867f99a84897e66160a6f998fba9de629f331ec106a05de6610025799853899e66fa92479986389ee6610e25b9985689ae6617a24b9984e89ce662fa25399849898e66111e4399a0cc9f66618565d99858d9b66616764d99995a9d66615ee5599961699666683a459984f89e6667baa599985989a6661a62499986a79c66619025199847c986662efa22a4a0ccc5d34fd330e1b2f4cc2ee4dd330c6d0fdc53a6614867699871195a6612466699945a91a66795e7a999b51834eab5331fb5254c5aa6686920976a54cd0a64e5334349294cc30bcc5331eef1df750a663d6e7c99863b8efbab9330b651b8a5b2662e9a4c9985219d26617fe54998596992662e5a4499845e9e266197a589986119a266144648998be39c2661a2e50998637982663d7e40998b7f9fc6614be5f19a1b49bc6677de4f19b00c9dc66f632571986ff99c6619ea4719915d8360af63308012d8cc29c4d6334219258cc7dd4e6335919298cc5ddcc6337d49218cc31c4fa3308712e8cc2f44da3309d1268cc5f44ea330a4f2a8cc5be4ca330bcf228cc2cc4f2331f311780564661bf269198527924661c7a7119869d944662e7661198f9d9046610567e1987159786612566e198fe59386610b676198bed958666da2661986a691866192a7a1986069686618ca6a198fba928662fa272198fde9486618e26219956382ad284331fb53e0ccf14cb8330a53360cc2d4c98337d493a0cc344ca8330993320cc5ddc88330acb3c0cc332cb0330df9340cc7be490333d95380cc293ca03326df05e7580661802401985a69ffa6add25fe98fda9bfa619ea4fe986ff9dfa678a657e9852999fa612a647e985a99efa6fa925be986899afa611264be984c99cfa62eee53e9856598fa6199643e99eca9f7a6539a5de986879b7a6656a4de9869d9d7a62e7655e98415997a61c5645e98fe59e7a62dd659e99b689a7a66e8249e984cc9c7a6135251e986d4987a6149e41e986a09fba63f7a5ee984f49bba616064ee984419dba616da7248ab74c39c4cdd326972374d3da4f5d332b52d74ca15cd5d317772574dc3a4e5d3094d2974c3534c5d30d0d2174d53a4f9d30c892e74c2324d9d34e692674c326ce9d360e9054d553a63f5664e98635913a6105678e98715963a619d668e98fcd923a6145638bab874c276ca1d30bdb3074c20ac81d30e2b3fb4c7f2cbed316eb37b4c216c71754f6987389dda61a7657698f9d99da61056476984959eda63f565b69874d9ada62fb64b69a7349cda6129a536986a698da611922d34a1b4c39c4fad31f252eb4c3494dad3093926b4c38e4ead317772ab4c343ccad333cd22b4c37fcf2d30cf52cb4ca914d2d30b8324b4c36ece2d317bb28b4c20acc2d30e2b20b4c7eacfcd30bdb2f34c3534dcd30d0d12d5539a6154a76698f828d75aacd31f251df7599a62f1a466987469e9a61b2a0854ad34c290cd4d30ae33af8529a63f0a726984868f392a4d30b4d3134d21a484d366a93e34cf654b8d309e33634c2b2c98d31ecb3a34cce4ca8d30d133234c224c88d30e193c34c37ccb0d31f0b3434cc8cc2e69486984009c1a6169a50698621981a6177a40698fde9fea6137a5fa984169bea616164fa98f859dea6191657a9868999ea6112647a984c99eea63f265ba98be99aea610664ba986399cea61be653a985a598ea63d9643a987499f6a614325da9870c9b6a67b2a4da98f619d6a6e95255a98f81996a61ac645a985009e6a6124259a986e29a6a61d5249a98fcc82142e3530a7128d4c310cc35309f520d4c37d4fd530bf52f54c291cdd530b3f2754c5afced530b712b54c23c4fe5166a985a691aa611067aa985a596aa62e966aa9846592aa61a2672a98b8994aa6152662a9858590aa617e67ca98719972a6105a6ca98b9a932a61b5a0e18ba54c2004a95378a93254c3204895308c10f9a5e2a6100258a985a69a2a6158248a986d68fa52e1530b4d2854c244cc1530b0b2054dd32410597f2985a697ca6ec526f2985de93ca6fb927729841695ca67baa6729b29491ca61a267b298ff99aca2b6530e9d28485aca6169a4b29857e9cca61b6a5329845898ca63d6a432996009f4a619da5d2985e89b4a614324d2986389d4a61c66552985498354aca5308012294c2d34f2530a532c94c20ccd2530c712494c2864e2530bd12894c23b4c2530ced2094c33a4fc530c812f14c2c4cdc5317132714c202c3d6976298fff958a6b8526629868e918a67baa7a298b8e968a616166a298689928a614a6722984b9948a61be662298638908a62e6a7c2985e883592b85340293614d4f2498530e193a14c20cca8530c333214c38cc88530d133c14c5c4cb0530a933414c2fcc90530d533814c22d4a05308713014c2f445e4d402985a69ff268f925fc986899bf263fe64fc9857e9df263d6a57c9b46499f2619da5008a3e4c2d34f79308332de4c2d2cd7930a1925e4c23b4d19173c9a34494242a7930b4d31e4dd7248793082d3ee4c2c2cbb93372736e4c344c9b930bd11ea45d726169a55c986d6997263e5245c98b9a9e7261be659c985f99a7261a2649c98b899c726580251c987299872611620870a0e4c2004fd930a712f64c2d34dd930c432764c5ffced931fff2b64dd324cd930ead2364c2ab4f59308192d64c7da4d5930c812564c2f44e59316c12964c2ad4c5930d892164c27c4f9930e0d2e64c3514d9930ca32664c268c1b8974c9a26482002a9930b4d3264c32b4478d44c9850c9e3261c3258c98fb48cf4ad1930b032464c5c0ce19325d51eea5432678a660c987299032612a67f498b8997d2611266f4986b993d2617e67749870595d2618a6674984f991d2696927b49845a96d261c1a6b4986c48b3d2969317ff39a4c7ffca69309d131a4c2f446c8d43499e299f52614a65d4985a99b526548e4d4986899d526132655498585995261596454986659e5267baa59499eca887fad29316f91149525261ce2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4385867a9f616162e5d85bea482ec2db0b1fb51e2953616aff20d6ebac2d5fe42f7d5585841582caacb0b080122c2c29c4f30b0de12cc2c5f84d30b080724c2c20e4e30b3d1528c2c2964c30b085320c2c5c4c2e657e8592ec83002bd0b36d114575ba168d0a0c00a742c3004ed0b170d2b42d3644cd0b27f5167251a16c50a0d40bd42ce744b50b3169074c5aa161a264a8585499ca161596528584658c14ac50b0869221050a1618027c858ff29721615426c8585d083a62990b0d413a42ce744a90b0de50f8a5921614e2448586219e21614865885abfc9a2163ff2488584029c216180a50858502982161c0a4085842b9fc163f9e5f0584179bc16115e4f0586d79dc1610de570586a199c1677de4705b2dc9ec16a1225b05b3ec9ac163f6a4b058b5b9cc163fb25305ad2498c16538e430584a79f4163e1e5d05909a9b416ea824d05ac829d416b4d255058591994161c7a4505a5349e41644060b3aac82c39c4d20b0a432482dd814e20b0aa52882d1344c20b28472082c5e14fc0b178d2f02c2c8cdc0b0c892702cda8cffe17605852195816426a6605baa091816154a7a05b4a496816508e6a05867b92816164672059f16948161b1a62058449908163e667c058fc597016f0126c0585ff930163ffe7405851e95016df226405859d910162efa7805861596016187668058f969201616ca70058bae9401618b2600585149001612527ff9873697fe66e4e6ff98b5e93fe67baa77f99cb685c0aaff30a7133fcc2d348ff30c433dfcc2ffcb7f317ff35fcc7ffc97f369f939fcc5f34a7f30d3d31fcc5cf487f31f433efcc29bcbbf309bf36fcc7dfc9bf30ccd3afcc250cabf365b932fcd42448bf30c153cfcc7ed4b3f31fd928645a7e62e9a49f9b6dc9c7e6182a51f98516907e2c3f3098d17e0507e61ce27ef9852197be6baf26ef9848293be61a0a76f9858295be6185e66f9865791be63fe27af98fec96be611ea52f8b57cc353c95f31efd397ccf7cc731152f9a17c98be6ef321eb6a17cda3e4f9f3088f2e7cc7ef4d9f333bd267cc294ce9f30b532a7cc344cc9f30993227cc2c2cf1f30acb2c7cc332c8a1168f98600923e63f5270f9871e943e6167660f98b9d903e618567f79871597de61b566f79a0cc93de62dd67779871895de613820998b3bcc22148ef31fbd3dbcccef4b6f3630935bcc294c96f30e5339bcc254ca6f30d1331bcc5c4c86f308933ebcc244c72b55d79b2dc9b5e61bde4d7987389d5e614865579847a995e6e79245798bfa9e5e63fea597984069a5e63dae497984049c5e6bf725179bf3c838f2c2f30c8120bcc34c413e17e798600979e63f226e79859d939e677c276798615959e6150266798655919e61ab67a79864883952b4f3171d353ccb0b494f33e2d393cc224ca4f30c53313cc7ccc84f30ab33e3cc39ccb8f31ecb363ccf65498f30a713a3cc310ca8f3396d323cc7c0c88f308833c3cca154b0f316c5343cc5d1490f31f45383cc27c4a0f33b85303cc7b0c80f30b113fdcc336465a55fb98ba69bee6656a4fb9869d9dee6167657b98f9d99ee6105647b986159eee612565bb986f59aee63fd64bb986ad9cee62fb653b9842a98ee61c9a43b987129f6e617325db9853683562db7379b926dcc367ceb731f9f2adcc24bccb7373c922dcc7ed4a12179b98538966e6188669b9a55c926e63dea71b984fa946e61bea61b985fa906e62dae7eb9865797ae62dde6eb984f793ae62e7e76b985b895ae611e266b9a84891ae6cfb27ab98fda96ae610ee6ab98fec9fca295731fd9295c5cae617520d58a95cc3004c573174d215cdfce4f9731fc92e5cc315cd9730e57265cc7b5ce97308372a5cd4244c9731fb5225ccf14cf17309532c5cdf524d1730893245ccdb94e17316eb285cc38acc17329cd205cc5cecb7c17f39860097ce62e9a6f39b7ec93ce61d4a77398bd295ce610ca6739851791ce61bde7b39850f96ce617026b39bac892ce6a12273398fda94ce678a66339852990ce61ca67d3984a9974e616a66d398689934e62e2675398449954e6132665398b59914e6161679398565964e61b66693985e5924e6199671399eca944e6fc726139995a904e6539a1ef6bf1cc2d34bc730c43371cc290c9c731f913b1cc34ecac730b3b331cc20ac8c730c2b3d1cc7eacb473087b351cc32ac94730d5b391ccf2bca4730b23311cc318c84731ec33e1cc26f4b8730883361cc2c0c98730b6d3a1cc7bf4a873082d321cc2ce48873174f3c1cc3ab4b07308ad341ccd3bc9073251f381cc7c14a0730a8f301cc368c80730b853fecc5e14bfb30c0d1e4a5bf66cfb253d8a7ecc38f4efb30d3b2becd83a42e7567d9924a91f667e967bd9950096f666e826bd9868c8a2ba97b30c8539ecc352413e153d9a92c98f66e1b243d9989a9f766cbb25dd9b8ec9b766516a4dd984bb9d7669ed255d98fda90d22cbb30e7122ecc290cf3b317f52cecc7fd4d3b30c7724ecd61641c9971d9852194766a12261d98fda9076686927ed99e2997b6614a66ed984a993b6616a676d9868995b66112666d984c991b6615967ad9866596b667b2a6ad9b46c92b661a7672d9859d94b66105662d9861590b6610f67cd985bd973663e5a6cd9a2c49336618c674d9847e95366164664d9858191366508e78d98486963662d7a0862b46cccad491b329cd045b5c366100250d985a698366148640d986d29fd66174a5f5986179bd663dde4f59840f9dd66a12257598fda99d66f7124759871e9ed661a765b59859d9ad663e764b5984159cd6618565359849598d661cb64359843d9f5661ab65d5985bd9b5661d364d5985b29d56694d2555985919956618c64559ad349e566ccd2595985529a56689a2495985c29c5661a9251598b7b9856614e241598bff9f966539a5e5984499b96619de4e5984a99d96618165659b7389996618e246598bbe9e96613a25a598f5a9a96613e24a5985469c9665a4a1f52a92cc2094c4b30e25212cd6a64f8b34e992e2cd0a64d8b35299262cc39c4e8b30a432a2cd8164c8b3) (ReplayFast.packedGroup 6 0x5695bb5299a56c92a469585c29ea5657765a9585c79aa56105a4a9585949ca5616165295864598a561a26429584c99f25610665c9587499b25619024c95b90a9d25616d25495840e82862c92b4625224ac3a741c79789585a6962561d3a68958f9692256105a70958585942563e1660958645902561a267f15844997c5613266f158fc993c562de67715846995c561d266715b30a91c5614d27b15ba8a96c56124a6b15ab0a92c5610f67315873d94c5610566315849590c562fd67d1585f59745617326d158bac934561c223af4ba8ac2004aa2b0c01328ac29c48a2b0bff3c8ac5ffcb22b1fff348accad4922b0d3b388ac20aca22b1fcb308ac3504822b0a213f0ac3204bc2b0dd5370acebd49c2b0c513b0ac244447c95615a8a28290acc2b0b0b230ac344cf42b08332d0ac3864d42b081d390a5285615420c94b90ac290ca42b17ff310adda94842b75413e0accad4b82b0bdf360ad1894982b1edd3a0ac3114164554158521990562ffe4415860a9e056a84a581584079a0561c724815bfd29c05680ca5015b07298056e7ca4015ac529ff9616165fe586899bf9617be4fe584199df963dba57e5870c99f96ed4a47e5840e9ef96ea825be5995a9af9616464be5862291892e7cb0b4d29f2da294c7cb080121f2c3004fbcb0e712ef2c290cdbcb17ff26f2c2c2cebcb0c8b2af2c344ccbcb099322f2c2f7cf3cb08332cf2c3a4cd3cb1edd24f2c3864e3cb081928f2c2074c3cb171d20f2c25a4fdcb0b692f72c35a4ddcb097f2772c3204edcb0acf2b72c304ccdcb0b412372c27e4f5cb0e3d2d72dd504d5cb0d3b2572c2cece5cb0b232972c20acc5cb0c2b2172c3114f9cb1fcb2e72c7eacd9cb0deb2672c306ce9cb0d1b2a72c7facc9cb0d412272c2e64f1cb218d2c72c31a4d1cb0c892472c5ce4e1cb0eb12872c23142ef160e585a6903962e9a7f658bff97d968aca6f658b9d93d96d2ca7765871595d962db667658bdd91d963e5a7b658fd696d9618da6b65841692d9616167365868994d9610666365870c90d9610327d658b8e9759612fe6d658609935961ad2756585679559613f26565857a8210a8acb0b4d3cb2c20f4b2cb081d2e125a5961002496585389c5961ce2516585a6985962ffe4165869d9f99616765e6584159b99618564e658fd59d9963fd65665bd52999963e5a466586449e996105a5a6586a49a99616164a6584459c9961916526584f8989961a26426585499f19613265c6584199b19613664c658f599d1961d265465840c9919616d2446586b49e1968c4a586586409a196167248658f829c196170a506585c7981963fa20ab8a032c28a497497fa5840097e962ea66fa5846993e96828a77a5868995e96112667a5841991e963e167ba59f1996e967b4a6ba58b9082862974b0b4d39d2daa94a74b68a531d2c2004874b0e713ed2c5ffcbb4b1f0b36d2c322c9b4b08933ad2c264cab4b0e9332d2dda948b4b0c3d3cd2c34ecb34b462534d2c20ac934b0b8538d2c2114a34b1fab30d2c2e3c834b0c893f52c2ca4bd4b0d493752c32049d4b0b6910325da96148656a5849299a963fc646a585f196c92f54b08452d52c22443eb16aa58fae92a96b14a72a5858594a962e1662a58f8590a961a267ca58b899729611266ca58fc99329618e674a586599529611a664a58699912963d9678a586cc92292b14b0b4d3452c7cb4105948a585219c2962ffe50a5858598296191640a586899fc9613265f2585ef9bc9610664f2585a59dc961d2657258f6e99c96c64a472584929ec963fc65b2585919ac9610f64b25873d9cc961056532584958fdf2c64b08012192c29c4fa4b0c432e92c5ffcda4b5a252692c2864ea4b0b692a92c3204ca4b1f412292c2ca4f24b08512c92c2e3cd24b0d912492c2b64e24b0b852892c27c4c24b46252092c38f4fc4b0a9d2f12c25fcdc4b3d952712c7c0cec4b08fd2b12c3714cc4b0d850f61518961a767a259bbe82ceab44b0c433512c290c944b081d3912c7fa4a44b75413112c7b64844b0b233e12c7d146e655c25870c9b0963e5a4c2584199d09646aa082caa12c2004c84b0b4d2212d0b14f04b7dc52c12c3864d04b3e332412c2c2ce04b170b2812c7c2cc04b0c8b2012c344cff8b17132fe2c224cdf8b099327e2c7e4cef8b0c732be2c32cccf8b0c4b23e2c234cf78b0e932de2c2004d78b0a7125e2d7514e78b30f529e2c3204c78b0e8521e2c3444a6117dc585a69771610666dc5861993716146675c58689957162e2665c5844991716122679c58ba99fd12b38b080134e2c2d34938b0d2938e2c24a4a38b082d30e2c2c2c838b0c8b3f62c344cbd8b09933762c20cc9d8b17733b62c3a4cad8b0a193362c32048d8b17213d62c2454b58b09353562c34d4a4d14ac586299cb1613e652c59b7a88532c58b0d310f9050b161a527cc5849497316105a6cc58585933162e1674c58f8595316191664c58689913162e2678c5844996316132668c58fc99231618e670c5865994316189660c5874990316ba8a0c80bfa2c22ccbe8b0b0b37a2c212c9e8b0d933ba2c314cae8b0e7333a2c20b48e8b08013da2c29c4b68b5d4535a2c3204968b0d1139a2c2594a68b16c131a2c2144868b0d913ea2c20c413e15d4586219b51617fe4d4585b49d51640ca554584c8995162e8a454584289e51617b259458b6c9a5162f324945866e9c51614c60dc4a8a2c7f8cc28b0be3059150516169a7e458ba99791611a66e45868993916112676458419959162ee666458f8591916105a7a459f19969167b8e0e18b522c9a5419014a458ba99c91611a652458689989161126424584199f1163e165c459f198f4b2d88b0b4d2622c294ce88b0d532a22c344cc88b0a932222c2c2cf08b0e332c22c20b4d08b0a192422c3ab41031704584f19411619fa1f02b022cf8cc1431404586389fe1610e25f858f689be161ba24f8585989de163e622280abc2c294ccf0b0d5323c2c344cf70b0a932dc2c2c2cd70b0e3325c2cf8cce151738586b085feaa70b0d61073b58e163f6a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f93846c2fe4a11b0acf3046c2e3c811b33bd3f86c354cbe1b57853786c2a4c9e1b0e1d3b86c23a450a5570d8f9699c3615ea470dacba9ec361c3a62f4ad86c5ffcd61b0a252586c3494e61b0e392986c203cc61b2dc72186d2914fa1b0bdf2e86c5f54da1b790d2686c7ed4ea1b72d52a86c3874ca1b17692286df5d48ae9790d8538964361ce2690d852192436a41a710d8bee944364796610d8f6e9043616467e0d853e9783610866e0d86dd938361776760d8415958361856660d8fd59183616f67a0d8431968362e1a6a0d8644928362eea720d86a48ca1aa41b0a433106c34ec841b173b3e06c20acb81b0e2b3606c21ec981b17bb3a06c7e0ca81b08433206cc4ac881b0a7d05915e0361272580d8bfc9a036c01a480d924a9c0365402500d9b5390032c01b17ff14b95003618027ff5873897fd61c7a6ff5869d93fd6167677f5841595fd6185667f58fb591fd61ab67bf58f6d96fd618766bf5bcfa92fd6193273f584cc94fd6194263f586a090fd63eca7df58f60977d61cda6df584aa937d614fa75f58f86957d63f1265f58724917d669de0be8bcfac2004b3eb0c0134fac5ffc93eb0a2938fac2ea4a3eb086930fac7ea483eb080f3f7ac3504bdeb0b8f377ac28849deb33bd3b7ac5f44adeb0a53337ac394c8deb0d133d7ac5c4cb5eb0913357ac364c95eb0c81397ac3444a5eb0e650b6058bd62e9a42f5a27a9f3d61c7a5cf58b9d9b3d61c564cf58bdd9d3d6108654f58436993d610ea6974a27ac2004f1eb17ff2c7ac38e4d1eb080f247ac5da4e1eb4575287ad2914c1eb0833207ac30ccfeeb0a332fbac344cdeeb171327bac224ceeeb09132bbac2e4cceeb173323bac5e2cf6eb0c532dbac39ccd6eb737525bad61d419017375853894dd61886637585ff90dd63ffe6274bebac20ccbaeb0a3336bac344c9aeb08933abac244caaeb0b9332bac314cd0e94575a2aa9e5d612520e18acbac21d4e5a969758bb4925d62ffe7175850c945d6106661758619905d614667e758719979d61a266e758b89939d6112676758549959d61226667585c9919d62ea67a7586d9969d618a66a7586a9929d6cf6a7275871c949d6d0ea080eb13ac24a484eb0d113e3ac2144b8eb0d91363ac27c498eb0e853a3ac2564a8eb0859323ac5d7488eb08a33c3ac33641b89587584c89e422d0eb0801243adfed4e0eb0c81283ac5b94c0eb0991203ad8b1477097fb5853897ed61a226fb5842893ed61b2277b5863895ed62da209f0b3dac20048f6b0c013ddac29c4b76b17ff35dac38f4976b0d3b39dac2ceca76b082b31dac30ac876b1fcb3edac7facbb6b0d5b36dac7b6c9b6b0c3b3adad5ad4ab6b080f32daddad48b6b0e6d3cdad3ad4b36b0e6934dac3504936b0a2138dac3204a36b0d1130dac2144836b0c713f5ac21c4bd6b16d1375ac2d2413e14eb58bff8a72aed6b17ff1ce555ad6100266b5860091ad62ffe7ab5bf1a96ad61a826ab5851092ad6190272b5ac5a94ad6a96a62b5873690ad68c4a7cb58b5e972d612fa6cb58f82932d6171e74b58518836e2a96b17ff325ac31a4896b0b8f3c5ac374418e158b58bff9c4d2d16b0801245ac3004e16b17ff285ac3054c16b45d5205ac203cfe6b0e392f9ada0d4de6b0e3d279ac34ecee6b0b3b2b9ac20acce6b0c2b239ac7f2cf66b1feb2d9ac356cd66b1edb259ac30ece66b0b65299ad98d4c66b097f219adf8d4fa6b0d412e9ac2884da6b3c53269ac5da4ea6b0a532a9ac354cca6b0d13229ac2a4cf26b09132c9ac38ccd26b0c81249ac2064e26b0a29289ac2ca4aba961358600904d6942a27d6bf1ac29a4bc6b1f11371ac39b49c6b7aa53b1ac2554ac6b0a7d0f86598d6169a4635850e9e8d6c46a5a35850c9a8d61c324a3584769c8d619d2523595239f0d2c46b0833211add624afa97c358400970d614526c358736930d62d7a74358b81950d6169664358689910d6122678358640960d611820c70b41ac5ffc906b1ee3381ac304ca06b5615301ac25fc806b087b3feac2874bfab082b37eac20ec9fab0b653beace734afab0c4333eac5ffc8fab08333deac38ccb7ab0d1335eac2a4c97ab0acb39eac232ca7ab1f0331eac220c87ab1f7d3eeac5af4bbab1ec336eac39b49bab0dbd3aeac31a4171d55d587369975612fa0b8ea2eac5da4f3ab69d52ceadbb54103169d585ff927562ffe71d58fff94756106661d58519907561a267ed5844997b562ea64ac4b76ac2d349dab09293b6acf14cadab0a53336acd14c8dab47d13d6ac344cb5ab0d6d356ac364495ab1745103e5cb562ffe52d5aa0a98b56173e42d5b8aa9f3561c725cd584079b356679a4cd5aa6a9d356ab020c52aa6ad4d54c9ab0b69226aceb4cf1ab08012c6ac29c4d1ab0bff246ac5ffce1ab1fff286ac244cc1ab1753206ac2c2cfeab0c812faacbf4cdeab0d1127aac2144eeab0a512baac2364ceab0d9123aac3754f6ab09f12daac7bccd6ab0e8525aac5c4ce6ab1733042c54d56169a6355aeaa90d561a267d5585859a292baab0bff36aac20cc9aab0e8b3aaac2064aaab0a1932aac34a43e39455584009e5567a5a5955850c9a5561916495585b49a912e2ab17ff28aadb154c2ab080f20aac2004fcab0b4d2f2ac2ffcdcab33cd272ac7cb4ecab082d2b2ac2c2cccab0c8b232ac344cf4ab09932d2ac20ccd4ab0e8b252ac3a4ce4ab1f1d292ac2864c4ab0e19212acebd4f8ab0b692e2ac7d0419016c55bf4a93156b0aa7455ab0a9515610f664558415911561a767855874e820f2b0ab0b4d342ac30f490ab0d3b382ac2ceca0ab173b302ac20ac80ab0c2b3fcac38acbf2b1fcb37cac7eac9f2b0deb3bcac396caf2b08db33cac21ec8f2b1feb3dcac356cb72b085b35cac3a74972b1f2d39cac2d94a72b082d31cac2c2c872b0d133ecac3004bb2b0e7136cac290c9b2b0b993acacebd4ab2b0e1132cac5d648b2b0a553ccada024b32b0c4534cac2114932b0d9538cac3504a32b0b2330cac3224832b0b8d3a425fa5610025e9585a69ba562ffe4e95bc4a9da561452) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d1d85a5934763d96751d8645954761106651d8f819147675fe791d8fd482e3ab23b17ff1b155a4762ffe491daf769c4766b2a511d85cf98476186a411da70e9f876ce5a5e1da3f69b87651665614a70ec2004ec3b0a712b0ec39c4cc3b17ff230ec5c94f43b0c252d0ec37e4d43b1ef9250ed77b4e43b0b8f290ec2b3cc43b080f210ec2514f83b0a612e0ec7e84d83b32b5260ec3204e83b0d3b2a0ec2cecc83b0913220ec7c4cf03b082b2c0ec30acd03b0d13240ec224ce03b1fab280ec37acc03b1feb200ec31ccffdb08d32ff6c7b2cdfdb0b9927f6c8634efdb3d952bf6c3224cfdb4bd906e251fb6ce5a7bed85f196fb6ac2a6bed843d92fb618f673ed841594fb6185663ed867590fb63f367ded849d93eb2bbdb080136f6c5ffc9bdb0df93af6c7be4abdb0b8f32f6c2b3c8bdb08853cf6c2514b3db0a6134f6c7e8493db0c8138f6c244ca3db1f1330f6c344c83db08933f76c31ccd9d95eed8bff9bbb652e64eed8bff9dbb6b6da56edac1699bb6184a46ed86fc9ebb63df25aed85c79abb6159e4aed84a29cbb68eda52ed840798bb6110a42eda6769f3b611265ced87399b3b63d9639bca676c2004e9db1f132a76c254cc9db0bb32276c21ccf1db40ed2c76c31c4d1db0db12476c340ce1db1f312876c36e4c1db08a90640503b610027f6d8f6897db61ba26f6d864093db69f0a776d857495db610e2676d848182de28edb32b53db6c2ea48c495b6d8bff9adb63dc64b6d8b929cdb617c6536dab0a98db610f6436d863d9f5b614f65d6d84159b5b618564d6d87159d5b61656556d8675995b63f36456d849d9e5b61456596da7d69a5b6173e496d9aaa9c5b61616516d8f85985b61916416d86899f9b611265e6d84c99b9b63f264e6d85299d9b618e6566d8469999b61d26466db5369e9b6101e5a6d85d49da92d4db0c012536c5ffce4db486d2936dd1b4c4db08692136c7ea4f8db0d412e36c2e3cd8db09e92636c22144175746d8600951b63f22646d84cc911b61942786d8570961b611ea686d85a08d07290db08013836c3004a0db0a713036dfa1480db0d413fd6c2884bf5b08f537d6d7ed419014fad9b689deb66e8257ad84cc99eb6a8aa47ad86009eeb62e9a5bad85f69aeb613ba4bad85b29ceb610d253ad8f8a98eb61bca0d40a1d6c2004fb5b0c012ed6c29c4db5b0e7126d6c2d34eb5b174d2ad6c5ffccb5b1f2d22d6c20f4f35b68ad2cd6c203cd35b76a524d6c8634e35b175928d6c28a4c35b0a6d20d6c29a4fd5b0c692f56c3224dd5b0e112756ced34ed5b0e192b56d8f94cd5b0d412356c2e3cf55b0d492d56c20ccd55b0c332556c28cce55b082d2956c2884c55b09f12156c344cf95b17132e56c224cd95b57d52656c244ce95b0d932a56c314cc95b0c812256c2944f15b1fd12c56c38542d8168ada2ba922b67c5a70ad9616942b6106660ad8449902b61a267f2d862997cb63e666f2d873993cb63f16772d8f6595cb61616422cb396c20048e5b0a713d96c2d34b65b17ff3596d60b4965b17d93996c24e4a65b0e393196c29dc865b080f3e96c3584ba5b33cd3696cf8b49a5b2c2d3a96c5c74aa5b08933296d15d48a5b0c533c96c7cccb25b0ab33496c39cc925b1f8b3896c292ca25b1ecb3096c20cc825b3d953f16c344cbc5b09133716c2c2c9c5b422d3b16c7d34ac5b0d293316d75148c5b0c813d16c3444b45b08513516c3644945b09f13916c3a14a45b0dc53116c336410b1422d85a69f0b618865c2db9ba9b0b6105a4c2dbae69d0b62ed2542d8b62990b6130a442da7269e0b611ba1ec2ac16c5d34d05b17ff2416c7f64e05b0c2d2816d1b34c05b0a772016d0d34ff9b0b3b2fe6c30acdf9b0c3b27e6d8034ef9b67cd2be6df534173d67cd8ba691f362ffe7bcd8bb096f36bc926bcd847a92f3618e273cdad3c94f36a82a63cd840790f36cc6a7dcd8536977368c4a6dcd85c2937362fa20b8ebae6c2004ab9b457532e6cf8b48b9b2c2d3ce6c20ccb39b089334e6c344c939b0c5338e6c7ccca39b0e7330e6c7e2c839b1ecb3f66dcdd4bd9b09133766cf6549d9b0c813b66c3714ad9b09913366c5d14c01146cd8bff9eb36e69a5acda5a69ab36173e4acd85b09cb3652e652cd860098b361ce242cd85219f3362ffe5ccd924a9b3361c7a4ccd869d9d336167654cd841599336185644cd8fb59e3361ab658cd8f6d9a336187648cd85ef9c336d69a50cdbcfa98336193240cd86509fd361a825f4d85f49bd3617824f4d8f609dd361cda574d84aa99d361746474d99159ed3669de5b4d8fc487c32d69b79f504cc52d36186a428cb9a6c5ffca69b2973150058d3616ea39fea1a6c5ffc72e57d4d86ba975361ac2528cb6a6c304c9a9b7e4d3aa6c5ffcaa9b262b32a6c5ffc8a9b0c353ca6c7e74b29b494d34a6c358414ed494d849c9c5362ff267d8a8a6c2004c29b096120a6c318419017e4d854e9f132bc9b0d913726c264476294e4d84009d9361226564d84599993647aa0c80a326c2004f49b0a712d26cee14d49b09f12526c2644e49b0b112926c3204c49b092904ac5093618fa0ab4be26c3004b89b0a433626c5ffc989b7c8d3a26c2e7ca89b0c353226da634889b0d253c26c5f14b09b17f93426c29dc909b0c393826c38f4a09b0d3b3026c2cec809b173b3fc6c20acbf1b0c2b37c6c38ac9f1b1fcb3bc6c396caf1b087b33c6c356c8f1b0c3b3dc6c216cb71b0b6535c6d4a34971b1fb539c6c9f5ca71b613531c6c3254871b0d413ec6c3704bb1b1ec136c6c39b49b1b0a553ac6c2a0cab1b0a7d32c6c36548b1b0d553cc6c2c8cb31b1edd19925a6362ffe498db1469c63614ee518d861c9ca32c31b0c0120c6c7e44fd1b08432f46c2eecdd1b1fbb2746c30aced1b092b2b46c30eccd1b1f2b2346c316cf51b0e6d2d46c3254d51b61352546c370419c1728d853a94a36d16a72d4b146c24e4cfb1428d924a97a12f91b0c152e46c7f6499196c8d862283562991b17ff3a46de034a91b0a773246d6c34891b29733c46c5ffcb11b77f13446d5c34911b) (ReplayFast.packedGroup 6 0x52038f9d9880e1056420384959f00e3f565c038bed9200ad8070e712601c3434e8072ec106445500e165664038b959100e1056780387159600e3f56680385ed9200e795e0e4cb801d3ff4a00717a73001c2674800769f93ffec7be4d5f15ffd87389bff62e124ffd84ce91a22effb2a4134fe55ff6d3f267fd871e91ff6164a31c0bdfec2074b7fb080135fec29c497fb4c7d39feddaf4a7fb087131fec31c487fb0bd13efec2744bbfb0c8136fec2c849bfb0d313afec27c4abfb175332fed8c248bfb0d133cfec2cd4b3fb1773048a5a7f6180249fd87389c7f63fc251fd850883952c3fb1ebd0f61507f63f6e7efd849c97bf654026efd985d93bf677de76fdb4fc95bf6e79266fd8be291bf66da27afd9b5396bf674fa6afd873892bf63f5672fd85b594bf61b3662fd872d90bf61b2a7cfdae4c973f616ca6cfd8686933f62f1a6588ba7ec38e491b154fdb33e993f6defa44fd843d9e3f612f658fd84159a3f61a5648fd84ed9c3f61cd650fd9e57983f6589a40fda0be9fdf6a1225f7d849c87edadefb7a7d27bec7f64eefb617d2bbed4244cefb32b523bec7c94f6fb0a252dbec24e4d6fb24f525bec22dce6fb0e2b29bec216cc6fb717d21bec2434fafb3a032ebec5f74dafb1fb726bec5d34eafb0d7d2abec21b4cafb0cb722bec2154f2fb1f752cbed9de4d2fb0b5524bec9f5c176d717d8bee945f64aae1fb6b0bec2074fcf9417d84ce87edafcfb0e9d2f3ec2674dcfb0bb7273ec23d445a5767d842483242acfb099d045b599f61a76467d990f8cc02f4fb095b2d3ec356cd4fb082b253ec30ace4fb1fab293ec376cc4fb3caf1480509f6ed7a7c7db4de971f614326c7db83e931f61226747d8f89951f61d26647d8689911f61126787d84c9961f61696687d8f65921f619164abcb83ec2004a0fb0c71303ec21c480fb0bd13fdec348419015fbd8bff9bef63f7e4fbd853f9def6168e57bd8f7399ef613ae47bd85579eef617de5bbd8bf79aef6127e4bbdb6a69cef612fe53bda95e98ef63eea43bd8fec9f6f6c17a5dbd840e88b4adb7b083326dec38cceb7b0d132adec2a4ccb7b0b0b22dec2b2cf37b08cb2cdecf654d53969bd8419926f61c6671bd8689946f6152661bd8585906f615967ebd846592af2bd7b0a71375ecdc9c9d7b17312bda5daf614a656bd85a999af61a2646bd84c99eaf616165abd85659aaf619964abd9eca92a22e57b175304f854af6857a62bd8fec982f2857b17ff3e5eda534b97b17ff365ec3174997b0b9f3a5ed4534a97b0913325ec7c4c897b0e933c5ec344cb17b0893345ec264c917b0b4b385ec7b2ca17b0c8b31a6582f69f3a40bdbdee9fcf6c27a5f3dac8e9bcf616c24f3d8bff9dcf6173e573da39e99cf6fc3a694ca39ec5ffcf67b694d2d9ec2004d67b0c43259ec5ffce67b17e9299ec37e4c67b1ef9219ec2e3cfa7b0acf2e9ec7dd4da7b0a61269ec7e84ea7b0c812a9ec244cca7b1f13229ec344cf27b08932c9ec2d2cd27b1ecb249edc114e27b1ec3289ec36f4557d613d8400904f6169a7e3d8621978f617fe6e3d8bff938f66b2a763d85cf958f6186a663db3ee918f614ee7a3dbf0e968f61bf26a3d8f7c928f6171e723d8567948f63eea623d8530908f63f427c3d8640970f612266c3d8589930f63e26743d8689950f62e26643d8449910f618e6783d8745960f63f66683d8f65920f67b2a703d955f940f62f7a603d86de900f61c067fdd864e97f763d866fdd8fb693f76168a77dd873c95f7611720dc4b3eecf7548fbb36951d865ef762ffe5bddb8ae9af7652e64bdd8bff9cf76b1ba53ddb6ee98f76173e43dd8fba9f776f5ba7f9caeeec7b0414a96ddd85ba937762ffe75ddbd6e9577614ee65ddaa0a91776b3ba79dd8bb48fc92b3bb17ff34eec20cc93bb0e3338eec344ca3bb0a9330eec2c2c83bb0acb3f6ec232cbdbb3d95376ec220c9dbb1f033b6ec5bf4adbb3aff336ec2b3c8dbb16f905c75eb7618865add8bff9ab761bf24add8f7c9cb76171e52dd856798b76af3a42dda0229f3763d8a5cdd85a29b37614a64cdd85a99d3761a2654dd84c999376159644dd86659e37674661ec2ac6ec5ffcd1bb675d246ec5c74e1bb3555286ec29dcc1bb0b0b206ec37e4febb1ef92faec344cdebb0b8f27aec2b3ceebb0a532baec23d48089675d85a691d762ffe7b5d85cf96d763eea6b5dbfce92d761bf2735d8f7c94d76171e635d856790d76808a7d5d85299757616a66d5d8689935761326755d8585955761596655d8665915767b2a795da4ae96576105a695d85b68a19292bb1efd2bc45c576ce5a515d8f7198576124a415dab0a9f97610f65e5d853d9b9761cf64e5d84bd9d9761056565d8715999761256465d86959e9762fd65a5d841d9a9761a764a5d85159c97617d6525d873598976a8ba425db0069f176d8ba5c5d8fba94172d8bb17ff262ec5c74e8bb691d053b551762ffe645d8fba9117652e6785d8bff96176a0ba685dbace9217614ee705d85cc90eb2a0bb17ff302ec2e7c80bb7e1d3fcec5ffcbf3b0a7737ceda2d4e2a94f9d84529de761a4a672cabcec310ccf3b404523cec294cf73b09532dcec2d4cd73b0d1325cec224ce73b099329cec2b2cc73b0e7321cec332cfb3b3d952ecedc114db3b0dc526cec2a143d85759d8bff95676ce5a659d8f7191676124a799dab0a9667610f6699d853d926761056719d87159467619d6619d850d9067614567e9d94b997a762ffe6e9dbf0e93a76173e769d8bff95a7611ea669dbd3691a762ffe7a9db94e96a76cef20b8eb54ec220c953b3aff0f815ca76c93a529d848998a761a26429d85299f27616965c9d86389b27611064c9d85689d2762d7a549da58e831e2c93b0801224ec3004f13b1fa92c4ec2664d13b0c99244ec3284e13b0d41284ec2d04c13b09c1204ec3204fe3b0c792f8ec2644de3b16bd278ec220cee3b1f4b2b8ec332cce3b0893238ec264cf63b3b852d8ec2d4cd63b0d31043852c762ffe731d848994c763e26631d874990c761a267d1d8449974761326)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c432df1cf454d7c71f9325f1c314ce7c70d1329f1c224cc7c70b0b21f1c28ccfbc760452ef1c7cb472596de384009378e14e275e385a69578e12a265e386a89178e2ea279e3af519678e14a669e387299278e1aa671e386899478e2e2661e385499078e3fe67ee3858597b8e17e66ee3871993b8ec08a76e3bd7195b8e105a66e3aa6491b8e14ca0cb4bd71c2d34b5c70ce53571c23b417694ae385b09738ae5c709e12971c5becc5c708272171c7fecf9c7085d2e215738eaac66ce3851e9338edf0674e3859d9538e185664e3861d9138ed1c678e38fe39638e162e5c42b471c200491c70a713871c5ffca1c757633071d710c81c709513fb1c3544bec7175137b1c5dc49ec70bb13bb1d158c14a557638fec99d8e7a2a47638fc99ed8e18a65b6386899ad8e11264b6385859cd8e12a65363847998d8eb14a436399de9f58e19ca5d6385039b58e122a4d6384be9d58e3f5257f0aab1c2674cac70a9d0fbb5158e1a2679638ff99658e1216696385859258eb14a716386729458e176a616384da9058e13fa0a8cbf31c2074bcc70a3d3731c34ec9cc70b3b3b31c5cecacc71f3b3331c20ac8cc70c2b3d31c38acb4c7092b3531c7eac94c70deb3931c7faca4c7172b3131c5bac84c717bb3e31c3a6cb8c779a33631c939498c758633a31d710ca8c70d273231c2c5c88c717f93c31c2d849d45586384009a18e14e2486384f09c18e17c250638bf09818e795e406385b09fe8e3fb25fa385a69be8e17fe4fa39e8a9de8e3f2657a3862999e8e1a2647a384499ee8e11665ba384a99ae8e13164ba399de9ce8e731253a3850398e8e120e43a385cc9f68e92925da3aad19b68e113a4da38fb69d68e1ada09d8aad1c2d34cb470ead22d1c22b4cb0979a3861c9668e7c6669a38bb09268e161671a386899468e3f2661a385299068ebd467ea39e8a9710abd4708013751dfe0c14e14ea384009da8e14e256a385a699a8e17fe46a384a89ea8e1aa25aa38ba89aa8e162e4aa385d89ca8e14a652a3872998a8e1aa642a386899f28e2e265ca385499b28e3fe64ca385f99d28e1b1654a3b8519928e2efa44a385b69e28e170658a3844e9a28e2d7a48a38556832d2e1470b4d2851c2ffcc1470bb52051c9794fe470ce52f91c32b411396f23850193c8ec8867723844695c8e131a6723874691c8ea4867b23b8a196c8e86466b23840e92c8e2e3a7323b7c194c8e1a4e63238bfd8d65286470b613a915f48e18865d238f819b48e11064d23847e987f2ea470e712a91c5d34ca470a432291d170cf24758232c91c5fecd2470c392491d708ce24768232891c201cc24773c32091c30f4fc473bef2f11cdeecdc470d3b2711c2cecec47178d2b11c20accc470c2b2311c7eacf447087b2d11c356cd4470b7b2511c3224e4470b232911c2244c44708452111c2554f847086d04315708e15fa6c239e8a9308e3f26742386299508e1a26642384499108e159678238fa58c14ab04778c32e215a08e1002482385389c08e18865023ada19808e599a4023a5a19ff0e11fa5fc384499bf0e67264fc38f999df0e3d9657c3870c99f0e3d8647c3ace29ef0e130a5bc385519af0e1bc24bc38bf083962e7870e7129e1c5d34c7870c3d21e1c34ecfb870b3b2ee1c20acdb870c2b26e1c7eaceb871feb2ae1c3224cb871fad3d525170e100279c385389670e1ce269c386a89270e2ea271c386939470e187261c3a1619070e15fa7ec3847e97b0e67266ec3870c93b0e145276c3b16195b0e2e4e66c3861e91b0e1a767ac3859d96b0e10566ac3861592b0e3f5672c38ff594b0ef54a0c88b161d930c968542c386da9f30e3fe65cc384059b30e1a264cc38b899d30e169654c38b658c14ac9875b432261c23f4ee8578c385219630ea68668c385919230e10f670c384bd9430e105660c386959030e15b67f4384ed97d0e1cd66f439e5793d0e2dea2c4cbba1c2d34ae870c4333a1c26f48e870bbd3da1c83543d855b4390299ad0e622e2ccca5a1c814ce6872693166654d0e121a6343861e90d0e1a767d43859d9750e3e766d43b33e9350e1056754386159550e1256654384269150e3f56794385bd9650e2fb6694396438b92292870c531a4a5c50e1802514387389850e1486414384f09f90e10225e4385089b90e2df64e43ae219d90ef486564386159990e1ab64643863d9dff2f487174d2d21c2e6cd4870cdb2521daac4e48709ed0b6a5490ed886624384f09090e2df67c4384ce9710edd0273c8b621c267498870a3d3a21c5ceca8873295333e5910eef064443851e9e10e1a7658438b9d9a10e1056484387159c10e11b650438b6d9810e588240438b7a999f2ff0709512fc1c35443f616f83869393e0e2ff665b8bbc1c2074af076f0333c1c3a548f0747033dc1c2674b7075f0335c1cdb049707080139c1c290ca7070deb31c1c21ec870708fb3ec1c2c8cbb075e8336c1c25849b070c613ac1c5d84ab070d2732c1c5fec8b070c813cc1c244cb3071f1334c1c3a4c93070d1338c1c224ca307099330c1c2d2c83071ecb3f41c322c73fd5e838ba69ba0e3f5a4e83861e9da0e16765683b90199a0e185646838bca9ea0ed8065a838ff59aa0e158a4a838b719ca0e2efa5283a24198a0eb7fa428386939f20e18725c83b4de9b20e7e4a4c8385cc9d20e16b254838bb49920e81061726a241c5fecf1070c392c41da6f4d1073f252441c2e64e1070b592841c5da4c10708072041c814cfe0731171fd257c0e1c5a174cb781dac0c9e072c413b81cdb0411b5570384fd99c0e144e7b02a381c243494057b038bf496c0eaa0654fcb581c30f496070d3b3981dc80ca607082b3181c343486070e713e81c7eacba070d9b3681c236c9a070c893a81cff0cc3f15503849c9940ea206450386a39e40e2dce5903b8819a40e164a490384ce8f69ae207099d32425440ebffa7002b081c200482070a713f01d31f4bc0776bd3701c21c49c070c713b01c2f44ac0709d13301c32048c0709f13d01c3884b40731c53501c2ef4c6114a03861e9c80e1a76) (ReplayFast.packedGroup 6 0x99330f9c2b2c83e72c013f79c39ccbde709333779cf6549de70e853b79c2864ade73b853379c2b641b8946f3bed9943caf5e708012d79c29c4d5e70b4d2579c2724e5e70dc92979c2f24c5e71efb2179c309cf9e717972e79c335cd9e70c972679c3064e9e708332a79c30ccc9e70d132279c5c4cf1e717532c79c5cccd1e709f12479c2c44e1e70e85042c543ce9ee660f38fe3903ce100e7f739ee697dce11266f7386298f4529ee70a713bb9c310caee70bff33b9c7ffc8ee771733db9c2014b6e70c0535b9c381496e709a739b9c350ca6e70cf731b9c25bc86e73e2d3eb9d15d4bae7089336b9c20cc9ae71f333ab9c2accaae71f8b32b9c344c8ae71ed93cb9c5d74b2e7091334b9c2c2c92e72fd3062c5c5ce100251738538985ceece6417384a89f9ce1aa25e7385789b9ce162e4e73bea487ec2ece766732b39d19ccbca56673b8d482efa8ce75bfd3d39c2c3cb4e70a713539c310c94e70bff3939c7ffca4e74a453139d15d484e709f13e39c20ccb8e70c333639c28cc98e70e853a39c344ca8e717133239c224c88e709133c39c2b2cb0e716d33439c5ccc90e7178b3839c39cca0e729553039d193480e70dc53fd9c228c2eb95fb386009bece1ce24fb3bd529dece16b257b386ac99ece3e2247b386449eece178a5bb386a09aece131a4bb385c89cece1c9a53b3866498ece2f2a43b386d082b52fb6708012ed9c2d34db670c4326d9c7f34eb670d3d2ad9c2cf4cb671f4322d9c230cf36709c72cd9c285cd36709ff24d9c5c0ce3670b4b28d9c5d2cc3671f4b20d9c232cfd670d132f59c5c4cdd6708932759c2a4ced6709132b59c5d4ccd6717332359c5e2cf5670c532d59c39ccd5670e332559c3864e5670a192959c35a4c5670b692159c373cf9670c812e59dcdd4d9670b292659c243ce96749490627552cebc6664b385b08ae028967174d3c59c5c8cb167090d3459d384c9167081d3859d0e4ca1673caf3059c3a74816778933f99c3934be6709db3799c376c9e67082b3b99c30acae670deb3399c7fac8e670d5b3d99c2decb6670b993599c2674966717ad3999c7eb4a6672e493199d29a4866709553e99db234ba671f053699c38449a671fd93a99dcb4caa676e333299dce148a6753853c99cf87cb2673e273499d78cc92671f173899c21dca2670d273099c7ddc82672b813f19d31f4a2995e338bb088b3adc6708012719c2d34ec6762332b19d60cccc6709c92319c3724f4670bc92d19c7c5cd4670c972519c2164e4670c192919ca3d42e65623385a6908ce18867c33872e970ce1aba6c338607930ce1cee74338bc7950ce1cb264338714910ce2e667833947a83862b0670a713419c5d349067081d3819d0e4ca0673caf3019c3a74806778933fe9c3934bfa709db37e9c376c9fa7082b3be9c30acafa70deb33e9c7fac8fa70b7b3de9c2e64b7a7099d35e9c7eb497a72e4939e9d29a4a7a76c8d31e9c7c1487a71fd93ee9dcb4cbba769d336e9d1b4c9ba70cf13ae9c2bc4aba70e6732e9c2c5c8ba70d273ce9c5c9cb3a7751304535a74e100249d385a69c74e134a51d386d29874e136e41d38b7b9fb4e16de5ed386479bb4e122a4ed387149db4e15e656d3870c99b4e13260932a369c29c4f5a770d32d69c5bc4d5a71ef12569d3c4c1b0d72d385a694b4e188662d3869e90b4e167a7cd38f9e9734e13fe6cd385bb9334e189e74d384879534e1c5264d38b5c9134e2e0678d386d99634e2e26174ab469c215491a7175507265c34e1ce250d38ba69834e3f2240d3bc499fd4e3fb25f5387269bd4e13b64f5386ed9dd4e10565753861599d4e1bd6475386559ed4e3fd65b5386ad9ad4e16f64b5385cc9cd4e133a53538f9698d4e2f5a43538fd69f54e5c925d53a5349b54e12aa4d53b6469d54e3e0a555385229954e1c22455386489e54e1912595385a09a54e1a924953a9299c54e82a65153843b9854ef0a62b80a0a9d394cfca778532f29c27dcdca733cd072f5394e17fe76538fff9594e2fee665385df9194e1b1e7a5387149694e7c5a6a5384499294e3e6672538fc58e08aa4a70a713129c310c84a70e053e29c5adcb8a70cf73629c25bc98a71f0f3a29c38a4a8a73e2d3229c216488a708930f995e14ecb26585385ff9a14e3ffe4853adc99c14e161e5053a5229814e8aaa405384199fe4e18665f9385199be4e1a264f938b899de4e11265793848999e4e2e6647938bc59ee4e2eba464cadc9dd734d72708f725c9db6f4e7270a1929c9c5da4c7270b69171350e4e2e9a7d938fd59764e10566d9384ad9364e2f5a7593958c9564e2eaa0854b2c9c39c48b27174d3cc9c7e44b3273caf34c9de24c93270e4d38c9c276ca3270ddb30c9c20ac83270c2b3f49c2dacbd270deb3749c32ac9d271feb3b49c356cad270b7b3349c2e648d2717ad3d49c7eb4b5272e493549ce294952709553949db234a5270bc53149c291485271f553e49c3244b927567d3649c322499270b413a49c3524a9270cc93249c24c4892747d104385e24e1ce2589384c69a24e2eaa489386449c24e148a50938ba69824e2f5a409397249fc4e10aa5f138fbd9bc4e1256175aa789c7f1cee271fd92b89c5d34ce274e132389c2074f627099d2d89c5fecd62717ad2589c7eb4e62765132989cac64c6273caf2189cca4cfa270c452e89c7e14da2708072689c281cea270e292a89db6f41c31651387389144e131a79138baa9644e10aa6913ae119244e12b671138fad9444ed046611384159044e1a567e1384039784e3f566e13840d94b0a9c27174d3b09c38f4ac273bef3309ca11c8c270d3b3d09c2cecb42772033509c20ac94270c2b3909c2634a42717553109c2dec84277c23184a5f04e153a7540ae09c39c4d8271f913b3e5304ede467413bf319504e95c66413861c9104e2ec27813a8099604e13c268138b7d9204e104e7013854e9710aa02767e33009c2a7480274fe33ff1d99f418795fe3bf868b8aadfc736c106f553f8e552a0c3cbbf1c2634e78557e39a298f14acfc70b4d23f1db78cf7c7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d6b2e75d5aacd9d70e5d2675c2574e9d70d5d2a75c330cc9d70ac32275cf14cf1d70a532c75c354cd1d70d132475c2a4ce1d708b32875c38ccc1d70b992075dddacfed70c0f2fb5d2a2cded70d9127b5c5d141bb1776b873895dae1486676ba4c591daebf667b6b848696dae1a1a6b6b851492dae1646736b864494dae1032636b856290dae1ad27d6bb738975ae2ffa16ceb6b5c2e649ad7796b3ab5d25acaad7498b32b5d7ecc8ad7178d3c255e5aeb886596b847f9a5ae2e3a179ea4b5c2d34e2d70c4328b5c3054c2d76f4b20b5dc9acfcd70e5d2f35c2574dcd70d5d2735c2b0cecd73c532b35c303cccd74a8b2335c294cf4d70d912d35c5d14d4d70d132535c22cc1bb1726b85a6949ae1886626b8f96909ae16ca7c6bb435971ae3e7a6c6b8461931ae13fe746b8487951aee712646bb242911ae2df2786b8627961ae110a29c6b435c300490d767ab3835c5e34a0d76c033035dd21480d70d493fd5c3504bf570b4137d5ddeac9f5757ab04b75deaedc9657ab9b938f752cf570e7123d5c2d34f7570a432dd5c3934d757095525d5c2634e7570e8d29d5c3844c7570c8921d5c2c8cfb573af52ed5c3124db57086326d5c35f4eb570d132ad5c2c2ccb573dd522d5c20b4f357096f2cd5c393cd3570b0f24d5c7db4e35769d528d5c38a4103161aba825906aead5666aabf55c2d34bd570c433755c34f49d570b3d3b55c230cf95556ab867a9c04acd57402b2355dbd2cf5570b4d2d55c310cd5577b2b2555d02ace55754ab2955d32acc5570d3d2155c2cf4f95709ff2e55c5c0cd95732e11e29532aeafc674ab916982c3aa9570a713255c21bc89570d713c55c7dc4b1570cf73455cd14c915745753855c21c4a1570c713055d5024106540ab861e9fcaea8aa5f2b869d9bcae16764f2b84159dcae1856572b8fd599cae3fd6472b85bd9262af6575c432d95d2cacd65777e3250152cae1002732b853894cae169a632b862190cae17fe7d2ba315974ae100a6d2b8602934ae1c0a752b8437954ae3ee2652b8ba1914ae19ee792ba2ba964aeab96692bb205924ae1066712b8fa6944ae1a52612b8449904ae1a267e2b8f99978ae14966e2b8489938ae10b2762b866e958ae1a22662b9d23939328c5708013d15c2d34b4570c433515d732c94570d3d3915c2cf4a4570ccd3115c7b34845709ff3e15c243cb85717033615d902c98570b4b3a15c224ca8570d133215c314c885708d33c15c7cccb0570ab33415c39cc90571f8b3815c292ca05709133015dcdd48189402b84869ff2e2f1a5fcb86269bf2ed8064fcb86a49df2e9c9657cbb7a599f2ed99647cbb7f19ef2e4d825bcb85cc9af2e187a4bcb84159cf2e167653cb8f9d98f2e3f5643cb86159f72e12565dcb8ff59b72e1d364dcb8f969d72efb6655cb85389972e188645cb85ff9e72e3ffe59cbae659a72e100a49cb86029c72e1c0a51cb86b89872e1a8641cb867b9fb2ec8165ecba2ba9bb2e11264ecb84199db2e3e6656cb855999b2e3f1646cb86899eb2e2eba5acb84899ab2e16164acb872c9cb2e18b252cb868898b2e5fa642cb96009f32e132216d8ae65d304cbca56ccb85219332e1d3a74cb851e9532e1a7664cb859d9132e105678cb86159632e426a68cbbaa09232e3f5670cb86f59432e2d7660cb8ff59032e16467f4b85cc97d2eee966df0b7a5c310c9e9716c333395dd2e14e2574b862199d2e6d4e474b84019ed2e3e5a5b4bbed99ad2eba964b4b84029cd2e140a534b84b798d2e538e434bb2429f52e2df21f0eaea5c3004da970a4326a5c28f4ea9730bb2aa5dd504ca970d3b22a5c2c8cf297082b2ca5db7c4d2971fcb24a5c236ce297177d28a5c2d94c297748520a5c3504fc970b412f25d5c84dc9773d105875392e187a764b869d9592e1676664b8b9d9192e3e767a4b84159692e18566a4b87159292e1256724b8fe59492e3f56624b85b59092e1bd67c4b846d9712e3fd66c4b842d9312e2fb6744b85cc9512ebf66644bb8259112ecb72784b86009612e2e9a684b85349212e14da4c84b825c7eb42e99504b85a69812e1886404b872e9fe2e12ba5f8b86ae9be2e19864f8b85619de2ecd16578b861e99e2e1a76478b859d9ee2e3e765b8b84159ae2e18564b8b84959ce2e3f96538b8fd598e2e16d6438b86f59f62e11b65d8b8ff59b62e2fb64d8b9e579d62e1732558bafd99962e1452458b870c9e62e1c66598b85499a62e1aa63c52a4c5c39c4e317174d28c5c290cc317720320c5c2634fd170e8d2f45c3224dd170b232745dea94ed1708452b45c31b410c5668b860791a2eb9167a8bb54596a2e1126640ab545dd02c14e14a8b85389ca2e14a6528b84a998a2e1a26428b84499f22e2ea6540aae45d902cd91717452645c3644700d748b85219522e3eba648b8f6e9122ee116788bbe099622e1646688b84869222e153a4e12b845c29c4a1170e713045c2d348117174d3f85c310cbe170a433785d12cc9e170b233b85c21ecae170c7b3385c29ec8e170e7b3d85c25ecb61775413585c20ac96170c2b3985c38aca617092b3185c34ac8617081d3e85c5facba170c9b3685c256c9a1709db3a85c5dacaa170cdb3285c28ac8a170beb3c85c39acb2170e9d3485c267492170b993885cf2bca2171f2d3085c5eb482171fad3f05d52ccbc175fb33705c7f649c1768d33b05c3434ac170c893305c35248c17700b3d05c3734b4170bcd3505c397494170d5d3905c330ca4170ac33105c7d1c84170de73e05c303cb8170e773605d902c981708933a05c234ca81727332c055902e1002440b8f899e02e14667288ac05c29c4d01708d32405c7ccc6319700ba3f99402e3e2e600b84db9002e10ee7ff385bb97fce2d6e6ff3869393fce2ff677f38fbb95fce570267f3b081959f28fe708013df9c2d34b7e77af335f9d1bcc97e709a539f9c3694a7e70c8731f9c7e9c87e71fcf3ef9c5bbcbbe70d1f36f9c24049be70b013af9c5bdcabe7089f32f9c2dbc8be709153cf9c5dccb3e708f334f9c2bcc93e70d1338f9c224ca3e7) (ReplayFast.packedGroup 6 0x17ff2bbdc7ffccef70cb523bdc5cd4f6f70989070656dee191a1748b5bdc200496f70b4d39bdc7d34a6f70ce531bdc245486f70e653ebdc3204baf70aa936bdc7ba47d194d7bba459d5eeb576557ba73d995eee70a457ba9c29e5ee7c3e597bb73d9a5ee82f6497bb11d9c5eebc66517b843b9316ac2f70b611167505eebcf67e7b874e9ba02bcf70d6106935b9ee1ac21f16a73dde9ececf7467b2b3dd98ecccf70b6104ab519ee16c2179ebd3dc2004b4f70a71353dc305494f70cf5393dc3174a4f72495313dca80484f75e853e3dc37e4b8f71ef9363dd26ec98f747bb3a3dc2204a8f70951323dc354488f717513c3dc33c4b0f70af1343dc379c90f70a17383dc3404a0f70b17303dc2a9c80f71efd3fddc5ec4bf770a5337ddddaf49f770d133bddc2dccaf771ff333ddd956c176947bb84009eeee169a5bbbb1dd9aeee1b9a4bbb8fa39ceee2f1e53bb951f85b3ac7770a7121dddba04fb7716f12eddc7bc4db7709c726ddc7f1ceb7709072addc281ccb771efd22ddc32c4f3771fbd2cddc5f44d3776a410bd8526ee100271bb85a6946ee139261bb86e4906ee2f927ebb8b9b97aee1d2e6ebb86cb93aee3f7a76bb8be895aee3dfa66bb865891aee13727abb9eaa835e2b5770801355dc2d349577563b395dc2724a5770dc9315dc5f2485771efb3e5dc309cb9771797365dc335c99770e013a5dd78eca97729e1325dd3cec89770cf53c5dc3174b1771737345dc925491772a01385dd7a14a1770df9305dc7be481770e973f9dc365cbe7729c7379dc5b14b4914f3b84ce9dcee147a573b9df799cee492a473b95009ecee1a765b3b859d9acee2e764b3b84159ccee1856533b871598cee3f56433b843d9f4ee19565d3b86b59b4ee1ab64d3b85bd9d4ee2db6553b8b7a994ee1802453b8bfc9e4eeddb6593ba3819a4ee75a2493bbd429c4ee1a92513b86a0984eefd0a413b9e0f9f8ee1a323524af1dc29c4dc771f17271dc30e47a8d763b9ea3829c2ac771fd93a1d598ee1002463b85389e8eec4765a3bbe219a8ee3e024a3b8b789c8ee3de2523b84e398faac4770801211dc29c4f87708812e1dc33c4d8770af1261dc285cf3d5743b8400950ee1802643b85a6910ee1886783bbd4d960ee91b6683b86e6920ee12ba703b86ae940ee1986603b8561900ee3e8e7fdb86f397f6e1cee6fdb94f093f6eb5b677db84ce95f6e147a67db9df791f6e492a7bdb950096f6e1a766bdb859d92f6e105673db861594f6e3f5663db843d90f6e19567ddb86b59776e1ab66ddb85bd9376ecfe275db8bfc9576e78a665db85299176e1a2679db84899676e116669dbb76d9276ef50a71db86a09476e168261dbbf429076e19027edb84b497b6e132209d8b76dc39c49db70a433b6dc2634adb70e8d336dc32248db70b233d6dc29149d095adb84009ab6e14e24adb85ff9cb6e2ffe52db8fff98b6e182a42db9e299f36e14a65cdb84a99b36e1a264cdb84499d36e122654db8ba99936e18a644db84f99e36e1baa58db85289a36ebc9a0c50a46dc2004e1b70a71286dde56cc1b7625b206dc2204feb709512fadc3544deb7175127adc33c4eeb70af12badc285cceb70d0123adc5dc4f6b779eb2dadc33d4d6b70b1725adc310ce6b717ff29adc3054c6b70c7121adc294cfab776bd2eadc344cdab70b7326adc7fcceab7090b2aadcc204cab70b4d22adc5db43dc9795b84009656e14e2695b8f809256e2de2715b8f789456e138e615b8bfd9056ec7d67e5b862e9796e54026e5b9b689396e492a765b9e8a9596e18a6665b84499196e12a67a5b9cc49696e18e26a5b84839296e2fa2725b8f7c9496e662a0a06b12dd5aac84b76c5b3e2dc21dcb8b716b7222d5b16eef367c42a62dd710ce8b77c432a2dd558cc8b709b7382d5116ec336785bb02d9616eb886685bbe219216eaac6705b85bb9416ede460bb6b02dc305480b7779b3fcdc2ddcbf371f7737cdd006c9f374781045b5de6e1486579b98f099e6e18ba479bb3ec9ee6e147a5b9b9df79ae6e61764b9b95009ce6e2f8a539b8f7c98e6e1a76439b859d9f66e6d4e5d9b9b689b66e10564d9b86159d66eea82559b872d9966e2d76459b86ad9e66e1006599b85b29a66e3e2a499b90d79c66e121a519bb73882c8ac337080120cdc2d34fd3709a52f4dc2e94dd3709b7274dc227ced377c432b4dc3174cd3767d9234dc37e491117a9b840096a6e169a6a9b8bf492a6edfd6729b84d294a6e1b4a629b864390a6e3f4e7c9b8fe79726e2dde6c9b8ff79326e1a3e749b84809526e1602649b85669126ead56789b844f9626ed236689bae219226e16de709b840e9426e122a609b8bb99026e3ee67f1b847997c6e19e66f1b857993c6e1a26771b8b8995c6e1126671b854991c6e13267b1b8ba996c6e11666b1b856592c6e3fa6731b862994c6e1ce6631b846590c6e12667d1b9eca9746e7e4a6d1b870c9346e3e06751b84419546e8a36651b8fde83aa28a3728553c8dc5d14b2370ad91dc25a46e182a491bbdc49c46e8036511b8b7b9846e14e2411b85ff9f86e2ffe5e1b8fff9b86e539a4e1baec09d86e1126561b85a79986e12a6461b85199e86e2df25a1b84389a86e18e24a1bb2429c86e2e62521b84e89886e103a421b84f89f06e58025c1b870c9b06e14324c1b86699d06e1a26541b84c99906e3f26441b86399e06e2de6581b9d7a9a06e1396481b86ea9c06e3f32501b9eca9806ecde60c50a00dd02acffd7178d2ff5c31349c956feb853893fae87d677ebacf595fae2de267eb8f7891fae3e8e7beb84e396faec7d66beb867a92fae3f8e73eb916394fae143a5c22b1f5d304c1b0d43eb84009f7ae14e25deb84a89b7ae1aa24deb86789d7ae15e255eb86f3997ae142e45ebb1c29e7ae98260e66acf5c2d34d3d70c4324f5d86ace3d7081d28f5c28f4c3d73bef20f5cc2ecfdd70d3b2f75c2cecddd71f3b2775c20acedd70c2b2b75c24accdd71fcb2375c7eacf5d70b6b2d75c37acd5d708db2575c21ece5d71feb2975c356cc5d70b7b2175c5f6cf9d7))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99138b3c34842db1516785a69859e18864167bc339f99e2f9a5e678fa19b99e138e4e67850b9d99e199a56678f669999e16ee466784879e99e78a65a6784009a99e14a64a6787299c99e12a6526786899899e2e26426784499f19e12265c678ba99b19e11664c6784259d19e2e6654678bc59919e18a644678739980aaf0cf08012c33c29c4d0cf5fa72433c2204e0cf09512833c349cc0cf0e672033c5c9cff4f2dc7063857e9e14e26fa7a6d393e9e148e77a78b7795e9e16e267a7847891e9e10ee7ba78bfb96e9e133e6ba7ba1892e9e10e273a7863894e9e116263a785e890e9e6e4e7da796009769e7c666da791268f4b29b4f5cc73ad3d431cab4f1f5d32d3c2f748b4f1edd3cd3da69cb34f7a070b7b5a69ea34e49a7af039c69e986209f6a8d3c2edcc34f08b720d3dc11cfd4f61272f53c7ddcdd4f1f2d2753d449ced4f0ce52b53d9c9ccd4f68a72353c3994f54f0d112d53c2454d54f17732553c7dcce54f0d132953c5c4cc54f17532153c274cf94f0acb2e53c364cd94f16d32653c2fcce94f0e0b2a53c252cc94f54fb2253c5b04f14f08a92c53d789c196d68a7adc39229e112670a785599429ee7a260a784009029e1b227f278ba297c9e2e626f2785ec93c9e176277278f7495c9e573a0a52b393c29c48e4f0ad13d93c2744b64f0bd13593d6e1c964f08933993c314ca64f08d33193c2f4c864f09f13e93c3524ba4f0d913693c5d149a4f17313a93c2144aa4f17493293c38448a4f088d3c93cf854b24f0d0d3493c2524924f2ac13893cc0d41ad551279ce982d32c24f70472093c7ddcfc4f70271e295789e2e9a6e2785219389e1682762787329589e1a22662785e89189e2d827a2785149689e904e6a27b5c39289e2e46722785919489e10f66227b6839089e10567c2786869709e11566c27850d9309e12b6742784ed9509ed1a6642787269109e10da78278baa9609e18f26827ae0983952904f56c705215c09e1002502785389809e169a402785219ff1e17fe5fc785299bf1e1ca64fc784a99df1e1aa657c7868999f1e2e2647c784499ef1e15265bc784899af1e17264bc78ba99cf1e13a653c7845998f1e161643c785659f71e2da65dc78b999b71e2f164dc786299d71e52aa55c786c59971ea9f645c78f969e71e113a59c78fb69a71e7d1a49c790469c71e17b251c7a7269871e145241c784609fb1e406a5ec786c89bb1e16824ec7865b9db1e13e256c7854499b1e2f1246c7b6839eb1e181a5ac785919ab1e1cfa4ac784319cb1e2ef652c7871598b1e175642c7848d9f31e1c620c78ae63c2004d98f1f012663c5fece98f0d872a63c201cc98f3d152263c7e4cf18f0c532c63c344cd18f08932463c2c2ce18f0a332e225431e908e60c784fb9031e116e7f478b7b930c2be8f355537a3c2c2c9e8f1f0b3ba3c344cae8f089333a3c294c8e8f08d33da3c21c4b68f5ebd06385ad1e10024b4785389cd1e198253478b6898d1e122a434784f89f51e2d6a5d4786699b51e3e064d4784c99d51e13963d94aaa3c2004ca8f0a7122a3c244cf28f17532ca3d5ed41901694785a69251e14a6714785a99451e61a6614786899051e13267e4786f19791e16166e4785659391e19967647be91820b2ac8f0afd3323cf14c8c8f0b533d23cc34cb48f09933523c378c948f0ccb0f815c91e2ee65247b542833cac48f08012123c29c4f88f4a452e23cb71cd88f08712623c31c4e88f17312a23c22c4c88f5ebd2223c27c4f08f3e332c23c5b44d08f3b9d22ba5211ef40e7f86b823d6ff4a08f35553023c2c2c808f6dc91a0e5fe1ebc0e5f8785db9be1e8f0e4f87adfe9de1e78a657879aaa99e1e46aa0a52a3c3c7ddcf70f61871e2956e1e3e265386b5c3c5ffc970f1fff39c3c383484995387840098e1e1902438784c89f61e11625d878f7490f42db0f087b26c3d961ceb0f082b2ac3c25ac1291658787389161e10f6798784bd9661e1056698786959261e13b6718787358a21aa30f7e0707265861e14e2418785a69fa1e18865e8785219ba1e14a64e8787299da1e12a6568786a999a1e1a2646878b899ea1e11265a8785499aa1e12264a8785c99ca1e2ea6528784e998a1e1616428785659f21e1b265c878b699b21e3fa64c878b999d21e2f16548786299921e19e64487aa7d9e21ef20e5887a3e89a21e13e2488785a09c21e1cca508786889821e2da2408785449fc1e2f125f078b609bc1e181a4f0785069dc1e14525707845499c1e195247078f619ec1e196e5b0784169ac1e18c64b07b5bd9cc1e103a5307b68398c1e16464307873e9f41e2fba5d07bc828218ada0f087b2683c20acea0f09ab2a83c286cca0f0e312283c25f418f1790784009641e169a690786c89241e10a2710786889441e411a610786409041e3dd268a4bf03c824c13b55e0785ff9b81e2ffe4e078fff9d81e78a6560785299981e12a6460796e390752f40f08012d03c2d34d40f0c432503c5ffce40f09a52903c3694c40f0ba52103c2b34f80f09cd2e03c26dcd80f0b6f2603d83ece80f171d2a03dafecc80f17532203c7d4cf00f0d132c03c5c4cd00f0a532403c37cce00f0a0b2803c392cc00f080b2003c342cfff70d4b2ffdc21c4dff733bd27fdcb8aceff717312bfdd6feccff70e4323fdc2a34f7f70dfd0f5a56fee18fa4f7ab5fdc29c497f763fb39fdc224ca7f7095310a358fee14e243fb85ff9f7ee3ffe5dfb8f699b7ee17a64dfb8f999d7ee1ce655fb8fc5997ee3d9645fbaa7d9e7ee8df659fb84f89a7ee162249fb84e89c7ee18e251fb8bc4987ee1ca641fb85069fbee2e265efb8bae9bbee17e64efb84a59dbee12b256fb865a99bee1c520c7ca37dc310cf5f70d912d7dc5d14d5f71731257dc3714e5f70871297dc5d24c5f70e53217dc3234f9f717132e7dc7b0cd9f70bf3267dc7c8ce9f70ca30b9a553ee14e264fb8621913ee2d8a78fb8742963ee130a68fb84f8923ee3d8670fb86c8943ee2e625b7ab07dc29c481f709153fbdc5dccbef7254706795bdeeb4f233cca7bdc29c4eef7) (ReplayFast.packedGroup 6 0x1f05263bc5e14e8ef0da32a3bc3224c8ef0c0d223bc36341c9978778521961de2e4a68778452921de102670778bf1941de16466077843d901de14f67fb7841597ede1c566fb7867593ede3f3677b7851595ede6e8267b784cc91ede18027bb785b296ede10d26bb7942787c52976f0a4339dbc2ffca76f1fff31dbd7f5c876f7ab73edbc5c94bb6f08a536dbc384c9b6f08133adbc5f8cab6f16ff32dbc7b1c8b6f0c173cdbc28dcb36f1faf34dbc247c936f0abf38dbc2dfca36f0cdf30dbc35dc836f0b233f5bc21ecbd6f0a7b375bc20ac9d6f0e2b3b5bc33acad6f1f9b335bc28ac8d6f179d1c5d5eade17fe5ab78fff9aaded06e4ab7a25b9cade2dfe52b78f6398ade3f5e42b7855f9f2de16fe5cb7866f9b2de1aee4cb7927a9d2de1c5654b7842d992de2f3a6c00a25bc7ffcf16f57372c5bdfcdcd16f08df245bc5b7ce16f0b2f285bc5edcc16f0939205bc31746f797f37bd9b97cde3d6e6f37849c93cde18ba7737985d960daae6f0c77339bc24e48e6f0c5d1ed35ecde986e5b37a99b9acde143e4b378f8f9ccde57025400a99bc39c4c66f174d219bc290cfa6f6c372e9bd90dcda6f172d269bc24f4ea6f0dc72a9bc7afcca6f092d229bc5f0cf26f17772c9bc24e4d26f0c5d249bc9254e26f3a95289bc20acc26f1fcb209bc7eacfc6f72372f1bce2ecdc6f70e9271bca76cec6f085b2b1bc2534cc6f0d4d231bc38acf46f0d0d2d1bc2a6cd46f0c89251bc2324154972378bfc948de1bf2623786ff908de149e7c378fde970de3eea2abeb61bc28b42e994c3784f09d0de3ff65437849c95d5ac86f24f5221bc38acf06f085b2c1bc3a74d801683785ff920de3ffe703785b3940de182e60378593900de12727fd7862e94802bfaf0e7137ebc2ffc9faf1fff3bebc3294afaf0b2533ebc7c948faf5dd73debc3424b7af0b0935ebc2bec97af0b6739ebc7f9ca7af0c1731ebc345c87af0b273eebc31749e015dd78ba69b75e17fe4dd78fff9d75ee3ae55d7866f9975e2f6e45d784ce9e75e617659d7924a9a75e192a49d7853682662e3af0bff28ebd5b5cc3af0a2f20ebc37bcfdaf0a1f2f6bc247cddaf1f1f276bc36dcedaf0c5d2a0055b5e17fe66d7a26b91b5ed5ae7ad78b6396b5e157e50d6b56bc39c495af62d7396bc2784a5af1f092bab58b5e1ce242d785219f35ee6ae5cd78bfa9b35e3fea4cd78f6b9d35e18ee54d785269935e18ba70e8a26bc2ffcf1af08872c6bc315cd1af1faf246bc7adce1af0c5d27ec5435e17fe60d7bbab9035e3d8e7f57851b97d5e1aee6f579e5793d5e2f3a54e8bbabdcd5caeaf0ac733abc5f1c8eaf1ffb3dabc317498015b578ba69ad5e14864b5785ae830f2e6af0e9d1df754d5e17fe6357850990d5e1c261efebeabc216cbaaf1f251a7a5b55e17fe4d578fff9d55e1c6a5557841a8337acaaf0b4d22abdf48c5601795784009655e169a6957a6bd9255e2fb271578f929455e3f8a615785129055e1a4a7e57849c9795e1c726e57b7739395e182a7657867a9595ec4ae665784e49195e1b927a578f7d9695e184e6a578bcb9295e19ae72578f8b9495edcf6763ab12bc200484af0a713e2bda15cb8af0881362bc254498af0d513a2bc33c4a8af0af1322bc379c88af0a173c2bc349cb0af5e7b31c25a15e1002485785389c15e169a505786219815e1486405785ff9fe5e2ffe5f978fff9be5eaa2e4f9784d29de5e1b4a579785d299e5e190e47978fe79ee5e2dde5b978ff79ae5e1a3e4b9784809ce5e160253979f1398e5e2dee4397844f9f65e539a5d9784499b65e12a64d978bf99d65e1816559784389965e18e2459784989e65e2e62599785689a65e13a2499796009c65e13e2519786899865e3ea6419786699fa5e3f265e978b799ba5e75ea4e978b899da5e1326569786ea99a5e1c22469786859ea5e13965a9786289aa5e15224a97bc4b9ca5e3d865297854698a5e2e46429784de9f25e3d6a5c978b9a9b25e2efa4c9786069d25edb0e549785919925e3dba449787469461af12f0e712c4bc318cd12f08fd244bc7ad4e12f088d284bd0c5cc12f7b17204bc3934fe2f09db2f8bc376cde2f082b278bc30acee2f0b6b2b8bc35acce2f0cc9238bc252419117b17873896c5e14866b17848692c5e1a1a7317859194c5e191263179b52831ea862f0a433e8bc39acba2f28e5368bc34ac9a2f090d3a8bc25ec16455517ac0b9945ee70a4517a9c29e45e7c3e591786b09a45e1002491785389c45e18865117843b9845e16ee4117845b9f85e3eee5e1785309b85e3f424e1786409d85e1226561785899985e3e26461786899e85e2e265a1784499a85e15a64a1786399c85e1ba6521784699885e3d964217aa7d9f05e7b2a5c1786e29b05e2e8a4c178fa29d05e13e254178f619905e1622441784e89e05e141a1788ac0bd7f9cd02f0877240bc2ddce02f16b7280bc39dcc02f17fb200bc7ddcffcf55813a7e57f9e14e26fe7b7a593f9ee7ce77e78b7895f9e3e8e67e784e391f9e3f8e7be7916396f9e143a6be78bb492f9ed37a0a18b9f3dd79ca7cf09af31f3c21bc87cf096f3ef3d7924bbcf0c7136f3d52ac9bcf0bd12bd55d79ea3ce55e7acf39979e121e45e785879e79ebc923c52acf3c2d34d3cf5e0724f3c3334e3cf1ecd3d335479e169a61e786219079e1cba7ee784ae97b9e1aba766ab773c2d349dcf0c433b73d85ecadcf42e73373c37348dcf0bcd3d73c3974b5cf095d3573c357495cf0cc33973c2b0ca5cf1f473173c379cecd542e784009f39e169a5ce7b4739b39e13924ce786e49d39e3df654e786139939e2f2e44e7866b9e39eec761f16ac73c5d1450a968e785389239e188670e7a8b39439e100a60e786029039e1c0a7f67858397d9e134e6f678fe793d9e10de776786a195d9e2d6e6767871791d9e19ee7b67ba1896d9e10e26b67b1b392d9e7c667367987a94d9e12523726b1b3c200486cf640b3eb3d15d4bacf089336b3c20cc9acf1f333ab3c2accaacf1f8b32b3c344c8acf29813cb3c244cb2cf0d1134b3c320492cf)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0b39d7de2bc191553af873898ebe1b7643af8bdd9f6be10565daf87159b6be3f564daf85ed9d6be129a55af86a6996be131a2d34a2d7c38e4f35f6c8d2557566be169a69af8f96926be105a71afb9ba946be2fba61af8bb4906be3eba4e4cbf57c210cbd5f0a7d16865babe2e9a4eaf85cc9dabe8d1656af860799abe187a46af92ab9eabe3f5a6c8cad57c38e4cd156aaf84868b922955f2557061e5cabe2fd652af8ff598abe105642af86159f2be3f565caf843d9b2be1bb62900a657c2c9ce95f17772a57c7adcc95f1ffb2257c21dca9f978af8689962be2e2668af8449922be132670af8fc9942be166660af8639902be17167f2f865997cbe18966f2f8749980aa9e5f0b7537a55dcbe3f6a572fbcab85f7ace5f0bff2397c7ffcf65f17a12d97dd8bcd65f0a5d2597c331ce65f17e72997c7f5cc65f0baf2197c307cfa5f1f3f2e97c35fcda5f177f2697c7d7cea5f0e132a97c28d4ca5f467b2297c3584f25f0e772c97c24e4d25f0c5d2497c9254e25f2a012897cefbcc25f277b2097ca2bcfc5f1fb52f17c33d4dc5f0df92717c7be48f75762f86b0958bea05e662faa17918be4fc27a2fba17968be43566a2fb617928bec2f6722fbe17948be1c26622fbc17908bed05e5c2ebe17c2ffc78915c2f849c930bad85f1fff1f5e530be146a4f00ba17c2d841b0d542fb0bd990be17fe442f84ce8f122f05f0b610fcf560bef2ae0846b417c2d84125d482fbcab838fae05f65570f81540be1ce2602f85ff900be3ffe7fcf860a97f3edaae6fcfa5db93f3e3f6a77cf867a95f3ebb9e67cf868491f3e16127bcf857d96f3e16ce6bcf8ff392f3e182e73cf868b94f3eda0263cf870990f3ebe1e7dcf849c93c02bb9f080136e7c2ffc9b9f1fff3ae7d7d3cab9f0d5f32e7c337c8b9f0adf3ce7c5e1cb39f1f8734e7c5d5c939f08ef38e7c5edca39f1edf30e7c384c839f5f0f3f67c24e4bd9f0a613767c7e849d9f0c813b67ceafcad9f09133367c2c4c8d9f1f133d67c324cb59f0e933567d31f4959f0e8f3967c344ca59f17133167c224c859f0a933e67c264cb99f0df93667c2d2c999f1fb33a67c7b2ca99f1eb33267c322c899f3d953c67c34e4b19f5d8f3467c233c919f50cf3867c9254662950cf8fe59833e105640cf86759fd3e3f520998afa7d883cde9f0e1327a7d7c3cee9f508f2ba7c24e4ce9f534f23a7df53cf69f0a872da7c28bcd69f0def25a7c287ce69f1f1f278054d3e1ce2634f8b8490d3e3e124c36bea7c2004ba9f174d36a7c290c9a9f498f3aa7d2c3caa9f172d32a7c24f48a9f08bd3ca7c32f4b29f0abd34a7c371c929f1ebf38a7c37fca29f0a6130a7c7e84829f72373f27c3204bc9f3abf3727c244c9c9f0b133b27c7c4cac9f0c933327c3a4c8c9f4c7d3d27c293cb49f0d133527c5c4c949f08933927c2a4ca49f09933127c294c849f0b4b3e27c7eccb89f1ecb3627c7acc989f0c8b3a27cf654a89f0d393227d763c889f0bcf3c27cb96cb09f0c013427d163c909f0ceb3827c2baca09f082b3027c30ac809f0d1b3fc7c386cbf1f4b8f37c7c27a49f1f0d413bc7c5ea4af1f17b933c7c21e48f1f0bc53dc7c2b44b71f08f935c7c24c42f614b8f867c9ce3e3ef2538f849898e3e178a438f8bd89f63e15a21fb8aec7c2d34db1f1efd26c7c32c4eb1f57892ac7c35e4cb1f1f6d04165163e1d32798f998a9663e12d2698fb84782f3a931f080138c7c5d34a31f0d2d30c7c231c831f173f3f47c7dfcbd1f5b573747c33fc9d1f0d3b3b47c5cecad1f0a613347c7e848d1f082b3d47c38acb51f0c813547ceafc951f1fcb3947c5baca51f09133147c2c4c851f0c933e47c7e3cb91f0d133647c5c4c991f0a933a47c37e4a91f0b4b3247c7ecc891f1eb33c47c3a64b11f33153447c25a4911f1ecf3847c7bf4f6ed508f8bbb9823e12ee408f86db9fc3e3ff64b0eaf87c2004de1f081d2787c3174ee1f08772b87c2ddcce1f17fb2387c7ddcf61f0a612d87c7e84d61f4c7d064052c3eda1e730f863b94c3e3d6e630f8bfd90c3e9e027d0f8bec9743e1c726916b687c24e49a1f450f3a87c27ecaa1f0c573287c7b5c9e01450f87389e43e1486590fa8879a43eb41e490f8bfa9c43e101a5c98a887c39c4c21f0a432087c2414fc1f0b052f07c5c1cdc1f0caf2707c29bcec1f1ff12b07c35bccc1f3abf2307c223cf41f0df9347c5683e492a6a0f95009283e515e720f86fc9483e3df263bab107c2004841f0bff3e07c2bfcb81f16ff3607c5b1c981f1ec73a07c28dca81f1faf3207c247c881f0cbf3c07c2afcb01f0b7f3407c35dc901f1eff3807c2984a01f1fa13007c3204801f09133ffbc2c4cbfef1f1337fbc3a4c9fef4c7d3bfbc344cafef171333fbc224c8fef09933dfbc2074b7ef0ad335fbc31cc97ef0b4b39fbc372ca7ef0dd331fbc234c87ef1ecb3efbc322cbbef3d9536fbde1dc9bef7ef73afbceafcabef084f32fbc37e48bef46f73cfbc2b24b3ef3caf34fbc213493ef1fab38fbca594a3ef261930fbc20ac83ef1f9b2bdb5fbde14e25ef786219bbde17fe4ef78bec9dbde147256f7870799bdea9f65c16a37bc2d34f5ef0bff2d7bd93dcd5ef5b77257bc7e6ce5ef085b297bc296cc5ef082b217bc38acf9ef0d2b2e7bc7eacd9ef087b267bc2a6ce9ef0bdb2a7bc27acbeed64f785a6913de17fe78f78fe5963de145668f78415923de1c5670f78675943de193660f784ed903de18d67f77853d97dde13326f77bf3b93dde105a7777857e95dde160667778fd491dde3f7a084ebdbbc32c458c95b7785a69adde17fe4b77abdb9cdde19d65377857598dde2dd6437784159f5de18565d7787159b5de3f564d77843d9d5de18765577854d995de17b64577bf3b9e5de105a5977857e9a5de1606497785b29c5de2d7a51778fde985de109e41778fd4839b2fcef0e712f3bc2d34dcef0c43273bc290cecef0bff2b3bc2ef4ccef5789233bc22b4f4ef2abf2d3bc7bf4d4ef08fd253bc213ce4ef09cf293bc7b0cc4ef1723213bc2c8cf8ef0cc52e3bc2a94d8ef) (ReplayFast.packedGroup 6 0xac72e5fc7b1cd97f17c7265fc2824e97f6e9f2a5fc384cc97f48bf225fc7fecf17f0c392c5fd09f4d17f171d35af522fe127270bfaaa0942febe7e60bf840e902fe18ba7f3fadfe82e1abe7f0a43379fde8449a814f3f85ff9dcfe2ffe573f8fff99cfe967e473fad9f9ecfe182a6e3ead9fc7ffcd67f75df054f52cfe1ce2733f85ff94cfe2ffe633fb74f90cfe9c7e7d3f8684974fe16126d3f84f3934fe3fce753f860b954fe1a2e653f8709914fec27e793f84b3964feb7fa693f840e924fe2e3a713fb9e4944fe12720b26b09fc3054827f0bff3f1fc5ffcbc7f1fff371fc7f64d3bd4e3f85ff9d8fe2ffe563fa81f998fe145e463f86f79e8fe2fde5a3f850f9a8fe123e4a3f8f8f9c8fe1c26523fa21f988fef87e423fa1a4836daf87f09392e1fc3174d87f6485261fc37e4e87f1ef92a1fc2a3cc87f66410ba7510fe2ede783fb81f960fe1272683faa81920fef7fa5090b81fcd0d4b7f9503f85ff980fe2ffe403fb6ef9ff7e18ae5fdf8f6b9bf7e1bae4fdf841b9df7e146e57df859b99f7e1c2647dfaeef9ef7e12725bdfbeef9af7e18ba4bdfb2429cf7e1bf253df8f7c98f7e132e43dfb32082e5afbbf570306ab5777e86920896b6efd267c9bbf52df2aef5d77efbde5bfcaaefc7f64f3bd65df8f819177e11fa606ebcefc2ffcb3bf5adb31f75a77e78a649df85299c77e12a651df86899877e112641df84899fb7e2ea65edf86299bb7e13e64edf86ea9db7e18a256dfad6f82942cdbf0955236fc28ecf5bf0e2b05ad56b7e10026adfaf26829c295bf0801396fdc47c14e152df873898b7e148642df87099f37ef6be5cdf8bfa9b37e3fea4cdf84069d37e1a4654df845f9937e1b7e44dfafaf9e37e3fb258dfa06f9a37e3fee48dfb7bd9c37e18ee50df849c9837e18ba675ea06fc38e4febf0e9d2fdc57d7e1b3e6f5fadfe93d7e103a775f9e1a95d7e1272675fbac291d7e164a3da6bdafdb97cb6bf0e6f21af5ad7eadde3dd4a5afc37e4e6bf1ef929afc223cc6bf664106a750d7e169a7d5f9e299757e86926d5f85299357e16a6755fbb5e9557e3d6e655f86899157e1326795f840e9657e1272695f8b599257e2f66715f86659457e9b0a615f86fc9057e3df27e5fb9249797ecb3e0d4eb72fc290c9cbf5f9f3b2fc208cacbf705f332fdc97c8cbf0c393d2fc5ddcb4bf485f352fc305494bf0c5d202f5c97e90be525f860a9897ed932425f862e9f17e2eee5c5fa9b79b17e10024c5faf249d17e10e2545f86389917ed0de445f84589e17e1a26585f86409a17e2e823af4a42fd6ff414bd705f840e9417eff3e605f860a9017e3fb26c98bfcfdf7bc14bd5f9fb34f9be7ef2ae4f9faa0f9de7ef33e579fb24299e7e45a6479f85a69ee7e86925b9f9e299ae7e12ee4b9f85299ce7e16a6539f86fc98e7e3df2439f86899f67e13265d9fb9249b67e3d9e4d9f8b599d67e2f66559f86659967e15fa459f8fb69eddaf33f081d2ccfd4fbcd33f0c5d354c5267e17fe719f8bff9467e10fe619f863f9067e1cfe7e9f875797a7e1a7e5fbcb74fc2ffc9d3f17ff3b4fc2f54ad3f17d5063f59a7e1486469f85ff9ea7ec43e5a9fb38f9aa7e114a4a9fa84f9ca7e1c26529f8bf198a7e1026429f85919f27e14f65c9f87159b27eca3e4c9f85ff9d27e103a549fb9379927ee13e449f8bce9e27e1aee589f9e299a27ed28e489f857e8a91ae13f0bff298f5427e17fe609f8bff9027e18fe7f1fb15e97c7e1bba6f1fab0a93c7e103a771faa2a95c7ec2de0b9eb38fc2ffc8e3f17ff3d8fdcfbcb63f6e1f318f5ac7efdde4b1f87159cc7e18d63ffea98fdf9bc10bd631f85ff90c7ebb7a7d1fa68f9747e795e6d1faa8f831aa9a3f0bff3a8fc93d4aa3f0e2b328fd647c8a3f085f3c8fd7d1cfc3d591f85ff9a47efdde491fa1a4835dae23f0d11288fc2c44c23f0c81208fc3a4413e17e1f85ff9787ec2de085eb70fd0d24a9f94e1f8fd69edbaec3f0a432b0fc3894cc3f3caf230fc7eacf43f0e6b2d0fc20acd43f0d2b250fc35ece43f097b290fdaabc1645621f85ff9087e2ffe7c1f85bf9707e10fe6c1f87099307ed03e741fadab9507e2fb2641f849c9107e1c72781f84bb9607edef60a0eb40fc39c4903f0d3b380fc7ceca03f57ef300fc20ac803f092b3ff7c2634bfdf1fab37f7c5f6c9fdf0c893bf7cf2bc4c6957ef869d99fbe3e7647ef84159efbe12565bef8fd59afbe2fb64bef9e5782532e7df5fbd063f54fbeb7fa1f9eb1f7c217c87df4eef3ef7cd554bbdf0b0b36f7c7c2c9bdf0c8b3af7c344cabdf089332f7c264c8bdf0a533cf7c234cb3df0e9334f7c31c493df087138f7c2004a3df0a7130f7c274483df0bd130bc5fbbe14565eef842d9bbbe6da26c00a777c2ffceddf5bfd042f55bbe14e266ef85ff91bbe2ffe7aef8fff96bbe16166aef8f8592bbe1a2672ef844994bbe3f2662ef852990bbe2de67cef8469973be1baa6cef8628933be14a274ef8638953be10e264ef87449bad289df0bff3c77c5ffcb1df1fff3477c5e8491df762f3877c21fca1df0c7f3077c39fc81df17473fb7c279cbedf0dd737b7c3abc9edf17ef3bb7c34fcaedf52bd0baf59dbe12b6476f96ca9e9f2f6df1fab2db7c37acd6df3caf25b7c2e64e6df72af22d754dbe169a636f848990dbe3e267d6f8749975be1a266d6f8449935be1326756f8419955be1696656f8f65915be1916796f850c965be7b2a696f8f81925be1106716f8476945bea992082cb0b7dc9bc82df514d3f37c2004bcdf56473737da51c9cdf686f3b37c21c4acdf0c713337c344c8cdf17313d37c22c4b4df17733537c2d2c94df6b4706405c9be1226526f8f89989be1d26426f86899f1be11265c6f84c99b1be16964c6f8f659d1be1916546f9eca9c0bac8df08712237c31c4f0df0d212c37c23041901686f8438921be18e2706f8b98941be11625546b037c220c80df1f033fd7c2bf4ee855faf85ba92a22df5f4caf27d7d958ca12177af9853836eaaf5f080133d7cf8cc8f5f0b1d3dd7c3874b75f0b0b35d7c5c2c975f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6418521b5907948296418712b9906795ea6418fd5b19061cd686418415be9061a56ba4186bdb690612f69a41b557ba9061646aa419e0985cbb9483172f4520c5d35e4832c4d5920d2abda4830ddb4920c2435c4830c2b5120c2ded84836aaf4120c7e15f8830c455e20c5eb5b8831f0f4e20c33ddd88309555620d902d98830e294620c3844c8a5f4418600ad1063f22d4418f70a5106150216e0f220c3a7548830b750717711062f428441dc20be106b85e3e1edc20c2d85b0830e2f4c20c31747c3de8418400aa106169ac84185ffa21062ffef0418fffac107e102d0418752a4106134ae04186d2a8106174ac0418643a01061d0eff818fd3afe0618cedf81872ba7e06185eef818fb7abe063ddecf8185f7a3e06103ef781870fade06163ed7818480a5e061602e7818566a9e061c26c781851aa1e07b702fb818fdaaee06f2ae0ceeedc0d99f53703e88175c0f6205570309b765c0c30e51703c98179c0c23d56703171d69c0c24552703177371c0c7dcd470308f361c0c33cd07030af37ec0dc91d7b030d136ec0c5c4d3b03089376c0c2a4d5b03099366c0c5d4d1b0308b37ac0c2b2d6b031fd36ac0c314d2b030e7372c0c354d4b0308cb62c0c24cd0b033d957cc0c31c573033f256cc0c38653303088374c0d146d53030cb907547260616de8981874ebc606b652b181995ab46063e4a91818fe2b8606144aa1818692b06062dee8181927abfa06539abe818715b7a0611269e818515bba0611d6ae81848db3a062e368e81842dbda0612a6b6818605b5a063e969681ac1bb9a07c902a6818fbab1a0618e286818438bea0615a2ba818498b6a0618029a818538baa061886aa819cc4b2a062e628a81bdc4bca06169eb28184e8b4a0615f292819600b8a0613e2a2818bbeb0a061a2682818669bf20675eabc8184c9b72061c229c8184e5bb2067b2aac818581b32062d7a8c8184debd20618f2b4818f61b52061b8294819ddd9e25bc9030c015240c5d3589030ca14240c37a5f1030d415c40c7fb47969d881849ca6206133a7520f440c2d8551030d616440c2dbd11035cff04db7c2061002b0818538b420617fe90818bffb82063ffea081e600b02061ca2808184a8bfc061aa2bf0185a8b7c062df69f018513bbc061b4eaf018433b3c061ace8f018673bdc063dceb70185f3b5c06102e9701870bb9c061c26a701851ab1c071a0287018bd0bec073602bb01af3db6c0616c2f200cd80c7ed5d6035e7b5580c2d85960309394580c5ec5e6030e675980c294da6030b534980c3175c6030d135180c264d860324954180ca805fa0328af5e80c5ecdba030b0b4e80c2b2dda030ccb5680c7be59a033d954900634076c02f501861cad4074202d501f280a5406c70ac500f280d99f54a03be016280c399d0a03171d7c80c7ec572030b4d6c80c294d32030d537480c2d4d52032a476480c344d12030a937880c264d62030b0b6880c2b2d22030e337080c332ca7fda1018fdab0406ccfa8101df00bf80616ea0e66df00c3a75bc0332b54f00c5c9ddc030db15700c294d9c0334534700c344dec030b0b1eea6d8061a4ed601849ca58061b62e6018529a980616a6c6018689a18061326fa018bd9ae8061616da018565a68061996ea019ecaaa8076402ca018fdaa280611eaf201ae7f8399b6403a2016900c7be524030aa77100d763ccbbda201fe00b08061cce8201862e99f63f80335552fd76f006f2ae1766ee00c39c538030a437600c5fd558031ff50526730063eea8c0185ffbd0062ffeb4018fffb5006e3fe940184f0b900615f6a40184fdb10062e0e84018543be0062f0eb8018723b6006168e98018463ba0062d8ea80186e3b2006ce5e88018709bc006146ab001a1ffb40061b0e9001bfffb80062ff6a001849cb0006b05e800184ce8bffaffff0b4d2fffc30e4dfff171d27ffcf454efff1f932bffc314ccfff4c2323ffc344cf7ff08932dffc2c2cd7ff0acb25ffc28cce7ff1f4b29ffcf654c7ff496f050c50ffedbfe7dff8bfd977fe18ba4dfeb6ffc30e4e7d54dff849c9d7fe540255ff924a997fe6da245ff94579e7fe1bf259ff8f7c9a7fe140e49ffb3208241ae3ff0bff28ffc5ffcc3ff1fff20ffd13bcfdff76bf2f7fd2bfcddff087f277fc31fcedff0e7f2b7fc5d1ccdff09e7237fc375cf5ff0eaf2d7fc34fcd5ff5fbd0baf52bfe17fe72ffa17f94bfe1c26083eb17fd84d49f3142ff85ff9f3fec1fe083eae7fdb55cd9ff179d358f533fe161674ff8f85953fe191664ff8689913fe112678ff84c9963fe14a668ff8469923fe1d2670ff8438943fefefe0c70b07fc7ffc81ff777f04af5fdfe10025f7f85389bdfe16624f7f8f989651aeeff0a352bbfc8b4cceff0a4323bfc2074f6ff7d7f2dbfc208cd6ff637f25bfc5ddce6ff0c3929bfc5c74d931637fbef790dfed4be0a5ebebfdbafcbaff17e936bfc24e49aff457f3abfc2b1caaff1fe732bfd1e7caff1457fbf5f9e5fe182a597fb4df9a5fec2fe497f84439c5fe2f4e517fa5af93612c2ff752120bfdb9fcfcff09872f3fc299cd87d6e7faa3f939fe3fb2767f9e29959fe14a6667f8729919fe12a67a7f85a9969fe1a266a7f8b89929fe1126727f84c9949fe2d66627f8585909fe15967c7f86d9971fe19966c7f9eca931fe877e747f94e68cc1aa8ff0c01323fde6fc88ff0e413c3fc7f64b0ff3c53343fc294c90ff0e53383fc254ca0ff0b53303fc344c80ff17133fdfc224cbf7f099337dfc5acc9f7f0b0b3bdfc2b2caf7f0db333dfc332c8f7f3d953ddfd0efcb77f0ca735dfca734977f1f2739dfccad4a77f0b8531dfc26a48c4943bf85a69f6fecc825dbf8fde9b6fe2fa24dbf859c9d6fe160655bf84dc996fe15fa45bf8756820b2f37f57f92cdfdcf7c83f969bf8738926fe148671bf8bfa946fe3fea61bf86a3906fe2dce57fcbf5fc7cbcbd7f0ddf39e45bafe3f6e4ebfaef78f752ed7f0c012b5fc39c4cd7f0bff235fc5ffcf57f1fff2d5fd3cfcd57f0c41255fc2904e57f1709295fc7c24c57f1f87215fc5d1cf97f) (ReplayFast.packedGroup 6 0xa434130c5fd5f8c3080d5e30c351db8c308094e30f7005d8c30ddb5630c5f6d98c30c2b4630c24ade8c30cab5a30c356da8c31f3b4a30c2a75c8c332b55230c7e4588c308554230c3955f0c31f6506486e1876542d8618fdaa618780c2e8618723aa18619cec8618457a21863ddef0618f9fac186137ed0618bdfa418618eee061867aa818698620d9ee030e7e8500c30e517fd0c5bed7f430da76fd0c219d78019fa1fbd0bbe86198eafa18bf3b3e86175e8fa1860f9dcbbef43b2a15bd0f6e85af4309e14bd0c7c1dcf430e8753d0c2f1d8f43082743d0c7fedf7430cf55dd0d30c4170ddba1d950a6e87c742eba18752aae86150ecba18417a2e862e3ef3a1864face861b6ed3a1867aa4e869862176ef1d0ff68547430b2761d0c7add0743f9410fdb7f6876542bda1dad0b768615f69da185d3bb68618ceada1848bb36862e2e8da1867abd68698620966dad0e5685ab4317072c17656879342e5a1e2d0a9687f282b9a0e2d0eca850b430d6f7cd0c33d4125db9a1f4d0b668619ea99a1d950838fbd343b2a154d0e06841cbdc9a1f8d0a26863ff28b40f8d0f468563430c2f7dc074687c34291a1861f930c3c343f94150d0c29bd8343743136c26068619ea0e9eff50c7ffd7d43b2a16f50c7bd53d430a477750c251d5d4308e76750c2b9d1d4316d77b50c32bd6d4309ef6b50c2cfd2d43173f7350c7afd4d430d5f6350c2efd0d430a357d50ec2857543b2a16d50c2a75354350917550c7c9555430d256550c93d515430e2b7950c5eecfd5db2a18621b4a8617fe92a18bffb8a863ffea2a18501b0a87014282a18f7abf2862d86bca18523b7286128e9ca18473bb28615ceaca1866bb32862dae8ca18657bd2862ddeb4a184f7b5286127e94a1859fb92862e7ea4a1865fb12863d7e84a186afbe286ce5eb8a18709b6286146a98a1f850ba2862fb2a8a1849cb228610ee88a18fba9bd2be143d0a15850fe50413bdd0a1ad94a4287b102e0a184cfa828610eec0a1861c93cbb014308017f90c2d357e430bff6f90c5ffd3e431fff7790fb0855e431ec96790c27251e430dc97b90c2f256e431efb6b90c37ed2e430c277390c389d4e4317976390c7e5d0e430a577d90c2d5d76430ad76d90c275d36430bd77590c5f5d56430c376590c38dd164309377990c384d66430a356990e70852643667d7190f9485464317a16190fb48506432fff7e90c26757a430e9d6e90c7c5d3a43176104ab7b4863e4aad21849cb348649ea8d218f8bbd4861c56b5218bb0b548610b69521ac1b8255bca4381215290ccad58a430c974290c7f65f24391215c90c24e5b2431f174c90c2065d24308335490c28cd92430d134490c224de24308b35890e0885a243171d14e66448677dee121851ea84864516c12192ab87d5b0243081d7f10c26757c430e9d6f10c7c5d3c4309577710c30e55c4308196710c20cd1c430a337b10c38cd6c430d136b10c224d2c430a937310c5d4d4c4308b36310c2b2d0c430c537d10c39cd744308cb6d10cf655344382217510c2dd554431f036510c7d5d1443b5c17910c5d3564432c4d6910c276d2443082b7110d387d44430c976110d639cf5e58221871cbf086f5e6bc2186c8b70862e8a16d8ce10fe5043eadec2185a6ab0861886cc2185ffa30862ffef4218fffad0877382d42186e6a508614bae421872ea908612bac42186aea10861586f8218fa3ae086198ed82186f3a60862fcee8218febaa086175ec821860fa20863e7ef02186bfac0862efed0218fdfa40863ebee021b397a80861c26c021851aa00863fb2ffc1bb97aff06cededfc1b33ea7f073b82efc1c1e0abf063e4acfc18512a3f061272f7c1927aadf061ceed7c18715a5f06b55ee7c1842da9f062e3ac7c18bcfa1f062fbefbc19626aef0613b6dbc186eda6f061056ebc18615aaf061cb6cbc185bda2f062fbaf3c192abacf06121ad3c18431a4f0616cae3c193eba8f06b182c3c185aa8e29307833bef7ee0c28f57b83228b6ee0c955c2fbd9dc1840ebb706133aadc1873bb3706b55e8dc18befbd7074b82b5c19e57b5706ec3e95c18fd5b97063dba36c0d2e0dcabd8b832c4d42e0dbabdf3833c8704ed6e706169ad9c18621a670617fee9c18bffaa7063ffec9c1d460a27062f9af1c1849eac7061a7ad1c1859ea47063e7ae1c18461a8706138ec1c185e3a0706142efec1848bafb0614dedec184dfa7b063efeeec1857fabb0614fecec1856fa3b06ce5ef6c18709adb06146ad6c18feca5b077582e6c1849ca9b061c72c6c185bba1b06121efac18fba9679b7583d2c16d60c7ed535833c537560c2d4d558309936560c332d15830b037960c7b15658309c5626074b06100292c1ad94b8b06a122a2c1ec40b0b0618be82c1840ebf30616eebcc1847ab73062e069cc185a5bb3061196acc18665b33061a268cc18549bd3061326b4c18489b53061c6694c185a9b93067e4aa4c1b2378386389831fb54260d8e25f1837eab5c60ca71db183081d4c60c313dd18316f92bfc6a30614e2c8c18621a230617fef0c18bffac3063ffed0c1f420a43063ff2e0c18402a8306180ac0c18702a0306160eff418f83afd06134edf4185d3a7d0610aeef418fe7abd06105ecf418697a3d06115ef7418557add061b5ed7418bd7a5d0618dee74186b8a9d063ee2c74186a1a1d062e86fb418709aed06146adb41e220a6d077282eb418fecaad07e682cb41a848a2d07f282172ef9a0c24e566830e3969a0c5add26830cf771a0cf8b54683089361a0c7ccd06830ab37ea0c7e2d7a830a4b6ea0ca6053a830d1176a0fd5055a83457566a0c20cd1a830d1347207d50617feb5418fffb5506143a9541868eb950619baa5418baeb15063db285418ff483163f2831fb53cab6e506103ad941f220a65075282e941bcab85cbb5283676f64a0d99f51283d88178a0c5add62830c3968a0ed90522830e3970a0c33dd4283457560a0d902d028308337f20c224d7c830d136f20c7ccd3c830ab37720c7e2d5c8329816720c34451c832c017b20c2da4f995)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb851d828b61461cee98518fbbba146164ea8518bfdb21463d6e88518ffdbc147f9c21fb6d828eca85a0a3e1914828c25bdc0a317bf5028c7f1d80a30c9f4028c209dff2317175fc8c35bdbf2308ff4fc8c27fddf23676f57c8d99f59f23a39147c8c2075ef230e9d5bc8c397daf230e3f4bc8c5dd5cf23fb9153c8c7c958f23761f43c8c7b74a025fb91d950aee46589adb9186eda6e461856eb91ba18aae474b22cb9185bda2e46677af3918587ace461c9ed391871ca4e46170ae391b55792abb4723b2a161c8d4245072332b57ec8c7c957b230b0f6ec8c93d53b230e2b76c8c28ad5b23179b66c8c216d1b2385917ac8c397d6b232dc76ac8d29152b2357af72c8c5dd54b230c7162c8e058410e185918600be646d802b991e8c8b664616ca999193ebba646c26aa9918beeb26461a8289918f60bc64614aab19185aa82053a32399a148c8c5b742fb9e191d170a8647ed22c1918543a0646130efe918533afa46145ede9186f7a7a46183eee918bb7aba463f3ace91b908a3a46faae5090fb48c20056d230a716b48c2d352d230bff7348eca854d23b4916348c27850d230be17d48c5f8575230afb6d48c5c1d35230e477548c7d1d552309c76548cf45515230d877948d99f565231f936948c314d25231f9d7148ccad545230d136148c224d052308077e48c22cd79230b0b6e48c28cd3923098b7648cf4b5592355a36648c7c7519230d6d7a48c5da413b1b49185a6b52461886949185ffb92462ffea4918fffb124765428491cf88be2461cbab89184aeb62461aba98918561ba246198ea8918bf3b2246175e88918f9fbc246119ab0918b66b42462f3e9091b33eb82463f3aa091995ab0246181e8091a345bfc463e3abf118745b7c4683aa098acf88c39c5de230a435788e7b859e2308894788c7fe5ee230d055b88c2c15ae2308874b88c5e9dce230a6f5388c38258e231fc34388c24bdf6231f9d5d88f4845b623ab114d88c25b5d6230a756ff06ac473c22cb1185b2a2c46c31af3118b5eacc4612fad3118447a4c462fa2e311e288a8c461a76c3118b9da0c461056fd118715af4463f96dd118bd5a74463ed6ed11868dab4462d76cd11842da34462f76f511864aad446c26ad5118fc1a54461362e5118601a9447c9021778e288ccad50a230af77c88c38a5722308856c88c36e5322309b37488c36cd52230bb36488c344d122317137888c224d622309136888c5d4d22230b0b7088c2b2d422308536088c29cd02231ed37f08c7ccd7c231f8b6f08ca554b35d9e118692bb846164aae118600b384616ca8e11871ebd8461a76b611859db58462e7696118f9db98461056a6118615b18461c5686118495be8463f96ba1186adb684610b69a118bedba846d802aa11b09ab28464fae8a1184a6bc8461a82b21186aa97773a4230a754908e5045c4230d255108c2fe5842309f94108e2785f823088f5e08c353db82332b54e08c5f45d8230af75608f0f8598230c714608c38a5e82308e95a08c354da8233353040c6504616cae411b0c6a90462d7ac41184bea1046111ef8118be8ae04618e2d8118529a60461ca6e81186a9aa0461a26c8118b89a20461526f0118b59ac0461b66d0118719a40470022e011c4f0a80463e4ac011dff08f6d3002332b57ff0c2bdd7fc3088512a677f86169a9fe1e1f0bbf8678a6afe18529b3f861ca68fe184a9bdf861aa6b7e1b622b5f861a2697e18b89b9f861126a7e18549b1f8612d287e18489bef862ea6bbe18585b6f861b269be185f9baf861c16abe18739b2f861c668be18416bcf86a992b3e1a0e4b4f861a9e93e18ffeb8f863f06a3e1bbd787de387c30b4d41f0c2fe5fbc309f95ef0c223dbbc30d4f4ef0c5f45dbc34cff56f0c31c59bc3082d46f0c294debc30e535af0c254dabc30d534af0c21f5cbc30d1352f0c5c4d8bc3089342f0c2a4df3c309135cf0c5d4db3c30d934cf0c2fcdd3c30e0b54f0c39cd93c30e3320e4627861802f1e1869dac7862e76d1e18415a47861c56e1e18fe5a87861cb6c1e1842da07861b2afee1b600afb86525adee185b298bfb3dc3a2617770e2b855dc3a6e16770c245d1dc309677b70c7e756dc350916b70c38e52dc31f277370c29d4bc0da6e1853ab1b86153a86e1d950beb86a122bae18f92b6b86144a9ae18692bab879542aae185e3b2b86bc0e39b4c570eca85e5c31f075970c2e9da5c30e2f4970d6ca5c5c31f9d755068b86182ac2e1fa70a0b862eeab0e0fe70eca8579c3ece16e70c2a7539c3966128487b3861ce2ace18521b33862fea8ce18406b7183e9c309e15a70c2beda9c317074a70c391dc9c31f475270c271d89c33d154270d99f5f1c31f935c70c314db1c30a9d4c70c344dd1c308935470ccad591c30b0b4470c28cde1c35c4504036c387fec2d0e18ffca43863e0ee0e185d3a8386115ec0e184d7a0387ecc2172effb0eca857ec3d7616fb0c331d3ec317e777b0c2ebd5ec31f3f67b0d99f51ec30a9d7bb0e0f056ec396610bef75d861ce29761d130b9d8736c2a7618b84b1d86178e8761854ebed86e792bb618512b6d86c48e39b4cdb0f1985d6c38b6155b0c245d96c30a6f7b3062d861ce2f3618521acd873cc2d3618482a4d862e0ae3618bd3a8d86145ec361854ea0d86e862fd618638af58610e2dd61d6b0a758702c2ed619f9abd5835ac30e1d66b0cf8cd1ac37fa53da37d5861802b561c0b0b558615ee9561995ab95861a76a561859db1586105685618615be5863f96b9618ff5b65862eb2996186acba5861c22a9618f88b25861452896186a0bc5861c32b1618510b4586106691618519b85861a26a1618449b058692865546c0b0d15d5fcc34a455f30c20cdbcc3339d38f767987ecc2ee61854eab986e792ce61871ca3986c48e1f26fb30eca856cc30a9d6b30dcf252cc31f257330c34954cc353af3f57719863e5e8661861fbe986153aba61b9e4b69863e4a9a618692ba9861c72aa618fb3b298617ee8a61927abc9865b8eb2618715b4986677a92618bddb89867e5a098ed130c39c584c3) (ReplayFast.packedGroup 6 0xe7177d8c7ffd5f63b2a167d8c34251f630b097bd8c2d9d6f6317e76bd8c7f9d2f630d1773d8f92c42e2da7b18fffb1ec7654287b1c5d8beec76b62bbb18517b6ec611de9bb186f7baec6183eabb18f8fb2ec7c9620c9ec5d8c5d35e7630a4359d8c7ffda763b2a149d8c2975c7630b5d51d8c388d8763092341d8c231dfb630be75ed8c207dbb6308df4ed8c33fddb635b5756d8e33459b6317f946d8c2175eb631fd927b46d6c61ce2d5b18521a56c76542e5b1fc58a96c7d962c5b18ffca16c6120af9b18682ae6c6160ad9b18b82a66c62e0ee9b186d3aa6c618aec9b18617a26c6195ef1b185d7ac6c614ded1b18737a46c61c12e1b185e1a86c63f86c1b186b7a06c62ff2feb1842eafac63fb2deb1a7eca7ac6125eeeb1cde8abac6426aceb1857ba3ac6722af6b18f97adac61c7ad6b18600a5ac62e9ae6b1869da9ac61676c6b18b9da1ac61056fab18615aeac61c56dab18fe5a6ac611b6eab186adaaac62dd6cab18bdda2ac61086f2b19e5dacac610dad2b1864ca4ac61332e2b18650a8ac62eeac2b186a0a0ac63d82fcb184aaaf2c63f1adcb19a3ca72c63ebad430f658c290d5963b2a16658e92c519630c237a58c37fd696317f96a58c21752963ee51165a792c610ba7520d258c2675896380014258c8ad5b801f8b18fffae2c61abed8b185afa62c63ebee8b1856faa2c62dbec8b18bc3a22c61acef0b18babac2c61a5ed0b18597a42c63ede3c92f058c7ffd4163b2a16058c7ed5016385317f98c2d7d7e6308df6f98c5b7d3e631f877798c2d9d5e630b2f6798c23bd1e631edf7b98c5fe56e63085d6b98c33d52e631fff7398c257d4e630e3d6398c34ed0e630b3b7d98c5ced76631f3b6d98c20ad36630c2b7598c38ad5663092b6598c7ead16630d9b7998c396d666316bb6998c21ed26630b7b7198c5bad466317bb6198c3a6d066317db7e98ce5f57a6309956e98c5d353a630a437698c30b55a6342856698da4251a630b237a98c29f56a632c876a98c218d2a630b837298c2a954a630b0d6298cbccc180585318738be4c61486b931d950b64c7026299318bfaba4c63feaa9318406b24c61a46893186a3bc4c62dceb1318f6bb44c61bde9131845fb84c61012a1318bdfb04c610ba7178c098c39c5fc63b2a15f18fd8c5bc6317094f18c331ddc630ac75718c5f1d9c6308274718c33d4e5c5f6318ba6ad8c6145ad6318738a58c61486e631d950a98c717a2c6318ffca18c6120afa318582ae8c62e0ada318b83a68c61b4eea31862baa8c6185eca318517a28c6195ef23185d7ac8c614ded2318737a48c61c12e23186b7a88c78b42c2318bfca08c610bafc318fecaf0c63e5edc31909aa70c6722aec318426ab0c6690acc318faea30c737a2f431857bad0c61c7ad43185a6a50c61676e4318615a90c61c36c4318f96a10c777a2f8318447ae0c62fa2d8318442a60c678a6e8318529aa0c61ca6c83184a9a20c61aa6f0318689ac0c62e26d0318449a40c61526e0318489a80c61726c0318ba9a00c61166ffd18585aff461596dfd18b69a7f462e66efd18bc5abf4618a6cfd18679a3f4652aaf7d18416adf4619cad7d1e3e8a5f46122ae7d18732a9f46c14e47d0e3e8c2d350fa31f6d7de8c80d47d19bbd184beb6f463f5217b8cde8ccad5d7a30b3b55e8c30ad97a31feb395c62f476542f3d1fee8acf461ca2d3d1857da4f462fcee3d1868ba8f462e2ec3d1842ea0f4619ea65b8fee8fb7457ba30a276ee8c219d3ba30e175e007b747eba2add184fdb3746150e8dd186e3960bbeba3b2a15ae8e2745aba3c5d14ae8c327dcba30dff52e8c7cdc905dc5d18ba6a17461486f9d18bfcae74610bad9d1867aa6746b886e9d1845eaa746197ac9d1915d82e0b13a31fd778e8c307d63a3177f3b97747463ffe91d1ff50b8747f5a2a1d18becb0746187281d18693bfb461ceebed185bbb7b4612ee9ed1863bbbb46164eaed18bbbb3b462f6e8ed1844bbdb462ff6b6d186dbb5b463d6e96d18ffdb9b46136ea6d18b5bb1b46146a86d1c1d09bebbf5a30a435d68c7ffdb5a3b2a14d68ee345d5a30a5d5568c388d95a309234568c231de5a30ac75968c2f9da5a31fe74968c36bdc5a3081f5168c7dfd85a308df4168c33fdf9a309775e68c28d5b9a3ccd14e68c7ed5d9a30cf55668d30c43f3dccd1da6887f7b19a31f257a68cbb04795db4d1b40fb5346516a94d1adabb9346103aa4d18fceb13461c7284d18fcfbe34796a20a0edc68c3005b1a3174d4c68c7ffdd1a3b2a15468e4d4591a31fc94468c30a5e1a309fb5868c2feda1a30a274868c249dc1a308575068c315d81a30e574068c5d5dfea31ed75fa8c7f5dbea30d374fa8c2cdddea31f3757a8c225d9ea30a3547a8fcd45eea3667d5ba8f9d45aea332b54ba8f9b84152de751840ea9d463f3ac75186aba1d4611aefb51cda8aed463e4adb518bba9c04b36a372af75a8d16bd56a30a9765a8c5dd516a3743152c87cd463f6ab351867ab4d4698620d56c9a8c5d35c6a30a4351a8c7ffd86a3b2a141a8ed945faa3093d5ea8c22f5baa30cbd4ea8c308ddaa30a2356a8c371d9aa317c746a8c385deaa30d175aa8c31bdaaa30b1f4aa8c5dfdcaa316df52a8c37fd8aa3177742a8c28d5f2a3e9515ca8c7ed5b2a30cf54ca8d30c414bde951cf28aa5463f3ac951852fa2547c2a2f1518592ac546795ed1518bc1a45465e6a1faaf0a8c28fd42a353af60a8c5e0d02a30bf97f28c27e57ca30a4f6f28d0234179d9e5186c1bb9461b76ae518415b39463f568e519e57bd946a75e0a3edb28c7ffdaca38a514b28c2d7dcca31f5f5328c2b7d8ca317874328c7e1df4a30d675d28c2d9db4a30d2f4d28c2cbdd4a31f6f5528c23bd94a33b330bdb629476542f251851aac94770c2d251c628a49461ca2e2518b7da89461b4ec2518673a0946162efc51854eaf146acd2dc51927aa71461c56ec518bddab146fd5ecc51869289deb18a3b2a17a28fe14568a30c876a28c3a1d28a30c677228c30bd48a31fef6228c227d08a3fce106777e1476542))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b8985ffbae262ffeab89fec4b2e2618fe8b8985a3bce262e8eb3898f73b4e2613ce938986ebb8e26155ea3898757b0e262fde8389849f9b533fb13174d5ec4c2ffdbb13f8714ec4c5b1ddb131ec756c4c205d9b130c1746c4c28ddeb1317af5ac4c7ebdab13091f4ac4c32fdcb138c8952c4c2eb58b130bff42c4f1225f313bbf15cc4c2d35b3130bff4cc4fdfc5d313f28954c4c35dd931317f944c4fb025e3131f8358c4c5f65a3130a3948c4c5df5c3130e0f50c4c7cb58313097d40c4c213dfd1308855f44c5f45bd1333bd4f44c294ddd130e535744c254d9d130d134744c5c4ded1308935b44c244dad1317534b44c5acdcd1317b35344c2c2d8d130acb4344c5b4df51317335d44c36cdb51329554d44c20b5d5131eb95544c2ce595130cb14544c5ba416f1f28985ffaca261872d289c144a4a2617f2e28984fca8a26109ec289a0468273b05130a437e44c2ffd79131f836e44c20fd39132c4d7644c276d5913082b6644c21edf8118c8985ffbd22610beb489b6abb5226b9fe9489b3b7b92261b3aa489fe84b1226164a84898f92be22617feb889f604b62261aee9889861cba227bc12a889842fb2226daae8889867abc227efe2b089b3b7b4226108690898fc1b82262d7aa089fe84b0226795e80898fd5bfc261cd6bf098415b7c261a569f098595bbc263f36af0984edb3c2612f68f09b600bdc262e9ab7098521b5c2617fe97098fffb9c263f22a709853ab1c2678a687098729bec262e26bb0986b9b6c2617e69b098f96bac2612faab09853eb2c2610da8b09b09abcc26109eb3098591b4c2619c293098be8b8c263ec6a30985a0b0c26149a830986b2a4423fa130c015e84c5d35ba130bff4e84c7ffdda131f915684c93d59a130e2b4684c5cadea13085b5a84db005aa130a754a84cf14dca130e535284c5c4d8a130d734284c2fcdf2131f2d5c84c25f5b213086d4c84d84d5d213084f5484c3385921317d14484c2d05e2131ec15884c3595a21309554884c30341569e10985a6a842617fec10984b6a04263ffafe098416af826839209ceef04f06853c130a437704c2ffd5c13da096704ea8251c133caf7b04c7ead6c130e6b6b04d7f8d2c13082b7304c34ad4c1309cf6304c36ed0c13097b7d04c7e0d741317fd22067682617fe9a098421ba82777e2f7f0d504c2ffd9413083f4504dba7de413f7f15904cb135a4131f834904c276dc413082b5104c21ed84130a434104c2ffdf8130a7d5e04c2c8db81317fd4e04d7f8c139dec098600ab0262e9acc098521a302617fef409cbf8ad027afe2d409fbf8a50261086e4098fc1a9026107ec409e004a102649eaf8099626ae0261c56d80984eda602611d6e8098b75aa0261056c809843da2026185af009853eac02618dad0098591a40261932e00984cca80262ffa20b2e004c290d00130ac97ff8cf2bd7fe30e6b6ff8c34ad3fe3097b77f8d10355fe30a4367f8c7d8d1fe317631e6c7dfc61b76b7f1a80085eebafe30bff5df865fc617fee7f18fdaa9fc619eac7f1842fa1fc63fb2fbf1edf8aefc6dd3e083eedf8c5d3537e30bff75f8c20fd57e38d7165f8f3dc517e30c2d79f8c29c567e30a4369f8c2ffd27e31f2d71f8fe9c547e3f6f161f8c33ad07e30aeb7ef8c5bad7be31eeb6ef8c20ad3be30c2b76f8c38ad5be3092b66f8c37ad1be30d9b7af8c236d6be3087b6af8c7fad2be3089b72f8c30ed4be30a9b62f8c2f6d0be31fbb7cf8c2e6573e30b236cf8c3a3533e3296574f8c393553e32ac164f8c352513e30ac578f8c303563e30aa568f8c7c1523e39ef170f8c25f543e3084f60f8c391503e317d17f78c2d657de33c536f78c3844f9a19ef18521bbbc61cdaaef185c1b3bc6172a8ef18bb18e083ede30c015b78c3265ade309994b78c25a5cde30ca15378c290d8de3aaf14378c20adf5e3087b5d78c2c8db5e30e8d4d78eb3c5d5e30d0d60786abc61002caf185a6a2bc63f22f2f18595acbc615c2d2f185a0a4bc678a6e2f19b93a8bc614a6c2f18416a0bc61a26fcf18672af3c61226dcf185c9a73c61902ecf184588d0e359e30c016678c39c519e31fcb7a78c7ead69e31f6b6a78c306d29e30d1b7278c350549e36e856278c322509e30b417c78c2f0571e317fd6c78c331531e30d497478c891551e3097d6478c5ce511e308f97878cf14d61e323456878c24c521e30a537078c2b9541e3099112e2703c6180280f18fc8bfdc6a806bf718726b7dc615c29f7186edbbdc61782af718f608a0639ee3174d47b8c290deee31f915bb8c2095aee30e254bb8c5b25cee30ac953b8cf2bd8ee3084d43b8c3135f6e3c4715db8c7eadb6e30a6b4db8c39add6e3296555b8c20ad96e3092b45b8c34ade6e308ab59b8c5fada6e30c9b49b8c256dc6e30dbb51b8c2fad86e3097b41b8c2e65fae30b235eb8c5d8dbae30b834eb8c21b5dae372b956b8c31b59ae32cc11e20635c61486f57184e1ad5c6121ad571ecb8a55c6795ee57184268afa34ae30a7162b8c294d0ae33b897cb8c344d72e30d91395e765c742e299718675ba5c615d6a9718b75b25c6105689718615bc5c61c56b1718fd5b45c616f6917185edb85c6590e3ee8d0b8c300582e31f2d40b8c29f5fce3fa715f38c3265bce309994f38c3285dce396715738c20ad9ce31fcb4738c3505ece30bc15b38c7b05ace366df0736659c61802e6718fc8a99c61656c671841da19c66a560ae0fd38c2d3574e30bff6d38c28a534e30ba97538c7ea554e30e0f6538c213d14e308857938c5f4564e33c536938c294d24e30e537138c254d44e30d136138c5c4d04e308937e38c244d78e30b936e38c5d4d38e316b37638c2c2d58e316d36638c5ccd18e30db37a38c5e2d68e30c536a38c20b528e30ab97238cfa3548e316e9059c711c61592847184268f363f0e31fff5c38f4745b0e317e94c38c24e5d0e3c8715438c28d47a65c8718738a21c63ffef071d950ac1c7c162d071cfd8a41c74f62e0718b84a81c63e12c0718fc3a01c6198effb18563afec62f8edfb1f2588209b3f63) (ReplayFast.packedGroup 6 0xf72972d4ee2a54b53088d62d4c5e350b530e8d7cd4e8aa57353aaa96cd4cf14d33530a7174d4c290d53530bff64d4c294d13530e5378d4c254d63530d1368d4c5c4d2353089370d4c244d4353175360d4c274d03530acb7f54c364d7d5316d36f54c5ccd3d5329557754feaa55d5309716754c2a251d5309d17b54c2c456d5347d16b54d961d2d530e657354c2c8d4d5316c16354c39f50d5308a904277eaa614e2baa9d2b8b6aa613e29aa984c8baaa611621748d554c290d95530b834554c36ede5530bbb5954c20ada5530c2b4954c21edc5530b7b615468aa6190682a8e154c218c164582a98538bf2a678a6bca98529b72a61a269ca985c9bb2a62ea6aca98585b32a7fe528ca984f8bd2a61512b4a98738b52a6148694a98644b92a6cb0ea4a98fd5b12a6164684a98415be2a61af60862dc54cf14db1530a714c54c294dd1530d135454c244d91530b934454c5d4de1530b0b5854ffca5a1533d854854d1f45c15309f15054d2b7d81530bd14054c2a25b651ff298538afca6169adf2984b8a7ca62e62ef2986c8abca74ae2cf298572a3ca6820e1f20fb94c29c56e530e716b94c35252e530df17394c26354e5385296394c27c50e5309d17d94c2c4576533c536d94c310d36530a437594c2ffd56530a536594c394d165347d17994fe4a566530d136994c5c4d26530b417194c399546530c0d6194c283506530acb7e94c364d7a530e4d6e94d961d3a531ec37694c5b055a530ddb6694c318d1a530a297a94c22a56a530c2b6a94c2c8d2a53084f7294c36ad4a530e1b6294c39f4f98d85299d6985d4bf2530a535c94c394db2533d854c94d1f45d2530d135494c5c4d925309914494c2f45e2530d115894c5d4da25309d34894c2b2dc25316d35094e95c5825354fb0bc4604a617fefe298fffaf8a63d92de2986fda78a61c4eee298fcbab8a614aece2985aba38a615aef6298bebad8a6186ed629851aa70832c53b2a17314c5e854c53efc96314e10a50c53e0297d14c7ed57453f2296d14ea8a5345317377514c33d4ccf5aa2985ffb28a702928a29851ab88a3e453b2a15914c2c5da4530cf54914c2d841ccde229efe4a88a76542c229e614a08a6ce5efc298ffcaf0a6160edc2984d7a70a612deec299f0fab0a610baf840e614eca8518530c877a14c30bd68531fef6a14c227d28533e277214c33d54853085d6214c24e4b88584298fffbe0a63ebeb82986b3b60a616ae98298697ba0a63ede762ed414c2ffd90530e174414c24dde0530c6f5814c2c7da05316ff4814d9cbdf0e1e029dbe4a80a62f42c029f7e4a00a72292ffc98673aff2615aedfc98457a7f263dde672ef7e4c29755f930be767e4c5f5d1f930daf7be4c207cec5db7c985ffb5f274f9297c98bebb9f27f0e20b7ed3e4c2ffd8f93b2a143e4e8f25f7930dfb5de4c389db7931f974de4c2b5dd7930c3755e4c5cdd9793d14945e4c28d5e793667d59e4fdfc5a7930a9d49e4c210dc7930d25489068f2617fec3c9fc38a0f278f12fdc9857faf7262d8eddc98f63a7726102eedc9860bab726146ecdc98bd7a37263f5ef5c9870fad726123ed5c9865fa5726157ee5c986bfa9727a292c5c9ebf8a172617fef9c9fbf8ae7272192d9c9f8e4a67262fb2e9c9861caa7261aeec9c98bfca2726173aec08f8e4c2ffd6393c4c968e4c217d23935cff70e4c367543930d7760e4f122503930d837f64c210d7d9324f56f64c5df53d930bf97764c27e55d930e2b6764c213d1d9309cf7b64c216d6d9309bb6b64c2d352d930cb17364c5f454d930a756364c2ec50d934cff7d64c294d75930e536d64c254d35930d537564c344d559317136564c224d15930a937964c244d659317536964c5ecd25931ff37164c242d45930d936164c2fcd05930e0b7e64c39cd79930e336e64eb3253993096d7664d45bdc211acc985a6b33262ffe8cc98601bd3263e5ab4c993ebb532618c694c98416b932611caa4c9847489c8389930c154264f2325f19308435c64c2e75b193f0c94c64cf2bdd193f4415464d56143f55c8c98592a23262ff2f0c9927aac327e882d0c9871585cab21930bff7064eed2541930b256064c5fe501930bf97fa4c27e57e9324f56fa4c35dd3e93084f77a4c273d5e930e2b67a4c30e51e93085b7ba4c2ffd6e93a7496ba4c360d2e930d9d73a4d023410bda74985ffb1d261d068749b600bed26bfc6085edda4c290db6930bff4da4c210dd693178355a4c207596930d9d45a4c217de6930b9d59a4c35dda6930c3949a4eb525c6930e2551a4cf2bd86931fab41a4c39adfa93082b5ea4c34adba930d7b4ea4c25edda936aaf5e046b52617fecd49eca4a3526121af5499d01ad5263f0ad5498622a5526109ee5498707a95261c52c549870ca15261c66f9498549ae5261aa633bceca4c290d32930bff74a4ec52552932c4d64a4c276d1293082b78a4c21ed7811b14985ff820fba29316bd72246452617fee149df24a8526102ec149861ba05262f5efe49870f99cbb7c930a356f24eb1253c93d2497724e29255c9386496724e59251c93c6497b24c7fe56c930da76b24c30bcce5d96498728b9926174ea649863399cbb8c93667d6d24619261d4afa498433ae926105e672eed24eca853493e8817524e892554930b176524c25bcce5d8a498b7dbc9263e0eb249874399cbba4930a274924c215dc4930e57339768926153ac249ab34a092649eafc498715af12610b6dc49ac1ba71261c7aec49849c985eb5893b2a16624c37ed18930e277a24c7e5d689317376a24c2a752893ed2117ff7912617fea4498bffb112765428449f024be1261bf6b8498713b61263f2e984984ebba126186ea8498b9bb2126146a8849b33ebc126153ab049ab34b412722429049869297abbc09317ff5024f1e258093d7894024fe1c5ff131fbf5fc4c29fdbf130b474fc4c5d1ddf131ee757c4c279d9f130dd747c4c2abdef130eaf5bc4c2fbd8711d78985ffa5e2615fee789870fa9e261afe9b88e3c4c2ffd0f1317ff7dc4eca8577131eff6dc4fe1c412fd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa469d950b11a7ff5284698fdfbe1a610feb869863fb61a614fe9869873fba1a6168ea8698ba3b21a63dce886984f3bc1a613aeb06986ebb41a6155e906985f7b81a62fdea069849fb01a62ebe8069b6a6825fbff530bff5fd4c7ffdbf53a8294fd4e58a5df53a7a957d4fe1c59f5316c747d4c7b1def5308175bd4c305daf530b7f4bd4c337dcf53bbf17dd469ea63ffec7a985aba1ea70252b7c8fdd4c2ffd77531fff6dd4fe1c53753c78975d4c2bfd57530a3765d4c5ebd17530e1f79d4c247d67530cbf69d4c35fd27530cdf71d4edf2547531fb561d4c33d50753085f7ed4c7f657b53c1a16ed4c35dd3b5317f976d4c2e755b53f88966d4f12251b530a257ad4c28e56b530e0f6ad4c20fd2b53) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ee74334c279df4d309d75d34c375db4d30aaf4d34c3abdd4d30bef5534c5fbd94d3093f4534c34fd80d1f26985ffac9a62ffed269ee34a49a7a8d2e2698ffca89a61b4ec2698fcba09a6185efc698757af1a720521faeee34c2ffd38d317ff7634c339d58d30ad76634c22bd18d31eef7a34c34fd68d39029055f751a617fe94698bffb91a63ffe) (ReplayFast.packedGroup 1 0x5f34c2ffdbcd317ff4f34c7ffddcd3b2a15734fc9a59cd353574734c7efdecd3087f5b34c31fdacd30a7f4b34c39fdccd30b475334c5d1d8cd3)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| pos 107 ||| neg 114 ||| pos 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| pos 107 ||| neg 114 ||| pos 118) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| pos 107 ||| neg 114 ||| pos 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b23 : f 23 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b42 : f 42 = true) (b43 : f 43 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = false) (b114 : f 114 = true) (b118 : f 118 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 47, 56, 65, 78, 85, 87, 152, 174, 193, 212, 214, 229, 236] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| pos 107 ||| neg 114 ||| pos 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 47 ||| 2 ^ 56 ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 152 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 214 ||| 2 ^ 229 ||| 2 ^ 236).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h47 : (2 ^ 47 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h229 : (2 ^ 229 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h236 : (2 ^ 236 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h32, h47, h56, h65, h78, h85, h87, h152, h174, h193, h212, h214, h229, h236]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 229/2=114 by decide, show 229%2=1 by decide] at ek; simp [b114] at ek
  · rw [show 236/2=118 by decide, show 236%2=0 by decide] at ek; simp [b118] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b114 : CertH5.Sinz.extAssign p w 114 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (49, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 49 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b118 : CertH5.Sinz.extAssign p w 118 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, false, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b23 b28 b32 b39 b42 b43 b76 b87 b96 b106 b107 b114 b118
