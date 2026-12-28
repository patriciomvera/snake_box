import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 110511187370119) (.fork (leaf 110511187370117) (leaf 118482109776547054372307076)))))) (.fork (.fork (.fork (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))))) (.fork (.fork (.fork (leaf 120295719893919480815894662) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122108149311589196837830788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782210711)))))) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (.fork (leaf 18144022454295) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (.fork (leaf 35736342700049) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628540137479) (.fork (leaf 127005875364007) (leaf 127005338427527)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)))) (.fork (.fork (leaf 130304812884139) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129968307114532419996565670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (leaf 1450033))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 64325524299827) (leaf 29140480991253)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64325524299797)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460773) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 135802505322675) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953559225)))))) (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 97926681115941660810297348))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 114912455598217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128107132035209) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710733))))) (.fork (.fork (.fork (leaf 51132727140421) (leaf 59928820162629)) (.fork (leaf 59929625501773) (.fork (leaf 59929625468997) (leaf 59928551661581)))) (.fork (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 114912724033677)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 61028331806791)))) (.fork (.fork (leaf 61028197556295) (leaf 61028197556239)) (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 121510330785941)))))) (.fork (.fork (.fork (.fork (leaf 134704470319253) (leaf 121510330671253)) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65427317923927) (leaf 65426915254343)) (.fork (leaf 65427317907539) (.fork (leaf 65426781003847) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609976631447) (leaf 135804653068487)) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776)))) (.fork (.fork (leaf 103972048137830297449857048) (leaf 123709622509781)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 68725718556749)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (.fork (leaf 123709890928845) (leaf 123709890928797)) (.fork (leaf 123709890863261) (.fork (leaf 121510330736797) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538517150)))))) (.fork (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 123709890896033) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526599)) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (.fork (leaf 67627146567723) (leaf 138004750229731)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 140203773452463))) (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202605))))) (.fork (.fork (.fork (leaf 70926084202601) (leaf 70926084186217)) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676543674628493180980) (leaf 136905641205973)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554745)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))))) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (leaf 8389615675))) (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114816755) (.fork (leaf 1252872095844639916863203786938) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (leaf 4243733))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4358447)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4342095) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4342105)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4211067))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4505997) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4489649)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (leaf 4489661))) (.fork (.fork (leaf 4555197) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522461) (leaf 4538845)) (.fork (leaf 4407775) (leaf 4456927))) (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549)))) (.fork (.fork (leaf 4473317) (leaf 4407783)) (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4506093) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4407807) (leaf 4456959))) (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 13422362635) (.fork (leaf 14227767307) (leaf 14362001419)))) (.fork (.fork (leaf 1794059) (leaf 15033171979)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 16643981323) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11677319187)) (.fork (leaf 12080021523) (leaf 483347))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 14362001427) (leaf 1794067)) (.fork (leaf 15033171987) (.fork (leaf 876563) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 16643981331)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 117657945423896) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (leaf 10201489432)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11677319203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 483363)) (.fork (leaf 1531939) (leaf 1335355))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14362001443)) (.fork (leaf 1794083) (.fork (leaf 15033172003) (leaf 876579)))) (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 11543207980)))) (.fork (.fork (leaf 11543273516) (leaf 109962706092076)) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 11543666732)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 11677425710)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 117659421818926)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (leaf 11677884462))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 12080537652)))) (.fork (.fork (leaf 136351522422836) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14227767363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 1794115)) (.fork (leaf 15033172035) (leaf 876611))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 136353669906516)))) (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 14362239062) (.fork (leaf 136353804124246) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1794163) (leaf 15033262176)) (.fork (leaf 15033327712) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4a9fe4c7d442ea217e29be4c28ac2e3127c986108276277930dc5061187a8c11b616db04858322c159616eb123882692639316d30f8c85f6c5d93090b0b954db262e12176510088281a55931fd30615824ec19660e450622859a249931fd305658372c1216168b046d85f6c2e761ea30b698ad2618460db3065948d261c620d089ea4c5c243f02090705dd836ea72930ad9058c4a5261836168b059585c627c9320f106d54b9263de209c5069283424151208729924c7f0c709217db0485836ac19d20dd89c24c7f4c15a616d30f7e8344c1bb20dab05d58242c16163709049d8d6c27b131fd3070585c2c12161f0b0bed8dc241a7623b09f44c85c416e12e899a44823f415a617db051d8242c2d160acb06658e2226913307117388e22648e217709444c32cc1a2617729044c5d2413493f0985c0828c41a113709846d85f6c3d4608fd05694cc263fa621090f51823f417860ad31c84c32cc2fb631098485838ea42131fd3046d82b6c12161f0b071d820ec19660d1305694f02616920bd89604c7f4c1c16170b048587c2c11b617db069d87a8c6fe30ad30539832ca77e30cb30b4585cea67e30dc506118d7c27be308e3067182b426be30bd906d582eac12160b0b046d85f6c3cb61ea31378c5b4c75e308bd051e4abc63fa608bd05b1832cc1b8a0c230f518e3c617b228f1846d8c3c612160daa9078c242c11b60a2306fa82e8a4ee31fd3056587b2c1b96090b0f8585a2c11b617db04ad85cec5161317184cc87c6242e325b10fe18b9c63fa60b4b0fa58332c12161f0b0b45838ec15b60a3b19d8491c63de20a2904148342260e31fd305658372c1216168b046d85f6c2e7633b18f5188ec615a616d306898d6c63d660cb292d8c2d2c78a20ccb139885a2c117a0a3b0b694dac63fa60e0b0b8582a2c12161f0b0b458236c2fb60d3b06ad8a2c62da60a3d045e82d8c3d4637318611832ca4e631fd305a587d2c1996090b0f8585a2c2cb60e3b056d828ec147a1ea30b698308c6c630b630659498c63de20b4b0bed85dc42da60a29047183424147a1ecb1418c7c2c12b5303186c18260c2f7d3fd1845f85bdc17fe086f04ef837fc3c9e17bf12a88347a5ba33051056d4d74618020b5d058a834543f020b3d04d083684126a0bfd061c828e43e720c989168c2eb413aa0beb040d8242c1916165b061d88346147a08e30b694bd4612160e0b05c049d462ec608729da8c25a43cd208c499a8c5a2c18952351840085c2c125635519b1082e024aa3080d18a84e5462cb60a3c94a8c2c341c99315195608f7047f822e5185c58312c1216168b0b2d838ec3db631a09e28c28f458a3090b0b2d4d1463d4624519788820ea70a31f13051e4a1462ec616d29828c7c2c3e9520518494820343d212f918fa58de463e161f8a93c8c8e443fb53b91848585f6a572317db19c8c242c12d52391858582a6a7b231f0b16c8c24ac16313591848385c224b230bbb0ffd4e64616ba17fd05fe827ca43230833050382c1c2d760c7b0b938345c186e176511088257259230ba31a48c7b5449230adb0f8587faa51232781051e4c2462e3220918bd18fc4612562f118f8582b6a6e2326810b8449c4613e20833048385c5c3fae170917f0825726a2308a70bb2494463daa3911858c8306c2d160b2a9088c242c2e560dab1b08c7c6417b12611851285aca74232be105dd8df8264231ef30bb2488463de616b29e08c27c410660b9d05e485acc2eca0bd71008c5aec2e4d3fe185dd85c5a5fc30b9d0b594df862e2e1fd71f008357257c30b5d054b87b5c167a2de186e985ff42fa525e185068357273c308010f7882e041a120a21061487a426dc30e45043949b861bca17b49d70c20043de216610f3082a4279c31fd317c08a0842f4524e197c0832ca71c31ef10fe9832cc2e76168b06e582b841a112761858582eac13b12b6184ad87c2c1a7523618622821e27ac309f104198281c190e0bd710d04a58617ae31618b5d8345a42c30c1305074f9863fa60e0b19308f7024cc31fd305658ab0464c3090b06218290c7a012c6185ae82ef418fa17d29c30c371413b1286197c082e8c58421725049d82cec16160c8b05d5832ac6d0123a184f5837ac12160b0b046d8796c127631a197c08e882434317090b598ba8613620e250be449a86100224010f784aa863fa60b8b06258242c2d16172b06d58596c1c761edb17c08848452420c3d0b9988c842e4a36409990c2074131923219c9085b0c3e320911051182f6272430a2304d14a48614462c209890c2b142ff12121840082a0411ee3a209b10c23a41631262184dd8371a74431fd316108290c6042204106594b0863fa609a305d18310c504317f306594c0863fa60a431da04ff0610021ef11b6082e0410221e9118a0838a41a113dc18fe98382c2e160a8b048587c2c2d1608db069d8356c418136c18f788f90462820d089560c7f4c15961ecb06e58242c3e16168b046d8256c2e7620c197c0832cc2fe6204105d18ed063f860a3c95a0c7bc43ffe0d5f06844f50612221e9096a0c27c41a520b290b844e5063de224410fe94c50618520a110f484f9061c52176104c84d90614460ba29320c2fec3ff616bb05dd82f5c2e2e2c419f008257268831fe3059e491063e660d089c20c7bc43fa60e090659481062fe617430bd14be0617e60c2305d149e063e8617a29dc0c7a943d212b81857885bc417623d8185e887e025b030a2304888268c15ea2981846d8242c1a352181840a827527d03090b0f4d4ba0616160cda9b40c7c6413b126818b5d8281a75030a3d1540c2e041ab6168b05454f2062f120d5c9640c7d0c134534818b5d82eec15761ffb1840c7e0417620af09f80c30041b761ffb0fc0836c415e12b01868d8242c143523018b5d82aea7a0308db04d14b406130617189a80c31141349250186e887e0272030dc5061185f6262030ac30722859627c03200104194b80618020dbb0b6382f1c3f0216b906e882de2780308010f7885c7c48030b81068485c2c3e161eca9000c302c2d65) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadb182882dc2486b0d1d0b844e0d6692217a2941acfa042fb53035961482dc2406b090b1feac28ac16312fd5840087bc43fa62595059282294772a35550b40859843cc2096105bb8380469aa3ad50bae822f42e8620e89d6ac7f4c4352090b0bed85b4c3d662da89a6ac8d544352090b0415828ac155608db0bed829643d4616d312d487d8c607123558bae8aea27aab0d5d16aaca5842d653555923882b2c1b96090b0b458236c2fb6173b0b6987f4c61d20c430f59832cc13ea2f80962ac257468ab0d9d0b844915613e208330fe28209440ab17091fcac5acc160e3795863d830da4f2b16bb05eb4ee5610020ca9055487cdc48e20a2313b085b2a4b2b0801174a834043e020add06ee8c5125d2b1fd31a0a88454762a3fe505218250c3eba16dd0f518c89411b60adb048587c2c3e9617710fb88254443893b15840087bc43cc2096105bb838042e023a1918a287f0c68a23848908ac20043de21fd306218ff943cc20961070085c047432324918a24d056100208e505808220419ba09dd1e5c4ff96100221710bb887dc45eca09511d0c8c8943f863d8905c0838841242082113148344c61ca2ae50485836ac59ca0dd89572c7f4c2fb616d30f598ca6259cb1fd30b95838ec3e3228e58561832ca61cb1ea3056d87c2c46a12f65840087f4c794a226519328e6e477920cb3196282d8c4d720c4104a08d7142e56165b0f8c8c0842cb21ea31532cba042d5532659be287bc244cb1fd3123489e942f66099918b885cac1216176b0bed835143f7216d293d2c7bc43fa639b910528242c1596172b06d58596c19760d090f8c828f4604209c505a487d24158617d9065987bf42ee53ca59fe28ac94737220a50485887142e8622249052c7f4c11d617db04d285b4c1b8a35b09592c20043fa617b311128242c13b617db0b6987ee4117a17e312d487d44644a3d891c248a89610420b809912cbd145c7122258f7887f4c15960e3b10e2834241966175d05a48cfc27f8b1ef113e28df164992234893e2c7f4c73723bc906598cb1416c621c51ae2c242c11d6370904d28271450d121c58f7882b2c1b56165b06848c084138a3c089962c5b4c2fb61fdb041d8242c16161f0b0565822ec15d62e4904d24bd1610021fd30f8082204728a0c43052187a8c15b61f0b0fa58a512728b217114a2c34c42ee13145840089c1411ca3c45171c832a415521eaf16fc8dfe463093c45840087bc43fa60a810f308258416ee0bf1051e885c467e2165b04ad87dc412161f0b052585f6c1a7616d306598223442713185840087f4c5c7208a9065482aa43d5e2df9180283714500a30850b6987acc19663109194c4c2163fa617db1f82c242c1c7637058661832ca4e0b08011e5c822a419520aa90f9b87abc5bf237f91802837147c0a090b1be44f8163de21fd3071d832cc480a16d30fed89aa416160a89045d8f762480b1fd30f598a0166ed230e89802c269411d6090b06d58eea26ff31ef10fe983494191209450fb88a5e416952df98f7888be42da617db051d8242c2d160acb06d58332c1a12177104e282d243db122f98f7887f4c46f21f7105a587d2c12161f0b0565836ac1c760aeb06848271413b22b4904d248de63fa626b91ddc834943f722e7914bcc242c1b560e3b1b98827625cf31ef10fe982d2c2ed608db0bb8835146f720cb3049d85cec1616168b05d58372c3db20b4906844dee6184627b98b6187a8a77731fd31cdc832cc1b8a0c2304d28276461e208ea9cdcc7bc41c76173b048585a2c11d60dcb19ec49ae63fa6176306d987d8c40720ad09e5cc20043de21fd31f1c85a043cc2096105bb82fc4147a217119f88596c12b61f71048587c2c149617db069d85b4c19661763109cc7d8c15a13e399a1c8b8e610021fd305c08382c6d62090b06218290c11b61ea29a1cc200415ca0e3f04fa8b762607316690b8c480e63de20a4b07258242c16160acb06758cf661a1209c504d24f7661986087296ecc7f4c71b216d30bed820ec1876090b0f858322c1c760aeb056d834ac2f460ba317c0832cc2f66394904d24e3663de21fd3124c8ce646ab2090b05a58236c2ee22f81065985cec2d160dcb11a44d5663de21fd30565836ac1c760d0906598271418462f81066d82b6c2db60b0b0f858322c3ed61f4b049585bac2ee21f7104d282d243f720bd90b8c87a641a8933998f7887f4c6532090b071d832cc1b8a2f81056d85b6c3e160c8b0fa585bac3ee20c8904d24ca66169609db0fb882d441aa217e2924cc7f4c13661eb30bd18336c16160e1b06da4dc663de20adb0f6d87c2c2d161f4b062587dc411120990928cc20047cc20b80948cc200419ca0ae505118244417462981067a4e8662eba1f5d046e8337415ba28a912d88dac42ee21f710698820043de20b810f308258417e233f114f48338c11c62af10568838ec12160a4a94f4c7f4c2da617db041d8242c3e160e3b056d832cc2e8630e89174c2ae42e093ce9855d836ec2d760bbb068b87f5c588130e9851187a8a41d316d319f88e4225ed3310906594dda615b627698f858eda61256171895b4c2c2c17b5336984658322c1a56171896b4c26446ad30e1b058585e2a72d30a07048385aec17760ce70fb38a5426cd30a07048385aec17760ce70fb382c3412992c6999a887b6a68d30a490b84491a6117a08c318e44a1a63de227710684481a62fea1f4317d4c27546f5324910bd149ea616160e1a9dd4c288c13b12ba985118d7c267530a4b0bed8f7c42da52da992d48e1246be125a98fe98308c60422b610659486a61b56165b181082f626d53090b046d49aa62fb60a3b048585a2c15960ccb16944b2a63de21fd304c282e1413b128a9840087bc43d020b910bc8838242f1e0c4f1f444aca612160acb123848ca660e22e711694c91c43ee135298400835041c821f7117c882642425316bd065e8b8a62da63629922885e8a4c530ad306fe85f6c12161f5a9114c7aec137609fa9614c232c19160d2b058c4e0a612160a2a9414c5b4c60531ebd0b8c480a61216) (ReplayFast.packedGroup 6 0xbad1f064e40e13e2271105dd87fec15e20dc904e4825742eca1f17063d8329a440709c90bb24f00e16ba0a350ffe834d248072afd06004e00e157e0aad0b5f4c00e13e20abb06dd85aec17760bfb068b8241c2de23dad06ae4f7f616b21f591afec29f43d8525fd8b78896446fc129fd860087bb42de20af104ae8370418e20a2d051a4abf62d8209c105ac48bf610660a07070385aec13761727068b82c9c2eca095d0f79824926efb083306dd8f3a41776099d15da48df615a617db0485821ac12d60cb90ffc4a5f6100208e506728f9b417bd2e7d8fe98218c18c60bff0ff98260c158a1f6904698ae4468d9247d8f418c54270fb26ad0bfc4a1f63de21fd30f428277c3fe609a49bdec300416ba08330591827b460da29bd0fc04b6f658a231cc9adecedb41b5239bd934e88cd2537b242d06e882fec2ff61ffb0603899042d7609bb05dd831ec3ef608470ba382b1c112e0bd706e38331c114e0dd7064c85ae4596a1f790bb28204c117216b3059e82bcc10061f11051c4c4f62dc216c3151e836a476da17190f5288242547b0801186e826443d4a17a3046d8bd7415b5383d85fd87fec180e16bb05dd831ec112e0bd70b8b8375c545933dd84008360c76da30dd04c887a4419c22cdd0485828ac16320ae905c08d2741a160e310b6282c2c1ad60804966ec20043de20e0b05658a376521a0b80986ec200417161f8b17aec242c3e160e0b04958b4b256bb2b0d18a84cd7610020e0b0b2d82e04639a081111a88de443d21315d8b70885762d860a589f2ec2e2c3f160c4b048587c2c2d16165b071d824ac3db623b5122ecc7342e323a0d05d18817616320abd057e828f26f3b17a704338319c2d760bbb0fdd8225c17ae171704eb8a8b2733b0e310b6285fe2633b0d83056a48676101a0bde9f4ec2e0418221e909b4ec5b8414b1269d856587b2c12161f0b05158256c639a17189a4ec2004170226a112968382a613b0d3b11da482761716084b04858322c1c7616eb11da82692663b168904d248c7615fa0ba29e8ec382c2e160a8b048587c2c2d160a2b046d834ec1ab6171911da8e876147a0abd0bd14c8761002165b06ad8242c2d160b8b0545881341321301d84008a7b4132208e105c089fb61c16170b05458242c3e16168b046d834ec1ab623b514484a7b617163a0d048587d0c72a12eed840087f4c2fba0c4305218268c11b60adb0f6d8242c3e16168b0705824ac18963f6d85c085c641482099093b6c290c13453b6d86d487d847bea171891b6c2c647e2209a296b6c2d7410f62dad063d85e0c17061697059e4f9b61b06080d1c8882b524cdb0ba9042c4e9b62f860a3c9536c29cc1009326d8b61889b613ea17a29e36cbab468d92c6d85658342268db1fd306318598c3ff1286d86b482de260db09ed04f882aec1b7616bb05dd82fec120e37e10b788f6b62f12170896d6c2aec1b763ce90b5d82eec15ae1fd7165a4fab61b060c8e9756c80d412d536ad86c1826fa4d5b096b06b58242c16160a2b0f2d8c734163134ad870585c2c12161f0b05a587b2c71113f2d858c8e0a46e5b086b04b5832e42ff12b2d8b3882012665b282d040048cb661e20a2a9e96c2eec57c12d2d85c082ba41631252d8485833847ee9292d9bc8824aa625b0d2105c0484b63ee221b506954b8b6100208a905548f4342f9d2a2d85ae85bb412ba2cb51616c2e0c2f060b3c9216c27b41ba216f09416c382c726a0b809016c2b2c3d96090b0f85828ac2e162bcd858c8200419d2362116e6c28f4786a0b8092e6c5dc43ee209311f5a4c7361106327490e6c5a2c1ab60a3c9766c7f4c2cb6095b048587c2c11b60d3b17c08a39479c134cd86d482e02499b1fd306218290c1b4530cd85658232c536a177097a6c20043de208e5067285b943f6e170f06cf8233c17be083f04948335417d61feb048587c2c15961e9b0fc5834243d220931066482732589b0b4b16288ac32489b099110288a1361822204c9826c22f42f45204d847082e027f1b080104ea87b545e1a1fe50fca8aa02671b1feb0f6d8f63613aa1ed505d1832f419fa0a3c94c6c360c631b26611f308268c58d23fc09b46cc544401a2b0c9d46c7bc43fa6266106848c50417160c4b1d068242c2d160ac3071d87b6c49c12f0d84ea87b542fca1795051e4ac3615061f03051e48c3675ea0daa9e86c5b0c2dc20991062c8e7d42f15290d8ff083422621b16e10494826427c1b168f0b3b8c5442fdd260d851187bba741b0b8b06258242c2d160e3b0f6d8a1d2681b0b350b3a49036476a310905f54a03612160aca9806c38443d21200d8b2d8256c1ab6090b0f8585a2c17161ecb05458ff027beb092b1bc8826426beb0b3d12face64417a539f5858585aaa53eb0b190659887d662120a2a9f7ac7bdc101e09291eba49bd66d520aca9d7ac242c17152af585ae820cc2f260853167ac5acc167a1fd71c7ac2eec152d28f5842e8797261eb08331dda836ea7eeb0b8b04c84bdd61a3a0c5d13bac343412593b75850685acc4f2a0d6691bacead46fc13d758b6185b8413220b8b06258242c2d16165b071d87b6c476a0da30bd185df464eb1683051e489d63cde09291a3a4b1d61c220d089a3ac5b0c2dc2387596b4821d250eb23b50bd14c1d617761fd6903ac5aec7f6b0bd70b594bed64c4217fa9bdac27b42dda0ace9ddac2eec576b1fd70b594ced617ca0b8091dac7f4c17e6282096dac242c197535b5851882e024b6b0dd3048287de2536b093106844c6d616a21f7090dac322c11953eb5859887d444d4136b585ca82e024d6b0af3042e4ead617760866955ac26742d6532b58b6185e8a456b16c3056d85e8a596b083305e9892d611e616b29c5ac7c2c516b083b05694c2d61c7616591f9ac242c15552f35855d85aec138d27359b5485e8a766b16590f8587aaa666b1ed11ac848cd63de20e290614834226a6b26410578494d64c6a08009c9ac20043fa60dab0b2d828f460420943131ac9f2417b13a358fe98310c14861ea2911ac238c3d193c35843485c62586b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd17061b835747556095c9355c2b8413113aab9d25820ca5557091d044a82532455709f1056b8f4ac6e2134ab85ae820cc2fa60dd30bfe8258c11e60d529795c30041b761ffb057885bc42d623d809195c2b8413213d2b84f887b5c1bae0bbb063d85c5c180e095d06e482bc25c570c0104f882d741066271105dd85bec3ff61f870bab87b5c5a060af10b7885ac41b921eb10f64820c412ba09c1068b82c5c2d7609bb042385d1c17ae09470b5985d6415322acb1b65c374c17a617bd07094ab2e10660d930fb98306418712ccb840083394629524cb91da8e32e42460cb29465c354c1ba530cb860085b041062091d06f04dd2e13e20e4704a385aec13760a070bfd87c9c2e12220305784e52e790216f094a5cff843ff5314b84f28892c11aa17f30ff58bc4457153a4b852685acc11e60dd29125c265477153c4b8f7887f4c11aa0beb048582b2c3d360e3b0684832cc196216930be64ee2e671638a295c5c848c7145338b92068235247171fd3046d82b6c12161f0b071d820ec196616d3056987d8c65160b4504b78f22c2edd328b8b8f8327c79171f131e694b22e2d863de30bd187af478a208da9845c87cc1745208b8fe98218c18c60bff066987fcc6c512b0b8ff98e90c2f45230b840087bc42cb208590b308226272172831051e4a42e1c260dd29885c5f6c10763e0b848587c2c2cb60adb1d05c5e8c17461f431d364882e2e620a049e05c7f7c11da0bde9a05c802c2da60ad306718e142601737f30b5f4802e19061703051e4bfce5fa61ef69bf9c914c11da1fbe9df9c226414b12bf3840089aa42ee235e30ba88d6d26be70d1706ae497ce672208049cf9c242c1c7631f38411832ca43e71fd31679832cc1c760d3b048587c2c2fb6095b17a182b4a59e71fd305e1829cc147a257305694c3ce2f520b809079c7fb410e53f738fe98596c1c763d5293b9c20043de20b910fc8829e246e716d31a91829e25ae708970b5d85e5a4ae73b910b2d4e5ce10020e0b0b95836ac2cb60a3d0534831a417021f19129a4c9ce3de2094910444f1ce19962e710b45823f414760ad29439c2ad4196a0a8c9039c7f4c16961f4b06658242c3e16168b0b2d82b6c14763a5305694d6ce3fa63b531c1987edc2e1e0e3f1c5982a9448e20acb06e58242c2d1617db0b9d82b4c2e262dd29259c84b42e3138b3859c882cc5da616d29059c7bc43fa624331a198bb4c15a60df905fc898cc19660e3b048582d2c2ed608eb046d835c4134a0c891936835124c671fd30f59836cc134a16eb064585b6c44d934338b898fb4a4867355316804e0ce7ba616d3061d8322c1a562bd297e9c20043de20b910bc8835c257a70b3916804cf4e11860c5891e9c32e410093dd3859c8974a5ba70cb304fa8d44a4ba716e91269824a443a531d3955a8257243a73ad31f69c2b4c5da70c3b0645834ac5a013ad385fc85c4c79a6090b10f14f34e3fa6165b071d8f64a49a73a35056d87c2c12562d009069c20043de20b910fc8821e24ea70ce31e914ed4e56c60b39048c8fc4474693d5396c9832ca5aa7316105034d54e3fa60a2b06958242c19160e3b061d85b4c7f260ad29329c2ce412313a5385398344c75e21ea29129c7f4c3d660b6317a187a8a48a70d6d05b682afa50a7083305eb828dc71c53f938fb188e8a5f271fd30f658372c3e16168b04ad85cec7b273631051e4b64e2da60ad306718344c14792993848582c2c75260a6b04228354410f126938b8982b4a75271ef10565825ac6225229395da820ca792716c7041382ae4160924938b5d85c9c2ec928938b59838942ec920939b8885c9a7e271fd305658372c1216168b046d85f6c2e7637f105d14b44e3ca21f709a89ccd8c3fa525138fe985ecc1b662e289889ce6741a1121138fe9879cc1ae6361385698914417453a138464835cc57853213853982e8a44271ef10fe982e2c11d608db0f4882644134a0ba30464835cc71c137e38fe9836ac1c762a2295f1c5b0c7bc533e3871d88f8e6d520ba29ef1c5e8c54ca08589af1c7bc42fb626a904858354458d921e385a585dc27dc7090b1771c2e2c3d2136e38fe982b2c1b96090b0b4585f6c2e7616d3056985d8c51c538e384f985aca51c70b1306594c38e1616174a9071c20cc17f616bb064382f5c5fc217c895b1c2ce46ac53363846d85f6c2f461eb30b694d58e13ea266292b1c27c415760dbb0b5d82eec2e4e37e11b31c31242ec92663848c8e98e3fa60a2b0495834ac12161f0b0645838ec15b60c3b05d18818e2f4616d30569829cc6b6127a38fe9825ac1c761ff911d1c5c4c19653da384f8820cc189225a3955a8797273471e510f6888c8c105d21a3851285d927d470c01041987db46efa1f810b6885bc417f626410b5d826747f6924a38585838aa71471fd304ca8235417d61feb048587c2c1c760adb06598cc8e10460ba29191c2b8c7a4716d30b3c8d48e3fb625238585829aa72470c0104d082a8418712123866185e8a7c471fcf0ffa8c88a6c47090b06354988e3ec60c45063c4a88e68460cb29911cd90415b61f0b04958246268470c231c304908e18020af10b7885ac44a01202384f8820cc13920e2513e1c2bc47787207505fd4af0e3de21fd30561832cc1c76173b048585a2c15560dcb068483384148a1f989b61c7f4c11660b770bc78e8d418fe0adb16a187c2c3fca38c38ff58275251870adb1d2187c2c162628b497a1c23f414793743840085f6c10760c3b048587c2c1916348296a1c200411b60adb0f6d8242c3e16168b070582b2c3fd60c4b18414e90e3fa608db056d8242c3e160e3b041d8a144196538439ec183002508723350f484c10e3de22519133082e8c1a1223350f6d85d842d162383862585a427b0717d70feb826ec17760a8706dd87e04430716b10b8885f225d072703056985b4c3e2608e31941c28f42cb6090b05f58fe3269070e0b056587e2c1036308385c088cd47e071ed5051087a426e070c93056949c0e2fb60c3b04858322c2cb6081b17864b40e58c2350387098af824a07) (ReplayFast.packedGroup 6 0x2c369e1bccbec2f7d2c3796938ef5a686f08fd0f7e8c25a706f099d0f2a87cb2606f0833045385c5c3fae176511088797277af24d7150b4af5e100209d505a085c627baf16f11bab82bc26baf0bd106e88384a73af0b5d05fd8301c2d760c7b044b8375c5a8d26d785ae82aec10f616bb063d82b5c2d2e2d469a6bc7ac4742d24d78fe98e25c3d260cb3051e8330c4e6a165a9babc300413e20bb11b0b4ad5e180209f104198da5c181a34570fc085ac41762170910abc5e2417121e5d0bb28995e3de6085c9d2bcc8443cb92a5786038de5c18f60b8306eb82f4a68af09f10b7882bc417a216d10b84837245f2f1f1d0f2e4de5e16ba0bfb060385aec18f6089706eb82cf42f060bd292cbc38ec1a76090b0f858236c12b62f4305d14da5e13e2383d18134ea5e16ba0abb043d85aec18f60ad70b4b8b0b417a538978b4982a4c542d309785d18825e7b220ada9f8bca51c3fa52f178f6b8cd1c17060bd29d8bc2b142fb12b178600827c417ae1fd7061b85aec17760c7b05fd836ec160e16f105788d85e3f0209b11d0bc5b442e112a178fe9828f4402e165b053988f8a682f1f310b628dcb2702f09f105038d1547ac12017851e8264c56d21e5a9bf3c27c415760dbb0b5d82eec17f609070b7882bc413a209b10b844a79e11c20bb498f3c20043de21fff05c885e443f22085105fb8363c171e1f8f0527824043fe23f8706478aa9c4e4e2b6705428793c6a4e089313534ad9e3dee2a671733823f43dfa0ba3046d82b6c12161f0b04b587d2c418d2e67851e8596c12160b4b05b84a99e4d4e1e4f06428283c6f4e0a3d0b2d8796c12160b0b05a5835ac4a0e08049bd3c7f4c2dd20c0504b5835ac12160b0b05a5831ac11b6093b17f985e8c174608a505e18d6c414f126a790838d8a415a52aa78b7682db411da1e4f04c785a3c6a4e265b12938a30c15a617a30fed88e445b0d272794938282c464e1e4e9993cebac15a523279d7582b4c5a4f08931a93cd81c3fa525278f8982c4c57752927952382e8c11b60adb048587c2c12d60d1b062d8596c3e960a3d05be8bf1c484f16e906024e09e18aa0bcc9413c2ec43f0130278b788df842f12271097e3c244c2dfa1efd106382a4c3d261fff04c787a742dea17e104888303c6d8e0bbb19a38224c3c9d36c784f8820cc120e1687045385c5c3fae16b30512826745d4217651ed185c22418f25070bfc4fd1e3e2609cd0f2782274668e3fe104ae4cd1e16ba0a970f6b8b51e167a0bd30bde8374a728f16bb044b4a51e147a165b04ad8242c3e1608db069d8e32a748f09290b484a91e688e17a3046d8242c2cb63a6c9a23c208c408e0d3b0f858256c74d920479b8287f4a7f0f218717c3c28f42cb6095b048587c2c11b60d3b1ec3cd8ec2f452d878fe982ecc3d66168c9cc3c2a143dee16e9181a4861e6e0e0d951c1a4ba1e2dd20dfc9b43c304c2fa20dd30b788375c18f60c069e43c7cb415e21ee71243c5aec17f5388785d8826c47d4617089043c7a4c17993f078494825c25e0f3fe10f2e4dc1e3fa60cc30be182e8c11b6090b04b5838ec720e0cb29283c2c945fe539078f6282a4c2dd20e049083c7f4c74c63a071b03caeec18663a5a9d03c7f4c4cb62513056187acc2da61fdb041d82c2c3e160c2b053582b6c14f20ba30b3482bf412312bfb9efd8cfee57763aeb13494f7ee2eba265b066185e8c15b61f0b041d8224c15a53efb8bd182b6c3e16083b056985bf4706932fb840087bc4477616610f308358416ee16f70ff98b9ec2eba297b0bd18336c15b60b0b0f858386c10761fd3132d85b4c13661fb494bdc7f4c4cb61eb31f3dcebac2da52e7b983d85e8c11b60adb048587c2c1a36083b0fe98aeec15a60a730b3982bd260f71f43051e8596c121608db05d18d44c43e52bbb9fcd8896a67770d3b065948eee10021fd31e1d8310c148609a3046d82b6c12161f0b070587fac13aa1ed505ca8ced265770801119a8b50c1c8209909a5dc38ec1a76090b0f8582fac11b6095b1ec64bcee11c60dbc9b9dc382c2e16090b0f858236c613a17a29e9dc34ec1ab637aa9a9dc2fac3fd6395b048587c2c2cb60e3b056d8deaa6c770ba30fe98e8ee198631f2951dc382c49b6170a911dce9b413453c3b90ed8f76c7fb623b50bd18e0d411b60d951e284ff6e1c760d3b048587c2c17d6095b0f6a88f6e1b2a0a3c9eedce3ac476a0e3b048582fac1bca09d498edc20546d6921db9dad8ab6a7db71743065e822f413aa3d9b1cad4ab6e19861f43051e8836c2cb6095b126dc242c3e1608db069d8d96a41b71fd3051e8256c6eb71f0b069d8c7ca76b71fd31aad82f0c19fa1ed51f8282faa6ab7395b12adc36543da9395b85f587fac12161f0b071d82b6c6cb723b505d14996e4212308a9d2dc28f443e623e30b2d4896e3fa60cb31a898242c2cb63cd3051e85b4c48a220409fcdc38ec1a76090b0f858236c2fb6095b137885e8a7b371fd305f58206c12160c8b071d830ec19660a730fa94ba6e2f860823198d49a6e2d920d089d4dc300416ba16f105fd85fec3ff616bb04dd82eec15760897053d8289c114e1f81059e85d9476a217c0998dca3ac1965231b9cf58e46c12160acb119a8f86a72370beb046d8d44c4302308a9f0dc7f4c2cb6201b04ea87fac10361f0b064582b6c18760ba3056985b4c14e608fd1e694806e100221290720828f413221f8b062587c2c2d161feb0f6d87b5419fa0ba29cf5c7f4c6e862d430b6985e8c17461eb3045e887ca75d717db041d8cbae12161f0b0b2d838ec15b62faa9275c5f0c174538eb86f28bea251d70e3b069d8242c3e1608db04ad8a2424ed70c0105ae820cc16461f811c918350c2d660af310b54e5ae1646216a94b5c2c8c7cd6216b9735879727cd70b9d11494b9ae123a0a0c9b35c20e43fb216a10f884a9ae18020b5d06a6825342cfa306b052487b0418ea0c949835c5d141425206b851e82f0c17452fab85d18deae3fa608230be1832cc40820a3c91d5c5ba414793dab84f88bcac2e120a07058385aec18f6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f0a120c30043f02222906385b10610461772a620c242c193574418fe98235478960beb1cad825cc5ed168419de1820ca908308010fd485ea4750160418bee8db0c137d7f8185ae838f498024f8184f8820cc5bee0cf3047985d94114e0ca705dd831ec3ff61f170b7885e243cb95d818600827c416ba08331ea78c00c2eca1f8113a785bc415e21ed10bc4827441b620bb11bf082eec2eae0cd71a81838f4668e0cf306a956a0618021fff067f82bfc1aee0b8f0b578357c147e0b39328085d942e4e1f27045385aec13760bbb055d85d1c17ae0b570ffd85bc415e216d10f688274418621f810ffa82d7410661fff2a808d40c1c7a173d19a38c9dc3ee63923060f82b14820155018b59820caca0327ff0b6887b4413a20bf53080524063fa6170b1bad8a8eac2037c013300504063ed226ad05025780617060bd3068182b5c2d760d96b300c2d74106616b3260082f5c3fae0e3d0b5d82eec1aae3502be00c7ffc144a3151060f53006180208330b5982f5c2fae1fd70b5d826ec17760bfb046b836ec7e02334705788a09c1aa527ff841987ffc2de20bfb0b5d82f5c63fe17f50f5f8a95c53ff0cf30b594c7fe10662eff0b594fbfe14060e34977fc7ffc18e60a25060f87da416320a2b04958b3fe12161f0b0b2d838ec15b63a20987fc7bc416ba08330fff87ae454fe0813060985acc167a0d0d0f798289419e60c1f05e9899843ffa0d090496825fc3ed20cb11f964a9fe3ef225b50b5c489fe503e16f105fd85fec3ff616bb04dd82eec108e0bd70f838251c10ae08a70bb283314537d23bf8b6185e8c54ca0a589adfc5b0c2f46219f0fda4a6fe10022abf0454832a4185e1eaf05d78ad8c10dd2abf8fff8857c727e0cff057f82e3c1abe0a3f059c827d41066209f0b5987ffc18e60a2515dd8307c11260de911be4b4fe4c2208329a9fc2d7416463dfc9c9fc9d3c3dea0b391d1f484fe106616b3051282a6450be0a6e9d1fcf0fc1b3e0e3f059f89e7a787f1fd316ef8218c3e6608f706278822c2da60b430bed820ec12161f0b056587e2c2d863e9f06774b77e4bbe28de9aefcf6342f4525df8f7887f4c3d0a0b850baf8db7c606d2edf95f1879ba6dbf0833058e85acc144a310b054c85b4c15a60893142f8b22c3cdd28df8f788d57c16ee178f1d1a8dd7e11b61edb048585a2c15960c4b068488cd46019355f841985acc18e62bbb0bae889ba42bf1fff0f278277c17fe0dff0b7f85bdc4e9e1ef50b9c85cd4561e25cf181b8a17e13e20b5d059182124753e35fd05ac49e7e10663037068e85acc3fbe0c73158582d0c2d863a9f04b74a67e2f4617b510cfc9ea419b53e9f9d4f8292416c2269f919a82642753f09f10419821242d661f59051282a62693f1fd30b2d838ec19762889051e4827e3ffe0cff057f8357c147e1739130f85f6c1076090b0f858596c15b617a305d187d0c10661fff181089844183d261f8b6982b4c19c63276990fc5f6c1076090b0f8582b2c15d6233504d24a07e3ca21ed104e88afba7fdf0c45198482ad4196a0d8c9df7c848c6e9d2bef84008f6bc42de396f15b78dbbc4cde08e50b7287f7c43df0ae31f77c5b4c4f221e8c9b77c7f4c10c60a630b31859fc2da61fdb041d82c2c3e160a6b054d82b6c14f21e8d0b4687c94116a16b50bd14adbe18fe0ae30b69820ec3e160adb0b9c8e8d272df1e9f0b4f85c7c4cdd216f8400822a42d5239a30457499be13ea286f1e3782ce444df327719934f1be1672246f06718f9ea48df089f04718f9ea50df1ef10fe987a141b0a0c5f058f82b8c46e53baf997d82afc2d7e28c313c04f6be3c9e09df05ff837fc10de16f7045f8267c3cfe0bf5059c820043de2222f06f187d0c182a2e2f1b9d85e8c11b60cdb048582c2c15960d1b0f8d82a6c2eb60d0906c687a341b7a1fed048682b342d9a0a691ae785bd41a220b809717c7d0c605e17a306228a0bc56ed322f8585822ea445f327718178311419862b770bd18a0be5d0208ba9817c7bc43fa635cf05d18236c12160acb071d832ec1a1221f706594b73e5ed208da9ae7cba6c3fa525cf841985bc417f61ffb0b5d82eec108e0bd7045382a64559f26110bb24cb3e13e20b890fa285bc419320bfb0b5d8211a519f390318274c33e106617170feb8bf843cb9374f932d8d49a4e9f083305fd899042d761ef31fda4f53e13e208a7065382eec18f61ffb0f8b8e52a429f0c01122789c4445560bbb0b7d87fec4d1e16f112bb85e047b5608309227c27c417120c4912fe4c13e13e221910b844fe3e13e2298f05dd8c0dc2f120d1d0b7885fec180e09bb063d82d5c1bae290a94c7c7fec2eae1ed70b7888cdc1ba5368f84ce879724d1f0c0105ae836ec3ff617570f6b8cd1c3f0216f106e9838f46bad308f840082e8c54760adb05c087c2c15d22d909587c7bc415de16c31d0685e8c2dc208db048582b2c1a122335070885a425c1f09f1045385c5c2eca0bc90f2e4c83e627a0aee9107c27c4782233f705dd87fec5e560af104e485d943e4e0ca704dd831ec2fce1f1717cb4cfde106608a70feb8a24a5bef09f119a38e75c177616f10bc48c0da43ef0bc51dbb4fbde106616b31b7bc2f5c636e17d69d7bc27c415ae1ed706eb85aec17760c7b055d8281c142e1717060385bc415e217891bab8a3d276ef169d0bb94adde13c620f299bbc300413420c709ebbc2e8c2ee62db5046d495de13e216f106bc8374c15ae16bb173bc2aec140e24230b844e9de1802227704f84c9de4b2e2236913bc26c41762170905038241c2d760bbb05fd836ec485a1f8097dbc27c415e20bfb0b5d8281c2ece1ee70b84834341b3a0b2c92dbc3674165a178d0f2e4c6de2d7609bb068b8385c51e936b78600827c42e4e1f27045385aec13760bbb055d8281c16ae1ffb0f6b85bc415e20dd31aeb87e042d6217090f6888cde13a20e129e9bc2bc417f616bb056385f1c45d129378b788b8dc15e12137921187b442e112e3784f88d35c7e01263785a285de2746f0d090b628d402646f0d231429488de686e) (ReplayFast.packedGroup 6 0x60f1848a85c7412997f718fff87d34d6c26c513f6882ec42f6270710bb283314eae20cff057f85abc1abe0a3f0b7f9ed44167209f525385d5c610667b510b6885bc42ff61ffb04dd82eec3e0e0ae70b8b960c4ece20d1d0b59833ccfd6176718600829243cba1ec10716820b4129a7eb0a538c7ffc2da216f105fd85aec1a4e2d3f060f8249418e658310faa9a1c414da170d2fd85a1c61b362cff05cd5c1c6114e619105dd85b443ff616f0afd8c7ffcf6a216d10b7882fec2d760d270bb387b9c1a1a63b1169f8307aa763233530d858ec616ba0833066c8249418e60cf30f79824b42caa0b3d0b9e8ebacf4623f170bb18224c11a561b18b6185b84c3a17eb19f51830343dea445105129e644996217393c188210417ba1fdd05bb85e3c3eba16dd1d1a8287c6d52332ca658c27c416ba0c7305129e6442e7216d10b7882fec2ff61ffb0b5d826ec177608470bb387b9c14f60947042b8c0dc153217ed04248d4fc5eea7ac10b2a83754167a17c10b9e87aa4f062793138988b9f41c3d79318f7887f4c3d0a0b85176f5c4c6100241313098c32a47c454131b2189e8c4122266312b18928c4641d5631989e82dbacc631e4f251885a3af4631fd30659896a467c54a318bb18330c2f4608db066d8242c1616172b10d4822ec6dc21f18b218c303c627a0a6ebc18ca46413dd583184f891144144a79910b6885bc417f617fb0ffd85aec13760bbb04238251c10ae0a993c4889d3c606e1ef50bf6821241a3a0b1d1a9f97644ab2263912668824e4f5823fd139c89ae444a060c8f1d46835bac3a33a0d0b48507463ec60872bf68c2bc417f61ffb0b5d82eec2ece1ee7050b8229c2eca0cc532689714488a208330f798c0dc165a0d1d0686533462fde0bef05d68347ac9a31fff067f82bfc1aee0b8f0b578357c147e16ff2ba887afc3ffe445105129bc44183d57518faa97144b6a27b51bcc891142b6a30833042090d443e5a1ef30fce58d46466a1690a1a8c200416ba1fd3041987ffc2caa0b3d0b9e9540418e60a250f798307c165a0939068685c3414da0d9b0fcd8242c2d160e0b0565838ec665a0a3b05c08ad041966089306f48234c3ec63416ae28ca7fc10656c5185eb8ac5c2d760bb13228c2fec15e1445184199a1444f8558518b8a82cf2d0a343410419521463fa6171312cb832cac0a31fd304318318c11a55f918b898234adf2308010fe98339415ca0d9f071f82cfc63e61f74b5c8c7f7c175a0bdeb9c8c22bc175a172eb1c8c2ffc2cfe0bad06df5764613be0c5f05d68217aeb230c15179d556461bfe09bf05d6831faf3230b5d04199e84419e60b3d0b9e97a42c3230c010b938d204114d5e918600820cc9e220af105fd87fec2d760bbb055d85d9c3dce08a70b8b87e042eca0a250f7982cb43e5a0d0d0f2a9e2441a3a1e5cbc48c7ffcb1230cff057f835dc171e16af06af828fc183e1ebf3788c24e44aa14f118600827c43ffe0bb10fc082aec6fce16bb280882fec2e4e0d17051685bc42eca1ed10bc4828943cba0c1f067f82bfc2d5e0d5f051f85bfc10fe0a9f049c82b8c14460bf51d7582e8c11a608db04498f142f4230c0104f887ffc14a67be12808835542caa1f81055d85aec17f60d170b7882bc42f120a2d0f2e85bfc10fe0bad0f5f540461802083327b085aec17f61727057885d9417621ef32a7087e02f7c30c010419827446fce16f10fc082fec3ff60bb106aa85aec17761ee704538c8443e5945e1860082d7410661fff3190833fc15fe0d7705c785abc1abe0a3f059c942849ac26b6138709150417260bd306e985ef4167a36b70ffe85d943de654e10fc082ec4790d54e18f5d85eec6fce09bb0fdd8279c11ce2774b870c300415ae0dd70b5d831ec15760c07184053d8618020abb0bb387b9c3f020d0d05d885cb2d6c30897054b85a5c2d760bbb063d82fec120e087b1eeb535863ffe097f22a08300413e20b5d041987ffcb7420ad70b6b87b5c13ae0dd70b5d826ec17761fbb063d82aec108e089704a38229c18ce0c070fc085d942de20af10fe0826841b420cf3051285bcc13a20d89060f82a6410fe0bf5128c832b44cc21ebf119a97804167a1783071a825f416b23b6d0fb756e863ffe7da106c99e28417a60b830bfa87afafb430c0105ae820cc3ffe4ca10b7882bc43da209d1043f832b43d7e5aa10bc182f4c2fa60cf30bc9859f42eca424104538368417760867071a56a8616ba0833059e8225c2d76172706ab85d941c260cf306e95328610661ffb1ceb82eec19e63510bc50c2d741c7a0d931b5b8bbfc2ec950a18b6885bc417f61ffb0b5d82eec17ae08a70bb2820cc3ffe550106798289454ae0c1f12a887afac64308333ee0973042da216f105fd87fec2d760bbb05eb82d9cb2436ec10b595a4862e821e8b04c58242c16160acb0bc589a7abc430c9f06568227a9c431ef1056587a6c1a120a9d0fe65e8861a125a218b6282012d443301d24208e6f2e443167f065682dfac4430c5f06568597af84308011e8e8d6f417014c2186bf832b418fd54218b5d8359c14194421840082e04ff823c350f4f85a7c1479502185ef87f7c195a083ebfe0c2004170217a90b8c53f06191e168f06568263acf831ef10fe9834241b0a0d9f0baf82c7c90820878b1e0c89fcab825a80bee0cf53cbb0217650b6889d3c2de155c1ae6085b442de20bfb0ffd85aec17760bd7045382d9c2eca274f2a809bb069f020d93181b8a95c163a46c1859182832f58308010f78859841ac235bf055b54b0616ba085305e98200c3e095cc184f89fe048a824f8106c98dadc7f1e17650f6882094144a16f105fd85fec3ff616bb04dd82eec108e0ac704c38251c1b8e0857181b82a642d720849058e8d4fc50d9434185d88ac5c2d655d4185c5828ac2e3217a91350830a460194541b92095902f28308db056d8242c3e160acb049598506466a0b1905748bbb2bc830c9d1ebb5b90616160a9b0f465d9065bc20b5cab20c20cccc0216b304e882f5c490e16f0a520c7e4c7f1d7241841987b447786)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9f058f8317c2cbe6221251c8378c65054a39853c829ac161617eb1fc6508e63fa65bd90659838ec1a76090b0f85828ac18d6170b04ad980e4afb20d6320a48af82c073082f0b8f8327c113e5e21051e85f94449557d98400879e411525b593f8c56f663fa6086305318598c3d3e167f3910829e43cd6168b0b4d827943d1955d984f882d74d8a246d90b6887b4417127f81252082cf2c3b31ef10fe9832cc1276173b058585a2c3f960dcb134d51b66106616f10ffd82eec16ce17171ed196482c5b31ef10fe98310c148608b305bb85e3c134608db0f6d8242c2d160acb246cc312ce1b3300d06845436613e20833044b8325cd6c216bb04dd82fec2e4e0d17070b8855c2de15b5984008239419ca0d9f28109d104107d435986069b964112e0c97054b85a5c2d7609bb05dd831ec17f6172705f38345c1c2e0907043d85bc456ae0af0b72cd716417f61ffb152b85aec17760bd7045385c5ca4b25c510bb25496613e208330624892d43cb95c5984f882d742de20af10b6885e2413a20b893fc082cf417064f990b5d82a9c2f4e0ad70b4a8fbfc17a54f998600820cc15760a07050b8dd5c3f0209a106d0976643cba085d0579823ccbc015d99858b85c5c13760bbb0b538219c2d2a0e34bcccc913cfb8159998fff833fc15fe0d7705c785abc1abe0a3f0b7f88ed41c760d3b048587c2c1456170b04ad9ca64fe320a9eb94cc7b442e8a16f105fd85fec3ff60c070b5d826ec17760c7b056385d9c3dce089705eb8371c114e0dd7187f85d92fe337fc1058c87ba42e321fa9051e55c6613e208332a9485e141b4a0b89062485d143e8a1f89196785bc417f617fb0ffd8201c180e16bb04dd82eec3f760c7b0fbd85d1c14ce1767050b8225c17ae0a3704b382b9c16ae0b670b8b8319c1bae16b306399eea43eaa173905fa820cc3ffe47e932f48357cf0321e5d04798a95af0331fff06178367c1abe175f04ef82c7c7b460b0d0b2f985a462160c5f057182ab42da547e9841987ffc15fe0cef1ed187974161a0b7f04798a95c2d86616905ff859fc155a208ab2f4c7f4c106650e91ed187974161a089d047982bccf3522a573c189cba4c2d24b292d748310c1c862d81050f56ba695d260892f8452ba6d9d258e8b974c20043de20d61055b85adc2d862d80b674c793c131e080f06078283c75d62ecd1a05563a6ce127b290b779ac242cdd50e98fff833fc2d5e0a3f0fb782a7c3ffe0b351d75941a42dfe261f2cb487d348ad20a6d0fe985b0c2f4608db066d8242c16160e3b045d8addc1965456986cd8cbac173559698fff82c3412fe0aad043f985a6129a0d4d0b8a8284abcd308010f7887f4c47422661051183424174609c505888236c2db6090b0645836ac1a360e3b0b7585f64196609a50fb18352411a616f50f7e833341a420a54a834c2d7416462a5706c982cf458c217830be9859f42cea0e0d069a5eea63ffe59a91ed1835dc171e0d5f0fb787afc1a7217f50fff962443de279a906e18dd7c174579a99b3583002b3531fff058691ca419fe0aff0b578357c147e097f0fb787afc1a7217f505ae87ffc99521ead065685bfc10fe0d4d0ff182cf41b260bd30bce8e64299531fff279485bfc16ba179d04ca902a41a9a1fe3059e8e6441b260bd2a054c7ffc6296087eaf94c59f4de531fbd0be953ca65776175d1f7d82b0c6e9d4729a6948913af653310b130f56ca62f1e2bfb0f2752ca6100208a9309854ca6195e16bf0b2f82dfc131e32fab694cdb2c16b94d29859185cd414195529b1e091784fee273092e14968a413a20d1d0b78897f417f617fb0b5d826ec2ece1f070b5382b9c16ae0b0d1535568a6a452177f0b5f82eb43f7d5229be1485efc195a1e7ebe14c7ab470055c29a4a49822491127c4924149a324195e083f0b2f82dfc8051482984ef82ffc10de08bf2014c2fd42e7209f125e485e242de20bfb0ffd85aec17760bd7045399522979309f105ae820cc164674c9060698b24fc9217650b9387c9c114e0ca70b5d826ec17760c7b0f7d8281c108e1747050b8251c10ae1ffb0f8b8a4dc2de20af10f2e831c41b12085d05798e48cbd1162c9841982f5c6dee16bb0b938345c74ad74c99ea7835742eca0d170b5d82f5cfc9168c98556822bc18be1fdf0b3f85ce417ea09f139a485e242de20bfb0ffd85aec17760bd7045393a242ec97349981b82eec3ff616f10f688227c192645490fb18ebac11a56549bf2485d928a931fd3181787c4c1626331aa4a4c27441a3a16f10ffd9052617763036bf24c300413e24e890b7882bc42da21ed10bc4827441b12608924449b62484820da126249f1262dee16770556879da9893083313089e122a8930935051a87ef42d297849bac482d7416460c0d1bf08357417760d17058b8361c10ce16bb04dd824d4146a084705338251c12ce08570fde82a64166a0a7505b482d6413856d898419820942d65758985ae820cc164616b30f79879741a2e0b170b5d826ec108e0947042b97a2615323dfd2f8453a2613e2083305fd85fec3ff6274f0b5d826ec17760c0d04238251c10ae16b3181b828942fda0849068e82a646a7e7ac1304497c2491130dff06bf82ab418fd60898f2785a3c155a098eaf84dec24ce120aad0ff79ac242edd6709868f9ac2415dd7b0985b785fbcd6130911133094ec2e6130c010f78827c416ba08330fff833fc15fe0d7705c785abc1abe0a3f0b7f825fc3d5a0aad0f5f821fc13a216f105fd85fec3ff616bb04dd82eec157608470bb382f5c14f6094705738215c16ae08a7058685d94198a60f104fa94fc43f0208410f8a82ce4129a0b4d04248358c2f8216b30f3e8289414260c1f0f5c899844a320c930684827a4682e73f19dc88234aa7e31fc10b9c87bc413e21fd30fff8324caa020c7305128307c15322661128c8342419624cf104248d4fc3ede16c30f7085e8c11b60cdb048582c2c10d6096b071d85aac140a080506598c4041bd20cb905118e5ca99e3094d06a685c541ac60a13046987ae42fb6090b0435825ac47a5) (ReplayFast.packedGroup 6 0x178506d292a54a64a7e952a92926543fe6766504a19d01411dd499586ff99c22e32b53a50f8e8908c46020be6bf4ac5f449d2a6065179553a5613e21709050385aec184e7864bd4ac27c41b922f07179552a5613e20b452bf282f44c62a74950b848bcac177630ceba4ac300416ba0a0704838341c2d760bbb0fdd825ec3d0e0e470bd38339c3f2e0d5706dd87d9c148e1f81058682a641b425ff9071a839342f7a0a12b18ac300413e20833062e83134942a170905038381c120e0b070b5d826ec17760c7b0bd38795c11ae0e3706dd8fc04186e1f810b5983684ffca0e3504f98e64412a54a15860082d743d6216b1179587e0417760abb0f5d8255c126e22930b5d826ec2f4e08d73ff2827cc12a60a031cc8838d2ffcb0b5d05918348c73220c03071a55f96180209f105ae82c8cddca1f1d05f385f9c3fce08170b5d826ec17761fbb05038211c134e1fa70b7d85dec168e0a570b8482a64106230cb0b58827041b8248e4b772c300413e20b5d0591903941b9216b118678797417760d17058b836ec174e08670b5d826ec3f02084704a38215c2d8209c106e082a6491cb17590f61838f4177a6c84a072c300413e20b5d041982c8c2e123ef705038381c120e0d070b5d826ec17761fbb057d8391c1a2e1f9704fd85e1c3f8e16c70523820c43cba0ab9054c85e042d8209c10479831c42eb20b050f61838f41031766584f8961942e120a07070385aec13760c2705f38345c1c2e78653d8497c243e3a1e5d042e831cc57763a4312755e1962fa208c4ac32c27c41b927fa5179585f44c0cb0bbb071382312ff4b7ba5121182aec1b7616bb05dd82f9c3e3a30cebdd2d4e943cba0b1704dd8289c118953a58f8e82314182e0c7b04935769613e2374b2cd285d942e4e16bb05038883c2e1159a584f8820cc198a09c90b848281c1c0e0d07058385aec13761fbb063d825ec17ce0d170fcb8385c148e0c37054c9d4943cba17ed2efc90514a64a1f1d0be885acc18e663c5338487fcc95d27f252f82831141c8a166ebf92d7c14198617a3046d8336c12160b0b0435825ac117608730fb185d4c47a553258f7887f4c3d0a0b8504ef879bc3fe67404ba92c995c106555258f788242416ee16f70b3b85adc3cee7c490ff98288c51860ba2bf12c27c417f617fb0ffd8201c2d7609bb05dd87eec15761f7b05038321c170e08470ba382b1c2f8e09a70bb387b9c112e16570fab82f5c146e0a7b06bd8261c128e0dc7051382b9c2fce1e97042b82d5c114e1717063385c241c927ec5058685ce4fb8a220eb1e2c5bdc3fe67ac0bee2c5e141b4a7e8538229c914f38a65c5843787fcc965179c58f789c51412120b770b7b87fcc8e0a568511495fb161802083304d8836743cba1f1d11078808c2d66381733a28860c3f020bd10f8a9e31475360be105a287964898a68c53ba2896da898b16531e9b5e31673221655071a5a31616ba0833059e8ea6c3cd21e5906ac835f417aa1f2d3ba2c30643ee61fd8b3a2c300416ba0a99044885e04706e1e5506f08294c2ca60d2d059e85ae42f1a1f8d05c6838d410fa0bbd047c85d64118949458fe28794ae28b0b0d0b9c95914fd0941458fe98390c1bfe08ef0ff985b846b7d5645b8229c914441e178506d2989142ebe4904b922c22fc3fe67830b122c7bc43fa67f8506218290c143e09a31330824443db60d09119a85a2c15c22382b822c30947cd6218324c285d92ff0b0c0105ae820cc87f2178506d292414c30a5e85062e87c742d6649850b588860c2f920a99338487a84168a5ff9071a82ae473225305059e85ef416994985860087e0417a27a84b0c2c7fccdd0a7e858f8e97a167cd61e5cb742c20cc8e0a16b32b42cc33c18e617ed26425ea163e2a0b4d21428284c168a097905f085f02850b0b5d071e85ef4d90b1755071a5321616ba5f05066185e8c11b60cdb048582c2c1176087306b18f34c169a0b7d2c2857c163fa66f058659838ec51d6090b046d893aa8e0b0c010be882f4415721f810b5894c1618020b2311498838c619e0b9d0b8887a842d420c4d071a8341473220953191b5241618021ef10fe982614170a09df0b2f87fcc621647f9062f9d0143cde22932a0282e7417a21f810b5885f242fc21711130687bbc71e20ba2ba02c5b84477d5405860082d1445260b9d300287c54bff21f8110c182a62c00b0b4d06b18324c11a55ff9859187c542e2a0de10f6182da42eb147f9855682b4c2da61f1305718b22c163e0b450f3750fe640461764befccc42c6e055df99a9f8900c1bc14df98f78827c43fa60b090f8495c6417e617f30ff985c94194a16a50f52827d4b33242f90f278277c17fe0dff0b7b832cc1c76173b048585a2c17160dcb386c50be6f3324359286c98b64fd7275b9387c9a3e4c1f208f7305c836fad1f31f37305c85cbae1f31fb7305c82f7ac1f31ef104f882d743fa678790f8f8217c14ee0cb3071d834ec2e76090b0f8585a2c14560c6b0b858256c1b960d0928bc8358ca97216f10b688274417120abf3fc08378cb4f1517984f882d7494f216bf362891b643ca216d105c4879e4ff021fa92d3cc2cf416fa0a3ca53cc2004153a6c792e3c82e0412821718ae3cc22c488f16c798400879e42f520cb105c0911e61a2261d8bc3cc20043de21fd30fff982e42cc21e6106b08242410120cb3071d824ec1a76090b058587c2c14360b1b052d8256cbb720af5067a826543d395db98be187c8c4dc20a3cbadcc20043d02098106278e104141e0e3b069d8242c3e160c6b04ad9eae2fd731ed10b7882fec3ff616bb05dd82f5c16ce7738bd5cc27c416ba20d313b98358c3d7a0a3d05be82cf4a97216f10b6882e24ff0154b985fd87fec180e16bb05dd831ec17ae171706eb98ce2c17355d9269c85bc43ff66f3985dd93ce616ce4d28bb9cc20cc2e8a5920b39cc29e418d60a6b048582c2c1c16165b07159fc62c67308333b208374ca4b24ca10b59534e63de209f105ae87f4c3ca216d10f6885e2413a20b893fc082cf416fa5bd9211c83614185e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92ca976c20cc611e0a23130882fbab9db32fb0f8f826fcf65174edbfb6827c2a9db09f106cf85d7c10be5d91062f9b5b49eda0af105fd85aecfedb0a070643915b42e114f6d8600827c413620bb10b848281c120e16bb05dd82fec1b7616f10fc0879441ba2286eb6b6d4ca4621609e5056987c4c45a1456d860082d7413620d9d05788bedc17f616bb04d385d9c3dce1f570686834b414067a6d0f5082d52f4db17c9175092512d4db08010f7887a0413020e090bc78313c191e168f05d682ce457f5546d840087bc43eaa66cd0f40826042f221f91070485e3c189e1e4f0ff982fd4a95a17391d7596eb49e9a0c0d25d656eb6131e6089353a52eb613e24cad35b09b144e55a0af105fd85fec3ff608070b5d826ec17761fbb055d87dec140e0c8705c38211c2e8e0ac70f73828dc1af6094706e38289c2fce1e970b8b8319cfd8a1708b956c27c413621709050385aec17ce0d173b06532b6131e60891b81552b6180209f10fe9820cc2e1a42cd060685ce4621645693f1682eec1b761ffb179585bc415e217090be882f441c0e0b07050787e0413760c7b05d88268415421f47061b91734131e0c0f06498b4fc187208d306e187d8c2d660ba306398b73afc5b09f10fe9820cc16f60cfb048385a1c188e0d4704638389c3fce17170feb824dc2e12220f06d291734181e3e6b10c185acc18e66fcd0b7882bc42fa209b105078263c192608d30fb19bc12df9b0bfb0bfd8201c2d7609bb0fdd82aec170e0ac704d385d9c3dce0897053d8371c15ce1e9705ab8319cfd8a0b0d24c2517363ffe0a23048882b14174608db0485836ac12d63b17040287bf41926171305368aeeacd9b1fd32ea6820f4187a1f33047b82ffc3fe60bf5326650b364e220bbb06dd87fec10ce16f134c682bc2c99b17392266d81442fb6083b061d8242c3e160c8b070582b2c3f160d2b119a98d329e9b0c0113888ddf417760dfb0ffd82e9c10ce16f1057894d36be1a2826b1a6c200416320ae91fb657536180209f105ae820cc961a271105dd836ec2df60dfb0ffd87a9c174e0867054b85bc415e20c3134c692234be1a1f81041887f042d620bb106d082a842e120935051a8381c1a0e0b0710c887ef413761fbb063d83694168a0b3d0fa38291c186e35d10b5982df4167265c5063982fd4bb1a1ff3380695494971a260d3dea52e36a01a2bbb21c682ab4fb19438dbe1082dbafb1b588d0ff75763613be0dff068f95a343ed265f4b2c6c2e8c6d52349ebcc6c224c17d20dfcb4c6c300413e20bd1179587e042e120da10503828d42d760c4d1af955a36180209f1244697c343f0216b106d082a842e120a3507038341c432209bb0fdd836943e8e0a471ae88347cb11b0a230fb48c25a911b5f0d28465c2362d762852a846c300416ba1f8106d095122be1b0c010bc08370478060a350baa826c42f62375716a98a7f2961b0c0104f887bd4181a7e250b7882bc43ca20c313306826c4d8a20bb10b848281c120e16bb05dd82f9c1a2e0dbb0fc082f44ec196e0d8fff938368ad20a6cbb06c20cc3e3a25a2b306c27c410664b953caa85a64ed6a43f53bfa93fd4dfea16bb0b9385d9413920a25102a550363fe61ea504ef837fc10de16f7045f8c072e01b51750fef540361afe3a35244482b6c192638b4b7facb9dc13e14ff59107993d2efeb09f10f5885f146d9147f58400823942dca083f0fef85c7c15c60aad1f7750fd62f0a0da505a282ce4ffaa41b5057c9e7d2cbeb23b5101a838eaf3eb08010600827c4106664f506e485ac43d9269750b5d82aec170e174705eb828dc3f0216b30420914d41b8654f506ff85bdc117e7cf5951d8c3741702308f06088ee02a9eb1ff32fba593d6180209f10b848281c1c0e16bb04dd82bec13f608310bc0831c2beeb09f105ae820cc1c920dc90b5887b24d2ea16bb05c385d1c112e0bd7051b85acc18e6453506e18388c167a173d2cba87f7c2cee40d4acbad45d4e2e9697585f38345c5f2d71758639959d2a2eb0801067285b94107e0aad06498dc0c506a0bccab3ad29d416ee1e773e248ebacd4eb25270569529d63de21fd323da87974619e0d1705dd85aec3f0e1747051b914d41b860ba3046d8336c15b6090b058587c2c15960e3b045d824acc2820d09065983074c36947b58fe985fb43e3a0be70b5d82e1c2e8e0a37229a8370c174608db066d82b6c12160b0b0f8582b2c1c7608bb049598504196661b58bb18f762836b09df0b2f8317c3fe60aad14375dad6180209f1041985c342fa20bd1249a8372413921eb10b5887b24441e2f2b3d4a8e10c3f02178505dd85fb43d76087b0b598231c126e09bb063d831cc2f0e1697059c914d4ffaa0dc33dea8200416ba453506e18388c167a173d26ea85c0411020a01206a837fc1822308f186e8ee028a6b0b5d061c827cc1c060c18a49ac300413e20b5d041985c24140e0e07048382c1c2d7609bb05dd831ec2e4e0d170fa3836ec152e0c370fc087f045a7e17651c9185e141b8616b3063982bcc1c461e5d059e85fb42e7a7fd5059c9ef549ba97fd58400822a4195216a904178994c10f247d59291838aaf7ab1ef10fe9826141b0a09df0b2f87fcc19260ba304028ce4411b54dd5840095b5419ca16e50fdb822fc107e1ff3064982e8c11b60cdb048582c2c15964e2105e588cd44d5556d58fe99b35416ee16f70f3b87adc3fe60c9305d18ebac11a608db0fb18bda2d9ab40d506ff85dfc133e2a3b3fe09a88414560c550b7487a4c12161f5b06fe503563fe60ba3046d82b6c12161f0b0565821ac12d6165b071d824ac1736083b30a0828f43fa61fff11c5832cc14da1f13046987d8c19722426bcaac27c4106676553f4a8883c2e120a07058385aec18f61727061b8ab3aecab09f12e2a83724441e71950f2e8345c162e16bb04dd82aec144e242304625715613e208330b848281c1c0e0d07058385aec13761fbb063d85c9c17ce0d17047d87d1c1c2e0a47061b83264559e083306d287c74f35226b50f2e52e563fa61739392299714bb4a) (ReplayFast.packedGroup 6 0xa9b06959bc0ad847173d3f618263cca86377d060a9808c3d4a23b528219c08e1c76202917f95808ef1861e4f21a182dc43dee0a853bc182a6c16160e2b066d85c643f520abd050785e8c2fea0c8f1c1e9570c2de20af10f688e9daab8764c306005970e13e217a7043385aec17760a070b8b8df8412ba0b1d1a2a5fb0eca860c15060090d0c16e21ef728219e30c3c9e0a8534619de0c15360b0b07158336c2e320abd0bd185fd4191e2d6d3261c2e842f421f80bc61c238cf70616d2b461c2a14ef060a9b0585838ac19b617190fd482af4141e17a323a182034191d47439c1e8de742de27e430f6882eec45560a97224150d0e2e9608cb05858322c15360d2b181487a32ca871fc90b9487bdc5fe624b30ba5826f43d7a6e40b0a1c2a5c3dae4482bf21c5c5c6fc2095d0bf682274151a0c9b054d8242c16161e9b066d87d0c139a1ea30f3a85e8af88709f104198225c152e16bb05dd8345c120e1fd71bf08257490870b1d3821cbf842e1150438ff988ed43c9e0e3b05428242c19367783854687a342fda0d631d085ee0e4f222234adc1c3154704e4b8384898fd1ae70708db13dc54e0e15d20b80b1c1c28ac19360b190b8c85ba4147a1ebd04de83232cb071fd3045982ddc2f1e3a35137a891c2e30708010f7887f4c130a0d8504db85cc42ee20b4b04658242c19160e0b04b58596c1a5608050bfc87a4c15d22dccbe41cc6d44b995c838400823443ee224b305a585ea45ea1448385ae97c0c5e2e17d3049a834d41406167d059e5020e14461f691d8b57c0e585a0b5cb781c92cc163216e9051e87af4137a1e8cbd81d24041986373ab581c7d4417014b03849485dc2e607098305ff54c0e130608beb181ce56c3da9430384f888aac4e220bbb06dd85bec3ff616f105788f6aca8060c0104f88853c8c06242306e4820c412ba16c1058b826ec144e2e2b04625180e13e208330b848281c1c0e16bb04dd8345c1c2e095d0716823cc10b94c03aa3682fd4880554038bb28e40c412544038600827c4c2fa1e4f04ef82ffc1bfe086f0b7b822fc2f7e66fd3628951f49dfa170905038381c120e16bb04dd82eec17f608fb0bc387d1c1c6e0dbb057885ec417621f8104209a7f41672497cb4fec5ce47fa20801041985acc133a1f113e7a8370c8a694efd84d882bc4cd3a0bfab37ec5dfcd5fa5a29059c8f0dad5fb0c0104f89d5f486fa170905038381c120e0b070b5d826ec17760c7b05fd8359c1a2e1f4706dd830dc2de20af105e887e043f820b3935be8347c4a320be504ca8288c72b60ad4b5bec20cc724616b313b582bcc12b9437d979582eec16ce171714b589c42eafb202304f885c24160e0c7b061b9c5f492fb2d3f1fe85c5f612722d3f068f585f63fe65d9d0b86951f4ccfa0c2f042f9d1f42cbd667d8400909f411520ca90f5782ebc2e5e0caf0f568ad8a84fb58dd363e82ce4bf796c7d85ef87ab4107d747d8f5696372a8fb09f11bf39e37417f61ffb0b5d82eec140e0b670b8b89c44cc7a1708afdec300413e2713d0b848281c1c0e0907058385aec13760bbb063d82fec2e4e0d67068b827ec3e8e0b27070b836ec186e16f105789e3742fa20bd1326e9d3747e021f8119bb87f04154248bd048e879741aba7525042e85d9418e6178513b5972f43d5a1e7704c79acf2b97b1ef10647829dc3e3e0bef1d758288c12225e6906f88c10a917b673d0b5f87c7c19261fd304198ebac11a616b30fb1831ccde09673d8f56879dc131e4b3d064f5acf648fa1feea59ec20cc1646753d0b598283412ba247d0579830e43fdd753d969f82494ea4a0c730f2e97c142fda0c45261e5c4f61c922f2b05dd82d9c2e2e2711266e8883c2f0a463d331ec367472d5463db26e9d374ffba229305a2831cc619e17ed2e1e930f43e3d5c3d8f568327c987b443d3a1ec5e8c17460cc31ae7510f63fa608db066d8242c16160e3b045d832cc198641d0bfeec7bc4e3ba1ead0bb7879dc131e16c30bd18236c19b60adb048582c2c3e160acb0b9585aac1c360d0904f0829642cb2089904008c33c2fda087505a088d42e3bb08010f788323c14ee0d6f0b6185e8c11b60cdb048582c2c159616ab0f758386c1a1209e10b2c8c33c2fda087505a0826f41c294cdd848e97a12e9bb0dbf0f5682dfac9bb09bf0f56835faf1bb2b81060056376e0ba0b393bae983742ebe655cb06ed7d742f1e32fb04df57d7684ba625d3d9487c7aeebb08010fe98239419ca0d9f071f82f7c11aa395b05f587fac1036090b0f858322c1c760adb061d8818acabb17350600827c48cba170905038241c2d760bbb05fd836ec2de20af105e887e0417627df90b2f5197616462f2b05dd82d9c141a2710b92edd4942ec9525d9b81835fac4bb5b29197d5097613e217d10b7882fec3ff616bb05dd8281c16ce27110b848c33c123a46c0b82ec7f4c107a08630631823dc189e0dbf0fa985f6c1876090b06458382c1a56081b040082ce4a73b2bd7058c82e041a421ed4aecec7f4cd4da619d04318318c1b7e167f31c887d4c18760c8b040d9467613ca09d4b0cec2004ad3a08a90654830bc3d5e739115b155a761672469cb34ec5aece9d9469d840087f4ca9da671d2d149027411ca0ce5071f82f7c3fbe083f046a8a30c17d6081b0bd18242c19160e3b061d85b4c15a61eb3147150276a65232fb055f826fc51863baf1df755c761986374eb38ec20ccd8a24d1d13888ddf417761ffb0b7882bc46eae0a070b5d8345c63a54d1d84008300413e274ed0b5d82fec2e4e1e6705f38345c2de20af10f28826c42f620bb10b848381c120e0d0704dd82eec3f7608fb0bc387d1c13ce0dbb0fb38291c2cce1f810686821041ba216c106e09007411ca16e505ef87f7c2e3e0bad10f750076b9da55912af682eb42cee760d041987c444a06261105ae85d94611e0dc3041c830e419320959060c8240c681a0e033976557b63e3e0abf053b82b8c75d608d304899d8343e2252ed0bb282d74611e0dc3051182fbc10720c39064c82564183209031a069cbb618ba))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3d3b208304c2d660d0d06c98a95c8a160bd2ad85c2fcc2e4a0ca511da838ec1276090b0585831ac1ad60bdb33058283cd2160804a285d3f043ffa099d06965a42e13e2091304c98da1c3e9a410ba7e08bc5c54ae3a9705dd85bc448463334b305df02c10f1460b869287b14196620410f718336c4a460a78b105c236c4f01420b859c9702af8171ebd053c5702ec0161ef731919a02c1aca0a0b18f38793c2eba33fab405db7cc5cce17c3161a82e8ac01777f336f99d0cc5f0e4be324798793aefe70df306b28282c7c0231e70f279b1442eba098f15dd8949c42260ad312f985f6adbe7175d2779537ce144609110bec557ce3dee0b71319182d2c3e9608cb048587c2c1916165b056d8206c6bbd5ef384f89210c10654ef3ab7987bd4eaa556f3ba1996bcce5e633fb0f2756bce3dee0b7116e889e02e5e762f3247954bce1bca2068b179c9e0419b60adb058587c2c1536092b0ff585c64cea609bd0f5e87a342d1d48f3ac998be1c2e7a5fb33fd985a3c8ae62781046d8336c12160b0b071d82a6c182a0a8d0f4685fb43fda0d631c208d73c57c20bbb0b8b87974113a1ec51ebb515ce3fa6091323398323c2fca567305d185e8c40820a73045e832cc3d1a4c41071d559ce15b61f0b1c61519ce13e22a57178b8ea5c15e216f105dd8a3ac3e860c1504838245c2e2e17a31bab8336c16160a9b054685fb43fda1e5d1c208372418e6085cbfd9dc34c8f655fb384b5835ac12160b0b046d824ec896547b385ae87f4cc56628eb0fa185e8c11b60cdb048582c2c3d360a6b2d598244cdd660b3d044b9ad842d76098f05fd837342de20c9d0be8832cc46c20a0eb759c364c100a0d2510698283c18263d2d114956ace180209f1152b8bc5c752e7232b159c323cc16650b31b438283cd166090b071d8dda489670ba310208208c708168b386358236c609a1678a859c244cee6560b38f4d8266c12160b0b046d824ec7b0d7733bd9987e4c131e099505e65ecce16ba0b23059e8225cd6c216bb04c782fec1a2e1797056b837342de21f83044e85f4c149a1e5cac99c2df42eba6a330485825ac3d367c6319a389b5c73ae0bbb057885bc4120e375704c783154410d6a33846d8a91c1745723385dd82bc42de2090704e882f44d86717090b5887e02e8670bf30ff985c94194a23b531918793c1c76093b069d82cec12160b0b0f858322c14560aab063582fac193608db06b582f6c12b60cab22e99574c147943d3858c827f43daa0c8f2ae19f18c752d55d38bfc87bf4100945d38bae85cf4c9a6168f060a87d0c151a1e8d04d185fb41ac61ebd06f18288c57c20a0f060788c2c1776080f04028229c122e171705a287ce413261e5d0bb28b83c3e9a7524b269d9d4ce1a6087905078da1c91a7091304025c34e3d521fa905d48283c101e17d1060982d142de22fb5067c59d4e2e321ea904de87ea4175209d505078203c191e17d1060982d14ab862f35067c5d54eaec6168f31099944c99c60bbb06dd87fec10ce46530ff988ed4c6461e4f069d82a143e16095b2f89828f28ca755933829828f42cb6095b048587c2c2fb60d3b299182a14110a1e4f050782b4c2da61f6339915e14e16ba5f033bc9961441a697053b5c98793c190a0a85050787bdc3f52336905b85de4e18023c032f8187c54126a5b9384aa87e02d727639304428283c3f522752b1c9c7bdc6b661ebd0b69828ec2d160ccb05b85564e95261e4f2b4987bdc16e20b4b04658332c12160c8b0b458596c1a560a3b1414828f2ed2717131e6955a4eebc60c8f06fa8d49c42523edb17d452a4e3fa65b1324718323c1bea5f13051e8596c3cb6095b048582c2c3e1608db06b5834ec2f460ba306619824e70820a7306b982012be27173d15f08358c18260a0f0fd4859e48faa1718ad89c7bdc16e20b4b04658242c1916165b0695828f42e32173d0fd48858457c165138fe485ca42cca2d410f7b98c8c5fe6090705a58332c1776090b0b45892cc2cb60a3b051e85cf43f521ebd050785b4c3c9e0c1315f05884e16fa60130fe485ca42cca2d4131918bfcc120e0b4b1e3982eec12161e4f19a3825acf8c5601385ae9c38c99c60bbb06dd87fec10ce0a970f6b82cf487c639870f2792f8e2dd2089306028ae4415a543e3b3719478c3c9e79e306479d78eab8616f1057882744d31979e386fa8e98c16320afd04fe98c0aa3c748e306479998c12160a2b046d95b8a9dc716f104e88f6aaadc70df52b3159b8e3dee52e305b882d2c78e6090b33318793aa5c70c8f05b88f1cc3c9e1fe33671d7c0c2fa54ce384f8820cc120e17170feb8df8412ba0d1d38215238eab865aa2b871c7fcc476a63230f27824ec150a0b0b06b58266ccac55763b6119588cbe4659630ff988ed43c9e093b069d82a1416161f0b06b58266c12b60a3d05be9958ef2c65b8304c75e58e94c60832acb1d4e8cc9464fa305be9e18c1bea6c630f279998cdcc7090b05158236cacc7231d058c5998e1066096b0f4d9718c131e4a63be318cd1c177617170feb8c74af8c7091312135718e2f2a5da2b631c7f4c6e9e3a63061982c647486231cbc31c323cab863ce91bbe8b5b4113a098f0f2787c4cde463e8106e653e8e147a165b048582face7460c8f2ae18b5b4fe461e4eb9d1c37d4a33953a3b6d193a8c191e0df51fc35768e97060bccb6d1c2994150a088518f38793c141e0ae30b6985f6c3fb6090b05858596c14d60a9b051e8ffbc14f14ea3ad518793cfe460bf5132d8ebac50a15aa384f88e0f46f3a61430b7882bc4177609070b8b8df8412ba178906e485c22c9470a8504428793c141e0ae31aa985b4c163217db0b748f142fe4709f51a9357c8eba461ef6b791c20ac145617db0b6982b4c15c61efd047e8994ce7061668b991c5c4c7081532384fa8ad9ac6471ea5381188ed2fa472029071d5748e16e20b4b0ba587d2c1196090b058587c2c1916165b071d82a6c15b60d2b051e88ed416320afd0f518a1cc174556238fe485ca43dee2ff305a585d2c1196090b05858322c2cb6) (ReplayFast.packedGroup 6 0xb80a31dc7a94476a0e3b0b9d8242c2d160b8b05f58372c13221ed505708238473c1743b840087bc4172217910fc882144afb61ef6a41dc7d0c1b79703bbeed88cd415961ecb048587c2c17d608db04ad8d77aafb753db0f27827b4dbe674333f8d8d2ec19864eeaa9edc7fcc8536449b1a935f76edcb61e90aeedd24042e86373aa6edc200413aa31db0f6a5976e853661daa2edc200413aa1ed506f282f94b9b571db9b9d8330cfdb561dba24d9a5ac14797edb8fe985c2c4fda2a3b0f8582f0c677566db8fe982fac3fd6395b048587c2c2cb60e3b056d90b6e2f461f4330ad5736e172a54dab66dc2bd42d3a0cb2ba6dd37e4980554db86ca8ea02c9b71ef10f8487d141a1217650565884fc12160a4905a58b44afeb71fd3068d838ec1966169d041182bd2ceb730cf0b8451d6e10021ef1054085a042cc21e6106b08242416726c5abeadd37e4c2f95d5b84ce82894172609f2baadc25ac1ad6090b05858236c3cb6093b17d55256e3e160adb3a1e5456e3fa6615b851e82f0c6e097e5b8661970ac19656e5b85c587e2c18963a0d048587c2c2d16165b19c65a96e84b61736a52dc5e8c74760ba2a92dd88ac2de1625b854296a8a84b74df92a365f16e12160e3b11da5b16e9f3623b5071d824ec1a76090b058587c2c14560a1b058d8256c1632171937cd92c6c14796f9b855e9aa6a9f375e9b39cd828ac1256090b0f858596c15b624eb051e5ce6e163216e917c358e6e6a4e0afd0f7e8d84abb370b8b0fc58312c12161f0b0b458596c12561edb122e5a66e1456092b048587c2c2cb60adb3b75828f2bd374a9b0bd18336c15b60b0b0f858386c12561719354dc26f42f694a9b855e85c64a5370a2b1975824aa8537749b0bd18bea415b609bd13b45d26e197a0abd14a4827528937689b067e82bf44a21689b85d18e56c15b61ed50f85827f45b217f1b8bd18e0d411b60adb048587c2c2cb6092b051e827f416316b1baf7982572963709fd057e833d2a6371fd335f591fac10c60c6305318598c3e66401b280d82c642e320da9040087bc42d8617a3046d8336c15b6090b058587c2c1c160acb0b9587a6c1c9616ab0fa587fac1736083b11a882e04c0a208990710834843f9a1ed52015891c43ce217ad056882224148a0a58a80dc24ac3e1622b4a00dc26a43f0a171923ea831e29fd70801058c85c6415d234cca3f5ccad4f7d708db25b58f142d7d708010f7887f4c2f221f9107048313cc3d6165b0f2d8256c12160b0b0f858236c1ad60d3b0bd182e8c15866092b0f5c28f4edd60adb0f85824ace4554eebb5e58e102edd71fd30bd182e8c15860afd05e18a7d2d5d70b5d043685eb4135a0bff0b3f82dfcb7967c6b06299d904a9d708033275c304c792544eb851e92dac2f460ba305619c3ae3de21fd3051e82f0c15fa0b190515824ac12161f0b071d82bac19661e8504c28269296d70801046d82b6c12161f0b0705824ac163217190f748d332aad7080105a0829041769796b846182ea46121696b84008596c1ab6090b0b45828ac17d60a8b29ce5b9ae3daa2bd718965d9ae60420a3d05d1833a4412d7a6ba53582f4ab4d70bd3293585f4a94d708333935c2e4c2d65526b85ae820cc3fc6438abe35c2d74152e1ed705e985f4c3f263440b235c2cc4d605446b846d82b6c12161f0b0b2d824acfe31506b98e6826a42cb6095b048587c2c155608db045588c2c14460da2bdd5c7d142ec95babbd819d0f4975708db056d8242c3e16165b3ed5c24acd9555dab84f8820cc18923d54bad5c242c2e560898b2d5c5d44170145ab86c182f7af35708d104c6566ae3d1a1f71187182a6ae3570833068e8f552c357090b0f85828ac2e16095b365553aae13e22055041955aae74ee2fb6b355d02ac2e1146ab856b8375c2d760c7b055d8281c180e3dd6b155db1447c0142ab8b6382f1c2d721778b655c2c64995754ab11d55d2ae3f260b3caa55c200416323c3529c15e2ae15964fcb04859882a91573f9504195c2ae10465e40a855c2b4ce3966e0ca055c30942ec97f2b840087bc419ca0ae50b878208c174608db048582b2c1a360d090b4e87dd2a6570c0d2d5158cae4ca61fd30515824ac12161f0b04b582b6c64261ff8a295d48ac2de1792b8b7085b0c533d692b85058f804117e0bd70feb830dcd8a216bb05dd831ec17f60dbb058385bc4a456622b0f2891fd29457249337fa5c8ae2dd20b18a915c84dc13e1622b84f88bcac13a21708ae15c312c53da168b05e187b6c1745642ba67182eec3ff61ed727715a0ae10020ca905548df8aa05708a906548246280571fff056a87b5413ca166ca7e5c2b2c3d96090b0f858236c12b6206aade5c314c668d6bcb840087bc43fa61e8104c085e443f2245cb0f39829cc2ce6658d1c4b5972e12521e70a2e5ccc8c11b6090b04b59272e3d8a0804b8e5c2b8c11a551cb8ffd8219cebc541cb864e831543f995ecb8fb385b9c161a0b4cbb65c5d742e7a0b3935258793c3fe60b5d04199952cb696091306498263cd8a26b61059e89e0411b6090b04b585acc133a50cb060787da4624150cb87118289450a609f30b5d838dc17f609bb0b7882bc43d760e071bab56d2e3fa67d4b102085e8c196608bd39f8838eafa9708db056d8242c3e163cd3041d8234aca9717130f628201412d6090b046d85f6c2f4608bd04695052e3f52604b06719a2cc2cf2090b0535838ec161638410fed97e42d4971fd305a996c2c9f160a0f0fd49a2cc1216096b071d9812c7082504b0b3c829ac16160cdb05d19be2c54d9504b845e8c242c097204106228336c4a46660ab7c5d182c3fa54f8b85ae820cca916768b37458244cbb1616f105fd85aec112e0bd721c5c2cf41b2616b2aec5c7f4cc41617d1048585a3c12d60e3b0402834943d8a1f43065985e8c2dc61fed066d8c8bc10e56e8b84f88da1c8215768b85ae9ad8474ee0b3d26fc87b44e4820a530bd285bc4133a0bfb060385aec18f60a3706eb897d2a9170b5d041982bc417f60c070b5d831ec2ece1ee7044b82f5c1bae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2b050d8236c163609910f4882d842fc25303060082d743fa60b2306429b05c19666f9106398208c113a0da304ae82d0c1a2e0b170b8b85aec13760bbb0ba38595c130e09470433823643d520e190bb4830e412460e3d060182da419820934b60bc300410660cc33d938368c1b6a1fdf06e185fb499c60d5d05dd8345c1b7608670fb385b9c152e16bb3c2985d1c17ae0a37061c85acc11425d5b0fc082c3411821f1504a65779eb50e5a2705658242c171608db04c882b84d30d59e78b98831b2d3cf5ae7397388cd4159616cb048582c2c14360b1b3f93825bc3e7256a6b373c300418c21781043056b9eeb4e7ce704949cb9e2e6a6b26a973c2b2c7e26090b1a895f39e119e4367045f87fccbace6b2725b382f7c15aa0beb0bf587fac1836090b058587c2c2d160acb0615829ac3f160aeb056d82cacf6cf09910f489899c2f454b67aae1830341b760bbb2dd350d9e9ace1ea52eb3c38a4cd4e2334a6b3dac9c8ace0c0d16b69570a8acf0bdf056a82fac2fd61feb060d8e56c12160b0b0f8585a2c15960e3b0615829ac3f160aeb056d82cac476a09910f489e19c2f4562678f7887f4c1c2268a70684825143d660ac3044493e9c163178678f7887f4c10460e11065983424128a1eb305618222452fa4fa784d285c642df20a790b3451e9e13e2090733ad56e9e120e17170feb9ac6c6fc153a7a935929ac3fbe16ad041f5769eec0e09111f718346aeb4f17353593824a4466a08cf056585b2c12160b0b050d82c6cfe4e096f22d59570ca60641fb2b53dd81c13dd66a785658372c1216168b046d85cecd30d72a7845f87a0cc54f425b3ead50a9e13e21fff044e87a743cba0e49121a5529e3d06775cb253c2d44103a0a8cbc53c360c6f52319cb453c7f4c1b06319d05f58e7cc72b540a78b9d832cafe4f16c30b7085ed2de4f09f10f8482b842e120bb50bf697a12f64f0cc30ff6836d2d64f5a2711da9b09c115a45270faa85bb416da3c0b045f94c0c107e36e32d435149e17be4f7b066a87a0c3fd608bf0f8585db413da1f8b11958bd32dc4f16c30b70826446ad217b4b313c38443d223af53fad5689e3de20e3b0b9d8242c2d160b8b06e59041af84f3a97152b914aad84f7e47046795f1c17be77c7298195034f2565a8705658372c1216168b0415828ac11b617db0b9d9461aef8f0b532de355f1e633a0beb048582b2cb50d5bc78faa96a1c159616cb06e58242c1616168b05c582d2c2ed608eb050d8326c1b3608db058d8266c2e761e9104c88c434476a0b610570825bc3fa60e113b039a61c13de0b030f9c9431c19666f9106398208c16e60c9d06d182694107e229304da8351417761ed73e3585f4c3fbe0d633cd55431e13e21fff0661836d41b4617ed0ff685dd43fbe5d47063685cc43f9a0913178b82eec120e3037186787d142e115d4784f885dc42e62083f3e3582eec120e088706238351c114e0c570feb8c33cc9b61708bf23c20cc3ffe0a712d4382b2c2d960dcb048582c2c2d160b8b0415828ac17d60a1b06cd8236c2fb60b1b04cd85cec3d22099118ce88ed42dc20bdf04b79461c16a6760704f787ce483f655c33ec38330c1b6a0da30ff685dd412da1fdf2d598244c3d9a083f36289c9aafb0f1fd306599be4418e60c9d041f88a4cd8a20bbb25358bc5ad30f1fd30bd19fcac6e0951878fe994c0c117e17190bd182e8c2cd20cc306598884c14e617b9046956a1e3de241070f7887f4c1716178b04258242c16160c8b068d838ec1c3616eb11da97c1c1a120ae105da87a24143a09a5065982dccdf215f078f7887f4c1c227f5b047a8330c15920db50fd982692d60f1ef106f987fcc2d4a1ea511da838ec1a76173b048587c2c2d160b8b05a5828ac2e16095b06e594beca80e170f2083c7a4413220ae1163a5b81e2e524e0796b69238aec0f09110511833d2cc0f1ef1064282a142e3e08cf0fb885dc41aa22348b103c207413114207840087bc43d220991047082b8451b95407a2038363cc6994407b00382cdcc6995807858c90bec2e31480786748288c59020a3cb003c2c642e3263fb39fd95fec150a1e4f265555fee10026323217d82f3c190a0b4f25fdc5ea4a70573fba1fd83644c69963fb8b949f7ea87f75dfb3efdd8c8cc6995dfb8f76957eccbf61f8f31a6557ee149e634cb2fdc20043de24cab05c885e443f22085105fb87c3ce86541fb855d836ec10f616bb05dd831ec15ae1fd70b4b97c0c752e17d32935929acf67552fb864782f7cd95542fb840085dc43ee20e2104a082e02e9f716c305d4888eac9f7502b0400513ee3fa65a7b048c563ee3ffe0c2f06cf93eec1abd50fb8400822a41952086f132982ce474c54f7b84009d5ec11ca0ce506cf8275417d6090b071d88ed416725d7ab1bdc7f4c198609b306da575ee3fa638351d1d8e56aeaf70801213d822a419520c2f3f3d565ee67220b4ab4bdc21bc3fe60b391d3183462c2f70a2b14c9838aafcf7667b0b5288ed41c76090b051583462ccf71fd3059c83464b4f70a2b04958242c3e160e3b056d9296a84f71fff27dd82e3c1abe487b06f28275417d6090b071d88ed4167252f2a43dd81ec167266db22ed581ee17e617f30b529baeabf770bfb058397cea9f770b39040087bc4bd760d9105c885e441c120b3705fb8243c3e1e0d8f0fc78293c120255f3053885ca493760df30ff98793c150a743aa4ddd4bcccdb61ed506ca8be1a83770ca5185a88ed2bd7774bb315d5baee10021fd306599c76c1c760d3b048587c2c17d6095b04ea9a4ec3da962bbb4b5828f44ab60c1b0b4582cace45574bb86f28275417d60c1b048585a2c1c160b2b2a555c2ee1322284d0f48582ee60ea3e00a05dc5ce4abe57f3b8fa195c72be770aed292d5bcee2ee21f71040087bc41aa217511f845ecee13e20907045387f9c122e17173a9d974ec7cd61708ae9dc27c416121f45392e5d4ee45261e5d05129eeac3e39793b85b38283499c5693b85f2828f410aa0b80a89dc20042e7271db231d99b6ce07609d50f6a82f941442) (ReplayFast.packedGroup 6 0xacb0fc59081aef9f081321c555f3e11b61edb048585a2c18964a56b5e7c2fd412222e510f4854f3e17ee0e2f06d787ebc1a9e173904949573aeb9f1ff5269b5573e3fea71db249b8f974840d59cf84858236ca7ed49cf86618311456ed51cfa9fb827d4621608db056985b4c12165f8ebb67c2c642e320ae90b7492102f59f165b04ad8242c3e160b4b051587b2c8f6d42cf86dd82eec4526271105128958ae99f08db056d8242c3e160e0b37db5633e99c60bbb06dd9472ae19f1e9d0b7a5433e13e217651ed185c241b3a17c8b7a7c2d7418a65bcb06e982f4c3ffa52c10b9682ae418260d0cb9a7c32843f01534f85629e53ac69f17712cbd82012fa9f0c5335c796f2ada9f09ed067685db41b9e0b7f3507859faf29f1f691e365653e168a220eb4a7c7fec2de20af10f28830c4100a0cc50692829e43d3e0b4525155593e3fa6704f06218290c16ee178f059c9b13ae49f6f8f0b8c5493e11b60adb048587c2c1c166bf6b627c20041bea09a3046d82b6c12161f0b0705824ac3fd6539cb827c7ffce91e0d7705c78357caf1d5f8f84499da4adf1f4bfb058c53e3e1aa21f70bbc7c2a1419e1578f859c9263acf1f429b051e85f0c1b2a2c90b5c7c374c2fd264eab9c7c2d74f8d60b932ead82ff4668d5d8f85ae826741726092d05e987ff4668d458f858c88cb45951598f846582cacb00d498faa4788ed41c760d3b048587c2c17d6170b04ad837d43daa4ddb11ed51a3e18020b5d056097ca415294a8f840087bc4172217910fc8821443f1e0a4f2647c2404eaa5748fa6bb9603aa91f0df532ed5923e1002165b06ad8242c2d160a2b05458d542a11f1e4f04f687bda811f08010bed830ecb61e090b064582e042cb60d2b040d93bdab61f17db061d8242c1916165b069597fdc14797d0fa68782a2c7b1221cca687c382c1516090b0b458236c2fb60d5b056985b4c44a608bd16045843e3de264fb1259828ac1a560b5104858322c6199660fa3ad837d414ed7a0f8b558928c2e316a0f8400953dc981e0b81059887e54179a1e9b34078266a981f1f510ff287a34b3562b29064d5e03e147620d0ac07c5fd49f75680f848582c2c169616cb3ddb5803e9fee48f737fb82afabfef1ee9058c5bfdefaee1fbea7fbc27d4e3b6743d046d82b6c12161f0b35fbc2b2c3e96092b23db54fde13ea743cb1fbc236c15b6090b0f8582b2c3e967bb6bafbc7d444d5271f70b698238c2ec60a3d10f988ca2e3ef165b04ad8242c3e160b4b0f658b4a2ddef71ab0b8453bde10023c350b8c82c64147a0b4104fe85b52d5ef17510bd4892cae5ef17f527bd54bde1a566caab17bc20043de20e21051882c641a12280d0515553de1c16170b048587c2c16961ecb3ddb523de10021ef10f5288ed41c760d3b0b9d8242c3e16168b05a585c2c1b961f7131bb85dc2d6ef08330bb68c74ae6ef1f811180859eac6ef1f5105a88fc22faef0df504ca8d4ec3da94d7786fa91d6aeaef1fd33b3b9b95c2da62d930fb1832cc7ee60d3b0b9d8242c3e16168b05a585c2c1b966f3abb3bc5f6c147635e3048585a2c10520e0b06658afcae4ef1ef10fb18311419860873050e8e8dad8ef17f50647531de4ca616e9051e87d0ceb214477870582a2c1216168b05158356c2e320b19203bc7ea447557fb78fc2826a43cf16fb78b2d824ac579977b785658312ccf6f2335210351ede48e25806bddbc91c4f9055bb784f8820cc120e171716a0837b417da165cbedbc7f4c2fb6083b26dbc242c3e16165b071d82b6c85b60ba2acdbc20cc556a3534a4dbd2144147a0c450b2d8d88c4ee57eb7844282c7c15c646b7044995ade2dd226ad0ffc51ade996e5cb70515838ac12160b0b0b2d829ac147a1fa9063c572de16320ae93fe0532de1c160a8b048585a2c145608db06ad8e8742e3148b7847582bac12161f0b070587d2c12565806b79bd4d3418014f37919a9db5aee6f0ccb2c0355cde5ca226612fab8a10af66f0acb0f658372c12161f0b0b458236c12b6173b17d5574de2cb60e3b1bd5534de3fe65936ba9bc20045a020b19229bc290418420b80ac9bd24dc466a7836a49bc2b2c3d960dcb048587c2c2d160a2b046d8256c2e766636ab1bc310c4ed9663791da82e8c2f46205d134e5a8de3d964c3713305c8de11b61edb048585a2c15960c4b119a9295a986f283110055d0de1c220c111350590deb3ae17f33c1bc20047cba09910f489c75c1c220c1122ab8c734d7ae17c31bd5828f47a3a0adb05c087c2c12563c34b5ebc200417462a3b056d82e043e160a411db45775e3de21fd305d185e8c1b32179905cc8e84c134959d79f2e9c75cf9ad49d785429381ae3af0e3b069d8242c3e160a2b0b858256c639a634cbb6bd766c13221e91356b8c734f2d644eab56bc256c1ab61f0b0b4587b2c151650d6be6bc8ed4b6ad5cd78b748f472d9af0801058c83084ff8154d7871d834ec12161f0b051585c2c12b631cd3f8c5435e10021ef1067087d8451b95f578f788c5041022455718e6880b44a323e41068456d5e10021ef12ecd826443d220e1106089155c639a490105c08f9041482269d06845155e10021ef104ad8356c3e16168b0f6582a2c1a123e4105c05795e3ec2349cb72bc596c12b60d5b048587c2c2d160b4b0f6582a2cde754a5784c887a4419c21f61166e5095eef2e0800be2bdb15cb8af098304375b15ea60631cca62bc2d7410661fe3167a5915e10ce6142a22bcde74c2860bbb0b8b82574e0af099d11495415e181a7c432dd398e5c17760867314b53e5e11a21e70bbcbc239419ca0ae50b7282c04110209dd34f352e5e2ea21e70b9cbc2eec3cf666e6b1cbc36ec79d20bbb048387f5cbde637e0bacbc7bc43fa66627234b9fcac10460ba3046d85b6c3db6090b064585a2c1a3616eb062587dd413220b73198e51a5e3fa60cb3071d8242c171638e104c854a5e110a452ab14bc300416ba0d35049a83454162a5b93059e5525ed64e6e27053282e943f4a096f2d439779cbb4e5a27056585b2c160609ef048582c2c1716))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c01a49b88cd3e8034937279b6d006100277ff0f7865007b0025ffef200c27c4157630031e7485aec1b926450ec00c7f4c18860a430bc78268c11b60adb0f6d8242c3e16168b056587fac189632bb04ea57ffe10021ef12bc79dffe172217910fc882144b9bd7bff8ff988c6ab7ff1f0f2ae18323a97ff23b52a6b8267aa7ff1eb10fe28341287ff0e3b30d5834eabbff1fd304318318c14c616630f998313c3f5e1f3f046e828cc2e7276fea8ffc5f6c1076090b0f858382cdf9d6eff85118271417b176ffb09f9cbfaadff08010fc587b2cf5ff1e91060882e04601a5faeb97fd96fc3d3e687f05fa820043ffe4b7f0f5288cd41c520acb048582e2c10560a2b050d8326c10b608db0b8c85e8c174616c30b348250416820a410f4682a441c3a0d7514f352dfe8afe4cbf29bfc20042e320b193abf87e2c3e161feb37355d5fe10020991229b87a428aff0dbf265f820042e320b190f5494e0c1002094105a0829041b520991067785e2c3f160b45058587c2c1536083b0f468334c2cfe0bff060985f4419f209c706e385aec13760abb0bfd9570c2de1687f840087bc41c160d0b0b858242c16161f0b05c5820ac145617db06b587b2c2e320b19066988cd417fe633f04c887a4414820c210b349795c169208c90402596fe10021ef1315f8382c2e16090b0f8582e2c14560c6b0bed87b2c16320cd3119a82ffcc67e09910f4883084a57e0a79044497502a57f08452ea058afeba7e0bff319f952fc3d4a6b3ea65fc28acff9e092aaa5fdacfc114a2335071482b2c12160b8b0525828ac18d60c9b046d85c64d9ae0a790bd185ea415220cd104da87ad419196b3fa78f87e2ce67f1f0b0495972dac67f1ef504069381c1b7d5d3f866985f6c10760c3b048587c2c19160acb0fc5834ac466a6cd705fa87a42c27f0a85044282ffc3d3e0cd30bed830ec12160c8b0705834acb96d5a3f840087f4c85be7bdf04318318c3e660c4f06e785ce412527e6f066982ffc190a1e9f357b900fcb96e0b810695886d4c15d403f870585c2c695a090b0f85838c416961ecb27c78e502f7bf0b3904fa87f4c87be0c43052185e3c96bd43df840087bc43fa65edf04c2836141c1e174f04949647c943e0c85058f911dcd5ee0b81069882ba470f95edfa36f9db7addbf5057060699b7aedbf4937119a990dacdbf7c432f8151b7e10021ef105c885e443f220901319196bcc56cd42dfae0f87bd4a9bd5cdf84809082ad9bf1eef13068244417b154df859c820043de26f5f05c885e441c12178f062787bdcc6460b7124ad87d2adebf1fd33daf9757c3e66416f06e751d7eaf9e32b4bdafc7f4c18860a4325afc273c13460929046d8242c1c16471eaeafd697c173e0ccf04949587aaabf0e0b05458242c2d160beb046d8356c6bbd715f8fe99c76c8cbe090b05c58236c840e17a306e59e2ac19863bf0a32fc2b2c1c76422ead2fd497c1c5e0d4f049494c7aa4bf405f0ba79117c98be1ea5362fdecdc46694c5f8fe99689c9e3e23b52e175117e1c16170b05458a8ec12161f0b0b458236c7a75405f84949647cf23e779f3b0f9587aef3f1ef10fe994c7c130a0d8505c285fc4bb3e1eef1306824443d22230d05ec5767e13e2609f07058222c1516090b064585a2c17160a4b05a58226c1ab609910f4885dc43ee20b610b70823842fc20c310f28879bc3e7248ef05dd8241c110e1687045385c5c3fae7183223b8597c121a0b1f05689433c168a6383061285fb468d1509f8be485c22c13f4f1f0fc587c2c3e96771eb78fcc5743cdd4f1fb85d82002ee3f17710fb8909bccfdd471f856d87b6c3e16168b0fa58312cdc3d531f8f789b0bc12160acb071d88ed48a3e1edb1b8c85a2c91b1451fae9b82e8af23f4a1f2b0f5647e11d60aeb0b758242c3e160c8b070587d2c10966e1f8bb899fbc3ee1761fac7d8217aac3f6c2f04858382c15960e3b11da908ba943f1ef10fe98261450f9621f8400911dc61ba3e9cae0fd4f3ca83e736ea60fc2a5c3dae6ce2aa0fc7bc43fa61e8504c283614170a0e0f05cf85d7c19be174f0b9c824a4d7de09df0ff9922dc134967ef8400826443d220c4115125afbebdde72f7042f5cfbe1ba6334706b182df4147a09bd0bf285c6418be0e2b060982c2c163e0a6b063c5a7be17d6081b060d8242c1916168b07059663abddf0bf5247782eec2e2e1fd71bf0935bcd6ee17ed0b2f9f3bc2cb6321d048582cc443c57cefbc7787bbc3e721e6f113a8f434137a7beb3a7d5e3bee99e0a2324039163a91df0a970f6b8bc5cbe0617d3048982d74e306634f0b2f834c4f8d61f93062f82cf4b9060813058f5cdbee2de1f0f0bc78313c2e724a8eaeb7c203481756d6fbd97835c29adf08a70b8b8df8412ba09f1041988a4c4e221ef31b315c5bef8de0dcf0b9c905be12527a6ebf37c5f6c18760a3b04858322c2d160e0b06959dcdaf4df1ff536178242c1c160acb30179081c84df292d2c035f1be3fa6786f06218290c139e1739292782fd41345786f8b9c941bab0df1ff53f9d94b9c741a67b6a837c27d47cba493738ed99edabf5f1ef1068482fd47c8177af840087bc43fe62fd53d979d5dc3ee2177104a08310412a250af048582b2c2e56165b06848226416920c910bc587e2c10960c4b058587c2c1916168b0b5587dac1bb6083b0b7587b6c2da60ad319398894c1a8a33d31fe45cabe1002165b04ad8356ce3ee090b0f8585a2c17160b4b0f6582a2c2ee20b810f78828c4ec5e0d08a857c2fd4d85d60af840087bc43ee21771041083884c5ee0b1904449b8bc12557b2f85a58332c78e6090b0b45828ec2da620731e695f4beea5e0ccb1e3985a2cf01d752f8f7887dc42ee20b510518834241596090b0bed8cea415a60a3d047e8c1c2bc5f0bf53c1b5b8be3e161f8b06485d8be10021ef1044482544544a0c90ad17c2d2c1196090b06458382c1a567f18a117c7f4c840e5c2fbf2d8e832d85f08010f7882e2c169609910f4887dc42ee20889062082084169226a0b017c2d2c3e967fcf848587c2cdf9f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe35050185d5302c30b53059ca79837cc309296c20779861222e180cf30c7f4dd4c208b30bc78e8d411b60adb048587c2c1596092b6d3071986466a0b190b8c82fd4eafdda6184fa9850334c31fed13a87a98610021ef10fe9b4a843deabda105c885e443f22085107048313c120253f73edb915a411b60cdb056d8242c16161f0b0b9587a6c2cb60e3b0bad822ec3e96092b6bd0982242d1e1fad0f7ba5a85df4276cb051e93bac18660cc30bb187fb411a608730f7e8ab241231efa184428283c98ee49cf38e587ea490a1d7a18b8682c642e3265cb0f7bb6a843ffe0a710536a0e8484b676cb051e9d9ac686e41cb044c8303c55921f393a028203b07430885203b8283b7b431fd372d087cccc0a217db041d8242c3e160e0b056587e2d1181e5a1f350934dd7c0253250f77b61043e7209290ba7b4685b54262a70442a6404163dd1a1f0d0a5a85e241e1a18f7887f4c9a6e1e8504c28361418be53250fd6af8042e9e1eef3f5b87ce49bf25d4ccb50c7994c555e6a1870582a2c1216168b046d8356c7415daa18f328f80417ae1fd7061b85aec17760c7b2fdd74a873e420a71769082215394209f56e508337d7201dca1a266934db394308010f7882e442f221f9107048313c141ea8a1304485a3c3e9a0ae305fa8ebaca156089320a5926db5143170d0ffa9f6dd7e42098f06498234c3ec659cf6050c25ac1c7649cb1c206fc863ffe1f4d270667c8610021ef17d9082e442f220e09062787bdc1252e7218f3882d2c3e9609f519757ec87fa42174f04949287c11d60aeb0b75827d5e643090b0f858322c1c16092b0425b0c861632757f0b8c7f4879442605106e7824a56c41ed21c510ac885a2420a07070382c1c2d7609bb063d82fec2f4e09fb06d3830dc2de20af11f009633cde6e9e217890c317c155a165ee890c27c5ac4258cf4f108317c155a165f36288e21cb36d9e21bae7bb886c0a217db048582b2c466ab62185fa947fbac433e0105eb87f5cd8a216bb05dd82fecbe76b7c13ae7859fc155a0b7ee510c2fd49a6d8a2186dd982edc801b221ea10bb08417f61ffb132085aec17760bd71f009633ce0ae6088f610c5bc415e2375730449633cc1765f3aea10c281c1c0e0b070b5d826ec18f60bfb0bd3827ec1b4e0c370b7882bc47c0258cf379b98223a043d2c106f9879947c020a0b05eb87f5c186e16bb05dd831ec17f60dbb0583827d57781b7c18b789b144a52e8ac0f3e0fe7043deda7c184009d7dc170272af3e976ef063fa6c3c104318318c3e660c4f05ff87d4c2fb6090b056585ce4466a51fee1e0c20043de2b9c105c885e443f220851070482fdc3e1e178f04809082c3c9e17397ce087bdca7b65bfefce0c24a4daddb9c18fe9adb0418860a430459836bc1a7e0dff0b518236c15b6090b0f858382c1596083b0b9c88cd5b00209bf238f8273cab866c51292e6db0616728381071782e7c13bedac10ba7824a4b23e4a1eed60fcb042de26c51294b97ced15831e5120da7cb06ab86b701042f74b06b47e0a712eff827d539828cc105fb838bc1b5eccc0ce60c7c3c173e0d3f6660c5ce507018cc18fe9a4a05e1820c430521822cc2f1e173904d1be30611b61edb048585a2c1c160acb0625a2306466a4f1ef860c2ce4e5eec1810f7887f4d58021e8504c282e142fe20e33042f83035f2821ff30f528277c150adb415da0833641446458f366f8a3c4900dbb41e5a087bbbb683165b190e8242c18222ee2e5a0f4d047a1a74fb05d49efaba6831e6f0f9c907ecab864df962a08382c12160b8b04c882384c43e0b1f05a2a2604dfea52970b5d922ac2e4e21a2e2a0d3c7dc2821f8afca0cc42ce80a1e6f5f0087bbc3e72a14104858382d6283165b1d0582b6dc2831f0b3ed56850617160a2b050d8216c11b60b190b8c82e8c2f461ea90be182d0c996e0ae9040087ffc17024841042082384163e0a91044282d141aea556b070e85c35688274db04ef9570c15a60c93055d836ec2cbe16bb05dd8c3d4133a172705f38345cea75b441a0fd9570c9bf2374b44c082364dfea0de10b5d825ebb083b041048582e2c11b61e911d05830446439b04187058596c9e3e2c691d05681073702c281362fbfe0610021e910608838448aaefb8104858236c174637ab0be185cec147a168b2eed8372d8701fb8184008382c1596c380cdc0c20042fe61ea511da924041c76173b048585a2c17160dcb3d7f70e06bf5e0b80c1c0dc76d6b021ea511da838ec2e76090b0b4582e2c1b964206dac0c7f4ce2be233505658372cf156090b0b458236c2e7638caccc0c5ba42ff21ff90f4982ac3130309f105fd85aec140e594f0b847860614460dd8d0c0c5b0c18b1c181840087bc4172217910fc8821441c1209011a9d9ac1ceab653f7046d82b6c12161f0b0b2d824ad35020a8528e78793b3503b40136f9828f487a60b1931cd8793b65031eef1f249b37b25030b395580aec053901c28185c58312c1216168b0f6d9147b39031ef1664083824951dcc81dc4082fcc2fe61ff30f52b120413be49d73b0f712063fa63e5d38eb832cb7103a70164409381cb26e8a01042f7220701024d377a0095cdd0e020aef068f9570c3e7242cec040c277d6e02085f2ae1836eca64a0bbb5f00935bdee031f390f776dc06d2d6555f214d9023d2a01a7018542822154a018701b2ed934dc2f7dbb018fe98310c148608b351006ac063fa6c90105428221506020c430521822cc2f1ec301bca08268b06039d010ff98277c3c9e4bfece80c20043de2a50105c885e443f22085107049323b2a030a3d1a1b82b4b4a03f90104ef944ed5801f901a69bae406163e44774c80d72dc14563e0b049572407e4020e0f0baf9d87cc4b6425b04ef94c943e721ff30f77af806e99e17a305d187d0c6042165b32478242c11c20b8b051582a442db20b18e300c2004a6fe0b81049582cac3e16168b0fc58306c7e058a01b4b599e3be4031fd34a00bb00418860a435100c5e3d840309a3046d87b6c1216168b07059dedbd803b4015600dac1ce2be) (ReplayFast.packedGroup 6 0xc34f198cc03418224556e198c2b5542620beb0bf587fac183617f35698c242c16161f0b0b4582b2c18560a6b0fc582bac15b60b2b119a9ed9b72631ead3a47764c6131e1ead0f277a4c6e9ba0bfed498c7d9c2dce0b0d06a67c4c6c9ba0dfed898c277c3d5a165ec898c2ddc11ee475ad098c200411ca0ce506cf838fcd14e0bdecf18c236c3db69291048585a2c16321719070582b2c1896c450d318c7fcdfea1c631842fa81030c6324350f2e7e8c63d62243504a6768c66d8e0c0ecd18d0ffc4769ea318fe982c943d8a8a31b93b832cbe463086d2b276c8c62e2e1fd735bb648c613e20dd3056b87b5c2d760bbb050382f5c2e2e170935bb835741a3a0a7efa18c37d416725baaea18c27c43dae0dd7115582eec18f6171706038e52bb0630c0104f882aec140e6c32e418c2c4ce15588318661a6983e06308010f78ac744172217910fc8838242f1e0c4f04808323d3fa3080d47e887bdd28a2d7d0c7e8d972defa30b4b197587d2bafa30a7175e882a14110ac7d18f278283df7a3414b3aadafa4537a3343712137af46ed96a3d11a1b85f0c1b2a0ba3046d8242c3eb62e86d1e8c7f4c147a92910b2d8256c2e32090b0f85820ac18d608db069d85e8c9dd61eb30bd982b0c4ee61668c2e8c2bf416320a2b04958242c3e16165b071d82b6ca2b617a2d8e8c7bc43fa6c0515da887a14130a0d8505c285d7c19be0c0905998217c2e9e94517fa882035cda284515e6879b46e9b609df2ec887ab42cbe37e73c6e87fec17760b670b8b9338c1646b281050687ce4123a1e6f0f2e9e5ac113a531ade68c2d4d6282090b05c5828ac17d60d9b046d82c642e326cab0bd182e8c15fa1e5b05858352c1ad60bdb58688264c80560b9505588201361a3080104ca82b5416820b81061087ad41521ff51854282215bea309df4fa8c2c7c88ee76cf2235828ac1216096b040682e8d0ea29291067191adb0ea33437057e87fe376a31fd35e288218c18c61edd06df8373d28a20df50400a3544150a088505ff87a7c11a617db061d8242c19160e0b06959c93b1aa39a5105a9820052ca2b6510f85824ac3fd60b9b04ad82c642e32be5158a882dfc132a0ad505a094e0b62a31fff0fa6859b42e1afe510f9c93fac19ddfe51a6fca39437ca30801070f88d4455420911052082a431ca30ae95c28910836ca31ecb119a95bfb2ca31ef1070585c2c12161f0b05c587b2c466a4106cd28c2ffc11a617db041d830ec12161f0b06458382c15961f8b0695a09461632c4510b8c6f14750a298510fae85b74746a9291046d8242c15960df530a065146141696a16d50968a388a323353abf611461c166e63265b6e146ad560b932228661461bea5baaf428d2eaca7eda85184dfa414390a309f1048387f9c2e2e7e850b846414617eac2814600bfe0380a3dc917fc86014613ea5baaffc8c7bc43fa6a7910f42826151f22085ee7c8c5f14fa9d8f918406824a4134a08eb4bc8c2bade64216ead3c8c27d59b2209bf45c8932dd7d2254ab049587c2c15b653f6c5c8c5d7527220ba3151d92eab27230afd058c828ac1256090b0f8582b2c2cb60adb12388848ce1d5cd91840087f4d23220c43072187d742dba3a3549488236c19b61719058c8242c16160e0b070d82ba417020be5052085ed32323529b0b8c82c65ed224cb74f48afa46147ade91ace78596b3d230801055e826f410d2312d3c537da4610020afd04fe87ba45476395b056a82d041701fa9187058a8ec7a3a090b057e8ff5355230e0b0485828ac11b60b191d1a9735b25230a2b04958242c3e16165b056d8e8d41479dc918fe98318c2cc61f33046e836fc10da17ad05ff859fc1416080d0494a8245f1230c850f4fba244e67e56fef448c382c1a16090b058582e2c1ad60991690882b84ba81a091a3af833bc15f2871107058342c12160b0b05c5820ac14560d6b04c885c65a4220ae10470975042cd18711840095bfc3e161f4b049587fac2e32634d2e5b87aa41716178b06258c3743d3e090b058585a2c16820941060982d1485560acb070d87b6c15aa1e7105dd82e8c12ea0e31048385c5cde4e3940ec88c387c55423d40f488c20043de2a21105dd85b1c178e1ed73e35b8845742216b90f4f82ba594220b81068585c2c16161f0b06b587b2c48e2a6110b3883544f441a6118f38829e41c6208451ca06e84616ba0c1305a28af8410fa42aae508c7aa42f521e9f0609898dba4230ae9069883013c42317c5357568846126e5d5b1149608463fa61f5540b0b7b8410c60c6305318598c3e660c4f046e82ffc14166edf04fa82ce43de2f8c10bd182e8c2d860a2306778387c3e72ede10494aff841c16170b048587c2c17161ecb20836ff8610021fff278f980bc997e0b8b0bc587e2c16321719048582c2c3e160acb061582a6c1736fde10636b8f8417020b4104a0879c4131a0e31040e8e503c7c308010500838849f2e1668fef0c200461ba173104a0879c3dbc30dcf0542937e52bc20d9b04858382dcbc195e18fffa3383cbc31fff0565825ad1182178b0fc582c2c3e160a6b05cd9a53c12da1e6d05dd85c343e9a7b3af0f0c236c3db6090b0b4582b2c18966350ef70c7f4db5c20c430521822cc2f1e09f50b518236c15b6090b0f8582b2c12560b3930a06eb8697f6169eed70c7bc43fa61fff427087a14170a0e0f04ef8282cddbe09f5059caf984e80a174f0f3782a157c021eef0f9ca938519c3096d0f3685c343e9a7b3b05dda358349c30d9b1f0582e6b09c3173976b0ab584ddbe98e1f070824a413ea3e5d7fc0bc38610021ef105c885e45ce41e0e1840087bc43ffebd610f7aa0e04172217910fc887bdca7ee456905428236c19b6096d0f369db2c12160b0b0b8687d342cb61f5b071d822ed1ac20a3d277582eec18aa17c324e78241c141e7c2704898ba1b7ac3625b04fa87bdcedbded618505ab5863c9ecd618ffaa0e031ac30c0105ae836ec3ff61ea705d38219c152e4c1f178b85bc415e25f0358b087e041b420e350b3e85a5362c30c0105ae85e041b82))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x319d05118e56bc193d34979a4a3d25ce920d8f0bc78313c3c9ed6490f418940da0418f49868f8207db2921e832668b4083ce931fd31006bad2417ba0c430521837fc3d06318cf5a4cad7411fe0bff59a4ad2c3e6930a0b41a46cd2728a2a948e9a4c7ffc19fe0aff05c78da34183d8349840087bc43ffea94905c885e443f22085106c782e3c2f1e0c4f04808303c1b06420b17288f5043d4aebd0eca4c7ffc183e081f6b246a527fc92f149070fa6923e2930d830fffab92462a20aff2effb64443d4af030ff24c7f4c17ba0c4305218a634143dae498fbf823fc62a2081efb24db1448d567a6aeb24c5c354c92e64986c1a44c34c93aa490b428243c145e08df0b6fa69261b06a040f524e68c5d0a1aa49ec58aae25b542d248f924d982c17c66738e924ebe25f0920a857e24990ab84930e0b5b2860926ac6e1fd2fe24c5cd598e20b23057885bc413a20bd12a10b60c3e8930bfb060385aec18f6089705eb8375cb4d584498b2d94bdbf093c8490bc7837fc3fe61e8358e8b408390930d836810a7e25ff12f03105f985fcc3fe61ea50f27b1203ff130c4f05ff87fcd63a19f8984ef87fcde061af898400822a419520c2f0f5782ebc3fa60d83068c828ac1256090b0f85838ec15b623b5252d6ae27d9e21f4d47f8aba241be60c650f328f8043fae0bbb06c1b86243fa6a1896ac482f741166178f0fae85b75d512169eeac4c7f4d0b121f330627bb42417fd8589840087bc593120b910bc887e441c12c7d0e4c4eb8243de21fd30f42826141b0adf50f0c4c5f452c11a189840087f4c11520c2f0f5782ebc10de5a7b16806ba261b0617350fe9bbc24110ab489654482f741166178f0fae85b741bfe169f0ff9baa27552292912e5b72a263fa6fd09040087bc5b9120b910bc887e441c121e4f050787fcdf7a1dc89d70487bc43fa61e8504c2836154c6209deda44c200411520ca90b54837dc185e1eaf05d787c041bbaf2f1327d820bca81a0a2b0715824ac12160b0b0f8582b2c1c760a6b045d82bac4c46ea3113d17bc2610021fd36d04b6c2411520df7061787abc175e1f0106eebcbc45a02540d2d3d76c263fa6c30905ee8310c148608b30bc787d742dba0dff04d187fcd3c61c3098fe9a3425fa131f33062782ffc3fe6ed09b02885f6d5fe251fec684c20043de2e10905c887e441c1209010f2787fccfb6e99097b048283b3213414b51e88d0dd0ba208d305d187d8c11b631092775784263de21fd3570487a14130a0d8504ef87fcdec129f50d704dc76d89621ff374287d8262fa20b454638a582618021ffb067887c842f629cb106608b803b41353255004b60243fa6bc0904318318c189e0bff067787fcc8ebe08d3059282294643dbc098400b12c43fe6838104808203cf2d63d750b619a66d47a208a50bd182c64e80a08db06749d6abb0130801045482aa41bee0baf0f80837742f9e540d17168229457c5a0098fe987f7418860a43045985e3c11de723704d16bfc612160acb119a63fc614160a857af88247507e20d9d04cebefc417767056fdf8c300413e208330ffd85b9c2d660c37063d82c1c2e1209d10678820b43e422aab4e5860fc610661e5d068b85c5c2d760bbb05eb85acc1726e1f0faf8c20cd63e2a5f10b5982c8dd4e1a5f184f8820cc16460d9d0b5982f5c186e16bb063d8359c160e0a0d377b6c7c61726099d4638b87c6180209f105ae8379c3dae7c6b2ec78cd1c1ba60bfd0ffe821342f1a1f2d0f2e826c43e420d17058ba72c42d7609bb0fa08281c50a61f070b84836941491f2f1840087ffc11520ca90f5782ebc1b060d19397b834ac2cda0c8b0bcd7b3c610021fd34078822a419520c2f0f5782ebc195ee0f1050582a142e6aafb106c1834658ee20a2b0495831cc12161f0b071d82b6c4995e0f1843787a0c3d5a72f6c078efdc4150a9730dfb8ebdc5eee209df5898ad2c35ee3877175b8b5dc5eee30a0b0b9ab9dc3aee30bff7498ad2c3cee309f10591b4dc38ee3f67154b861dc63fa60c43052185e3c1b06c200f5b8f2dc41416af30e5b8c27c4164617356a58b4dc75f62f67154b8a75c41776cd7104e885c2530e20a06ceb8c27c4120e17174318735c618020dfb0ffd87d9c2dce1ed7067882c343e42d1b14258a72c455ea08250560a86c352e30c01715888a4c11e21f2105dda72c41bf61f670b7382b055962d1b105869315c10a6094d50d88347448a9f6718600827c410660b237638823c43e4209c94e5882b0554e216b37538e61c417adaa718591a61c416ba1767044b82f5c146e0b0d70d882eec2dce1ed72f65a12c4a4d635f4f638fd1c4ef1ecc718ffda31c61776e1b0fa38c300416460bd10be8a72c4114217214438838942f920c874c38c5aec1ace0d1705068257310e30833114982eec2d8e0827066b87b5c157253ff77d8829342d6629610f2e7bec6ec8228cad7d8c300413e208330591a0ec4173a0bc906e4b86c417761ffb0b638209c19ae1ed7067882f442fa29cb1055c822841a0a34ab052685acd13620bd6c1d8c27c416ba08330591bbac43de608f370d882eec1bf61ffb0f6b8cd1c17a60dd304018304c7926d1b1067882744149a17090503a26c62d760d67068b89783a3630c010f90831c3c3630b233c9d686c616ba0dfb0f6b97b2c668e0c712a7582f4bdd630c010419a4ac4d082778f0f90a72c4158216b305eb85f5c3fae0c370b5d826ec17760c7b0673827ec3ece0b07063882c35be6192b184e893aabc56309f10419881541a3a09d10f2e8a52c19e19cb186009cddc3f41acb1860082b04bd960bbb11496d2c63d06d020ea58f12c43d064fbb6c98a22c389631e4f4458612c616ba1fe3379482d33b16308430fc7826bc3ebe09ff7798622c707022b0d5858c596c12b60d5b7058c242c3e16168b05c5bfcc63d960a8b33db77cc613e208f17d187bcc61b068380d798e5cc411be16df0f2f8377c3d06b930cb98cc0c5a042b1316c98ba4c5e262a040dd98cac35b663165b04ad8242c3e160b8b0f6588cd5c6621e90e998c303446ea) (ReplayFast.packedGroup 6 0x4b03047682db54f821fbf604cc2cc4ef5e0b80ff8cc2fd4a1f5bf19845288cd4159609cb04858322c15560cab1df96dc6612220a2370f08368bce331ef10fe987a14170a6f1efd8cc20cc2d66d31904ce82894e11a0d16e58cc300413e20dd10f688f523a6330833066185acc10e617ed1b4760c6610021ef105a9b186413020d9105c885e443f220a0907048243c2f1e0c4f04808323c16720d83681093ce417760dbb0ffd87a9c3ece0de70bab87b5dc2319119eb2487bdbc23396190f7bb59241a1a5d8f450cb58653fa276cb0b9288ed470fa0d3b0b748e42bac33468f41d4658671fa265cb3e2d82d2b8c336f397a0c61866561afa19962882e2b74330b394d0c768661b06085ecd0cc360c17be09bf6ee4728663ed2458ec50cfc2a413620af0d90cf992414edd2198bd587c2c16d5e21985ae82e4cbab60bd306e982ff42f7aec18ce0cd117dd491ec1985ae82c8c167a2d730fc17d0661b761e7b0ffd85b1c104e1ea70fb385b9c1bce0a970bab87b5c1672efe922d5bc063103308d12cd57c067a032b01986c1836fba03336ad06c1829dc10be31cd1f2e8256c1ab61f0b0b45bfcc3dfd391310600827c416ba93e90628829442ca20d0f04478213c2c9e0a8f3bc7827dd67d21e8f3e35a12c4167a1f9365646cfa62f5a48f732ed64fa6100294693373b2ba5b0d21fd36034b408553d2086306318598c3e660dbf06e7b01442f5a09290b3fb6444f8d6cf9144748cf743d3eba1106776a7a78c621ef10fe9bc0c515d20ca50f52836142e9e17ad062fbfba736d20c01062996f2cde9ecf9106e982df410e21eef06b18304c3f020b1f04208cd74c91e090b051e9cfbc16b61fa9241d72ba611be8668c574f01a5a0429a31781874ba774221e9f4474bd3a42e320b192e5b8382c12160b4b06358236c17460dc374887d3a610020a2b0715834ac12160b0b06458382c1596096b05358232c48e2a6116908996ab11d317250f52abda4b96e0a2b0715834ac12160b0b064582b2c12d60a6b0465a1da35ed30e0b068585c2c12160b0b0f8582d2c18d60d6b0f65a1da6565aa610fdb4c28ac12160e3b44b466da610021ef10fe9b25a487fed9690f42826141b0a0e33042f85d3c2f5a0c5f3e35ae844163eed69a23b9db3c14560e2b048582c2c12d60a6b06edbc9242ea2167105c082ba42ff1d969fd4888ed4a536de913655725a7e2d2b668c4b4c8ed4a535f1698f7887f4c3d0a0b850f3785b0d72529e69051e899b417527a0ecf34c596c1ab6090b0b45828ac15164feadb34fea4487fe23b5294d93fad23220d6ec334c5f74137e09cf4124b40842f5a08db056d831fc12161f0b3e358382c12561719058cb71a568d24feb0477771a618026f4f0438b3e443f020a1f042088d4368d308015d08aeb8328d31fd30538be1a42fba08b356e47e1a61002b0696c34c239419ca0d9f059f82c0419bac33105ef6c1a7ff5278dd06869763c88a2c0698b4285b7d4081ffa9841982c8d175216df47f891a3c1a1af0a92ec78edd413e208330b5982f5c106e0c370b5d87eec18f61e67068b8599c160ed1a8c5d4f18c5ac92468f0686bc2a4bb1e83a90b42a81030753083372d485acb7b5376cf223b911ac1456092b048587c2c2cb61f8b1d0587a949e3de5a984f882c8c17ae0837061b85aec3f760c7b0f338359c1a2e1667058382835a3531709058e87975fd521ed10ba2a5823fd5309f116819b4a4681a0e2d06c49de3b9d5317b137a763aa6191ec630fb54c7f4d6e52af290505a8aa51552daa90459826fc101a8770ed54c7bc5a5520e090647837d596e18aa9a7e0b4aa4984209bee954f0aa410bee2a985faa810345538ff16e5470aa6101ad6496e54988854081dca98419ac8c417761ffb0fb38379c2eae1ed706869763d91525dab16aa827c41aba095d0bc4833c52c120e2d3694722a61066c0a90b597c2a618020d9d04d89de3c1a5a08c139a7702a613e20bd7061b85aec18f60d1705838b1535e53fb290f2785efc13bef328db94c2d4df6529b297394c323c101ad64905d685a3bf65309bf2ac8b6ca6101ad648cd94eaca410beca20d594c2035ac925d91269b7cca6101aa040d994c260da6538161681064ca6141649d6f194c200412524b03323587dc3fa53173904949b87bba53645705dd96edbda532d415694c281c160e16bb063d82b5c186e7a6aca94c366c1736a529848587c2c1c161f8b278f6e4a62f8616e911b6664a6106608a70ff385c5c3fae2ab53a9d6c4a688ee6b3ee894c300416522d41052e8281c72d236690b5d8304c11820afb0fe86b8a61a36e829058d638a617160a2b046d87a4413220b1905d19d4dc15fa4cb6fd14e0845a041ba298f528e82bb4531e837918668a61b06794141246a8a610660e070583826ec18f60e37061b9ce3c2d65a229b4f79b0bc13aa090b1a948382d8c019c2984c887a4415c208e13a1b630a76852200b38af6d0a62cb6095b06ad8242c3e16168b05c587b2c15164206ec14c36ac1756e829848582c2c17160d0b278f7c0a61306715ed814c7fd4167209f10b9aaef242ffe0a0b06e982b5c2dae1ed706eb85aec13760bbb063d8281c2fce1717060382bc468aed83105848ebdb7793098341c076f27a9920bbecde4c7bc41596172b06d5834243e326efed9e4c596c12b6090b0f8582aac1156089950c07f7263eaae4c8dee4e8105bb93db3118e667727d392edc986c1ab727049208db056d87b6c12161f0b0b458382c1596092b0625a0943f3930dff2ac887fcc3d066040f4e4c7f4d69920c630b31823fdac92a1c905ff98e456961a1c9841982c8c14160d832eff9c884d8a282c92cdb82bc417f61ffb0b5d82eec140e0c8704d385d9c3dce0b670b8b83434141a8ac9058e8968b95931ffd0b9662b2613e2170917db83674184a21830fc982d541a5982c98618aed442e4a1ea50402835ac16d60b0b0f858342cadfdb4c9dd98a8103a9931fa30f7fa6923c993d8c90fd18293c2e7e1eff1b468247bb193080170648239419ca0e3f059f827bc1b06)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x837906ff69de610021ef164bcbe5e5c6f216810b30879842e6e16f70b9c87fd522623a477d0c8802bc6f3fd7905e78233d06f31ff359947f5e62e72092905fa82005b8f208e5067282b942dca0b0104408337413ba72e6d2bcc2b2d8af3090b05c5a70a3f2f3083d047b82ffc3fe673037d146a5e65d920b8ae4bcc29c4e9b673037b3c6c5e7ecf217dd0fee82ddc2f1e0daf069f87bfddcf20dff04c19d36bdcf3f3b904df837d41672edc8fb3cc2d741066da79049e834f43cc60963067b8293c2f5eb6b8ed3cf49e43e5208b705fb82cbd14f31739593c7c9e61306cd60d93cc2fd5b8f1d279f63c87d9410ee1f0f0697a09e62e72bc78fe3cc20359571bc798ffab71e79ac2b0b118e67b1e7b0f274db2e2b827d4a6060b3918e68260c2cb6095b06ad85bdc3c9ee0b0dc3cc8cd5e051d879f9dcbbae57772cfb90ffaa41e50632430306d28a33b20f3ffb9053b8323c2e72cbb971547fee61672b219455c8360da0424fc15a6473ee6100208e5067287edc2e1e0b01066e8867417be17395d0cb0cc3777309f10584937e4f3321ef565dcec8647d5aba18f9dcc27c4dc0e532b78dcb0ee416124358e1dcc27c5a3725ab362dc85bc415e2f9b90b5885c24120e0b0705dd831ec152e4c1f52dcc30dca4d5c5b985fdb7b65e891f9b9860082f443f020abb20fd85aec17f6795505787c6e6d6c25f037b24746e790a20bbb06dd87fec152e8d610b7882bc4be06ad291bab7bae7f972172ed75cc260d20a1ceb998189d36b1d7321f511da7dae61b069c18db5cc5cfc1566b028cb5cc7d552171e6b984f0885734d730b4b3e2dbdf430d73165b04ad8242c3e1608db069d88ed4a7edcab98b9cad32315730aed6b247cae63d4a2335137a8933325730a711f838b1353bb1c2b98477833bc1479fcb98400822a4195216a90f5782ebc1b060b39525c88ed41c76090b0515993eb49730df5327d828ac1256090b0f85838ec15b60ba30bd187f4c19860cb306b998cab217308010fff82d4c3fe61e83699c87ca411520ca90f9b832dc2fee0c2f069782abc2d5e1eaf05d785ebdb672172904a78203567b1db39e59c8253c10da0df5287d72ce614e20b3906fab4f6456c5d3398fe987ffda2721fa304318318c3e6608f7057b8313c2c9e1faf0f9f823fc15fec53906e785ca42e72080d51ec714e610da60510bed820ec1476090b0f8585a2c1c161f8b066582035fa51d1398fe987ffd2c7208b305bb87ddc109e0daf069f87dfc3dfe0cff7b1cb68a4139df6398b9485ce4101af5d8cb1cf68a594729a397d1c825dde861fa398fffac8e41aee8238cd1cc7ffc12beb23906af728e63ffe0d8f05c7ac8e757b2fc390b9485cdc3dee174f411cc5ce5e651fc39ca1c85edc161e092f0fcf87b7c3e9eebd96a1ca1f6414bdd439859cb6ca328730b397c1c85cdc3dee174f4c287e0e75072f03906c8834dc1a1e9850d41cc2984166e0bb74c287c0e7f7b2c7d9501c87c3c173e9850d01cf5f641c1e0e2f0faf85fd55fb2d0216b24976435fb308ad057687db418be2e830b2f75f6730a20bf7363ba3764a7b5c7d986faa44c30fb30bad3a477ef6619ee0a4f056f837d5b791ebd984569d23b57b30c8f053b8217c16729050d9ecc21b4d2f5d3d984569ce44175aa648d1ecf67643ea617db041d8242c3e16c248ceecc20043de20b910bc8975bb1bb308ad73947d7662fba1fdd04dfbe7243d06d8010b86822b410daa64904e776766115a086d31c8b59241b9dc9d984369529b13b351ff30287c7662dc216c35b8c747661846390106d187df43e7a0a3cc0ecc7f4c1b364db705cd77b66728e5f02cf6cce3d4be05eed9fd6c836b4fcde7b2f3e8785b4c15a65807058987c4c1456090b1e697eb6648e20dad05658242c2fb616d3056982c4c3e262f92d96cc7be414f1d2d9840087bc42ea20d5105c08342415d2399d06dc8386339b316656e947b36611d60aeb0b758242c3e160c8b0705824ac10960bf531a6713663f5a7b2f3e8782004f59e75f7706c82e0351b3090b0b458382c15960c4b6330743662e5263972ae178366ea5e0a290414891c4c5ee0acb17448242c4c61ef59aae1b4ca35eb308010fff87d9411ca0ce5057285b943f6e0c770b878223c165e179f061f828fc127e173f05808220419ba09dd71ac87f2572b1e359f6ac82f7c433a0ad505f585fac3fd6ad31060d7b56732b208ad7cac8233daab21e65474c755674ab21ef52eb39779b4ab30bf50b9a9759ca92df9598494ae56617ea5de6ecacc2fd4bb4d9959e8ac8359414ca09f5297388cd413ea72e6e8acf5e641252be59069b85fdc111e7d0f2c376f9661002b85904728339415ca1fb7066eb516544b2a6590b6982fd44931a6598bed820ec18760a3b048587c2c1916168b056582bac1a560ccb722c826942ee209f9058c689663de21fd30659838ec2e76090b0b4582d2c2fb60dcb0b6985dc465322348ea2cc7f4c1866f858f22cc7bc44d521771064488d23f0b30bf53acb6e16700b2660f502c82004f65e7d0f681092c0d4f82d8991229b02642d7da0598b9782034a1f58059efccbae65fe32d020efccc23b416daeb990400aa264115208af3087832bbaf339b990f94822dc3fee0b2f06a7b6265a0421eed0f9766e675732eb9985faa44c35733b899482887d94111e0cdd0467bb2643ddaae990b8fa4665cb3216d30bed820ec12161f0b071d82b6c3d8a321f042287fd4d30de5998f7885c4c3d8a0ad30bed8c87c1216084504dc82b2c12d60cbb24e5834243e926c40c8ccc7f4dcd320b25045288cd4643e0dcb0b6985a2c3ec640a6d74cc2215ad328e9986059a4ac61ea55c2eb4cdd36d2d3309f5212b79a670d321f63564c85b4b0d331ef10fe9832cc1c76173b048585a2c145608eb0bed8372c15a616d35e4c834242d8a09a50bdc8b4037933084504d2837e41631ec9990ce9dd7359331fd30bed87f6c1076090b058587c2c15960e3b045d82bac466a8a30dc4ce62641001d89984069effb313308a906548ad8b5133080168109ecbcfa1e) (ReplayFast.packedGroup 6 0xd7f418c8ddf49ade0bbb0b638209c3ece0de70f6bb2ba3494bb219405287bdc1b06d0217a9285b3c88be353b04ca82b54100286b906f282f94147a0b810f74a1be3014b08010f78b9c94172217910fc8824041b06d0214fe887a94476a7d230f3879c961b06d0215992a0c649ade0bbb0b638209c3ece0de70f6b9f1adf24a9b68d992eb495a041d325c192bf49416ee9131430c8eb83064b831975127f4961b06d02156928273c3deeb4c8d692c26b41afe098f655c7d4963ffe1f4d0b368366c2f36090b0645bea450891f92585ae8314cb7966f4f0fd8ab8952461c92586c1b4083124b1ef10fe987a14130a0d8505c2826dc1c1e0e2f05cf85d7d4f8ad625042f7b897dad20800d712c200c18263c93122a82094e355d6258406a3095544a86256312c29c5157186258ba7824a5df8a09ad4fe2ba896e72e4d6ed512c200418be9c250ba7824a42f5ad02115868596c1ab6090b0b4582e2c1516244cce12f3094c442da196810730970632a2a8c612f6865a042e825062f988842f5a83190ba7937e4d8a259b71d3ba60977b520b1ef412f7f1414e2092904d68597d3f8a4d6f4812cddf4177616c7041387d9c1bce1ed77f7477f17a492174ecfe2e0c642cbdefc5e8108ac342cb60d5b048585a2c17160b4b05459b87b4f8b1f5558e29bb7c13eac3c50ba7bcee43dde6cdf06d582eac12160b0b05158342c3cb631cd15e670f161252d8296da0a54a4d9be31cd6810b83143ffe1f4d222b831b42e1ac5c578b4797161456a529049571717938a0897054b85aec1776172705f38345d1189c9c585aea64a41776c4c4d8e2f87157589d1c58fba8304414a9e1c598e68596c3cb60d5b048582c2c2d160b8b0555823ac17560a8b536285d3c125209a5055193c7b4d8b4b672ae1b9c6483f66cdedd62f4085258a4b672ae19b81c3deaf16920fd87bbc4c1aca18c962c2d743ffe174f0494b6d143dea0c0d6c14a54a5b6826cdf706287d3418da170d78b4ba31417760a976262cbc5c12261f93059e85cf4ad6e0a3cf462c229c3fce17174462c7f5d90a2753b1ed183174606de0c58b2f85ab418be09f10b98bc5a470fa16e9051e85cf5f68a0b1f060982d1457c20bbb04838229c122eff8533557ed16c43e5a2f25cb76d169ade379d05dd82a5c3dae4c1f178b97c0c17eabd450b2f85ab418be0c13589482c7b7a8b0b5d3d3587e4c17ae0b3d0b5d859f41a2e0c350616825732a8b1ef10fe9ae415ea0afd8504c283614136e0e0f06178367c173e175f066f8302413be1ff34b5c8217c2e72f64526b782eec1b7609832ae185d3c1252ecd9143e7d91613e21ef5060685f541306d0212992af985cd42a4e1188585d3cab86be01055d87aec1b7617bb0f7785aec13760bbb0fdd85c1c138e172705f38345c13ce0e17048387f5c3d8e08e74fc29ecec2cbeff850b84830942eca0b45058fa6116192676cf0469828ac19c6090b49488252c12d61f5b0be1a660418aa798cffc2c27c416125d3b4eb867e163ffe1f4d053685c341a1ac8513a9d8f68c18ba17650be285ae5270a0a4905b0bae141216b140f5c2c2e2c145637c905489b35c3d520b79058f64e1611e21ed10b9682c7c122671cafec2ed614117e086f0b7b8793c1bfe0bff453c63616639ae2a8fac2c24a4bc5db585840087fcdc30a08a90f5782ebc2e729984fcc2c260c5a023f111ec36661613062d0154c2c28ac1256090b0f8587fd5a30b0e3b056d8f61bc30b9e85041e823dc189e17393981b7a163feaed08cf42e1a142fba0b770bc787d742dba173904c18e8d5252208db546c87b6b0d0bd2857dfca2a15950a08010b40a5ae414edca858b9cb7413150b080104c0a5ae4191dd2858faa82ce5f90a1f65043b87c3d78f1fc85ed7cb7213790b098348987721610021ef16e82826042f221f910ffa87f4c13063e5d6810a07657a0a1ef72ae182aec1b7616bb05dd85c9c3fae53f73aad8236c19b6090b058585cac1c7608bb598282c94114a8f054418832ccca964eeac782c20cc3ffe0a6d641885acd8e0a45cd060771c1619b20a25044c85d94e80a080f0fa282d148f4e0a0f0bf6910f3660b1e9135e785f85b462098f0649a6f4493967d4ade82c24a5e1c1dd058ffab34150702b0b110057341619ba4256c682c2915cd71f5058f94822dc17ee0e2f0597836bc3f5e0c6f059cbc9e3720be1050f94822dc17ee0e2f0597836bc3f5e0c6f0ff982ce55d71e1058400aa0141b021f3706fb830bc1a5e1eaf05d7834043e020add06ee821bd2d721ff32e2bb28134c0b169106d1838441aea0823068487ed4143a0cb2d502c5b854301ca058b9cad0141252be59327d828ac1c56092b048582c2c3e160acb04f58346c3dd60e1b0fc582bac15b6d404da02dd36c129dd4058fd6836b41c2a0a5504fa87bc42f460991057087cd4be0e0d08d402e6fe5f7f217397ffc822fc2dee1e4f06ff82ffc13befc790bdf7ffe63fe6d7f947fca5ae414ee30317818b40831ff30b3f10ceb276417bdd7f9e3fc88674119e72a705ef71fe72d72ceb905677efe63eca17df4b5c832fb37f31f55727cb3be5bbf21f65043b87c3c173e0d3f0f9f837bc197e09390ffa87fcdabf1ddf98b9ca57e43fe68df904c19a96b1bf3b329046794c0ce9b5d5f9b51bae1e32bf308bf0b7b8793c1bfe0bff04efaf1e373f31fd30b9587cac11560cab048582c2c3e160c8b046d82eac12b60b3b06d1b47646e09fef98b658272c16160c8b05d5832ac6c21cef9fd7c822fc2dee1e4f06ff82ffc13be0d1f049caf1e30df3fb69058c7ebe63fe69af96d7cc260dd7319af98b9cb4be43eca1f0f05cf834fc3e7eaf78e97cc200569f2b32904728339415ca16e50b87838fc167e0b0104408337413baf4f9a981bb56369f30d9f0baf8337d71f1e4f9e47c826dc1b3e0b9f41bc8277b71f309297d149287c40162c510475723e610021ef1507c8260414121f0f41bc8793b41f3b7790fb2821dc1a7e1f3f065f87fcdeef2af798b9c87fd412528c28fbbcec5e4199db779d3bc85f7416ee)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93d52ddba7b65b3a993d5c56a8de7547abb23105dd82a5c3dae4c1f178b97c0d7a89edd585ff9cc0c3fe61ff544ec7d756b76e4ce2daeac3214983eb5a5178b797563ffe09eb068d8316c14aa1e9d0fba767562ccaed28ccead307d4b722f16d4eac2a14dc0dc9d5846d87b6c1216168b070582b2c18964206d0eac7f4c3deabc7906218290c1bfe1ff304c1be3043d45ced58fe987da4158a1ff905b589ab43e160a4304a185eac13b1fad58f78829e41aa21751068489a8561aa16cac56ac7f4c107a086306318598df9aa0bff398187fcdbd09fcd58542832141b9e1e9f0494bd3a43feab4d562bc8382b69ab602f4c6a82e2c2f16090b058582b2c12d60a6b696ca984331ab080104c89081c11c216cb05c0ac35616160d6b6908643563fa6954505a9bfc54107a0c3d04318318c14c616630b99823dc189e08dd0f6e824cd792a0dbf6aca824a417eaf7954daa6ed562cfeb3a505bf66d57f182a5794a94ab8a538520b8b0bc587e2c1096090b058587c2c19160e0b06c585f2c2e56096b04f58316c179616ab054d87d2c2dd60899642abe5557fc2d020fcaac20043de2e1556d2a830441c220b8106848254522aad4550b3f64556142a3320f0aac20043de20d25472a859fda42216c505c08342411c21f513103639562e1a08010f7887ffda42216c505c08342412a265cb2cf387dc3b4ab92556a2a87ffc2cfea3a50402b48441c620a5538676495610021ef10b918228c134ad4550b3f82015a4220e3105c08342411c20a150f448e1d3a8ab08010f7887ffc2e1a08056908838c42e620b810684831b412a21f70e42ac20042d8616e11e86a341414b20da91ca0832941a4a2cdd05c091d7c1b460a31050c82c8416ea16c8fbcaef6941716178b06258242c1616168b070585cac1b560bcb0b5587b6d572b09110511b4e542d86a99504d174e5610029bc90f8c82b8417b2de61069285c9411d20ba306d182e0414320951349085ad41311d59586e798cfcdc0e0c0d5f4ab865412229c2905c58242c1b564082d4cac5b0c2dc2f1d90b92832949be60a190b2c786561c3ef3b9041aa70a552f2a694df4ac7a94164a23356b4a8387df74af3b90677907ecab85d69584888288de3b2fef8d34ac387c1132f3b92ae182aec1b76087b20fd8ea5c2d760bbb063d833bc15ae1fd70b4b8f434135217d35ad287a7b792b1f550406a92541b9ec62506c1b4084e442831966129b145059259b6d24ac24a56032d02104d685eb5b2220b7f0b3fa0c649ade0bbb0f6bb8844f8d633dd6974833bb412bc625418c9c883012b173131a77fc5610029d15440a87d9411ca0ce5057285b943f6e170f05978367c1c7e0b0104408337413ba0b394d8a76c5617eacd04cd8ac5cd43fea6b27212b824a4466a08cf056585b2c12160b0b05f582c6dba2a319d05ef77457e77256a6ce8ac20043e5208a9065482aa42d521f3706fb830bc1a5e1eaf775c85ce5842a1fcf470a87fd5822a094f58bc9570c83f62e2d0be788cd5540a3f350565704563de20929070c828ac1256090b0f8582b2c3f164106c70ac3034ddbed0d94dd2935bcf886094f065782eecbe064c1f178bba1941c3208af0515834ac12160c8b1d4985cc411960b5132e5708563fea82158f7887f4c12220a236f30836ac17561fab048582c2c2d160b8b046d85b2c1276171b119a88ed42d220da305708330c3e6a6cdb0684620561672f015c492a805410ee1f0f069faf1e3402bbfe5045b82fdc1b5eb278dff2ec69413ea8fe4cff2c20043de20b910bc89972b1fcb08010f78b0e9577ca16610f3082ddd226287e585488b6f41715bbe5840087bc54dca0b910bc887e442f1ec3e559f2d972c1696090b0b2d8c7354d71c3e58f7b9b81c181a91e50607ac5e4b7fe0835055d836ec10f63a9720fd85aec17760c7b040782b5c3fae16971eba85b0c2fa61ea504528358d6b4a0a0f28359006b23cb09110511b1b94476a3e5d0f4882a44164a16e1477282e8c422208dac772cc73573f21e5b0f8c82c2c17560bd8d372fcb9569c9c6e5871d834ec12161f0b046d8256c639a09a3240385b0c50c1f2e58fe9b71e4148609430fae82445f18224cd0b9282f6443520bab048582c2c17160d0b0b65a230369cb1fd36e3c8310c14860e4304a185b741a660a1f795cb5d94139eee79370392d9cab860835055d836ec10f63a9720fd85aec17760c7b047782b5c3fae16971e8685f4d6b4a09a90b4f75d9778ca916572b2835fd3852f8c1571482e2c3f1624cd048587c2c2e4a086b04b587d2c2e62dd652581832e4100a08cd066687dd37acb17316eb2e70a54af2e5c505c587e2c12161f0b0705825ac3e96dba4f2b2c7d3572ca0bbb054b97c0cf8d5b965848385c5d3852ae2905c58242c13d60c5b2153b471415e99165863face941afe9c297c60a95e5cb8a0b8b0bc587e2c499a090b058587c2c194a0e0b04b585aac14d61f4b4d3282eed3252369d04776699610020b5d054b9307c5e2e0d630fc982cf41026169f696c9972c3cf2fc6586988c3cb78cb0c0d3e21a6e949ade5f0306bf82eec983e2f1706b18244c2e62e865063f85ab4c7ee24cd0b9283295a0c9e86585ae87f8c123a0915059e8280da661d0658b569b0bca9ee177131a78242c2e961f4b046582b2c10d6096b058587c2c19160cb91105829ac3f160d2b696c9d5fc3cf1fba58b6185b857e31dba5e96c879c3374b0c0d3e219970c9ade5f0305ddb4e93674b16ad46d274e963dae4c1f5ea28bc5b474b16ad719470e9614ee0c8f04dfa56937b4b09910f488c50411c20ae1040889a831b4b54f73017b8ca36b4b0b5d3be7820cb2b4b080147548c7342cb6095b06ad8242c3e16168b05c587b2c151623353d7f7c6971d721718d8d2c7d541beab2a54552b992410021ef17b5c82e442f22168f7b5287bdd6d4a4fc164927da962f5a92b8db52c27c50632cc257b249b144b36e0b030bd8826c49bf21709218183695d8f222fcc552c2ddc2f1eedc8d952c5c358c4ad325525282ddc2f1e09cf06c1b4084135a) (ReplayFast.packedGroup 6 0xca4d8617b35d3149b1ef10fe9bfa341c720965762687a14130a0b8506178367c2ebe0cdf5cba7b13610021ef10fe9a113411520ca9055487cdc1bee1eaf05d7ad1d3089b0801542685a0416ee08f74b3aa44c3509bf04d0b8782cfd4f69f04dc82682f742f1e83b4c826c7f4d7b1a08630b318313d111af1b97386b6c3417761fd765c6a3e363d3ebb8d067787ce41c3e09110fb482b148106d2191a366ee362d8616e10fc2826a59d6a0c78e5c6df09d071a5f035ad285f4c15ae0dd70b5d831ed38e9838d844ba3ad42d2dbd8d840087bc578f20b910bc887e45faeaf1b97386b6c3417760cc748f28303c3e72080f0b70a19d558ea0d637d14afad4639a0a0f0f2dacf24f84e0b0b050c8244c1ad60c04ff46c2ce43de21fd3794687a14130a0d8505c2826dc1c1e0c2f06cf85d7c19bea7c573da85ca4120e0b0705dd831ec152e0c375aeab35d3e51b90d50fe485ca45a820907058382eec18f60a97178b9307c186edbd506b1ad755011ae48d5c4682f7416ee8774f246c200411520ca90f9b837ddc7e9b88d840087bc5111a0b910bc88313d5ae9888de846823dd611beb0d06e77423610021ef15e3c859843cc2cdf4c046c200411ca16e5645a8233b3e1b1fff067f82bfc1aee0b8f0b578357c147e17395ee479c36120e0b0705dd831ec152e99d546b076c363ff6525b46b07ac361252b234d586c260d00a1cb0d8ffab27544999f30d85b296edb661b17bf18189593b261b09f53e2bb0c83461b0b5d0591831f43d85fd0d8b3283214163eee0d0b418220c639a165b0f2d8256c1ab6090b058587c2c2d160b8b05a5831ac1b3609db06b587b2c151609297e94a0435474a173105f18e1f4eafe0c78c086c7ffc18da20170468b4844cf81ee0d840087ffda04209293b67911dc14560e2b06958242c16160c8b0b2d829ac1196179b5906831b411a21e717e32821e3641b17317da2748362e9e0a850b94b1895063262216d0c9cbdb781b0b375dfab4083381b1fd3041e8318c2cc608f7057b8313c2c9ed80d06df7903760328319681082dfd0fea09ad06e776037603208337bfa87f242cca172916a08373c140e0e07058385aec13760c7b056b838dc186ea22904d6b64442d66e21905bf7dfd7a04287f506e7824a4135a0b7f7c48a0c630feb0a85504a7efd62f5aee24ddfac7bdd22320a85418c93f0357eb080151fa822a419521f3706fb830bdc7ebed3504a768fd610021ef166babd7d42d0216610f3082ddc11eecdf58b9b8f974748df5f5eafaad7d6189e8ad4eafac20050eea08e5067282b9418ee170f0447838fc119e171f049496a1cb44e6e27056585b2c476a096f048582c2cbbce0b4b0635823ac14360d9b046d87cec16360b035e7a831141986350124e798dec1b6a1fdf0bf6aabd43ca2b2d932e56abd765eacaf585dd8221c149247a6d97ac2d742dce0a970f6baa4c42e9a09d30b8a9d2ab79eb0b5d0fe9820cc3ffe0cb337c8831cc1046089d064e8368c107e0b43114982eec1b761f670b738379c152e09970f6b8274c3f260b3d4bbab3dd42e1a1715063687dc42ee21e51061885d341a3ada350b5973dd63fbe0d0d0468834b4186265cacbbac30041baa1e555d1a835f30eeb1fd37eba8290c1c86178f0b6e834cc139ef2b90b4fb759538520e31069885cc41716090b72ea7f5d610021ef15e3c82e442f22ad75d9f287bdb9aeb09b707078367c2ebe0cdf0ba782c7c1252e5c56da08c734ed9db975ff3a879bc3e721eef366f824441b560bab048582c2c171608db0f2d8c73574521e90ff3ac5b0c6d3a0aab0b558242c1616165b07158336c639a74fb0b8c659d6639a165b048582e2c75c18675859185a642dc23ef5045cba6d419b2ac75593aa6385a041b27585818c7342fa6b3c9056b8375c135216bb063d8283d38eb0abb060394a5b58eb1725065287a94413a0990da3ae08543f9e1f390be785b0c2dc2aa0520dd82aac2d5609ab048582c2c2d160acb071d85e2c19b6091b119aa981340ebf8c14e14893341716178b0b928329412160b0b0b558da7411de1f39050f824444351e7b596a0bfc534f6b080104728339415ca16e5071f82c0411020cdd04ee9ac9c3d4a0b25119ab5a5413defba50f9c825bb076b1fd35e3cbcb9412860a1f7c6087ce4499a08ef065285b8442ba0aab0b558242c16160e0b056585e2d1181d9b584478213d78f1e9b58600827c4106a17d3056b8375c2d760c7b055d8301cab860c5105289de3b7d6b16e10b6187e1413527fb7675acecd42cd58eb58b5d831ec17f6087b294b65ad78d6ae6b5865ba9ad618eebc78e35ac20cc3ffea2b506f98282c101616af05af828fc2d661fd705dd836ecab86f5850f6768ad7426aad350538bf4d5396a179f593c672d7616a08010494ac9e411ca16e56d8ab52d65a825bb7058382eec18f60a97178b9307c186e526b5ad28358d916b53a70fefa20642e3db0b5840087bd43faa08350494ac9e411ca0ce5057285b9416020881668296a1c5a82d9d505658241c160ed129041f8242c17760c7b0fef85ab416960a1b064d82a5c5e2e4c1f061b9ec9cc94e1f715ad29989c11a23c00fe9ac200411520ca94e9ac2fd58229ed358f7ab04535a6b0801789a822a419520aa905178253d53aa17290f7aa74541c328215051587f3c12161f39056588cd45c59f135de3c85e7c19ba08cf0b94a5a63426b1fff0b57828fdac6a23b5071d834ec12161f0b051585c2c12b6b63598e69b2abac6b905118e68256c3e161ecb119a978bbf46b0e312d106e8d63cd21f80ed1ac27c42fae0c3704dd831ec150e0b07284f6c8d764f208dd0f6eabf543deaa5796c14a70a593aab42905c585e2c12160b0b07058362c2f96172b05e585aad572a0e1f044cb215585721f39441a82ffce6061ff344ec620d61416efd50b328b504120e0b0705dd831ec152e2f17061bb6f5494d6bb54f7eae2b5521a9afd5f6ea8282c3feaf3d505bface942cfef5d505dda2b54983e0c135eb287a7bb7ab166516a09307c5e2e0b071bca949abe7ab)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcaad1680734778c5a8d1d8542abfb3ea3b951d0bbb87e3d78f1951d8fffa14741aee0b8f715461477b23a097706c7af1e3b23b08010f78aa074172217910fc882824121e1f0f0527824059c3a1e4f0ff9a5ae5150aee1d04fab17b3dc3b08ad0f76b9f039c3b0b530505b9874115a16ed66f68323bcc3bba1d0647be87553aadd2cfd0ec7bd58bd9ba1d8faa82035143ab3e50f7b85ca578198a1dd9f287bdc150a1729455cbc055a0424fc10bd282195ed52b2313628b50c5c9920bbb2cdb87ce42d8e08270fb38379d9d5209b105d88203c6f7a0a0f4fe8826a5e349a81df5ccaf1e3903b1ff3680e620763fe6b01cf80ec32dd2bd9b01dc7f6a4143a03b801d0fee82ddc13066583658660077bfda098354c2993ebbfdb098375ccaac33dfdb1f655e3c6bfb63eaa16ed747663fb616a6af58fbf6c22b5cfda175f3a478217bcfdb0b394ef68323c137e0a777ef6b4fb42e1ab3ed0b5f85db5661a1ff3626c6cfb63e9a600ee9f6c914c60160abf0676acc343fe6eed8fef6cded5661a1ff3591c677b6e91e0b770406b60039bdb08010f7882e442f2292b92847657b614c20b3705dbacb338bdba8ed5f76837cc3fe617250f5288ed5a75a0e3b049d8242c16160b4b06b5879c43dee5bff05429234c752dbeedc0ecbbbb414e2fd74f776c7ffc3dee17292dffb40841b76087b05dd831ec3fae16971f0094fdd0d7208db066d82b6c12160b0b0f8585cac1c7616ab045d824ade9da0b5354ea82a15d36a096d1d4b8244d6b4ac0a124e78283be9db1e4f7cc2a4794163283a1060782265c30a1f3904078f5d4114a315cf476e5ad551dba0ed0fd1833dc149e17af056f85cfdc1db1eff413c683b63de21fd30fffbdf35d2da16850f42826141b0a09b705db8383c1a1e0c2f06cf8357c2ebe0cdf0bf8830241c660b33059ca55b506f209df0505aa7542e9e09f57e869115cc8ae165f05ddbd75418be16ad68108c7342cb60d5b048585a2c16960a8b7194655b63f920b654e6c8277c3fea1ff304c18a1f52f228e28f4b6c7f4c3ffeb66d041e830f42e6608f7057b8313c2c9e16df057f82ce55cda1fc90b94ac8d41b9dae6dc1bc82ffc1416a9d558466d9b63fa61fff583685f743fba0c4305218390c16ee1f770bc78213c11be0cff059cb89b43fe6b3290fe4b2c33c4db0dff0505aa754139e9cd904fab21b4c8ae379d222b82eec1afe17171bf0bd75412ba17ed063f822742d5ad0210581824d41a6a1e950f72a21b390db0c8543ba621b61b6a2b010fba6c1b77d5a0df30ff985c94194a16a50f5288ed4413a0e3b069d85cec12161f0b0b4582d2c1456170b04ad8372d0f5a0db7579661eb6100281ad48d6aaeb411520ca9070c6aeb7ab5a9dad18e6bae65275ad3ad8f27a09e3275b08010f78a361417221791059b9275c3ce21ef6ced6c200411ca0ce5057287edc2e1e09f52d43756b6100216650b94a66b411ca16e5063b822fda96a08ceccd6ec6b4c8ae0bbb798682984166e8d84d8d6c5bdc3c9e930cc8d6c36441a6e17f70447ad8d3035b1fff06bbadab37d5b952d059cb3ab414c20b37735a73ab63ffef32d4b56adab6171e16af6e1665ab78d5a0d910bfbb66d38d5b08010b9aabcb57e5aacad0454832a41beea2ace556c28ac1256090b0f85838ec15b609f51ec368ab63fea9cad04378282d53aac11504a7672b61306b1cd327d6b2b61002e0ad04728339415ca16e50b8782c0411020cdd04eeb42b521aa1ff57856822fc150a08cf04949525be15b0b5304c1b8d63a15b0a0b7a7c822fbc15bbc7904faacca5faea93290f276fcb63f920b650b3285ca5ee59af2d8487828bd1e5b179f5e3c7dcb610025bb705dd9915df65a08a90654837dd8c59fb2d8400a2cb411ca0ce5057285c3ca606b958c596c7fd5fae9f32d840087ffc19020a810b40834dc1b6e0d774e9685ca5ba5b1ff55c46674b75a5a0a0b68966b4b721aa09f548988260c2dee0a854446654b610021fff071c825941aca0a65509683204150216810530834dc1b6e0d774896b44b7b5f216f6c896d6a8c13ead08cd096ef8b41b2217f70447af1e37c5b08010fffbd0b5f85a08a9065482aa4196e0a2f0b57a18b410de5aa36316e74d4129d862d84c1993ec14560e2b04958242c16161f0b0ffa85aac15b6aa050bd185f3c19861f39341587f3bf85b1fff4e16b70b6147ebc78ce16e9ad578f2179f0b9a87fd54f69f42d840087bc43ffe1e8104c082e4410a20b37048782e3d66521e4f2d519115cc8ae379d0f7b8263c177637e12671be8a42fda168f05818c7342d5a0d350b2d87b9412160c9b05467df363deabbcd06c8834dc2fee0d0f63e6c223c109e164f413c6ef37b59a0b390fffbb7342d0a09b705db8383c185e0d9f06af85d7c19be09df0ff98260d6652be610b9485d3bdb9b1fd30fffae734107a0c3d0b99823dc15ee16df057f82ffc3fe6c6cd5c466e7361002a1cd0454832a43d5e086f0ff98260c89f5b1cd8515824ac12161f0b68c2687370d9afecd5e4285bdbfd9baecd071f822fc3fe6530357ac6bb371d9a178f50ea63b363ffebdc9048782e3c3c9e1ff37ebab1b362e52b328c366c2984166e0c7750ea76b3616a692cd053082cdc196e0bb77966c31dd659b1f77057ba09e3259beccd0b42836dc121e0a2f0bcf8237c2dbe17396e3c7b3373e1a0a0b0606a293414ca166505d287e94150a0c85059c82005949ae48d4466832042d020b77047bb4233119b0801060082d756bea877504728339415ca170f071f85c7c119e09292d1396a1db2b26e2711da82b2c13de096f2ef38242c16060b8b05a5828ac143608db0f9d826443d220b610bf0bd7d41ac61ed374a682f5c2fae1fd70b5d826ec17761e87072385e9c3f2e1f47054ba8c3411b21ea90f3e82da41c320b3d05e085da41c6a0c03061c7a537b49a0cc306229273c1b6a0da30fef85fb41b861fe37d8c820fc2e6265cb0f28b2bd418020b5d06dd87d9c2dce0a9705cb82c34129a0b3d06ea87c541a061fe90fc0769363fa608330659831cc2d65) (ReplayFast.packedGroup 5 0x1f3706fb834bc3d5e0baf7e5c85cbd0e3ae03d04a78260c10deafed0642820bcc2f60e18f01ec260d1a3a086ee01ec7f4df9ba083d04318318c14c616630b99823dc189e16df0f9fbdb741b7e96b905ff8282dc7ba0dcf0b94827b4150a0df56312b90341b06d0213910a8aa53b92fdc8f1eeec065b3ba17f5576e822b42f5a09ad0b3f82dfdcbba1fc916a0a7035e61ad91105ddaa8a3cbbb90d529a78387c3e72092919ee833bbb3bb0c850f4fbd3a42e325cb707058342c2e16090b058587c2c16960c6b06b587b2df46a2471530882ee5f5a9aeddb6a7b40843f92a228fb6ec7d554dba0bff0ff99cc0ddc41a6dd850585bb551daeb0d06e785ca4150aa9d52ae1ba6d521aa3a9706dd821ec17760c7b0feb85a5d6b4a8f8cfe6ec20043de2b4dd0b40859843cc20b77438e827d50fc9b4dd8fe9b35742fba0c4305218250c2f1e08df069f87d756eba09cf0b94ac3741bea0d8361806c376137e1eed54769570c1b760bbb0feb8f80413eaf2b964ea893343fe60dff0542a0ed54dc9b75d8538ab574137eed5d05a98282c2dda09f50494b21b5baba2d4105038241c160e16bb05dd831ec15ae0a97061b97c0db7aa7a6b4eae831fbbabba075780a67577674a0d7ef6aef20741bfdad5d8406a68a39abbf55d0487a3cb3eabbc95d0faaa657552ba08010fb28239419ca0b01066e8360d6539995d84008260552bb0d83438e7257610021ef1762e826042f221f910f878323d0e3afc5d0f7b87bb42e52a8ed2ae18260c639a0dbb043d8793c2cb61e5b05dd831ec14160a8554ea8242c16161fd70b4bba6d4752e0c6b06b58244d6b4a0c0504028283c14320d2510697f176639a165b048582d2d3fc9ec5df7f6b7a741606b45d05efaf1e368bbbc7904008239419ca0ae50b7282c0411020cdd04eeaa17414165302d42ee21742dda5302c42eea3b4a6060b53454e8233c12520bf57fce859955fd9ff9db4f382994174a1fa5064285c7c2e6a0c0105ae9b89c12deb59d2a4b96a1c15965a276cac8242c13de0b8b05a58286c11b61f3b0f48826442fc20b6155fa8358c3da6e94d05eb85aec3d0e0e470fcba8c3411b20cc10f3e82da36b3b1ef10fff85fcc2e4a0ca511da8328c413a0e3b0b9d87a441322090b0b4582b8416960a1b042d8372c1a12660706da82d241c3a1f0d32e577a761002871d04728339415ca0cdd05efa2074117e0a0b0b76aa3b5153a08cf049482fd4bbce23b50b9d85a2c1b965a86c54ec5ca4150a9698d94ec2f7dc53a881d045f78a761416ec9d045685db419da083f0fef85fd45995ec9d8406b8274119e17290542a435484aee4c90f9c825bc633a0beb0ff58242c3e160acb071d87e2c15d60adb119a88ed43d225dd704c87827612520ad505f585fac3fd60c1b048582c2c3e16168b0565838ec18560a6b0fc582bac15b60b2b11da9ed9b0e3bf01d758e836441a6e17f75e3c7ac7610021fff7a8e822a419521f3706fb834bc155e16af04d785ebdf972172f668e821bc3fe6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa710bd6826b418be165f4fe2a4095eba9edbde2debe6f414ca080d47c885d3c13dad02158e8b48358551c5bd8b94a3e442e9df9bdecdebdfb5a041d9bd8456a2494190a0a85058fbefd42e9df1bd8faa82ce5797a0b530ff98260d2d7a09295f1e823ac15d616eb048587c2c19160e0b04958212c3feac320cb5ec7ffc2e9e1eed0b94b4085deb20dbb05dd87f5c7c0209f55f0094c946216a4e10f7787ce52a8a08853f5b82c7d308a0a6cde5ec277c2dda0a0b5476b62f42e9e0a850b949b81cab86ff150f7a8ea5c1226fe75676abdc043cddd8bd8538bdcf43f92166516a08281c120e0b070b5d82eec18f60ad7054b8bc5c186e5f036dea8244cf4d60c5f0b2f85ab50129f73d8494ae4f5a042a33d7f8abccf46f3aa3d50b2f85ab418bef5d505dd9307c13ea0c1366ba7ccf63dead8297f3a9b37c3e721e6ed19ec2004190a0b1f3b67911dc1c560d2b05858322c14d608cb529e834c42ce20b810bd4821e34a7b08010f388e1f42ea25382dc9ecc7342cb6090b05c582aac11d609a5055187a45c27a0c8566ba784f7fe2ae719190e87ce410221eeedf1ec5ce41252287ccf1ef28f5ec7a0843049f827fd04f1f63dcb1e82cbc3f5ec23ccb1ef1f343ffeba3d067f82bfc147e8278dd1efcb35547aa23d0fd1b83b3547b173f511e728f63ffe0a61069b822dc1aee1777067ba88f61672823ce11ec36bd04f1823de61e825dc1b1e0aaf061f87dfc11febc78e61ec2005807a0d810454832a42d52) (ReplayFast.packedGroup 2 0xd5f0baf87d7c19be0adf0604838cde37a085f4b5c8277c14160b396d0cbb6f43d4ab7bd0b3285ca45a82174f05038381c120e080d3b0f85aec13760bbb045685eb4135a0ad70fe38279c1b7616c70fb38317dfdd2165edbdefe6f414ca080d3b0f822b5477a174f6906b1895ed52622159189b144177659b70ffd826c4176216f1658ca6093477b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9af0bd7a88f31cfb1ef10fffae9f41b220e09059b82fdc171e1f8f0527a88f374fb1ef10fe987ffd3c7a16850f42826141b0a0b8504db82edc1a1e0e2f06cf82e7c12be) (ReplayFast.packedGroup 0 0xfffa39f43e520cb70bfb830bc2d5e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 126) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 126)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b27 : f 27 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b126 : f 126 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 55, 56, 65, 77, 79, 90, 99, 113, 144, 168, 193, 206, 252] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 55 ||| 2 ^ 56 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 252).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h252 : (2 ^ 252 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h41, h55, h56, h65, h77, h79, h90, h99, h113, h144, h168, h193, h206, h252]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 252/2=126 by decide, show 252%2=0 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b126 : CertH5.Sinz.extAssign p w 126 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, false, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b27 b28 b32 b38 b39 b45 b49 b56 b72 b84 b96 b103 b126
