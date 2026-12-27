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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 110511187370119) (.fork (leaf 110511187370117) (leaf 118482109776547054372307076)))))) (.fork (.fork (.fork (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))))) (.fork (.fork (.fork (leaf 120295719893919480815894662) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122108149311589196837830788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782210711)))))) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (.fork (leaf 18144022454295) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (.fork (leaf 35736342700049) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628540137479) (.fork (leaf 127005875364007) (leaf 127005338427527)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)))) (.fork (.fork (leaf 130304812884139) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129968307114532419996565670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (leaf 1450033))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 64325524299827) (leaf 29140480991253)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64325524299797)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460773) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 135802505322675) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953559225)))))) (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 97926681115941660810297348))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 114912455598217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128107132035209) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710733))))) (.fork (.fork (.fork (leaf 51132727140421) (leaf 59928820162629)) (.fork (leaf 59929625501773) (.fork (leaf 59929625468997) (leaf 59928551661581)))) (.fork (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 114912724033677)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 61028331806791)))) (.fork (.fork (leaf 61028197556295) (leaf 61028197556239)) (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 121510330785941)))))) (.fork (.fork (.fork (.fork (leaf 134704470319253) (leaf 121510330671253)) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65427317923927) (leaf 65426915254343)) (.fork (leaf 65427317907539) (.fork (leaf 65426781003847) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609976631447) (leaf 135804653068487)) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776)))) (.fork (.fork (leaf 103972048137830297449857048) (leaf 123709622509781)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 68725718556749)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (.fork (leaf 123709890928845) (leaf 123709890928797)) (.fork (leaf 123709890863261) (.fork (leaf 121510330736797) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538517150)))))) (.fork (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 123709890896033) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526599)) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (.fork (leaf 67627146567723) (leaf 138004750229731)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 140203773452463))) (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202605))))) (.fork (.fork (.fork (leaf 70926084202601) (leaf 70926084186217)) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676543674628493180980) (leaf 136905641205973)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554745)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))))) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (leaf 8389615675))) (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114816755) (.fork (leaf 1252872095844639916863203786938) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (leaf 4243733))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4358447)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4342095) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4342105)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4211067))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4505997) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4489649)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (leaf 4489661))) (.fork (.fork (leaf 4555197) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522461) (leaf 4538845)) (.fork (leaf 4407775) (leaf 4456927))) (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549)))) (.fork (.fork (leaf 4473317) (leaf 4407783)) (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4506093) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4407807) (leaf 4456959))) (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 13422362635) (.fork (leaf 14227767307) (leaf 14362001419)))) (.fork (.fork (leaf 1794059) (leaf 15033171979)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 16643981323) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11677319187)) (.fork (leaf 12080021523) (leaf 483347))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 14362001427) (leaf 1794067)) (.fork (leaf 15033171987) (.fork (leaf 876563) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 16643981331)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 117657945423896) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (leaf 10201489432)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11677319203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 483363)) (.fork (leaf 1531939) (leaf 1335355))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14362001443)) (.fork (leaf 1794083) (.fork (leaf 15033172003) (leaf 876579)))) (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 11543207980)))) (.fork (.fork (leaf 11543273516) (leaf 109962706092076)) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 11543666732)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 11677425710)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 117659421818926)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (leaf 11677884462))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 12080537652)))) (.fork (.fork (leaf 136351522422836) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14227767363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 1794115)) (.fork (leaf 15033172035) (leaf 876611))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 136353669906516)))) (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 14362239062) (.fork (leaf 136353804124246) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1794163) (leaf 15033262176)) (.fork (leaf 15033327712) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe5f3844a781da41dfc07a107ab21eb01ebd788a11ee8fff2f97211340906076603bf01e391e3e0792bc4508f7465fa3ffcbc788a16050b814300a1a050e03b601db80f0a07a303e681f380fa807d547d703ebc0fb207da02408198cbd8e07d0675a01f710d0404e6261697b6d14ae5ef645330253820ac8f2e438121c0d0e0885801f0da37580dd806ee02d402d780b58075a071f81cf00dda0e36073781f45977e3e9abd9e853202c00f86d0b505ee2079736094a4624ab71088b1899451a06ee1db3237fc08d8046e047b331a6906411c816bc05ac03e8a3e99a3f85204abaf5ed12f67a14c80b0044f80797216f0840ac5c66c12caa184a7113e079757b34b7ef08160b5052484284814280f8cd7ef1e5d0aaf027317a790cac0cff030617ad109485e3e435c21ae91aec8684068781a240d0606a4034802bfe130c3ffc1e5c8b7704a7108159af686ed437703afc201e057c201f0a4c93422439207bba273ca2a885081daf81f19a21816ca0fb88b76034116e29bd1a0f2e428502538703ab0ea6a3fa2bdc3a5686442b9f956e480ee3d9e08e45e77449f8299820ac8702438221c191bac06ee037881d680e941d1e43b08c0f8abda06441acb81f451f4c8b56a90104a42f2710815bcc4547f6f3385cf4abc40fa645ab01f45abae86ee1f06215f00c835d6615ee4a0d2b9f8fb35139e3d9e0800850903e32f36d771006a34352a1a180d1206b2034c1794908ca08e60207225782784100111ce97c3445730728b38a36990d08068e035501ae00a58862a044bb790d0a135d66a8fecc734b84a273c08803dde139c04a42f855e292f1ba18400fc807fc9e415e3443d303d7ef10d67c41ffe5e2e03fc81fe80fc53c82b34e5e2a2f112317edc1c3f3af1143ffc0864076503b401dd51ddc077902735e2083d6cf20af0ca1dd00f1a07aa03f083fbc0ff13c7a0800de014206812a009520956076781df40f4a0f5703d713a7c1e9cdc706f0181e510c1807b06dfd214240f40b7a10987060c2e2c07b0865fb767d0bc006300318818c818cc0cce03bc01e441f6c0fcf2edb81fb59d6807fe43411778c0f3a894e02de014280afa52312c0981834840aa1136551127724efd3018bb9a0afe2edd216a016bc05ac07f321fd9bba6893f082b36070b0cec44d43774a2aaac22f2c80f8689cf025205de43dcc14241f2ecb9704c72ed390d068685468721a100d0c0d0f034b01ac40d6a0d372b1784710886484eeab5f3cad2102a24fe51142abcbb6407fe467f8c0ce11dc1a0816ec5b8a6c3581e75129c050a2ae52c3a9ad96d5844e95a1bb50de086ee037883afc1d2c52d6b1f10400447bb7659102c0866043381dd8b8e0857ca7e10cbf6eaca2ef80c220612030a03c780fb007e505d7975d80f38894e2ec3215f40c1b01860fd88b772dc52c3a90dda86ee075f8403c0af84ea72ae48599119fe07fd428515b829d9411c8bab407ec6eada19580d040b7602be01290b6125d5d482b21c090e08870646eb01bb80de2075a03a501d84607c55ed1acb975703f8d5c0aa03d4b983fad70243fec16025165755d0f0969e2ba928aaf2ea61752908008a6f029c014e4080c05d90306dca68200210300c1b71c2080088f76e8da1030113c089f078781e25b8e0dd1f077ba2ddc129c5b8a5875218302ce286ed437823c9d1b4c8da7437701bc40d04050a2ae521a100d0c0ebf074b15b2d3a5686b1035a81910a5ac0501428021e090984052532c1167146d321a100d2d4ff2b7f65cbd4303174580fbd3c7a9e3c8400429c014e40a740a760203010200bb205dc2e8521a098195742116ecc0cab714b032432b172a00f3084a402bf173fd14cd6fea73ca853202970297c0a120f8e4567010050bacb91d03da373587494b856434d2e4589a9a068403de21a380d2c06c2036c0373c112e844c443f010d8afd48635065b9652d0ebc8dd6070b81c4c1d3e5862026c2106417ce12da11ee8fff067f029380a5215b8431485c800dc68dce444ba11310d080d16021d01a580d8406d0034e812157032856d424b0170d161ed3a60800dc70429c014e40a7405d903ef370200fd0868205bb16e29b95007984252015f873dc95b846e7234580d3ae15a129c050a996907de6e51970203f441a08b93685a805b7016e40fc08fbf457f1a6682c01720c0f30894e0285156117520499344e781ed12e6286be46bfa1a101a1e069a03718347c0d7406da0acc056e0112ebaee089904a402ad21af91afc8d7f4360a1a100d0c0d0f068b01a680dc606a103590347c0d7406da0353056e1cdbd701cb8d6844d03b283bfa78f410011ffe5c574254012a41d9e077d03d281ea81eac87ac07af13a7c1e9cdc5903d8233fcb552405ab462850ab7f55c54477703c7e78f43ffcb8a0077503c74aa3ae26a1dd00f1b3c7a080088f76e0521138113c089f024101e101e1e07920202170e41e4e8cff275a142a1b876057cb7a305a805bbc1f3832b01a08b86685a805bb16f643c4d70b80f12dc2f2ae55a5d857bdbd1855781600b850d3e6077ba253ac0f54f981dee850a04a713aa0a80ec205507e229780a604ab7231328a348c2a499343770ed99139e0e360390039bc0e7a4ab90236011b80f0097bd03c1317f109594b1e99d73c7a19ff701619ff701a0ed36f52b7f11412b8008bbf03bb0183060d361a6b7fa860c286537c98306133aec35429be78f42abc16ed6e2e0cad35ea0b505bf347d70f12c3e841398b7b8078903f601dc8b7bedbe5458716f981fac8b6e2c33233fe6c8c2cbde00c6510340287ea42dc9619919ff36ee2b7a5866467fce269e25a1dd80b010036080088f74227022789d48f10a0864076603b759a6adc536ef90cfa0cff05270295c2b70dae54371a1b910d080686034b01ad411ce0ef75ffb21428658874ae9b805bbb4239575f87ff83bdd129c3ff66102a1bb50de086ee037883afc1d2c100f1df933ac00db086d9436d21a100d0c0d0f06a701b8c1aac06e8035216e5d0cac55ca428515b2d0b689d2b432214b588502bce40f050f276867b4f10098cc2e003c0a1320a18689cf03c02575d0a505d46ad685b82462f81de40f240f5e03ed03f381fef3c8211ee8cbf47ff967dcb6968a16050b814300a1a076c03b701e0c0f0a07a103e681f551f5c07d9047f012040cc60666027316d509ec007dc4341157281e5c857c2c2f8ea2075128fa643771575c0fa28b562102a59c51b4c86d54342034580d2c068a94c7093f029b136700fb88aff067f818302f84c4f494710cbf47ff96cd90bc005e1066701de00ef40791079303ed80ff484e62d9d224fc129c56260f3b4f6003ff21a08ab95621a197e8fff2d8322ef8177e061103090184c0eec0eef078f01e400fb007f9427316c8d19fe4a66449fd86983fea1a08ab94079c66ce015f0b6123a894b9e8ea200ddc07f54747043f5abae05d445bf01fc50b900b562102a18180ac88565454b829ded8441426bb8415b520342bbeb57c867d067f829380a520a56052b856e12e4006e34372a37390d080d0f068b01a580d440d0e036a01a74b5e0876db4f504006d6036b10b5d484a8025484c3ad6a96b702ce24ceb2d7203c9e7904100111eed0d84227022780ecc3ae404738ef78200214e00a72053a076f83c380af8e15a08008a6604a716b310a700a7603b881fa1ad2a1e62b58cba8943771619d08640766a1b10ef60793d864822681d941dfc0788ac6d0fff03badab6ad2a01398b572843203b356b387ff9699cb568078e07ab5a1dad58a11341dfd5b3608008ace2d3d169f8b53484a8025481df6d5141a890d488684068781b8c0db4057c386f0aff2d4e01ec10d0455ca2a208794830616719be4c1001b5068538029c814e814ec0f0e0203010200bb205dc2d429561115fe5a8703f4214280f3084a47495065603064d63834113e5c3f453c790af84a662bafb2990793c24fc0a6c0a6604a75a7783c201e881f3d3c7a0800bb7643770ea24b4de84a8025481df6d18c1001b4d08538029c814e81e1c30329a9d0affaebf040047ff810240814081603b281db40eeada5c44a702bfec47569690d056916ab08857c2322218301dec850ab111040047ff8138c0a6805350299169090812040a040b010c80eca076d03bab69109f5a3bda62ac057cb10b5a3e422683bf80f113c7a08008fff2d0b9687d095004a9025501da40f440f566d1801ec162ac565c0f29060c1be4a1a890d4686a4434201a181a1e0aff06ab01b68a0540c5e479f21864139e35051e7f0fff2d0e01f8a78f55ac89e3c8f9e056702bfeb794100111ee8fff040b81030089c045003b301e100f1cca660793ac55875103a894b9e83bdd0f1886ee087eac730945e8b7e078b218182ce28b5602b2a369914ee06840364858a857b967b9089a0765077f01e140f10079007934f20acd6813981ffe59db450b01db00edc078303d081f340faa8fae03ec81f7119fe060c253330cf8129c3cba197e8fff2ce7217800bc20cce03bc01de81f6c07fa43ff233fcb363623a0800d9c24254012a41eae07b0467f81831be441a890d4886840687d0c5acd8166fda13c3bdab37487e303f4233fc606535eab3708f1eab850fff24ef21e100f1c8f27467f95d7d129d299a0864076603b8d5c2832b166910864076603b481db80ee20eef03bd4f20accda28580eda078403d103e780fb00fb604e74f1dac3e21a080b0259284299029980a5c0a5f02850142409cc04006c949624cb3108409040b01dd80ef162160800840142eb35f58aee08538029c814e81e1c07e307c721e61094839161c2b33534723a15b8034d21ef10f68b9ee4342018180d1c0696035101b080db00dcf02262225d086c087e2beba18d4196e594b43af23af91d7e8dd6037601bb81c2e0713072f03a7c1c5e074a2c310136112ae0be7025b2130d0bcc841e04b70158d0c021386b25a861902888f3900ada862d47dfa2df80c3a0c7f263781f81119c34e9445395ea4080285d64376839bc1cec074a03a7016180b2885e642ae82a3c0c0a897f103f0cbf4330219a50ce2335a0f435d6611ee8cbf6c5fa138c0a68591b450b814300a1c07a103e683eb80fb35d3a080088f7465fb6441095004a9025503b3c0efa0f5703d75716820036429102c077603bc15cd23225641d1e1c07e6ade5590442ef03c7ab70432fdb1bc8630063301e44b110cec72c39961b50ddc0ebf2c7483e5db1dc07b944e781f0d0888096f028d0c101984a5b16186c0876050f812b0ad7213c6721ed8e0181f14b58197c875a43aea37580de35c720e90d6b81d2d0400447bb3c79089c089e044f95d7d9d8e58732c36a1bb80e3253c403c0a273c0f0088762b9835c680c6a4a2f6b5f059c50f048da764f32e43d0d0c04c2032201ad4280c139811ee8cbf6c53a285c0a18050d028701db00f0607a103e683eb80fb251f26b79a25380e088706437701bc40e9407612aeb5759aac2224fc129c1056438221c190ddc06f103a5074797c1887612af6818d4abac58802c49962390bbc0776aee104004254012a41d9e077dafc70400447bb6221089c089e03c8d75aac42a1de0b0d61e76080088f7678f2219810cf5f6608008538053b15a243cc43ffc0ff207fa03ba81e381eac07d503f10273a4ef41c110e0c86ee037881d28ab990d621bfe369286b104a4ac4d060c8a010aff2ae49664829b3b7687ef24605e4d415f0751f09860bac862602f88c378533014240f8cd83b460b018202ce28da646d3a1b510daa868403430343c1a2c068e034b01ac40d9a06dc035a834dc0d1404a4252fb6101a5c408ce031f05f0d7f5613c61ffe05b14e8001160884a83e608008fff2102a129079b6bb88035121a8d0d4a8684034301a241b4c06b2034c03678b04c05b1422c0239da63e13c2119d45be1e5c850a04a7148c498c021112616bbd383b315fba102c32fd0bc00631063301de00ef407910793160343f6d301898c0420543fb35fc00b581e76980c06606bfba24fc14cc094e082b21e750e0487034383237580dd806f103ad01d8c0ec24a2242d61113519accc230fed42056bf801e75094805ac03fb3123e6304142aa4142d7a91dc3bdd9888050a263020fc820035f89095004a9076781df40f42565b0f290400447bb5d64afae881604330219c0eec0778076725d3ce25d5f550f2356a20800d770429c014e40a740771078701e200fc6079847c72129070acb9161c8e81a691a6c95b803da21a100d0c39ee434b01ac40d7006c2036681b601b9e06c6030315e790a220619080aaf3906f62056d47dfa2df8af5488a726d334e9abd321bb80e10049272f105d6473b01d281d6e464a459721971151cd52e0bac8cbf433023ffc0cd2a27d4338818800b9005c90316a1f810c2c1928437701bb41cde0e76039e81d280e980eb7032e2327c0bccd7742bbca2c38151c05b10477a23b9114e0461059721714ac5a335a1f7e8585022c0169508c2d3a60802855d0553958b82fac32fdaebe8612030983c78176c066503ce33a9c1f2cd35d650e2118c08ca08ce034721a12ae9c100111eecf1e422702278a7cc3bde0ed8078303e683eb80fb20f2e43e321290a3a6416d0b38bcdbab9f83d9d139e0f775f66a11100d5a86ae434201a180d1c06d806d3859c4945c225e186c172d4355235590d08068606d301a8c0db216711be5898e8b38a36990d08068e21d7062604cb021d82bde84e86b6581364ae34572621c642058303059c5197cc9e643ad21d7509580dd6037881e090dd4070174a50a4e02948295c2e401132a8400f3f44e783cf9186c087628152dd800d548d56435621a100d0c0d16034d01b8c1a3c06d90362056628195063c94389664434723479149c0529034201a181aac172d03dc2273c0f84844425611056a8ff0400429c014e40a740a7603f181018081005d902ee0e4d514ae05260acc352d40f78d2ef04e787b4865fb3c79a74e061403e13063c139e166443dc214a410ec17504355235590d080686034181a681a3d06220f1007909e3d0401423e21580197c875a43aea37580de206ea03808c3a908a2045278f70876061b0287c09583b7f4acd8d6686eb01bc40dfc06f074a556b143b481dc678f419811ffe56a2433e81a080d000f5603eb01f8819ac8ebf437701bb461d450d71e6f56426b2d211c8acbe569c47cf4f26ab430100109484f26429c029d8a8da90565dbb21c190ddc06f103a5074797c1887611ac914b580c6a397207dfb30207c74100115ee0abf02b0012909e4c8538029c814e814ec040602041416570ac90566ae681a690e088706652281f810d0806ee037883efd16ac0696036101b240e941d1e5f0621d84726e39490477b4b5872320458200f04004254012a40afd510615ef51060800d6474254012a4095407a203ca35729129c0af72a2e2130da84006a2479fa1a10139e069a0acc168ea78f23e780bb2079844a74cb487ff83d580fc456354adc21b8d0dca8684068781a881a1c06d40b38b54da282259c50da88d0f069b85661e8f4118d08b4259c40fc11f11d7c8761437601bc40e1407067c854f2642ec02edcabf48af727a9128349438d5c9250b01a391a3c8684034301a0c0d1a0d3e06a701a781aac54ea03e1a1320aa124ea144e7958200ffcb033067fcdc88341157ed14cc1056438221c190ddc06f103a5074790ec255ed1aca556eaad45584aaeda1a0815fe55e703fb34b981fccd5d74377156a07c18864129af0f978533041597c189d1e4383254f5ac95579176eccdbcab9b55a80b9e918990ddc074a075b8f8313a3cb03ea2bd07fe5819833fc15ff372276ecc7320a123e0c696b1d1e87ff81af00d8a06d102a902e5c577c299a52dcf8319da4747a0a14e0760db08db74342034580d06069a0348b810865fa2bdc9e3c8611030901ff519fe060c20c78c57865fa25bc0a3409ff435b25ab11a1e0612030a0357826e423dd09e484550457012152158d5861a6d0cbf42f0018c00c620c662acf81ff960660cffa17b050a028481e751f2e84a425cb82bfcab2ccf510d073d012ac621a391a3c8684034301a680d6806b226d2c43282002113170208438069b210390d0c06b5884b0cbf68aa21958a8fe85e002f0818c00c6206320633033380ef0079102ec02edc0cc8549e03f6b53550948057e2a7bd56c87f334b983fb5063c9ea44a54251d128710d1c8d1e468fa1a410d080686068781a240d06068d069f035380d6806bc036881a781aac06ca0697835d8099055092aa790ffa102c100111eed5432a96a11040886040e4242a1150aa8855151fcd054221330400447ba1494aa700fe66212828d8081c8485421c022bdc08c2c38080088f747ff91094146c040e4242a115069d2b9e611df55242a8a83ffc1fccd2e202803109408c6055279870400447ba31380c50052c6a8a83f990a00c425023181039090a843802a10245cae1c100111ee8fff058701401884a0463046701039090a85b1022a08ef8200230d810ec1617682c01349095a10534294814942ecc040e5f5c218b508c404c20213215d849b54b790d1c8d1e4348a1a100d0c0d160341835380d5a069e06ab036dc088806222a72a30d8a99418b20800c9ec44c7810e809bcc33d4292829380970062e4316a1039098404541092a2b5824641e757e62381d42c0952f8a9868444250e21a390d0806ad60810c36043b1371d149c052919f6213084d341f0d9dce8560250e33d2aa594295c0a4c15986a5a81f0da5de4ee743dcadf81875411100c444dc79f7f07c3426413b9d61d486ea4376a1bc16fc01d2b46eb01bb80de207b943ad03afc1d2c16174256032f9a5ac3e5e155e05802a4901e75a462060d2102a844d98c05219114692681db341290980c420542d602d78889a87f647f3331807b5886ee075b9108c6b1e977925d287b9a91893181089c2339e58c1001a8b854084537814e00a72053a053b03b7c1e1c07a603e681f8c080c040802ec8177009cd51b20afd4166159c0aff1c9aaea400948159843cc21a691a6c8684034301af80d8c545d0b9887dea773b95a82002253c095004a90255025581d9e077d03d081e941eae4ebb44e7150841e7ed438057f951040f28cf4658752df802d1c8f3e4acc340a92b3e1a6a11ee84a40261a1a890d488684068781a681a3ee0820b023edd66c294bb07b58b08f03ca21ea50ddc303e1f0627479a61604c343d421a890d4a86840344864ad119c0698022b34e9857f823dd197e8444031110cf50d5a86ae46afa1a100d0c0d16034701b601a6c06e406c7056602b7008964316a10e80c320acf1b668485827314920a8048770078781f9678f54ff90ed0077e03d6cf26a963015f29fc4100111ee844e044f34e98200223dda5c2d3ee44330219c0eec4644422525ed83474100111eed3b2422702278113e0f1e29f0ad3a50d2c868406d3059c675943bdd703a858129e201e059e8cbff642b001ba90dda86f04e95adf801bac06ee037881e010eb40ebf074b0575d186c0cbe452b814a00c6a52d603c12d609b00411100c4453b10adc05d3c112e844a4293021d8a770062e488806d88b38b3f381b4e898f034301ab826f54e9e9cb41b8d0dca8684068781b600da8167103162e010186c430a197ecf1d430901850175e044420c785991149c04de495821ab90d080686034701a141a6d0622197ecf1d4308818480c26061405db019940f84cea729ba81e719e76b81d5cda0c3a90ac006ea4376a1bc13a56b7e006eb01bb80de207b843ad03afc1d2c1617465f34b5809583e5aa63c534469a981fd59438c18f251d01a391a3e966443420343c149c06b0035a034bc119c535d181a213a40a00859802cc8aef8467128719ea451d303472347d0d080d0f034181ad01a5f4bb6165e534e437701d28607cd63e0e080e8e250e328e80d1c8684035e01b4472a051c50af507f1697301fd59438c18f27a91474c0d1c8d1e468fa59910d0806860687814a40d0606b406ab01ac81a5e532c4377129302e5a1ee2080085d643a50f8313a3c8635064f817990c800f9666d28d3a513ce846533c30581184794bb07b58b03e03faa1bb87c189d1e431a81910119c530b03f8a2d5877e216644527014a6982c175918fe05c402a2017990c05199616ac3d0d5de5023b9796286840697234bd0d30869a035801ad00d0c0d0f0344813a5341086b2068f81a949b4a3fab13cf0c36043b4c7ea6d288e782c08c23c61d23dac581f01bba972c2d5a96c43adc7c18d15e3a3d0b5694c7077203c481fb296a41131112e9051021c010e8088042b277943d0194c705d65e7d8660820032ae12ce28da6436a21b550d080d0f068b01a381a6e068a0acc3fd7a75c098e8557815f4a54c52a824998100111eeceb74227022781e2cd2b7077bb4ad841f9492616bd3a9208f8cc60290c924dd451a3b6643030237808d827ec04872c0c10a5a4f1b2fd10776078f49db8587148c4a4ca529243bb03c780f38860d2102a16b00feacc600bee8f6b10ddc0e360390039bc0e7a0eb797534c26294003bdc0c1a4205692b83cd97d101b9502a6015690800ceb0029e814f80bc4840e44bbcfb08200223dda4e6844e044f0227c0808060d2102b17f114ae15b8589788e7830690815a4cccc601ed621bb81c6c0720073781cf41d6e358f6927cb6ca92d4205a9301497d0eec4644661810eba630522b830690815a4b4079c077bc99682d601fd40f193aa61ffe0b2f05b321b351b3c86840344912be488417590ca234f65e5ea237ca47518920c1b081611ee8cbf450b814300a1a050e03b601e0c0f4607ce07d7147c8a46a1f4296b610020c0006410c93a55110a40d58e0b0052186915348c108e53aa21e5c84a428fda16b0a3f83a737b59040043e8b48701e5c84a405af108152c348da6436aa1a101a2c068e03451644a90c88444985b081698c12a8a985a4205690581f4542228b5e263003cb94fd8228d1db32772c95bc1f1aa3fa84720252016b01f4cd1fc1ed625f740ddc0e360390039bc0e7a0eb7977f49251e5d4c601f4d42054b0d236990daa8684068b01a380d2c068a7c3b0aaf28e30fb740af851e1079733b9c1eeebecd4356a1ab90d080686035101a141b4e16712cf504a42506905b494a83ecd4b3890815a3068fff05978ea210b628b0e28e8cb47835132948352547250e90874a46eb01bb81c9c073e03a2d18882eb329310ddd4646a38746ba15de84410aa5167146d32369d0daa86840343034580d1c06aa035c01ab80d1451b20797212900a58862a7c7939b41875331cd6fc0fb36840ad1a45cda0c3a9703a8af725a3adf801eee960c985305d647ff83cb90948516d457b81604941a4a5420b68fb35a3068b2f02d8a2c38968ed18b437701d283a3c8644064f81799179c3b5a0bc50728073f83a381d7e45095b95a62dc0ba276061f4c8b5603e8a11f1119c4b474be1a25d80bc48bce28b781f190c820516087d21bb80e08072803a2143fdaaccf8457a2ce9d27b58973d037701d281d6e3e0c4e8f2c0f80afc515e07d322d580fa28641252307c682eb2d65d193e075e42f32375817cc074502b0a16842ea423dd197ed04e682b9437d0a18050d03b601e0c0f4207cd03e703eb80fb2048103ee233fc9d6807d044e7144dc7b5886ee03768183061d40f2e42521366cbe1411f115ee0581055f01830840aa932619f10acc87241a1107972c3a9807c06ea46eba1bb51bbc8f7746eb01bb00ddc0ddf070701c701c9c073e03a281cf00e860704075f838dc0e7050fc1b9ba3e99a1fe090e4290829b90a2c07c643248f36d0cb086a2431c81a1089488694035a036bc187c40cc42a8ac67823e212186e5d1d721ffe0b2f02d922c380b0a45095b95a62dc0ba20a6e451f02758a1c80492421b143ad0d09051a0d1c06a2093ea1129759a0957027b07c6823c022dc169c87c6432234e3a86b01fa00f600ef6079381ff40ffd3ca22ce32a8e0948f47a08008cff2861a12a01eae07ae04e750cc830604059223e70de0c181016435121a910d080d0f057f81b8c0db470dea17885e003bc01e44139c3033057fc85ba85822ef80eec0f1e05d782ed8139c060c0ac5b12900db0cd8a1b6f50a527f7942a0a1528400440b13ad03b94273a82ec100108184eb40f130aaf02731427d14de07700787cf1ea7d6d09d830646448200223dda0ba840c044f0227c15fe0cbf430605d3c840acdc0282f03bdd61d486ea4376a37580ddc0e4e075f8efc96d5606d8436ca1a100d0c0d4e037181ba0a0cc85260294141e18c1006695a54b5dc833023ffc0b64c609066b341c459d01e0609b205220264029b95016078045178145872f0878245bf2f08844baf3d410fc462d03c6219248bd834e4695f04a4870f0aff282c903818d0c68020bb2ea420a253ace129e076803bf01e8c0f4c07ad07af81ec509cd3c9ea086894f03b401df80f4607a603d683d7c0f628cff02734eba820034029081a0ecf03be81e840f4a0f5703d701014101e05da02ee81ec19d680cff1d475029844b218b50886057503100121515be85c20cd30876818509ce280b212909a7cb7c9435121a8d0d48868403430343c0d3406bc0362835dc0d860d1f035d01b6a80acdb2c3ca42d7c0b5a054302a9015f011ee8c5e4226210e8159e383e090b4fec27f7827389ffe07e8077b03c9c0ffa07fe03ee13c7c7ef433fc9feacff8275a01dc823024607840b07e60b98137243ef53fc52e6007985ca987dea75a13ae43cd429bc1f7cceb40fd30aaf27c993ee49fba8a6f03b803c3c0f9c07e507e781ef50fd284e4057f833fe7eac27389fa88cff27ec21831b4ad29990f30b0326d973b159e1d07e8077b03c9c0ffa07fe03ee4f1e865fa35391a9e86a84354a1a100d0c0d0f034481b600d5c06d40373018b59b8a50761a6c869c434301a240d5c06a9221b4faf03f403bd81e4e07fd03ff01f700f8a84e49e3d4b6f098d0cff27d621832675c27389f4a8a6f078781f380fca0fcf9ef5040067cb129990a700539029d029d81e1c07e303f301018081005d902ee0c0ca6adc1f341f5c07d99f1d4f8943b601f340f9c4f600fb904a42517af851340091460d710400447bb3e0908180482078793d80793d3dd914de077003f283f3c0fd28cff27bba273815fe04a494314f460f334f7245df01dd89ec01ff6080088f767a493d3c9ec6881604330219c1d9c8ef644e702bfc8c889c4b66179a00a7af81e790f300cff94cd09ce0252015f80800cf1d429c014e40a740a760203010200bb205dc73a7069a434201a3a50e417800ef007fe467f8c0ce517c49b8347411c86d96b0339e6f4f3745df02efc0eec0f1e03d681f941fee4f3b03fea1831b65d3b9c0fd8857d027349db82eb219819e5a85e402f28319c0c68077903c903d7a75b53c95129e076803bf01e98139d3c9a0c190d660afd3c769e368a6f03b803c3c0f4a09ce9e3d05809d530aff21acb1a18b38d3c346d96ba8e02be0c0c809cc16714306036990da886d5477b03c9e341c5662503d3b9c9d764eee277c82bfc9e08cc601818214b4f3153bfc0ee4078904e713ba6551c1398984c4ea803069081541f9265a08008538029c83b7c1e1c040602ec85cc00fbc89ce26174661823e212184fd8a667457b930982d5f30ba08f8b81d5a9913b1c9dc284864d61047c6762acd599da208f6423d33b3d11ac090e438221c190ddc06f103a50f8310ec2d64a0dfccdbd922f0401422f0207d0dd4b7e006eb01bf8554e11ea436a303e926f4509437701bb41bfe074a21ac223d908f4b03e252d1d5da74f8f4e8306450488c0b6cb8af815b88306cc1c87e7019aa50342abe742410f0ba841a596d1f17de1b4c86d443420343c0db006e50adc3bf284e7499682dd4935852b856612bd8599208e41c1f4b234ddc83dc01ee42f141001095004a904ab03d5c0f5c060d027313a492b7086e3434201a89be4c15f46f9286a2435221a101a1e06e3036d018b918bc8cbf430c819a50cead4c608008fff032b033fc182e4e6544a7812a009520ecf03b483bf80f4207a503d503d591eae07ae07af139b5129c079442c04de6a73481e510b60057d6f8504720273015f49bca636a197e8fff2722a317c0c600631066781de00ef40791079303d7c1f9e07f803fd339440f3a894e04e7016026f1416c045028dbe437021b890d080d0f068b01a0c1a3e069902c04a5f865fa3ffc9c68866803bb03bbc0f2007ad03f283fbc1fee07f9671b928b43ce42538139c05809baf4a2d2714938b09c5e87748c2f0fff271301dd671043ffc0fa84e260fab0fff03c681e399bd4ce1f44a703b381dee0f2e04e74a67a70a23b780f0c07a407cf83edc1e5ecdeb270a937c03e94139a536c13989c1e0ece077b83cba286538289c0e844d03b281e16286410c80ecc076e8a194def26f8938091e1e07ce8a194df543c181e8c1f5e0afe26fd10815926a89ba0b5005ba05b781f45305c3e9a8a18877e1dc693761b79415f6322416b9e25c1de40f2407da02bec9ed82d43c4b83c481dc80fa004e68a0905b06f4b05a81139a16ba49953734195e8dbe437021a101a1f2486080088f7422702279ed7416a2539c2ef8177e07ec64e7a305c801a8b0e02d4016c092641e720b5005b01138b24d43cec16c1ca54ff89140c21d8186d31da0c4210134316a2fbc179e178a197e86cd5db606ce8e29b03e8af1b03ea6d7816b47b3e3d371e17832d90cb4b80643230323c0d44868432cf11c442d681a690d080dbe065b219690c8c0c8f327d09f709e50400447ba22b808aa040e4242a12e82e6684ed09870a6694bb06b8435d235d90d080d0f034481a0c0d48069002bf2cb185af8f4dc785e04005e6b8efac9b06103a0d080d16034181a680d230cc6129c3a7161d53d2b4251012802388bbd1034d248b80d08463261d5299608008fff0537814e00a72053a053b03b7c0ee20f0e03c401e981f3c07e103f121f901f9c04060204017640bb84d63449fcd4ea6ad81f792e60055a435f235f91afec65a0d834d4c42d41353c0f30cd554533ccb8a6a922bdc735ce7ba0afc0ace1cd73a4a8252015f9cf7415f9cb7535150a6a053202be0e7482b30057c73a74cf54252134f90eca0efe03c40f0bdec3410019a1c8538029c814e81dbe05d9268a934899a640cb642bf132486df21b810dc286e243420343c0d120d16034d01ae80d4a06992689814b111dc84fc098d08f7465fa19a50dc68dce4342034580d2c0dbe034e832d911dc932924b10cbf4330cd0f847ba4ab111dc848924b1057e74d74d001e0c934080800bd371e17908156068c1f226468651099023f5a1e9c85806f854cfd2675931fe102c16e00b6c4ceb020033229095007a85e1087a9a6762253c0ed00eff03d301e55991a420545bb8f4fa675215fa322532388a088a6f03c4017640f30cc9b45bb932e81f1cccc46669832d91b7c86e043420343c0dc606da051b87c250a200aff70cb08f74647028dc0cb48dbe4f84a1a100a2004ec034d01ad00dd234e44242a24bd046c32fd996685260294056613e12069d465b2345818dee5020a104cb543408d4952bc2c3aa6d96857c75214cb046379326865b423dd197e86694371a37390d080d16035101ae01b7c069d032d232d9993c0485451b014b113bc405a0a20052c427e84c68b982ebb865fa36f91b7e86e0434201a181a1e069a037181ba00d7415988c514c8c080105807fef04a8025498da8200308157a6e3c2f181a216e00b6c41f207efa11987af6103a0afcdf0a0a501598434d21a710d080689035501aa4cfdc11100c4443c30c5b08f7465fa285c0a1cf8f60cc08cd66632a17300a442c430e8b0401423e21174116e495e0cc08619066b219c116fc78b6080088f7432b130c50818044d022702278113e0482024181e101e3c0791020201e2509cc060d2102a9cf10ddc06ed06ff8395c1cde073d075703ade621d24d477bd30d01deec93502c28f1b898504c3522fe2d36c149c15b84be1a1b9512ec684e78b12b828bf0b4e95b478696939ecc178b0d245183474139a616418343e8418340fbc07ec93bb096f78d14a870236047aa499877286af2343c35b417590c9c36ae432f219750bfc0bde98373e88925705d643130179933ac307e0dda0de706ff838d80e400e570737839d80e7a074a075703adc09cc4bfb5ab44c07822c3566a602a18343f6c5ab40c1a077203e8059c52e9e06d4436aa343c1a2d19fe8c880401423e2175997c884510229022980f0a078803c803c980f14bc7b03be32f981e2eb58f634801799193f26a616bc3bc46dd30400658a0e76497524b0d065fb2c04840acbca4318018c418cc0ccf03f6a1e758a028b5e025203f99889ab58f627c92e202ef20f97621707b9a318a23dd197ec60765d4214a414ae050d079722d780fa2cb6c4200a194469ecbcbd627c819750bec047007bba18d40c82081f43e3210402eb2bc490342017897be606d604afb70483ec4b30a580908158c59181e885c0f9765c412e5c131c84c65da721a0d0d080696035881b600c5c861d88970400435121a8d0d4a8684034301a240d06069a035a01ac80d3011c4221931095ab4c293814ae4b7a1da721a890d4686a5434201a180d12069a035a01ac80d312dc20d068685468721a100d0c0d0f034b01ac40d6a0d370b4d4432835121a100dc72d22080088f7465fb2d257fe04b4d450b814300a1a066303e823cb916bc07d15ac7b10b80f8cbb881e6da1a890d468684034301ad00d6406dd2493a22b811cc040e425d09fea257856e06ca444bd6a9b4b47966d15b86ca508f7465fa285c0a1c0f67461b12938967805e24b66212b9e0bc36990daa8684068b01a880d14d7f2895e3ff00adc0d9486bf844c40f6b0bbe03f621e719240c20545af01b610db487f143420343c6b1e8683035202639098ccb1d258b0d7f03dc41005797a8470227c8207d0f84841022b10400621743ae865fa11c8961e8bbe033449da820032c190a70053903e681f98080c05d9233087dea57f8bb1c0b0a3c6e1144228581f6d040a0cc08626257423ed88ff03c5802c292a1c78dc15db423e2198119ac875e43b021d851bac0ddf03788399c0e8a0e6603834ac5a318b24d478b0058525438f1b895c08a168205066065698cd69e6daee206b1006a2435221a101a1e0da6068f8682d14aef8f208f8862603af21d810ec28dd606ef81bc41cce073503a2839980e0c0582448721718174ecabf445b828ba41a411f1302c252d4b02a168c091af1ee11bcf2f60f1318c6197eca76253d21a0895444aa86556a19a00fd885808ee108f76552a120c0f12857d8ed320fc2552a84303f652a840fa0057e820547f8953b0580249a92a744223040a0cc0c6264377037fc1cde073d075703adc0b0a3c6e2544ad5b82aac047c42eaa1751123c0479641a0168d296c19819502335a080285cd02360f1ed0b4a84187967047c43af21d851bac06f103a281c18aa3529bc1e4e0fde43ee4a67832b129bc94d8878942c0124d40b5c3c5a0fd8a26a42c04935a53501f42114c1600926a226e765905808205060c21a0420583413ae48200212906068b58911df09ce02523e1d9d44a1bb9dbb441590e04870646eb01bc40eb407616b2f06cd436721a101a1e0683068fbe3c861f025d8b6c419810e500e7f074703afc2b54dcae7710fcd6080284a6082b217480e0492d34966a37580c820418037d08bf8362b282c36341a380d4406d8044ba1131098c862e5d95a17e9da651082102c295cd05c305e313c1834414f24820cc08703438321bb00de2076303b08f1cc66b4f7947a1a855c434204a540d0700c608988897421d010e1d85d28583400fa8e1b4c86d4436aa1a101a1e0d160347034dc0d14e0420d5a86ae434201a180d1c06857c79060c7d470aff0273011f1159c49ee07ff21a080cba875a475b23add0eba8dd6037601bb80de20702073f03a380e02047a4ea291835090c77ae0c190382932a1fba11ee869a06a701ab4090a898f7fbb0da6436a21a101a1e06aa03540132206142abe4c9d04098cda59c69396860d249021b610db48db743420343c1a2c0683034d01a900d2314820ffaa26a067f8305d040c32fd932c8631063301fe0926a49c203ff289c634b419810c4c068203068ffb94226a28d24d00ed9908f486fe46ffa37580ddc0702038481cb01cdc0e77039b03a380b0a058264d421718c5a42ffc5a7411f1121c9dbe42e68148430600c9f02ab05a58230915b9149c0a57028021ad50d6c8686068781a15fed519ba0814317c1fef24b2931a8c5f03c903f381fee162d0f89040064c1a14e00a7207e303f301ef10c1a173143111b53a4b2b259c92f0c97343c683c780f220f27649a8305c302908160f8a87c024a68305c45990816197e960024b5a17780c22061203fea305cb18c5d690ff007fe64b3469683414960a28a494a87ff81fe40ff4078e0b1687c18200223dd1ffe494a422702278113e045003c681e391e3c0791020201e050c1a341048a70415d14af17ae1ffe07c143e04935a49f9251c0f8724b20c1a0fff249d045450ff4bfee6226a295e303c32fd0bbc06110309058c83e143fbc0ff011510f81228d1aac35978587124c90c1b191292548a1603c201e880fb00fb60306c102a316450ba346923a8855b24966832063e4e7348fa2487a1428923ed4260d0714da763432fe159c47190313011e911ec845c022f0842a306c1bf90e028dd6037881d200ebc075d6b2d0da677a54909478f01ff519fe0c1722e3420583069081591f848ff2303a19f819fc0cff052b83c9e048c1e440ffc8cff8b8d07dc467fc6078200212a0095207a107ab81eb8197e860d0262a1a890d488684068781b8c0db415b86d29479b459791fe09174867d02988299c201e8ebf43770183491860cbf6461123550bbc0668078f02ebc176c48ab1f2d0cbf64682333c0f22485b0ffd0400447bb2325089c089e044f8120e2f8d20e911ee8cbf450b814300a1b15f6117d20d208008cbf425401e841eae07ae03d82de5880b41834159c0cbf643da1420912c48a942ef019a01e3c0baf05db01ff51f2c8cff225511291da7432fd90be0400447bb2275089c089e044f8120c1e4e8782467fc5efa41d223dd197e8a170286014348c641f72080084a80254825580efa07a107ab81eb8101e05dd23d3adf250f40ac0a035121a8d0d48868403430343c0d3406e3035901ba00d74188c231598bc8200232fd905ac86d425401df40f420f5703d70203c0bba47a7480b2b029bcb432fd90c285de0308818480cd00f1e05d782ed80ffa862c467fc63c865fb2161199e079103ff233fc45028dbe63fd3fe28200223dd9086844e044f8120c08080f27467f8edbc909848370f0534a022f1276148ba006584317231bc0db092116bb908f7465fb20e9142e050c028681f7119fe48378af936e32348a33fe285c22f80a2c47180200a37fc08f2884f046f11a710832403a526448022406832fd903c8630031881e440ffc87b9467f8fae10cb0852602941f09820031a4519fe40e0420201e016b4e15d7461b0d9948bc48528062f21319501686d8425cb56b8200212a00954077d03d70203c0bba0f3e560505a390a5063ea197e8bbf0308818480cd00f1e03dc2ec4c31641a100d3456620d04050a23eba17108fc085cd02e611fbd0ddcea0e0802847c4330237fc1cec0cd643b0a1bc40e0c090e422e011e50b40084f0d55469c833022e9d0e8a8e8e46eb01bb80ebc0cd6432747c3833031f188fa40cd64313472b823e219810c4c05cd066b21d790ec28dd6037881cd40e0c058277bb064e02e611c600802847c42eb21cf41d6e358f5e37271650cba85fe05ff81640163c0b4f45d3a11b0109e074543a331a711bac06ec041781c0832848e0f0487214b4249410011ffe04a8025483d5c0f5c060d0262aef4d0d4a8b6643448d9e8200232fd8f0084a8025481e841eae07ae03d4b1e0d0d04050a056711be80c1a04c563b8a1a890d48867103420343c0dc606da34c907b0460b82d5dde9d1df90a1519d28ef4c77703ee3191a34b51dc08ed6c775434102b3a3b9c1ff98c971a5a08f886268ecb47378e950cbf4308818481e3c060d804347694341467a823e21898159c4695637d11cdc8e94c75c437711d6508b8090e63860702823e21c101d1d18c2080286fd06ff839bc1cec0eb7023ca1618109e46c5634811a712bd40520020d46c28200b1a8d32508478042781bb88d3886fd0737839d80834469a6362a16187518865002ca31b090b8a55120802847c4330218988e3684780427812708d38841a2395033598e181d7a0c4c470c02eb239b80e90075e03b1016188d8686ee073b03adc69bcc6901ac915f5a38b8f1ed1bfe86ee8d870401431301178117c469c4214021388e108523049f21c251bac073503a2816082ea41981325086ee071b01c800eb20eb702750ffc88df68592066b243485d3c826cd314100508f88660431311b810b9c049e024e91b0d0ddc0dff071b01c800eb20eb7023ca1178117c469c4275010a00a0a1aa542c9033598d901d7a08f885d64330218988d768cf7033c11b0d0ddc06fd06ff83adc38b2865e432ea18000c8219272362811e508b80592048721c091bac073503a290f48200a213c238c1899b93c17590dfa0eb71a6f2716508e2b5ca0cbd0401433031a90410a3c7b442791a7108340cd643af23af91d7e876146eb01bb00ddc06f1039c81bf01cde07060238a161a33ec1171aae411f10cc0954042e281170174e9a5208f304015dd9885f8200a106869bc86ee32510c17840b4691460b8ddf18c9b1a221e4f1a220bac8c7f129e8596830803c7c0f580faf03fe467ba070258691b4c86d4436aa1a101a1e0d160347034dc0d14ede608f884788c5f060d81c1467443ec03ed81f4e87dd460bc64e88c0908158c8c464d23259191e081458691b4c86d443420343c0d1c0d370acc1198c44bc16042bb015862c0204417551055a632121af91afc8d7f4360a33f80d0806860687834580d3406a103590347c0d7406da035305661cdbc2d5de25c1e3116ae3c9e5d961ffa1cde0e7602c30595976487fd83ee22d5c7d341dd80ef0dae208008538029c81f340fc639450fbd06d846dbb12900d080d160263226390d06069a0348c511867fc57f83e841028ac20ba7846b856102ca471b43c0cffc0adc432fd0a4c0a371dc9866982d83c9a874703afdddac11f10cba875a475ba37580ddc070203af03a38121cbbb542eaa17143f9415f409ccd5da08f88eb743aea6aa10ddc06f1074701c04d29c100508f886ea0381330d83233543830cc32c8200223dd8b8c844e044f0227c09060f1e03c8810100f12858022fc03bdd8a2917d669d286964d748d2f8239117ad0a1405080793a1e09694036ab225f27614e424d36c8bc49d85061f015340c5c86d84342036bce17432fd0bc4c4a406d321b51131c8684068781a800d6206d80372831796bb88cd7066f0186833b8259a0bf404c6435121a910d080d0f06d301b8c0db436a218bd08f7465fb14048adc8a170286014340a1c0fae03ec812040ccc07d04797314508afe058022d9b14422cf4db2d0fb8a26e45ab83e9939fa2ec746ffa1bb80e6c0e8e18e621898814c858244e7817101ece8ba75ad381721b1941958828c8684034701a880d7c06cd036c01319131cb54d462f218b90bf40da7434301a540d6a06de22c3019306a00854e023505008200215300ab4841602072108415ae112a0a14050803ee21f1977103cdb5ac401a890d0806b402c0018b98ae044a4431cbb588ec2817e84ffc32fd8a3c8630031882edc0fda879d628a015f40800c5584285014200ffc8f97432c236f90dc28684034481a0c0d4af24e8a5886560200314d08a6c8d0f0352035fc0d9c06d40263226398a7cc54603fb215300ab4841660e50fff059782d99161c453f44e78d7f03dcc9fb229c410010f8691584855011100824112a0974450e42110d370acc3fda847ba1a0d1a1c8684068781a381a6e1598704107fe432c236f90dc086e143420343c0d120683034d0347c0d4a04c66288898ea28531431175e0bb60ac5b12900db08684034d015f5050c1a08856842ad4a2d15987f57068358cebb4c9aad21939144415f5abb4d5d1df941fb2282411f10e080e7f07470a17c487415f88142401881ff449d89ff057c6aed08f7465fb13c9142e050c227c07d0851f3caf82c0012900a5886b8435d3099c6bb415f089b207ec22740ed30897cb54a43522343c0db4efca175c44e4031726e29aba417e8098c86a2435221a101a1e069a06d301b68238818906b870400465fb13110c22061305d782ed82b16c4a4036c21b65131c84c6434201a180d0606c3025d010390a7c041215bd365204c721319896e3b4c225e0178979cc369a080085ea02f6012c02d22e51e080085fa02fe025dc37141b5302ad2105820741a0d371497174342017e8abfc1a0d0d0806a2036c013192b16eb3a0d4486a443420343c1b4c06da0ac585e2865fa18c418cc0ccf02ec01fb50b600b5e03ff23f990d0405800252112090a120f9762458fccdfed41a0d0d0a8684034301a380d6a044c6212810e90574fae00f7284fa223821a0d0d0a8684034301a380d4006a2035a81131131cc425021d010e0415c259a0800bfda4687834bc0d480d7f04c72b2c5769c09570347234790d22976147cba1a100d0c0d16020b010500c8205161aa821a680d860db702ad2239d0ddc062e42ba0118c0e080e8e1c9e905383e1a42a882bc100111eec4224377038d80e3c0eb71ac7b108c885c09d607cba12e88852040e4342a34390d0c0d0f035a834dc2388443244730115508bc239d09e484630288105382eb219040a2c10fa42f8355084ab825781f2e86413b1904ba02328501851f35d583b20dab8c94432fd155e434021dea18c00c62063206330333c0f2205d803ff21a087dba057c0273023dd831e0c5e4317230d80c4407b943e1a273c87b684a421ff21a0d1a1c8684068781a381a6ee08208008fff1f1e2f4047e98068e468f2347d098c898e434201a181a1e069a035081b280d9c43df02d8b0f8c081c8416020a0239d0b18846302e0105382002100808463a7c12cd04004bb0a23380828239e0f3a850a13f610f510d9a86840341c3d387ffc39887ff81a680d684188468f2347d0d0c0d0f035901b38794a85b445b3a1bb8161c0b2f6e6f06d846dba1a101a2c069a0348a2b1865fb0eb50c220612033403c780af80c56436c21b690d080d0f034d01a9009cc82866fe83e5a11ee8cbf47ff90e41142e050e03c181f710d043edd02be01398867c280b079723d9d0a14403e07bba273c872405b445b3a2c38165e3737437743588366a683c3674273886b6435a5f6e90e0d0948057c0ba7903fd080088f742270227a139c100111ee8fff21af22bdc81c0844e044f0227c1deebbf252d4014280db086d942da22d9d69b60684034302c38165e0da606d781b8c0dd0435842f12d7710ddc0551061f0f3900e0807825c87a1910e174da440af80ef77db70682079382bfe070410050bac86ed06ff8395c0e5c073003a50f8313a3c88f6423d2c0f8868c081f42168158d17cc2a5a080285d6440f010740ac68602155d06560273433c8252410d822240c3865fb0cad0cd00f1e0ac5a1b610db48684068781a680d490cb62b3004c644c7215f9fd5c15f1050c2dfc8ae4100111ee8cbf6152a2bdc85bc844e044f0227c08a0048303c88101077e4bb6f12d401b610db286da434201a181a1e0d4e06cb836980dc60dae0374034bc0d4842f51220a3c5916be0ef7615a10bec69b605e25aee219840c320c6e05bf819610ce08bf7093504c4828401e097718bce41a71a257d14242c38098c898e5a7483bdd855a0fff0239016c985c036905a6d817896b361d851a70013200f02926a04e78a02c3c04142077001e0a197ec2d3466788a051b7c86e043420343c0d06069a068fc188a1598ecb1807c293247bbb0435139e04a4079730b15855a39514284101303e350b0d8569091e11ee8cbf5d962285c0a18050d03e8aa4c916be403e079723ddd76be09cf13f62cae8533b5518341a1a290d080d16036c01b54d05c299c201e875e475fa1d851bac06ee0378b77ea13e211c884b68508214e015f0853a87d9809d2cc876590400447ba1138113c089f024181e440f04c28a1220a3c59165e063a02bf06bac6a8486481a503b64858702bfc76de427e03c6219240cb08c6f1e7301ad00dc634e420870fff0597ac1c8200223dd84de844e044f0120c0f220ef742520239d0d2c8d2f42be1ae9a12fa3cb909483e14435c21ae91aec857c03420343c0d120683035201a40098cbfab131d42295140a1e75094908da845042262122a1c090e06870646eb01bb00de206fe072f01bf00e5a0761047b211e9201e3cc61d9e908f10fa285aa1f4d047c611a8f318847887d142d503e99451a1c2376cd3ceb5140a36f90d08069a0acc015f9ff14403d0ebc8ebf5146837580ddc06fe1b9f107d879d68fe642d507f682bf3b2c8376add06009d0854843686fe46ffa41311bac06ee03af0403c798c3a83488308f6423d275744882bcc65ba0b73e838121c0d0e0c8dd6037601bc40dfc0e5e037e01cb40ec208f6423d2403c798c3b3d488341a5433e8299c201e868203af23afd0ec28dd6037701bc40dfc06ed0383015f20f7423d9451a3a52835141cf1def04005df5810397aa6f4be197ec1e14318018c4199e079103ff232bd1b7c8684034d027382b30ff8a080088f760e721138113c089f02280120c0efc0f0f078f0101068208f2744e71073c1deeb6f27fed04a47b5b0cbf60db218440c24066803d681f940ffa8c56436c21b690d080d0f034181a680dc009ce0acc100340fd8be3803ce2c3a8451aba4a09cc40e043d181f380fb8c1ad0797212907c4cf852834e08f651468e9486e7c08a756c130ea203b07d09f8b211c87fdc057c20ce106610efc07a303d6c199878781f380fca09ce81c10cbf60523061d0c220612033403c78139c062c436c236dd0d080d16034181a680d2215987c7904e61de99030411ee8cbf600d2285c0a18050e047f0198c0fa0858120a7a33fc14ae07dc4285105b482dc84d903110f1a17d9a91e2700941691eef0da64b84a1a10088263ba82ca96175be5a12b9afbc3d9d139e37e0187509fb082a28683434201a38089884381f0881f190a2c40c815feae9491bac3544472718b09f1e3050c68fc684450160f67601f03ddd139e4142434201a0c1b4c1a0b436d2343dab7c1a380d4406c2036801b60098c898e43172317912ae0c3e030b0ed300974040047ff8103941080410021c01f1908948508028b015d46b5485c34587104586d9687dc5875219690c9206ea4376a3e991bac06ee0af0a17301c9c073e03a2b72b9bf00c3a84fd81a5d20640136157fa843d46eb06f4a08321a100d1c06d8044ba682d08825c260d060da61f1e24b18d05d03b081423e8d02002225d088204431d54103bd0d0806d8031726af5187c0dce42f1234586ddc069d81c30400434181a6a070c100119fc0a570adc280900dc68dce4342034580d1c069d7faf3d7e081d36e3206b2295c2b7086e346e721a101a2c068e034eb810865fafa8d2b30869a434ead51c0d080d16036c03738d31c25d813fc89ff464b846a823e21bf91bac07021e53090e831104dd861b04d18200223dd089c089e044f81140090604040dca8e0d46d563bf2436c21b690d080d0f06d301a908158850a1e710f27a00b2cfb40bc4b2f002632d9c4793c3ddd249efb3609cc406a6037409c834721a450d080d1606dbbe28847bb02650906f152811c867e067f033fc14ae409143ee2eb91f0dc32fd2e9e3ae30cd340722044ae070764cc0280fa140801d961005c7674407043dd21f1561d489cf79a107dc603b01f4161d486ed549921bb8807c3dac44e78f779ad28faa86ca03c4080a9050a028440529b748ecb07ef432fd0c22061203344022865fb01250a1405082030218440c240668078f0829c3165017119fe07dc0793bff48200223dd80a4844e044f0227c08a00483789905e24ec2865aa02781f706e45006a765887c65dc40ed390d449a0f0d49402743c183eb87c36b6911b4821f71526489cf067f83ddd79960c5e4317230bc21028da65e24a1a100870068e035101129136c131a0800bfb2420721a910d4c8d0f068b0347c0d82607e6b4af1e6197ec014200da18440c240f1e031621b611b6e8684068b01a0ddbdd0058706a3ea35d9215989d923b3c82002ffec47bd0035fff411f10dd498014973a3758093a8a26197e8611030903c780c5886d8436d236dd0d080d0f068b01a681afe06910dd4855c8200223dd78f4844e044f0227c08a0fb3a19fe6c621e1e30ea0f1315b85d6507cc846b828fc282c1b8d6ac21b96197e86300318818c818cc0ccf03c883d7c1f9e05d8033102739fedc36f90dc08684068781a0de7ec18880a38137a7e42ff4e08008d1f069b8225d0882040e4b00bd7e9fb483e5d7f0a057e020023ffc7f688a570acc2128c0d348684034701a800d4406c2036481b400db0098e462f218b9186c0966420a0105808240b1702252170c0aea73ca7f50bf4c020022639098cbfab468fa343c1afed6760800844c5d94089783f6afd300800898e42632255c60e48400420a01058082404ad022621ee51a3c8d1f428b01a181a1e06ca037002c5c0cb20fe643ff21904117c04f9438e21c751bac06ec0375037f861d423da080088f74341a1a151a1c868403430343c0d1c06a00351036f80d6a0d3704c7213190cb2159803ff2fcc40898889742090108412ccba9e424b012602804100111eebf514341a34390d080d0f034701a880d620dbe069b813190cb2159803ff2fcc40898889742108fd4809e48488415d0510415d3f2e03ff2fcc47e948a577e6b06a25e7f86a49f9aa14a02b3084a3034d21a100d1c0692035101ac40d9206d804c72eb3409e48c5e44af0112908b2856c056b85899f1e2347d1a1e06a4769d0af702c00e0703f6c19651b7c86e04370a1a101a1e0689034d0347c0d4a15981d66815f844bc14280a1007fe47cba19651b7c86e1434201a240d0606a5769d0400465fafb417dee863003188333c0f22079d44e7012907b3e065903ff214241f2ebbd51f800ed39081c86a54ad83d418341a34392d4a868406878118c0d2c0d371e3e10538273015f0197ebef04308818481e3cfad2080088f7465fafb790a18050d03c183cb909483e261f0a214240f8cbb881dea8103908ca04ba2f873ed87db73a8242c0bed99d9205661d84cc23d81f4100111ee844e044f0227c0808313119eb1cda9f0722bddf6541011a0843ddd2c18044409bd04e60200223dd7d7a844e044f0120c1e3c0791077bac4c408ecb6a41a5f0cbf5f5b8fab9199e3da00f3b3cfa2b530cbf4308818480f38862c425201b610d0806837c713e9643e701e650948f86a0d06868a4342034580d7c06d8036a9f75865fadb8c7d308684034701b6070208c5e434ead51c0c3247ee0d3406e37a213e9243d181e550948f8ca7d000f2e1f440fa3114ae3b372b310cbf5c8b0f8f12b70f43a0d068d0e434526e290d080d0f068b01b60dcbc12907c4c3e275f3d8f86df0d423dd197ebe324286014340a1c08fe1f3703ddd2c180444044ba586026f411f17c828683434421a290d080689068b01a380d240696036401b54089888974477223bd086c0876021c021f808c208a707b3a273c7b8886ee038201c201c2c0728074703afc60c63b8807d3216100f8c845a5e612145860e2852105bf12c5849f090e9f1e2347d1a1e0d2f7c7717511ecf3743080108ee4477af641efcc1b691b6e8d0f068b034bc0d22f87611eebd0d434201a680dc615b81f14236dd263a0d164d893b2e0c5d3e147c3506b8435d235d90d080d0f034481a0c1a5e069004772f7e4477cdf183e84f4350d080683034d01b8c2b70f44211ee8cbf428617c282002ee202ec25cbe79e43e0a7b67074a075bb1cd847ba32fd142e050c0286814380f0607ce07d701f641e5c89ce02520f7d40fb88cff1da2052c820021131112e841129153dde1de987d0832ea71650c6a05f602f1217b014fc098e43e8a1a8d0c82068603e321ac8278c1af90d8086c1434201a241a2c068378cd057e1ee221bb81d1c0ebf087eaf6b1776a0b7e07d32f73d1b4c9709434201198c784f71c1eee89cf07b3a57212c2e85ec1afbb7cb9e65818887008f1a20e940eb70e8f2c0f8197c864402eb2c18c79628fa642328d63c193e07d142f32c1380c801f1a7b468f0f078f01e44139cf1520b00dd027a6e11d60e500e8e087ea175108f886604c942447119ee63367b1e879d44e701291ecbc36f90dc286e2434201a241a2c06830352bb3b857f8f4350d080683034d0f40470209692700d0cbf5ec3a18440c24079c44e70f2480afc18b2139cf60a15fe373f1ce90582ddbcc15f02e9e3b241b71bb79847ba12150afc413e080088f7467f855f87a6e3bab0477a23b908280411022a0f5090d08069a06a703698090a84c8024b011251a3c8d1f434821a450d0c0d0f0344834581aac0d6f036e81b801aec0db7065b2196933929948028aa65e493fc10011b4c86d4436aaef8d0d080d0f068b01a380d2c0d370345023b9081c88f742310f46c242c15f9e86c100111ee88ef44772108008463bd14263212207a3a1a920d2c86994ce381a101a2c06e2065b26700cb3cf4ad0d3299c7068b3c07847ba23bd11dc84560231012150d34868406df04ae40cb485e242fc11c182bf3b0786878347c224c100111ee8488022a05228224c1a590d308684034481a0c0d4a98fe197eb8105b4f960b8200223dd0d1c069602262225d11de88ee42440104408400496215906964697a1a101a1e069a068fb81083203470836c236dd0d080d160348ba9482bf01110229c225e0efc07a303d683d7c0f2a89ce02523cea857fbb2c857f8db8c7648174f70210684036c3bf2830c81444eed4efc90af81a11036c21969196c868478fd04c644c7212e812ec82121b4c86d443420343c0d2c06a2069bbb788376a1bb83250911c429118d4836c21b690d080d0f0341bb7d98e621bb80ddad38a172e2bda08f88a6e4c5b824390b9a24fa0bac86511a7b219750cbc8bff106922d3909d486410b0b0429103f051a794f08ee5bd3050083288f1d5a7b416f00b720b6e03cea1fd9782a3f9a12de5b1e0a2c78221bfe08f6423d2229c08c20500428c8149409e40f97428b3514865faf20d0c22061203bb03c7809ccf23678fa263a0db086da43420343c0d06efd60800857d031621b610db48684068781a0c0d480d7f5ce50fff1e2581dd40f1c07d578f5064864b737f4098d045511df050a08f304e678c9365002f1230f80a9a449a0cba897e6b9305d65ac7a19386d5c85fe38b305d642e6019380b48865e45ff9c59826325a6095341a600d4ce01a789495b84371a1b950d080d0f035f034380da8057d055badbb0dbc410050bac841a129f054a8200223dd089c089e044f811401e3e0792020232ab9dd63c0682beb6e98200236990daa8684068b01a880d1445561e4e85bc1def040046df21b85786c06840344810391b4c06a503603bdc86df21b850d08068906d301a9477fc178a7858068a491b96708341a1a290d080d16036c036f80daa065a465b265200bd0481a11eeb7c94cd221a890d4a8456034201a24b30cdae10afa1dca1aac98a4131d04005de50f030081c8466054f816791b2ebc050d9908af053f82c5d6acc929a0d9306e222c10afe6ef90684034301a581a6cedde77f8bbc41dfe87ea84bb84c69dd78fdf82be0db8c5e1686d8436d21a101a1e069a069781a91dbc415f1785c1b610db48684068781a681a5eedde115e12ac1df1832d90c700c6e02f1267c094c436990da88684068781a581a6e4a5a6ac6243a0800958704c7213190bc4841602fe0ab6845702578cd242bf9bde41a95aa6c100111ee8423023101319090a96020d450683468721a101a1e0696069bbb778200223dd14ae15b84371a1b951b9c86840687834580d2c0d0e034e823bd776223ba0cc08b6e32e3081f480c0de684578115890fc15f40a981b95156f057d6d710cbf5dcd8ea74196c99360637819a533be86e546e721a101a1e0d16034b034380d3adcf61b7c86e24c7aa1a101a2c04a0034181a64cfd423dd18de0511030c819c10b84762e15fc1e263298897602f1230bd135c1a0d0d148684068b01a880daa098e42632257cd5c4287c0958279e1b4c06a42cf5069a034885661c0844711c0344711827c11f10cc087040747041590b7a05be174d0cbf46df21b810d080d0f06d301b8c0db436d00c5d06604ad515959142217890a220da64c4699dc828401f190c743b584324025d82d5827fe76983b4e435121a8d0d08068606d301ac80bc4895f09e304c6425d20ff8341a1a290d080d16035101b600daa170b131d06b8435d21a101a1e0683069781a91c034b2c8200c5661d6dc1a65c034453821983abe3085069a469ba1a750d080d0f068b01b600da80dce357d0da603719abd867fbb26820024059098c84120210840e9d9205661d83c1a691a6e869d43420343c1a2c06a2036c01b501b9cec660c225b722b70062e462f25d00b96434dd761843320db08db74342034580d3406910acc3a9488c11a008221811048564eb9919fc04004ba781131112ebae3022181104755016711d7aa30f8357a85e24b8b81b69081c8d0f035215878200218b9371406da42072343c08244b6e11ee8cbf431723179099a099e02670642c29645d3c75c6eb3e0a14e0720dc686e543420343c0d440d0e036a059c5658cd9b8089888975d6a859c46b4ed7220da886d54687834581a6e068a758515b8756d09762e2f040042632108507fc1b8d0dca8684068781a881a1c06d40b38a63f8200223dd0872086f2ec508f7482881100755016710b4004c51209e1216080088f75b3701131112e844302208eaa02ce2202402072413c0824172c090b0400447ba1b510daa8d0f068b034dc0d1404854827840e8437972586d321b510daa86840687834580d2c0d370345373d82262225d0872086f2ecd3a7b08013a8d430607b09819167182eb2198118fe579a0e60c2862e7a30a1437703a380ba885cc3251058118478e5d974e206ee03983a51822c08e7829c014e40a740a760203010200bb8e796115c239e0ddc0de773b306ed4973a1bb80e080ebf19ef10fd847ba32fd72323a585a9fa18800c5c86d846db236dd0d080689068b01b141aec06910577a11310cec5c66197e86694371a1a100d1c10e3089905086a51040142eb215950ac8854502a30c9d82f34e4d5723a053202970297c0f68b8565cf72e5b8722c069a469b218180f788684034301a380d4406c2036c01b1808988897421b021f86064840142eb232fd0c4c05091d06819a544fa86710310017200c5a85d4430b01d150e8c8e8e46eb01bb00ddc0e2e075301c300e280730026c2255c0986896e0270a18910bc60601025b210642b2410050cc086191c9b818b50ada8fbf430e82df8639885d5437701d150dda07300737839d80e940dd61943a38b80ebc07620270a3359085036ae040fa161808300a8f0b2938565c8b01a690d08068e036c011310874e196119c16c673acb9d34acc21a691a6c8684034301b080d8c393f03da2273dcad410050862881e0861396b1ce7a1290159ce4d60d34991f4342191583cc2e6c00fd08cff1cd70e4d5736807de42ad21af91afc8d7f4360a1a100d0c0d0f068b01a680d4206b2068f81ae80db406a602262225d7322317a61d485810376a1bb9cbb4e6b114ae04a31cac95989c9aae6a10b0216d661d507de42ad21af91afc8d7f4360a6d4d0d0806860687834580d3406e3035081ac81a3e06ba036d01a982b70044c444bae61c62f423dd197e84431ca2a12150a280cd7030d0122072f8131a11ee8cbf43100110c0cd28485428a0335c0c3404880be9214b1131c89f602790966823e21c11b5cc1c101d1c0ebf1b1a90fd9ac90d6501f7e8b560fc1381b4222063bc362c2b38726a84a40acc21e610d348d36434201a180d8406c61c9f81ed16ad0b0ea58192df8070361ef20d34869d4342034580db00dce70cb07e8460b8da41b57c11f11ffe05c805cba2e9d09265612182ebaee08ac05c00b15060d095e9731865fa18342e6286be4cf99b5386e70669861b021d856f411f1121e043a0487215b916fca17a0c320b7f0adb39160adc0e4350b503928455782dd80b6c1a0743f42c0c80fc098ed70ad07de5bde21565182e0d7f43f42343c16dc05bc068f86a60b2f430d810ec044c496a8ade82218225d2bd6dafe11ee86e346e721a101a2c068e034eb8208e9587529a944e27c0f30b8fa03ef2e3ec60642c0a1a938e1590d34869d4342034580d4006a2036c036f81b9ce18a0cace3da2e6286be434201a69c2b42abc70ac869a469b21a750d080686068b01a380d2c0d6e035c01b080d9206cd036c01b180d980dce044ba11312c2215b8021b010e80f688cbf42218e06c70ca87bc43030273c71840669513ea19c40c40067602e4818b50a5887e04c94215b00a2a86ee075b8d63c197c8fbf431ab567823e23ffc0c32056d4316a2df816fe0aee07dfae2b90b6288ce059fa19103a3c86ee0382076053cc20a2f121d047c4477223380fc0b58f437701c100e100711038a81ca00ea20ebf0f308db24487419811ffe04721c2b21a691a6c869d434201a181a2c068e035001a880d7c06c2036681b601b7c06c6036603738112e844c4b98856e010ec07de43da2e1890cac381b03de2273c6fc030ea1c37a18640ada862d45bf82bb80b680fbf59ab21910166e07e05146b593865fa19a544fa867102e481f813250a28d03770d650e8f432fd18bcb53f283b0cbf581901fa1131c8c5e4317225990c3206694c84219c813bc196211eeb820447ba32fd0d1c8d1e434821a100d0c0689036281b8c0d860d760adc0e0f8090a843a02b72245c0b84052c4334a19d913ec23dd197e84431b5fa15e10c32049a02b6a337c296423dd0cfa0cff052b0295c2b7086e34372a37390d080d0f068b01a380d2c06a2068701b500d3a37d25c0523c38112e844c421d15c684a705b598e2411100c4415e611ee8509028503e390f3088ef44772115492c417002464100111ee88974226210e008745d8a7010878d5963380143b32cb182632df404c7412e40c4410260bc504c644c72dfc46fe6b7fa428503c9daa641001626237d003cf214240f2c895e60e537f04226acb184a737ef9bf70c4c5658c2ddc6fd437e9478facb183c92cb18200223dd6a98844e044f0227c08a0077e0787b30b837521bb50de08dd6037701bc40eb40ebf074b0c0f83a568cbe5ac90d651b9bc1e240fbcd536080088ee4477a108c0828103a186c04ae3711350208010cbf5bcb04c487ff81e840f9a377c0fab04004254012a40f60994c427318cb82002dead0a70053903e6815710d7c86840371856e009ccdeba197e86190336056d865fa560d37166d4e0800b7904254012a40f42de7e22721a5a0f608cff02730632c262c1a8932641a8e6f328a560adc21b8d0d0806a2098b0cbf4273013150d4486a443420343c0dc606da6d290fff1bbe01e380faa3784429e815710d7c86840371856e009cccf4a6f0204e61b6cb6e8833f033f814acdd760dfc07066e7d04e60200223dd6ebc844d0227022780906076603bf01e101e1e078d078f81e48080833ea4239025386ec8867d067f83c9d0a14dc2e67a436d9055ba1534e1f414a42b4256e26e96dd4608008cbf4334adb8c0dc686e543420343c0d7c06d402ae2dc9455bcd6940bc49b544360a34580d4cd44e0a7a055c435f21b050d080d16034181a99aa5411312c84225e2b82403e139ccfaa185eb8ea0b74da4a11dc88ef4200223dd08aa08ae243f047c438201ca01cfe074407470dcad6e5c1acf121d047c4243028bd749c64a1174e85221abb8b8f839b016098e6414f80bc48550081d040044e70db8c6e3036d91b81a1571156e853e0211040e852b856e10dc68dce4342034580d1c06be034e81131156e843a021c10f38200223dd089c089e044f811406df43bde185e17b66dde9598434d234dd0d080d0f035f01b600da87dd66de40f2742de0cfb46616363f4dd281865aee433fc6ca03648392b369d112f202446171b9d82002157136e22ade6ca0db860800855c455ba14f40a7cdb3a373a86196dbf36481ad285e2865fa34392df89b8a468781878ddcc32fd0d7c8d7f4da9a1a101a1e0da6037181b6818bc8c2f6d43054e6d95057a45cb066993f6300c82a6902b847ba243c145e0485453721a693f200684024921a58c8b432fd0d8a06e30334a2e580c4015ea3cc2243a080088f742050205810cc0867021a8121009ccda364fd8be860b9805220327067c835a21ad50d080686036c0369c0dc86afa1a1e06da5e170cbf42f121878a0ec18646a1c19a60d1c8d1f4348a582d0d080d0f068b03698b1ccda4076743179371618ba6a2223da0a14c55a4fd8b62a0d0806e32b71367c4adc21b8d0dc886e5434201a181a1e06a2036101b180da804c644c72d9f46c68178a0bd4d9566cbc3673435121a910d080d0f06d301b6835c8178a098c8976387d1c9542fd02fdcc86c1a391a3e869143420343c1a2c0da60352036dcba241a890d4886840687836980db435db0bc53654062f21b650db48686068781b0c0d48098e42f60ade82f5026390d449ae90d49364b062f24af90db485ec25b905e902f5049482ae4d9150bf205fa2229062e4da981b69156e8d0f02fe1136862f2560d0db086da43420343c1b4c06a402f1217f02634cf782ea417f00bf415e6197eb5f51afc218c00c62063206330333c6c003602026322639095a0400447ba30d818bc86d8436ca1b690d080686068781a0c0d340d4e06cb81a4c1aac0d2f06bf81b380dc01158020728a0409900423021282cfc156eb50048e20239d16bc045a42440144826941a911a1e56a209580a1f04c72abe0278c1001098c898e425d16658ad4a1b616b68451e080088f7465fa2278113e048303c88d7851b4c8da7436a21a100d0c0d0f036c01ad40dca0c5e431721869920c17896bb686da468781a91a89cd3d4821c32fd18bc862e430d017e80c3c57ca0bac85b005af016b00ffc8fe643fb2d3d96b1e8651104da18000c82649e0bc4b5b4062f218b90c3408f7465fa17890c3c05fa026321a890d488684068781b8c0d740669450b81430296410010db086da43420343c0d0606a402632263912ee5996080084160209056e830c012b8890c10011b4c86d54342034580d4406be03452e72855ba75e8b48c42040bc4862e425c9d209aca065e832f2d64865f419810c9c335a0bac8660463fb47082eb21d281d6e065e465f2327c822c119981ac1b610db486840687836980d4898fe2ce284ac06d321b510d080d0f035501b600d501a184311062d85178a6e981b8bc2d0db086da43420343c1b4c06a46a9b047c433021244aabc1a101a9c1322115c103a0c1a1f7a08b01632162e88ef4c7086ca833021714aabc1a101a1e06a2068701b51aa6c11f12a8019823b9676fa6a80243a0eb4875d46eb01bc40dd4070203809d779146900f871b01c7813ac27ba098cb54a35710c9f0bcd040042632561d83941a6969f886846823153f0cc10620413d065a5a71ac1d82908a6e8200223dd0a72053a0787018800c5c86d8434201a680d8a048545cb0aef82c0b1568ca6232fd0d4486a443420343c0d6806da0c8489ff9a8908f6843b030d8f9941a08201e87e843af23afd0ec2a28d06eb01bb80de206fe037681c1811ecb5121a888229d5fc464915fec25d82634764023e411f1353c045c121d06914b79234580c3c0db70c5d31cc4377037fc1d6ec772080084a9025518fd8254012a426243ffc0ab48ab7429e0b66834d234dd0d080d0f036c01b50d6041944e2cc100111ee8cbf440b81030113c089f1a742339c0ce40ce616349d23825208e78c4ca1b610d0806b4051b8500831d065886ff81cc18f5c17240aa22cfe1cde0e7602c3059685d702f3809cc34950793a33fc0bac86605a548d2d90c88064903c628a34436a05e6481e21b610d0806b4066b217306984078144b790918311814883284867c46eb01d8d0dfc06ec047b211e91bae07033abb0cbf5a578410018bc866942f408fcc371c1b610db4868406878659c0dc01962191c0a37028021ad10d0806d806df031790bd0196212be3481031c8cd1513cc8684035921b8c0d0c104346dfa27e865fa1958686c347c03c12257c668a8684035a01b8c690210435a41027990d648686036c818b968fa5b2a0bd0448620808511036ca6251a0ccd06065fc17590cc0b44a5a2d8d1750c88346e047b21bf91bac074803af017990c9a335a197eb411445f01a101e2c86b40371814010a4a0a370617819a518bc8c7605bf81b653d1219c208f89c2d684105d650da8772d0bcca7ec445b8824d0ca40a5e047b217300dfc870146eb01bc40ec4075d2be905d64330211e90dfc870146eb01bc41cdc0e7703a401d780eba05e6504da190419ac85850326875286850197a0cfc0a4e0294856e10dc686e4434201a180d6206b5036f0d0640f04b4250a0120fc45ff817302d2c11f10c88064c4e1682cbc41f89d1e4ea5074ac0ddc08f64c4215999a0784f08292828dc0cd29040463b81b65312813ca0db040f209ccd03a17ae13ca68020ef758988d0150a6a06820e78a3c9d175c6fe667da1cce461f056183174cfec67da330b0e1f2c7d067883c9e0cfa053503410403d39e28f27514682eb80f189bba4e4a064400cb499f41b7d0bae67b90622022209be877ba11d9626206964697a1a610d080d0f0344836980db406c03eeb047c5842066099ed22bdd955ccc2c67acb3d30dfc8f27877ba11d922ec40f267a2cf120a7a4b02207886d9436d21a181a1e06ca0352035fc131cb2b902f602f5c162e3c5a664c1c3e45e70cdf866fe0f1659d4040f10db086d9434201a180dc606ca02a081629162e8b7e05bf818d420869e75087d21bb81d1c0ba742e4028dceebc32fd0c88339803c4a29f86734062e462f241000ce405e80334a2c5d41181b8e0db48d0f30c7047c4ea5074793a56047a447b21bb835c40c2f02a081c100e880e8e062f275740db2868603650162916fc0b7f05d3a410d093a06710ba132c366f106b4435aa1a100d0c06d80372334882eb232fd66a29ae20617831790db086d9434201a181b2e06b219ab2191066ba05e643a4286d41bac078c437f0167511ec85c9045f019a521b01e0a0c9a05004292865800f0486410b4b99288200a11f13a941d1e4e95b31383c4acd0466841c2d03c12cd150d0806e3096e818b920800620208706b1036c059044f34191199dc365d0d988684034301b600dc870de666e8c9f03c6215302cf417590c4c05e643a4286d41bac078c437f01d141d3c075a02cea23d9183e05c8065f216485d3c17d8175c3315434201ad01b2e318f0e2ca75b03ae606ee023d223d90e081d5d03c621544e1041b60389418ba0ddc047a447b21c1008b8045e04872235840fc19f819fe0a4e0294856e162628f274371a1b910dca86e6434201a181a1e0689035101aa80d6206be036481b600d6a06de036a01aa465d032ea0bc504c642fe02adc0f12b0ea58c79d2b84ff22fdc28042eb8179c32c9078b21504185e058a458ba18b116fc063505eb818f40c4410fa43c121e05343006ee03c0214010e500744074701458139e064c45d3a29b93c1c0b2f525732b91961813c00f049c2d4322050084ab8257c095c078243c0222f80c820516047b256f827cc263912ae05ec04af812b80ab8078243c021e25117c0641028b0c3a92b3c13e663740f1659088c8a4639886ee0376837fc0e603298467f856e162628f274372a14281a1e06d4191f05e299352ca0c0bc48da6436a21a101a1e0dbe03728c4c90a1405080793a1e090cb48cb64637b13382eb2c0f864f622860acb32750793a14240a140782477ba257c25b211da08029807581f02a3c0ac88554103f3271428401e0912be65721dee99b545eb832d90dc48d16034c8476992a03c9d64b40ef7423b21a590d308699434201a241a2c0da6035281b882504178a191c659e63d6078942be8725525201b6f257d0cbf591b2c7100f12857d191f017891b4c8da7436a21a100d0c0d0f036c01ad40dca0c5e43172186420868672033a850085e7043e90c6a064103c12257c13ccaaf8131d0ef7423b21a590d3086840344836980d4a05e244c722f3812be10d021f5093f04a70299820ac8ef75898867f90e088696434ca1bb80d080d160cd2236980dc405e245e70257c17ae0782465b03c9d0c8243ea0bec3201449f8253814cc10565898867f90e0886964ce381bb80d080f274e2ca1ad18c7c1759638631cc437701bb41bfe073003a503adc0bccb1f04e1983c9d12ec06480280a44e832d4c76563c40f2758f381e2561d408f6423d21171632c15f4319604c642fd017f1818cc7100f12b199434201a880db0c76a11ec845c356f057d63350ef758e9211d90d2c99c703420c664793c1e2508ec99c70793a31fc607c32fa08f88660438203a381d7e10fd42ea21715841cc3a98ab433fc2b70b1314793a1b910a140686035a81b318d4cc4346234313e58d3233fc2b708f27437221b950a140686068781ad40d9806d402f1217d8634e30760f1931940cc1317258a48c5f10bec318742be8c6341e4eb199434201a880db01718098d0660435a0365c631c078c58c7871650ddc0e8e075f997183221c84854f316e865fa79753196066102632612cb8c41e2561d492e74bee85b580b90078c4793a323c627a902f0b3b05e246d321a100d7c317303c4ac3a92dac313f1e4f057d5cc5316d18ae01e250afa70fe60e8167a0a64050a0284073c51e4e8782431d032d91b7c8dbf434201a181b4c06b20365017893dfe13ca62ac0f27589fa15f836989aeb2285047c4bc185cf4614288f6423d21bb80e080e8e087ea1751123c049d121d050a028403c9d0f04863a0caa832d9098c8dbe44bb114782be1c9598970ef7835001a881b7c0cb6432d218e817ee05f80ca62c1cc4b343238821c15f0e6d4295c620656e225001b8e08ec86964697234bd0d30868403430343c0d120da6037181b280db406a502f1256e0098c85fa062ba6708317424fc129c0ef74cff21a591a5c8698434201a180d120da6036501a9581ec2f3861be078c585485f740a823101452b856e1610406e3494019fe986383c9d61600476077ba142860f686ca434301a8c0db2098e44af817a80f048c5e457f01e252f0630ea047b211e9116e772e6192100608f88e5e4398237580ddc07020747043f50ba885c62a8b30a902a08100561600476077bac208618e0f2742850c31560f686ca434301a8c0db2098e42f50317915fc07894b6b010b810bc207e0c703077196d050a183da1b290d0c06a3036c8263912be05ea03c123179617005800f1317830b9e823d9613e88b7037706aa00e94c1221a5c8698434301a240d9406a509408b17849f825381dee99fe4cd2234b90bd80bd7413b074a075bb0488747043f50ba88b7e02e4016290d9286ca434201a181b2e06d906178167118ae8ae718bd047c433021d210e948dd6037701d140e080ebf087ea17510b8c10fe121d0cff0adc23c9d0dc6850a034201b240b148b1745bf018d4885c44f0ac4415443906864438bf06d8277904ba081d06a2036481319131c897602f122f5c0bd81626197e866803bb03c782b1695ec23890400447ba32fd0a18050d03b60233811dc8696434c21a100d120683035a036980d4a050044ff2325c097459da2b6259d2080084580477a66910d2c895e22bd05d6581f07479197c856442b2a180817cc179a0c44096f3a3716860bad19a44263225d80bc48bd702f60b17901221864dcec22bc20741290477418303ff418303f446d4c55bc11f13550111c437701bb41bec0dff047b211e9356e300a4200a11f13ca0b0184c420127408c085d4441b01d190dd807220d470518823e21981121c87024381a37580dd8074503a1817510b4606780ba12d8a02bf300885372604cc904100508f8afa1079381f700ffc07fd03d803bd80fd00fde57eca8a345f142fdc048721c090e06870446eb01bb00ddc06fe037c038781c5e07630376811e911bc046e040fa10405fca84e65f4909ce08bfa10010cc08cd642e60223c579e861d5651046c023d2b96437f43fb95faa251602731d878200a11f15f562fb0048721c090e0687044383237580dd806ee037881bf80e6a0745071781bb40ec208f6423d21178103e883f02730bed40f8a9314429f015300c441b530ab506604c49a335935b8067a0ba91a9e437701cd81d1c1ad222391880023e224390e0c86f103b08be8c3f2c45fe09c81f960f8b0cff173722c385f142f9943d081f415f163e9a0800af904254012a41eae07ae07a721ea516ae636a5d8caf8d02732f7e83ef22d5c3f042d5d763411f139fa2ec7437f237fd1bac06ee038101cd81d1c111c578c890e8200a11f15e46090e438121c0d0e08870646eb01bb00ddc06f1037f039380e6a0745037e038bc0e4c0743037681d8411ec847a5763822f808bc2ec917658407c103e9dd9041f810a85e8885c405d3a1755525605d04537219c4143c1adc17a722d5c1dce078c5e6b08f743c481dc81f1e87be4d75818880888259e423e9841979c83f591f1e8649065fa198135d60658466b231bc0ce2a0f616ae0ee703c60bcd03e4c5f107bfc19810c4c2f2b066b216080ba897c4033d013847bfc7e580a48a92b033882e9d507c8b7e0288af0c824986a790ddc07360747044715d981e08450f0bc610b9a6b4e5d922ecb177fa64a10a2c06710f30a2df85e1c2f0c1f1f0b5703e4abc2018bc862e430c9e75865fa1b610db28684034301b8c0dd00669430ca2e0847babb8d16ae0f6e477381e30186c0c5e436c21b650db4868403430343c0d340d4e06ab01b0c090a843c026922699099084004f30a2df80ae0841622b10400447ba1e240ee407b5461b031790db086d9434201a180d340d5606bb81b0c090a843c04d32798516fc0570420b017b02a1c171142f41fb516ae1fda0fd88b570feb103a08032e8302730baec5d828fae5d532ebe478f06fa43f64ba405d2225371f1f0400465fa14e00a7207cd03f181f790ab09b53435f235fd0d808684068781a240dc606da037098c085670100508f8ae98048721c090e088dd6037701bf80dda08f6423d21178103e846e13f78fa6831306a790ddc073602c1111c94958a6e8c0e87f5929b1be9823e222f811ec86fe46ffa37580ddc0702039b04471121c9e6142e220d8865fa17800c60063103bc01e440fda8caf46df21b850d080689034181a940d8004004273075e8098c840e42128ab7865fab6545cc28630031881fb51fcca2710657a1b850d1206c0029e055c82002b969095004a903d083d5c44e6636a09ccb9621bacb72e08008cbf56e50b8e44a2c2e40429c014e40fc607de47dfa1f810ab09862035f21b0118bc8684034481b8c0dc20cb6432d2335cc71494c937d207ea43f6061883d767bee0c3279760cc0a28d1716044712fba06ee06ff823d908f49d5d4381237580e8a65c608008401423e2b72d1bac06fe07270399c0e7c0745047b211e9114e046c046f011b8121c8703438221c150dd806ee06ef81be01c3c0e2f039e01bb41cde071207330207d0b0a0410022e820d8083a2e00429c029d80fbc8fbf47c7216b8f784b73944d42dea42d703b9858368660444786051221805d64537278850c3a04e04270a132509a804c14302058150c06b74e1f1e87ea43b9018e835d6065843220b06d111e2dd20537217593c42861d031101ef909c084e14264a1350098286040b02a17442d2419813c428622088607be8df483e3d0fd894de5b7e11f208f887cd07d701f4144dc07d156d6ab6f008f486fe46eb01c080e122da8121d0401423e211b008dc090e438121c111bac06ee037f01bb411ec881f445381174f61494c93422053c032d2323c8b4410050bac846c02e6811e93b7c86fe46eb01cb01cdc0e770757816140b4a860216cba215c2ab424f9215ca292080088f7440b8103009060f1e03c881e251e2c85ae02731bfa8200223dd155e2cd9440b81030113c089f024183c780f220f27467f815f85a9409ce0d758b5d9597885815ae9078c5220ab95823e2b531436a228d16a9811e90dfc8dfe46ffa1c011bac06ec03770377c0dd40def038101c240e1c0710071701c681cee0762037a81c500e3a0722073f03a5c1d1c0731146f890e823e211b0121c870246eb01cf80e8ab06e0f18a441303b0401423e232fd0cc08b0e166821604139c1a1112d40b47d0ddc06ed06ff86a7811ec847a4487222f808bc0703438321e09103e86ec0378811b80858042a071781d8459d0078c43c0a19243f2c04e1432c2187418de0cd64317219c4f3b411f1197e8660437b01be40e080e16038881c540e300723073f83a381d7e07640487278210a5a2ce803c0a6b3c30600cd643388b3f411ec847a445f011b00f04878c43248196118dea0f60dfc8dfe4380237580dd80ddf037501c380e34072c0737039dc0e9006f2038e81ce81d2e075603988a37c0b0ca1921ffe06220222014680c5c86d8434201ab40d681d1b428022fdc0c920c8e02d91bba865fab2b90bc005e1066781de00ffc8cff02bf2cc9888e21bb80dda0dff0398023d958ca11ea139c228146df21b810dc28684068781a240d06069a068f81a942b30b2c60802911c4bee81bb80dfa0dff039701cc011ec847a561f1c8282002131909745b7e0802847c42eb219815868111c437701bb41bec06fd06ff8395c0e5c073003a5023d908f4846116328b111587c081f4230220fc11ac046e0216810a8121c856442b121c0d0e0a8706489822f7c0dd80ddf0378814b40a2c05e6471781c480ec21175066b217d809cc28e90338815f858dc8cff16018a4a858e8960c55ef2c020ddd2b1c10b54b1be421e1eda588c3dfe0fb807fd03e2ab16912deafa60c5c92ad3e4b0648025f05fd8200a11f108bc1a9e040fa2439085a070242b1237580b2267d60802847c56222b0f8103e88d60216810a8121c85624381a1c15226086ec06ef814b41c5e071208ba81f150c44096f3a432c3e58850dd63285040142eb2207d085a922a0802881e020e8601c0ac48aae4236023783aba99562fe50401423e22bdc0b02291f047b211e9114e0461160ca11b0451a046e048721c090e088dd6037701cf80e8a06ed040fa117960dc3ffc4b5016ca0cc08b8f3169047c43302a9d1554e899615ad8afc057f62bfc55fea37581c9c0a6e424e01488aa0433fc14ae07dc03fe81ec01dec07e82e032ba21f7f07f54ac5a91100db486492b471dce08f91e085793047c446b828f8936c10010a700a7603f023efd1f1c863a02d51eef850f014b40a2c04e6157f8ad8009f4af9e2b7095800dc704004200a11f10cc0abc9424e82358126e2ba546eb01ba80e1c0e2e03af01d88103e8cd642080aca10c3a2bca03fe83bd80fd01b8a0bb0810393c42844120770cff577d0401423e224390e04870346eb01bb00df406fc023022078238c11f10bac866042498127411ac093715d2a37580e1c0e2e03a401d780ec40cd643388aca10c3a062302f322f38574c0fbf07732ac095d12ba3839f01d14e9f419c55cd410010a720a7603f0216a80c92181d4ac1059e95ca21dd81dcea48f0d758725032d423dd197eab7805d3a79850e8a86ee06eb0387c1c5c07621594218740c5c86d8436ca1b690d080686068781a680dc606e8035208284090a866942e0ab61865fa2df8171e873e46eb01c381c5c07621594218740c5c86d8436ca1b690d080686068781a680dc606e80352082840cd28c6e26ef07dc47d321f4519fe05aa3d850401423e21981161c08be022f0ac91093a049c046b82358126e1e084d4f2a95d3086081f450f01bb816fc0dd74378233590e300764037601bc40ce20e1e074b013985650aaff030e8abdc080085d65594218740c4605e645e70abb1101c040802010ab000ffa04410f10a5d8481dc175909c2867c430184c18200a11f10bac8660448721c090e0687044383237580dd806ee0378839380e8a0e2f037681d280ec2081f441f87e5814dc9893450f0187419ac8671033d0188c174e85e645bf02f3855fe04e6157baaec8200212a00952095603d02653109e098940d4708f7465fa14300a1a07dc47d3233fc0c92062e4280244e436c4100155b48539053b03b7c0fd087e0467f819240c5c86d8436ca1a100d0c069a108e21a782b306ab2197eaacd43bb03bd91dce8ed7467f819240c5c9aeb032c21b6118de4b7a558007fd07f721f31371420ff508aa1a890aa20976064b81a101b5e17f619fe062e436c21b690d080d0f034d01ac00d680da6037181a900d9c06e0105081789197e8fff0d1c219a50b648c8f032c231bc09d2721208f88660554daa97c3c10090e438121c191bac06f1072701d84f35411f1551c849d0f042a98c174e874543a3237580dd806ea03910621028c411f10cc0890e438121c0d0e0a870646eb01bb01bbe06f1072701cf80e8a06f8071781d0c0e2407610264879a90cc0852d05c78959d2b582e9e197e89ce14498a3a452dc8a1e02968a95052642a5f14950a99119fe299b430a0a02c3dc41ff521cca5c9171e9884480c073e845f0a97153026a7a08f8890e4381237580e42a61e08f8849d0e0f1a9e823e2145853f4845e15188a92c121c9a9e43771e618200a17590e0487044382a37580ddc0ddf037a0385c0e260e5e039c83a7c0eaa06ed073781c48103e85860265010b44ffc056342c9a2f783214100508f8866042e8816445428090e438121c0d0e08870646eb01bb00ddc06f1072f03a9c0eb0076303768407c0ec2081f466b210b453fe0563433e244cc32a410050bac88d7046b06a79103e86ee03752375d0ea807640c94237580dd80e5e03ac0a7fc0cf886544301044cc2b1c17590c4c06254899818042b1c100508f885d643130a775171e873e473f239fd0e808dd6037601bb81bbe0702038801cb01cbe0df606f701c580ea4090e42650118134c208d6020e010754e24100508f885d643130a701093a08d60f30a2e9d0ddc074543a321bb40e5c073006eb01bb0103e8710038a01d40106c041c020e81328135c8c3742f1817b9426c100508f885d6433021898121c9def438121c0d0e08870546eb01bb00ddc0ddf037d01c4c0e8a0e9f037e038781c7e0e36038901181174e84ea026502078106c041c033c011c5135c8506461ba178c260411f1530c090e438121c0d1bac06ec039081cf80e8a074314c3890dd487c0b8f05d3a17410ce21bba4c259ae4845f0518823e2127452fe9a9e445f01bb80e46146252ee9884437521bb51bac06ee039f02e3cf30ca5c8174e8746437601c8828c42e3d0a30874143788724823e2697452cc0a6e4727237580e041e08121d047c4330214640938090e438121c0d0e0a870646eb01bb01bbe06f1037a01cf80e8a0e9f03a181c480ec204ca149582e9d16fc27ee14500a4c8171e88be066b219c451e22439467f89751527ea83e42888144c7b34a0f90c320c5e436c21b650d080686035801ad00dd006704637832b8cbc423dd197e8a17028701f711ece8cff50171d4c0cc108f7424201dd81dec8ee6476b23b9d491e0cff031106188317411f10dfc8dfe46ffa1c011bac06ec03770377c0dd40def038101c240e1c0710071701c681c7c072c0737039dc0e900ea6075781d780ec406f2037a81c300e28071d039101ce81cfc0e9703a801d580e500e8e039882439092628df02c30273851de78221dec8cff41af0a1e02968a17d510628931473a1ec119fe94d211eea8a3424201dd81dec8cff141c0a168c94410050cc0846c02e682e9d171e9e084c40033593a06a8b94c180207d08bc0a8f146386cad087c851604d38a320518aa8bb3b690ca63b2f11330553056382eb219810bcc9b2b44b38269c09aa05f542af02d3d09820cef137f040142eb213280890881e0ec1a2a9c087a06520653016950bcc89d6058f02c7c0b1c056342f8017b809f009ae0a310a3f194f058604e70a26942fc32fd0c2607fd43dc233fc10ec7ed6510628930f04228780a5a289147d7282483f4233fd183c23dd197ea87f4308818480f84862c4866011101b6e84854acc03458087460e20a421acf0c180a190537410050bac866053f8228780a5a282414308a1790ba20b8f466b2a19111ac1830049f2132848728857028b09ff80ac684ea08998a0c80bcc8bde0b2d0401440fa117942bc33fc50ba0b8f0d678ba783302a0e019ac9e61433882df942642a3c0b2ca85003212145809e8043e107d05d642f182f78155c158e0baca83e430c831790db086d9434201a180dd00670431a8659d0b2c85f6450d0cbf4334a1b8d35c48684036c1ae48200a22f808bc04ea040fa2358080286260c94263813cc285ce04470215c10ac059102b1a1414226606543b130401447ba32fd0a18050e03ee23e9919fe1a1113fc01f4550160f674c942a0290b9c045e040fa2358127c887e0447058301eee91e30c5d08763f710401428b064a10b9c2801454789ff9103e983009950596431a8192432c41898151e0a8e021e830dc096c26ba0b54065a465b2323c0c741a2603e3214587b3c620053746844c0ec7e55300810f611ee847c465fa1218121e263a433f033f819fe0a4e02948295814ae057c133329f401e4e07dc03ff01ff41dec06694371a37390d080d16034701a75361c999d4d6026c2136889d7c4ed627c313e289f050ef027410fdb0ecf13a08f4e876f89d043ef423dd08f885d6465fa9e1c1f1e87d003b9019a50dc686e546e721a101a1e0d16035101ac41a1c06d4034e812154f44863513a5023d9116c045c024701fa940fe063d4f2d047c42eb29e501faca28d136c2229c116c048e04f3a81fc12be05e642fb05e28200217284f1aa78e0207210504c7411a13c44100113ce895e023481039088a9b86080088f7465fa3ffc4e8288660433810d4090804800334a1b8d0dc886e5434201a181a1e06c2036301b480da8276e02bd215e50a982e5e187c0c4f087605e282002205c081807910821a1e090dc686e543420343c0d6206d44eaf08b7047b21bf91bfe8dd6037701d780e6c9cee08f885d64cb0267710c6a0bd702f1217d80bcca74a047b222d8091c81fe0dfc8dff4380a37580ddc06f103af03a380eba9cc64dd4272c047b237fd0ddc07364a59066045172126827921ac50d648684034301a0c1b4c06a34c7f0660504d819754d24214c19ad08f7423e21759197e88a7045b022dc123c045c0247081fc0bcc85f6137b09c410a1a07a103e681f190fa28fa6508889c510c7a60a609e486b24343035f8b1fc32fd4dec06694371a1b950d080d0f035101ac41a1c06d41380a9be90c6a24a021f507a007c701f250f90a11e02f1229f8d244100113ce84a8135b263f865fa18c00c640c6607cba3f99422604f246b3a34581b2c053c162f047c42eb28a344db088b6045b8123840fe20940bcd08f7465fa19a50dc88dce4343034581a7e069d36590660447b237fd0ddc07360747062dd093423dd197e86110309019a00eec0f1e031621b611b6e8684068b01a680d221601090b047c433021d210e92a1b506eb01bb00dfc0e4e03a281d0c3aa023da08008538029c81f344204208b0fc10581134ea1d210e92874a474b237580dd806ee037881bf81c9c073e03a281d0c0e0806f0047b2756823d49a390dfc8dff4ea5237580ddc075e039403a384d24228e14dd047c4330212442b482e9e08f885d6447b211e9116c091e022e0123840fe05e64307099f11bac072a072f01d68152c1fef0cbd0401433021ba80e0407420eae8207d0858042d133702e9d0ba0867a033c201e83a323a390dd806ee072b01cc0152c158e3c8883be1ffe07f903fd01dd40f1c0f5603ea81f881fec95b84371a1b950d080d0f0351034380da82653131f87ca845b828b811ec86fe46ff237fd0e028dd6037601bb80de2071a0737039dc0e90075e038e81ca00eba1fe114dd20ff4263225dc131c895f0bc5047c4330294a9143c052d024701244145c0a2f048f879a411ec86fe46ff237fd0e00870146eb01bb00ddc0ddf0378837bc1c5c0732073701d080e90075e03b101cd00e740756039b03a380e62075d066b219c44aee8aaf04e7015f80cc08fff12fc097a50faaa60745d3a19e0ea543ffc0f4207cd03eaa3eb80fb887c64c5b816181f4ca5a10d0881f450c7405aa196d066047ff81fe90f7298b705d3a16180fec86780ea5030d84b4207fe47f3216a8d10432fd0cc0a5c24c5b82e9d0b0c05c8033c019e84ace1d4a11838974c4b42253412eb218440c2610360f8525d45220a43e92e6a5c68200223dd086a076a476b230d881b43c9d0f18878043c0a1e0935d6166e340b2439529b83dd9486a3d9a1ffe07f907ab01f881ede87ca47ff8159835d6258207fb27c314b4c8b2f12d4016c9197e8c36062f21b610db28684034301b8c0dd01dda0cd306cd4d7486ce87ff816180fe885aa03f8216510b2a8a8e0c850400447ba32fd217010cc0311012150c5c851c022301b611b6c8684034481ab40d8a06e306bb026f90cd2852c4637812540cb08af645fb81664084a154a0bac86260ea5219340bcc90c6060f032f917cc0ae602c1856587ff89599316e077503c701f541ede8fd7427282bf81ffe2246447ba959d0c3a1f5d0c5d1acd08030fff02c3094e00ff207fa07ab01f540fc407f447b7a3f5d09ca0afe02eb23ffc4a988b5702d483fd90fe08595463f817990c9a065e45cf113387ff894f01fec85d645cf015304a808595463f817992266064d0cbd0fff0d2887f085f302f7c65f46ee9175c1bef430d1e5d92961e448d089f0c878f06fe8793c100109508c860f520fd647d301fd80f186fa634da175a0c4c0ace0b0520f150f408efc4866a50e128b211700b8a08f64bfa21bf91bfc8dd60376039b81c1e0e56039d01d580b0c6b2a4a240fee47eb216b87efc943c1fbc85a91fcf0b57300724a4122089110491e2504526281ea40fc00fa603fb250083ee01ff80f6007e802bf0273808f8a4f4448f023d90dfc8dff46eb01bb80ebc07284953047c42eb219810c4c24cb42c089344493e0a6e47272393d0e50872946eb01bb00ddc06f106fb81c080e200e2e03a101c500ea00dff07478764811ec847a45d3a11c5091a05d0433d0624d22f419810ebc9ded46eb039380e8a752e3cae05d5453721d151bac075e493f05aa03d401f441f7e0fe604e7015f808f8a4b3448f023d90dfc8dff46eb01bb80ebc0728122e0a6e8ec0a1bb81bfe08f6445b81f210c9224a8463786bac32c4927c537432fd3d028c8f03231b19822e0171411ec8dff43771d818200a11f148b808f6423d222d8116e091e022e0123448822444123688241085a248c477b23b990b543b9e0cc0910c490f056442b122f7c54b491ad0bac862602c0843f50baa86ee03a2a1d190e1a073006eb01bb00ac88562438801cc80e28073403a802f7c0994056602b9212d809ac18720cc0852019ad05d643302189819ac8cf705d3a1d150e8c8dd6037601c400e280750026505fdd21f411f10cc086fe46ff237fd3cb88dd6037601bb80b020710038a01d4019ac9d81429102df8092005c5026507e5441ae2441121f21ff50fea85aa0fe30f27478b216a83c6490dd487285aa07bfa90d47b741f15486a1eea0f6c8f7e4222043311b94100511ee847c42eb219811ffe07f903fd01dd40f1c0f5603ea81f881fec87f445ab816a81fae87f0422e023d90dfc8dfe46ffa37580dd806ee037501c401cdc075e037901c500e74075003ab01ca00b0c0a6e428c88f040af823f2040fa1040151e04e602ca2165909200635041f2335917ce0522032121f0513ae10cc098a21924090a84bc0e82a44ec32c420fc139c08f7423e232fd1ffe06491015219c40a4407c142650433026288485423488f3109201f9507b7a30d810ee0c5e436c21b650d080686035801ad00dc60d560281214010cd29011425e813a50c44674e0b2885954547018d40c84865844eb836f90d0806b0035a197882a202e382ca43ffc165e21b5114688b7d08dc08de11c1829b90a3223ab03fc81fe81eac07d503f103fd9456e84e602be2394833028add116c08f646ff237fd0dd806ee070781ce81d1c230651cda171419ac867946bf0401424922e9d106e05a302d0016511afc3ffc116c08f6437f237580e4a1f9603e0a14910ce22306455788e140b648b0e46fd06cd4ff306ce8394289850ddc08b606ff88f687ff88add116c08f6437f237580e4a0e6e073b8161446e21f960f83159846c305d64330213640a488671033c833dc0b488aa602f322f3835d623174e8fa31b80c901962186c087645c318af42c082bdc451085221133a8d31139c2307020801778177e0776078f02ebc176c158b43e124ab4b4cc11f10bac867102910899d139c08b6047b21bf91bfc8dff46eb01bb00ddc07100737039dc0de4071403a80760509940b7e024807e542bbca0d70553015740bcc883e45e70255c460e23271191a5f383e1c23dd197e8a1702871f6e820028c810952623e4612a317422208c644634a3143c1317910f6d0f27518a0f16865fa19a5256863e618dc0619062f21b610db28684034303538256086e80876898f83c085e443d944c483de411f1451085221133a22d811ec86fe46ff237fd1bac06ec037701c400e28075002650891d3cb89d81457b82df8092005c502e307e5444dc226a113888b3109c820d708bfa89cc44ea181403c4858ac3dac582c44b431bc338411e90dfc8dff46eb01bb81cdc0e7703a101ca014dc85191164a8a3845108660467b876050b4c85c50b0b0f7e43df216b83e2c3ffc0ff207fa03ba81e381eac07d503f103fd945740fd747ff88a210a44223d0f830aaf114708ad844ce8a220cc08410115802d3d19ee2e7e2b30225a080085d6465fa19811ffe0aa602f322f38405486710291033dc0f8285a6427201615161c05b24366a367d0d080d16034181a680dc6169943710103920b486694324012f40cb08c6f3a0b1ff20cc1075e4e8d2375808dc06fe08f506605142987c854705e690580660865fa32383a6819a6197e863003188658864706588200232fd0a72053a03e681f8c0fcc19f115df0fbf42d707de83d4216b87a741ff91fcc85ae0fdb07dc43e8a16b83e841504dcf41ff50fd885ae0fe305d643302885c0cf205e645e7225e8200a3939204a1ca208028660511e011e90dfc8dff46eb01bb80dd40e6e073b81ca01d1c081f45372148819ee05a645a7a1615154e224742e28ba787ff81fe40ff4077503c703d580faa07e203e0a3f5d09c845520802847c47ff811b8103e86ea4e7e83758440486fe072701d140b4408f64537222dc123c052205d381f050ff207fa07ab01f540fc40ff643f821f2909c8063a0311015f835d6062e432c21b610c90451e0802847c47ff8194843ee220242aa82a98103e86ea46eb01bf80e8a08f6423d224780b440ba707fb21fc10b5c3f5e0802866050de237580dfc0e4e023d229b908dc0cf710e5081f8200a198108b81cfd047b2207d0dfc8dff4237015541bac06ee073b81ca022122d3e080285d6433023ffc426207f903fd01dd40f1c0f5603ea81f8809cc214210d6286d4438620a84327019790cba8bde02f3276b417fe0a6e467b88728103e846e384f0dd746ef273f40dd80ddf039e01ce0aee410050eb4875d46eb01bc40dd40701204304014375039b81cee081f42c2811b85a741d210e948e9646eb01bb80de206fe038201bc0ebbc3ffc0fe8a0a84200a11f10bac866047ff885d90eb48eb6475ba1d710eba8dd6037601bb81bbe06f1037501c400e900714039401cc40e02081f4537223d908f4883f0216010b40cf20522067b01170091a07c1426501fc10afc131442d4843301fae9598100f01799183c056342fa013582db63dbe1ffe216f43268851d0cbc860e057f0fd78200a17590cc08fff10a6023d908f488b7022e01fc10b520fd750ab230780cbc8cbe433c8327817cc0a6e504821ca1085a06ee0398056382eb219810bcc874846eb039380eaa0a6e4321819e432ec19811bfe9d734377019e488ac17590bc6064d0ed687fb8537422d811ec86fe46ffa37580ddc075e0394029b90cc08fff1015219e40a441d4a03e0a45507ebc198141dea0ce445b023d90dfc8dff46eb01bb80ebc0736106e8cd684172345d0d188684034301a681a3c7cb20f9285a90f9108f7434d0365c090a85ca167f0485451b05008b80a8210bd9c3f990b521fda0fa285a91f4d04004b8b85ed420741fd50b521fc61bac07350b0504004207283fc2b0e0f9707cb05e283ef23efd0b521f820800840e44af098e83c4a3c590b521e3211ee8cbf4242a14340f9a0fae03e32821027847f2141d4815a3cae206e4537222d83cb823da419c88b6047b21bf91bfe8dd6037701d780e5007360537279714054a07c4326876053a9405c6031305828200223dd10cc04350fda876a82eb219400cbc8600141f047c503f882a140f8864d0ed6878fd14dc88b702900148811ec86fe46ff237fd1bac06ec037701c400e34070c038a01c740ea01d81426502758092005c60fca96c282370746866b41a380d44098e44af042b1094258064126826a0db086da43420343c0d3406a40acc0131909745bba0b92775e0d0c06ca162f10f60bad0660500ca335908b8075e4e1208f6864f9e3f8330222dc30f623da0802881f4944047183100cee834206c9865fa1561348e86be4da9a19d096f461ec3304100112be095e20570bbe0c3687ec82eb2178c4018847c4330277d90cf20678053721ca10e5286ee0378837fc1d1e08f6448f0ba78200a11f10bac86604f2b8600414dc881f4f2e023d908f488b7048f0117008da046e087ea1bb81d5c07590c0aa178c38b286790cab040147ff81fe40ff4077503c703d580faa07e20273080a414dc8e4e4727a1ca11bac06ec037701ba81c5c075e03ab037fc11ec847a445b022dc08b80461040fa2bfc0bac866047ff880a9302a85e305e7071653b920cef0c4981f050a34808219ac19823ff888b6045b811700afc8086197e8d0e4dae9b8a9007a01984b785ab0281418380cbc860543ad237583a6c17590cc08cd6500621d791d7e85e306eb01bb80eaa60561ffe052208a887c18200a198119ac875e475f23afd1bac06ec037701bf80eb006ed080f8716508f49c820cab066047ff823d90dfc8dd603af07fc515fc0fd74ea5219e466b419813fdc335a0c04158e1ffe0671029101f0512de04c6435121a910d080d0f06d301b8c0db4422e11ee85d6433023ffc13ae1fca43200190419ac85e642c2833dc0a44067903e0a197921980bff0242a16900fe8896f0234969f84f7a56d04eb47c0811ec86fe46ff237fd1bac06ec037701c400ebc0e0f038a01d400e500a6e428c9fb2861b031792994134a186c0c5e4f980adf820027ea9095004a903d083d5c0f5c18da0f610fff0fa827e4c0ff207fa03c701f540fc404e602be019813e400cd647ff819c40a441bba43e0a1920097a5f62221819820bac86262fef1e5c457b81398fc5c198119ac8522026507d083d947e1d0f9a07e303f31f3c865fa7dd90c600ccf03bc01e4434408cb6430b036f90dc08684068781a681a3e0c360f9787b98fba1f628b1b8c5e847ba32fd142e050e07d707db4ec0c63e87b3c19810b8c0cd642910684409940cb6432d219203e841a261ecf08f74faaa1dd81e3c158b436c236dd0d080d16034d01a44090a95982c030660466b219c437748bae3d910fff079381f700ffc07fd07fb23bd83cb88af704e702b383c349e740ec0a11f10bac8626024807cad2fea135a0cc09d8142e2833591f7e86710d0d21858186c1f2b0f690c5e456f24af036cc7cac092484360acc044c823e2198109200cd644d7a1488265432fd1b4c06e30374848882f143ffc0ff207fa03ea81f88139c1f0c46df21b810d080d0f06d301b6818bc862e4617819811ffe1081088607c1865b219690c7277261b7c86e043420343c0d3406ba0acc052c8453822dc08b87bea0a22121942b5015a42c6c6240f2ec10013d6e9ed00f69a7b683dda1ecc429c029d81f7e863a065b244f058bc32fd0c600632063303f99196c8dbf437021a181a1e06b2036501b6809e48b17458b2293c0ad00ad618bd07f1431d032d90dc08d0f036d02738ac5c3e5c1f2c0f8e3d99040042540255831661ea20af81ec20f63813983b92726609cc1ec4431c9bcf83e4218e0de7c23dd197e8a17028681f450f8c863a33b11be903f523f5930c440f21e4e07dc03ff01ff40f600ef603f401f311fce857e02730100111ee9e88431e830bc0a821e8e4dce831790db086d9434201a180d3406c506c781b281b5c048542c6a2c5d0bda8b7f02c221668166c04b20f3a82bd9088a103a185e1e81462f214443d04776a0d0c1ba23b921e814288818643bb48c5e481706e8847ba32fd3cea062e436c21a100d3406e30374812153be019a625bc1b62365c32fe0cc088f6437f237fd1bac06ee038801d780e5004ca48860a6e823e21238145e08f64264a1bf91bac1c42302679060cc08e8e075f843f85d3c6d30e4ac19810dfc904c46eb033dcadfc11f10e508729437701bc41bfe0e8f34a704014f2204471355006ee06fb037fc3c5888f64eea02078356e118208f8848e024897f4823e244c0487411f13c6486ee0ec0a24780b8a08f646ff21c050dd806f103ab01d74d09437fc1d5c0eb7047b2766032ec17305d3c10050bac86ed06ff83ab81d6e1c59440fa23d90cba85e33aeb0400431726e280db4840e4687812e889b423dd0f748c360b058317910ec06d8434201a68090a959802218896823e21ca01d1c0a6e424f0ba78bc887ba823e2441c3bf286ee06ff86a7808f4849c05372393d0e5286ec0378839f81d1e74fa0cc08728075f9922823e271653ae606ee047b22478ec0c1478eedc198119ac875e4ed88ebe823e21d691d6e875d46eb01bb80de206ea038101d081d1c0701047b211e9123c1d5d2bc50b9619dd063c33c10401421604718317233b92b6c1b6208f888f6427a819750eb48dd6037501c083108243a08029dc808f91d343b11046c0237024390e04870446eb01bb80dfc06ed0b42081f823e211e90dfc8dd60381039b81cee090e42c2817342d3417340b4c8b1e174f0dd6037601d140e86578a0802847c47272393d0e508dd6037601bb80dd4070203ab037fc1d6e08f6423d219753aea081f446b02439116e045c0c87047a437f237580e340e3e25d108f64ec7047a8c42022dc487411f13aca407e0a2c27ba090a8a36202b062532851d853b0d1be91fbd1c963af705f805fb9d2182e602a9c5a7c19810e500e8e075f829b922102e9e3ac8742a0800855c420b098e847b2757423d4117808ba190e0bac86fe4380a37580de2074803ae9c5682eb21ba90de08dd6037881d681d2c715a11ae742e197e9d23064b819a50bc486190ace0da68200a11f108dc74360802847c4330274b50b021d45040fa235808dc090e448f01238174e8a6e467b85d088848ba78380a74f50de2060e03ae865e823e223d908f4845e045b02439093a0b8f174f05d6437f21c051bac06f103a401d740bcc8c1e0cbd06e34372a1a101a1e06d8036a06178317411f12f0672060bac86ea4378237580de2075a074b05a1832f432580c94742a0c5c91370db51c52197f0eb70e2ca183832f414684df4100508f8875e475fa1d851bac06ee037881bf80dda0706047b211e9103e846c045b090e865fa17893a008da6433918f88467828d8b4ec11f10e04154521af05e2432624b686d3c11f10dd486ed46eb01bb80dfc0704047b211e908b8046c121d04380add0400447ba3ffc089c089e044f811400efc078d03c723c7c0f240404047f870fc0f129caa0e4e273690a140f274e4aa1920e5643bdd39949cce42fc02fdc0c5c86d8436d21a101a1e06b406979c6082f1236990d08069608ed1cac0793a14240f049cbd02f1236991b4e8684034301a580d6a1c140a010cbf44bb014050d6886b5434201a180d2c06b1036c01b9033fc8c5e4317214a00c3c11b509e51c100946865a85bb016d80b700f2743c623c59392a9b4c4e4a061880cb48c5e46dfa44e0e1b472490d041c981e4f1aeb0cb51aeb032d21920381a32fe191e064637751c4a031721b610db48684068781ad00d8a06d106d3034bc0bc485f60e3f025d8280c15442cf411b840fc23d921fa891e2239064405fb02fdc38c0864a064b83ffc0f188b97057b221f8088807814e36a1bb838b206481e4f047c433021c101c2c0728074703afc19ac852202e6042b814dc98b7121d1c1413fd0c8f02ce23c9d0b901c59487f85d482eb21d281d6e05e6432f22f7832ec37583a4417891b4c86d443420343c0db006e534c704a4112d1c45062f21b610d080da62d9706200e2021b951a1e06d42d97141d197f1c3002f1236990da88684068781b600dca1b8d18bd0cbf43370335c58b414281dee89762b031c1d02a6958384bb05fd8320822f80cba88f643aea1bc4380c2d3d08f48e7746eb06fe8237011b0315e243a192e167a094811d221fe2e9e197e8619061f018b90db08684035a01b8c382619a60a4c67fa146e064a04bb0503865fa632c38161bba43309b4b865fa6d313228061a066b832d91b7e86e043430343c0d4206b2036d013c80c5c896602fd04c48dfb86ee935d664b2175c1b4c430c831790db48d0f03700192032d431790db48d0f03700196917ec560e080088f74ddc2219810ce043503bb03bd919fe1bce45d706f4818bc86d9436d21a181a1e06c30370032fd36988cb643360adf865fa6d3119ae1aeb196d1bc1062f21b610db48684068781b140dc00cbf4ddd219690ce40ce60af50c2f02f1236990d0806d8031726454cf846cfcda441b94334c1001197e9b874308818480c5886d8436d21a101a1e068306bf81571156e854e2b7304004acc06159082611320dc686e543420343c0d7c06d8036a1637831c05ed8341a34390d080d0f036c05c8462f41b940daa6af60d7c8d7f4da9a1a101a1e0da6037181b68d5ec18b9197e861933e306834db20d0e8b65862c8db806ddc36fe15b8062f2560d0db0854d228f06e34372a1a101a1e06be036a02add0a9a178a35c695b84371a1a100d7c053d0ab905402b5b1b5b36d50c2e02f4817a00ab89b3736a7061906178178936c00da6436a21a101a1e06d803729b4d865fa17890da88d0f037299f1865fa6d550c3c05f9055ba507c35f46d4c0a9a2ade0d7c8d7f43420343c0dc606da0adc062e89081a2182f1267c031f0369a197e86694c8aa1a101b4c196702f1232d9228841020dc686e543420343c0db00dbe036a047b062f432fd0d7c86c0434201a240dc606e10334a19c8657c30f80c406c66126c1216080285d6447b21bf91bfc8dff46eb01bb00ddc06ea03a401bc80e440728040fa179914dc915b107d1ae20cd31af34d89a1a100d341598361f06be036c0645420606886197e8da60d80015711afe86c0468781a240db406e1031721969196c867202fc1967820024a40082605e242262347d0d228d0f068b035fc1b6e0ab742fc862e865fa617430ac0cb6462f218b919ae05e833e10dbe437021a101a1e0da6037181b68d5f430f8317414f495f41b8d0dca8684068781b600da8448a080285d6433021898103e9893430a833590cf46b420c4c6b420c4c1acf0d670ba782e7192882e205828270226fd10ac223e080285d642caa165117cc1ac10249220dc0ae21526145c190a0bc4861e0c5d062e465fa1880187c0669482005e284bb05e2823e26a78121c87024383237580de2074503b0817553556175208741232349619820b8805480b29047c43ad26a5c88ec17590cc08cbe432ea2ff80c6806780cab04014376837fc08f488f6446b1037821d044c823e23add0eba86ee037883a380e0205d4424e847a8200a11f10bac8660488e21bb81bec0dff070f83ab81d6e1816023d223d911ac049d046b824dc08c085d4420e01d150e8c8dd6037601c401c5c075e038a03359135c84ca4d35019750cbc8bde0c8706604326833bc098213860800853934a315b80c480669832a865d8200a20d808c085c4087b047c4389a1c511bac06ec0381037f81c9e090e4c04047a881388f6887f8dff829e069210ab08cfe06bfa4478d1d4164819ac86780cbb054c347708f7465fa15610d7c8684034d0365c0dc604854334a11a4192c2cfa3472628e3120628e2c081562197e86d8436d21a101a1e06e30370019a5196c865a4637868a50a2c07b40d138f6e87c701f25191e659e186c18f7462f22f5c228e1b6233e018ba197e8630031881ff90cb28cff251b0cff0c258c5e8200223dd134c84d0443304c888c105e28321865d86df21b810d080d0f06d301b6818bc862e461796cb8467050287dfa16e03ef46800196c865a431c91438cfe8fd68304830382f1465f877bc65100b703f7e0990134a080092ac4477263d5115c56d60e8a1756227214020d0806e303100669865fa67980cd286e34372a1a101a1e0dbe036a0617832d432fd0c3c067202f12675032d4257820742dfc338432fd1b4c06e332af0400447ba1138113e13ca196c989509e5074846eb0e9e889d8da6820021a0c1a9c06ad06d301789096404b102072263caca423dd092848820d3291ce468b017e00dc4196a0ad405690b150cbf434b234bd0d3286840687834581b4c06da03710652c32d432fd32b69983476f83c380fc619a34295047110d34869d4342034581b7c0dce032d23238cbb45a404c7413983340196e196d08f7465fa6610330a196e032d213f409fc198c0334a1b8d0d08069606b701ae00db004754296212242d921456197e8cd70336814b11aec868906db16c88647196f8caa90168cbb832d90dc286890352997a8200223dd089c089e08eb04e6202d061809a304e90a0104e632e9066942be191584bb06590094865c22b54175232d6065a4370a1a240d4a405a09fc0c8e0cb3a1a10c78432fd1b4c06e3326f158b436d2343c0d48405a080088f742270227c278418e4c4bc636909cc04c4488f958b8c9b066988688702865fa1a890d4a8684034481b8c0dc20cb64c9f865a827304c483390191423d6315e197e8cd7031b0617862bc16d40b6c1faa0cc0875e03b118e3863798b8865fa34dd0d3a8d0f068b01b501b9c118d0bc50cb6432d218e40c8a178a0d0806860c95a1ac80a20045509e10c8e0cb508f7434d01ad0c88c56e8330438d80e4004ea0a0d0dd607270a6e866b2148c53744474727432fd0d34869d4342034580db00dbe06e7047f43174229c477c636465fc32fd19bc066d251d1733090b0cbf4673819d40cb491440c5d0498033a987a8339062e847ba32fd0d1c06b8036c0225d0898852c4317212600cea438e197e86ad0371988a861b18f78371a4ab4317431792994134211ee8dbe495621a1008aa5b1a0d2c23ba0d08068e112f0cbf434d21a750d080d1606df03738196c865a463718e2833e0cd68323066983430d2e833021bf91bac070903af043f849f41398c6ac1b601b7c0c5e466b8cb682be18cc823e21ba90dda8dd603770393821fa849114dd04c4465fa1a890d4886a543420343c0d1206e3036d01b840c5c8c5e465b219690ce446d6197e86b40371827fd191c19a608f886604248856a85d3c229c116e18980f41052214dd0401433022dbc2fba081f445b023d90dfc904c46eb01730adfc1a18351c32fd0a980558435f235fd0d080d0f037181b680cd286200c5d063a065b227991b7e86860d6504014216010a8270c186462f43cfd15fe62260d081ac618de051109e318850cd3104d436d2343c0d4813120c42430e0802847a447b2235880a411f10cc0849c0291811e92b801bfa11ee8cbf430d019a50dc68dce4342034580d54069d0242a10e40a24267e197e866803bb03c782b1687f1436d261591a1e0a7f06bf855c836d2612d1a1e06462b4505f80bc5040046df21b810dc28684068781a24c12c10010db086da46dba1a101a1e0d16034181a681afe069130430cbf436c21b690d080d0f037181b80228419a6306e10062b30225e11ee93144866018b9090a959806dba21b81a2c0691112d0ebe475fa1bb00ddc070a03768207d11ac088e127d181c032d232d9191e063802f1236990d0806be2c7f0683034d0347c0d80040e4acc02add0844225e0c92196a1b7c86e1434201a241b4c06c02c3d10c6032190fa82d7160f823e244710ddc0dff023d21274093805d4453723a3d0de21ca6093829ba0bac856245ff85658bf5040183f5216a87eb411f10dd486ed46eb01bb80dfc07450382023d92d6e175609ac89af42f90c37847b244d087ec100516ee08f6423d21751083a047142d10562841b0107026b419810e04870346eb01bb01c9c07450393029b90ba88cf70a4906604376a4b9d0ddc05cc2b75065a46df21a100d6006b4027489ff8200214e00a7216cf0fbd0cbf4318018c40ffc8cff03060146812de0658489d16c5860b91518b5609fe847ba32fd142e07dc467f852c8200a17590cc0862602de05b042f64207e228c59c62db684ad0b9615988b42211740dfc8dfe46ffa1c0520988dd6037601bb80de20def0388038b80e34074803af01c740e32072803ae8132413ac15a644f7a29b90c8004e8466b217990cf40600044784e2843b030d82f1484ad0b6da263914ae44820800976102262295c18bc86d84baf06da837f237fd0e028dd6037701bc40e90075e074701d74b45410010c1a16db0bb081131112e84390bb321a100d4404c6425d010392e4a86854231828d80d0c06b50a010400447ba1a0c0d341612081d040043472347d0d080d0f034181a90b4b458688a8c10010d060da60207259c408801158489e8897843b030d826941a391a3e869143420343c1a2c0da6037181a901b6e15b80b38826392c16862e4263217a80bf4178a1cbc87304398a37580ddc0ddf03a401d781d1c075c2d150463051b09fe8306855a82c007de82072110444bc21d826941a691a6e8684068781a880da81671131d04004207242b12d281a0e0dca56e20d1c8690434201a240dc60d760adc052c848b052c82fd062e8341a34390d1486840687834580d4406d8037281b54131c95b802f1217a862f410011b4c86d54342034580d1c068a0b20044c820025bc808988438020721a0d1a1c868a43420343c1a2c06d8037281b542b70448a0d1c960b4342030bc8a9c1001197e8bbe0308818480c5886d8436d236dd0d080d0f068b01a0c0d480691020722639082411320c2418b2095a086f0afb898e82632447c316417590de096b64378830780c1c0e960bcd060d02c00444c2ad412b8268430f82f1419c8280430d80af8317a2d5c5b160d341216197e8631063309ff825a84f682de011f10dd486ed46eb01bb80dfc0704087ea23d9123c243a0dd486ed4973a37580ddc075a075f95a6830687898ac006b4830687ec835a21ad50d08068603510369c2ce2131a0d068d0e43420343c0d2c0d37244704c6494181ac00d6804e913fd08e60a011682080111e10d4506ee21f5040e425d04c68342010e4aefc44f435241094207423bd2b601a96080084a802550585c79f4175916ec05d44ad321838183c179a0b78045d11ed06830ac9840e834d234dd0d080d0f035103438098c8400425c842340bc49587081d08ee4477a1190ad7c1820ae4c34580daa178a197e8da6436a21a101a1e06d80372840f829c4439e095a103a197e86110309062d834d01a602b6423ba080088f7429c014e414ec0edf078701f340f3087de43f0212900ab286be46bfa1a101a1e069a06cb8347c090a88974232012642ce41a59228c586a089891404220964082f40c5e821c040e820021571156e961e453f82a7c815435fc1b6e055c455ba18b90bd205f90bc5060d08660433c0c5892c620ff11514b00161a847ba32fd219804854828a1a390d22960b4342034580c3406e306db90e482ae22add14fc0a9e0bc5060a060785e28af586ad861b021d8089884d14af98d1e843f8485843b0129022643c581dcc11511efd06221eef068e4348a1a101a2c06e306db95c282b30ae68adc2484435f41a1034d4110c44bc36990da886d543420343c1a2c068e069b81a2883fc1a91227a11320bcc91330cbd06861aad04c64334a484435143bdd0f0084a42baf12ad0d3506840d1d05d64330232780ca00cd642f323afd0ddc1d2a0ba02e9e0cc095bb0ddb068e089905c502e8816142d24160919ac953c0e6b15ab21fb0c36043b011310d1c86914342034581b4c06e306db856e00c5a8c5e45f7030582f143d9d0948571608861216186c0876096b05708adc0c5e83770ebf86eb01d7866b442306ff416f016ec1e6a0ddc0ebf19ad053e081d0cbf433f1082834206e98231040e832ea14104f7c1190242c1158477c1a2434c41198115e42b20a9c103a0cf417420ddc1cc20b98335a186c317a186c06da18bd0660432f219e066b4343c0dc0196a0dc689a6434206aa83752375838e44ab462f426991a1e355e116e44d611ee84a3025084858826047a8ac604008200232fd0d5a0da602f1242040c28127c09bd0cbf43088184862bc18e058bc12c04c741b69228211da0b8a243a224a317a205e36fa250c11da0d0806a2098d0400447ba32fd2a6885260294054ec2aaa881604330219c086807760201855952ad68bae02f4030b8970432fd2560868406df032d919ae4ada2ab012b0434201a800d4406aa036c036f809a40c57465b24ad118de4e06175c4aea0baa90d219ad11c4434d21a750d080d16036c036f81b9c0cb6465fa4b850c220cd70334a15f081f417510b9a243a08f88660451f81480121c8cd6438321bc43b0c37583af41001095204aa0767847110c4410dc1a6d04004a9721014101e05da02ee9451865fa54142a20151b0a7fa18480c280baf05db0315d291286d8436d21a101a1e0d2f0477223bd08a851c2080088f74433810d00eec0403040704c2c28a28c3f08a292438200223dd197e86110a7fa219c08680403040704c2c24925146080085380203010200bb205dc274f040048e8023b911de94de422a04c2c29128c3f091b8103908460424021004a310c8a14e14a7521a100d5a14e609bb0cbf46df032d919ae4ca6197e8d4e03718263d0c3419a618ae86da468791588200232fd294e94c80a6484ecc24f606694a34a18d827588411020a051d41a9c0da604c7a4204134c8c5748170d568a3e88f7865fa4b1029788cde0266047451a9c868406b7036f80a2a89df196d08f7465fa4ecc29408684034d035380d5a0da6037481215131e85e2484081470092c092f030d026f90cd28bf719dd147f4a4d04ecc294086840a38230b8a44432fd0d700dbe0296232d90a3a46d608008cbf466f052210d0806dc06df032d913be05e8063f24ad0115e1489491b8490d0840103a28bc4e3a11ee8cbf434d01b8c28e084854334a2eb8092c47e611ee947c49321258865fa4ecc24f606694a34a18d828e08684035c048740a58851c258508f7434d01ab41b4c0485484081470903c32d91b7c8dbf437021a100d0c0d0f034d01ba00d74124e0a590400465fa203c0810145343088184818ae86da4687834bca294474008ca23ba0800941c429c0511c271c84a9025503d5c27ec93fd28630400447ba32fd08140867021a01dd808fc05e248e8047e41b4c86d44477a1a101a1e069206df01b94196c866942c413908200232fd271c84a80254812a81eae13f64a00a147428049421065b2335c0cd2921126530cbf46df21a100dc606190cd3040049d3a12a0095204aa076783d5c27ec93fd0a00a1474281e868424fb08f7465fa1b8c0cd29404065b236fd25588686024501ba09bbc32fd19ae12dd25c3052c435c21a100d5a4aee11ee8cbf4292812240a2808ef49e90696847ba4fa0196c8dbe437121a101a2c069a035681a64090a88ee428e012584dbc23dd197e93d80477a1a591a5e8684068781a680d5a06e3035d012150a3804dc492d052c865fa4eb02776852504ef84f390d0806ad03718467426e423dd197e869606b701b6011dc851549de819a50dc88dce4343034580d5c069d04dba1258242c1884186c315e197e93b30334a14740c42052c426e2478435c423dd0dc68dce4342034580d70069d26f30cbf4637019b418de138008b50400447ba32fd271e88160433810d00eec047e02f12474023f20da6436a223bd0d080d0f0349036f80dca0cb64334a31b818de116a270a0400465fa10390d0691ad4342018440c2406d818af0400429d01f8c0af84dda12cc263a11ee86924349a1a100d0c069a035c812150a3814b20c3219c2197e9363065b236f90dc086e143420343c0d1206e3035d01b680d4a0c5e4317240f80cd28cde0929852c847ba32fd2648133909aaa1a100d2c06d80477240f80cd28dce468b01a7492c423dd197e869a035681b8c090a8669428e01884207c86d9436d236d90d0c0d0f0344835bc1a5e06a406bb023b911de852c424b0277c09bc898e44cb8515847ba32fd265286840371819a50a3a103e436d236d91a1e06890697835d811de84890a590696036e023bd08ac045518fd0cbf43360335c18bc86d9434301b0c2b6c23dd0db48db74687834581a5e06910477a122022641001219e103a08008539029d018880888062e4819057985d702ebc0bb005d902ed04a88236811ad0477223bd08ca0400447ba103910ce0434023f047e425e48639031c047a908b486e343420692865fa32d91b7c86e043420343c0dc606da0334a30b8970c13a850741ba90dda8dd6037701d141d7e411a0c44315e196c91f9242712110cd306da468781a904c741a1836f41a610d1206a5131d044c4361a1a1868f41c090e088dd6037701ce41cde454a0e04870446eb01bb80e720e6f02c3059488ac8db78249090e82f401860938c23dd23b8121615fc0c2f02ae2449062f41a18361c188826e418888fac1a481b7c11f7196d12b4092191f5865fa1884210290da0cd306ad06d30420426f41a1036c436f90dc48684068b01a680d324a5a11ee8cbf42860143826e4100111ee881702270227809060f1e03c8922f834201a688e244704239c11c411df0400420a8104c11de913e08990bd602f4832d92288317a0cb485fd46df21a106d7c375d0dd81bf20d308689035284c6834206a2865b22f5c4c741a1034b422bc115c31fa0d44263a084213720a3a0621062ba1b611b6c8684034481a681aec11c40a590cb644c7a36f90d08353a121c8a6e48800702865fa1a840dc806694289814444b3432fd0d34869d4342034580db00dbe06e70315d196c8621033686698231848584872207d0e0886ee0ddb04da098d06c1468b01a984c744780356c23dd0a3805250242a1228338430fc24868dbe434201ab409721376197e865a465b22fdc0c8a04dd4356a1ab90d080686090ea1b908dac32fd0d068d0e43420343c1b7c121d437291b888e804768912a17e00cb48dbe437121a101a2c069a034c922388e084738238823ba0cd2864519dd092e0a59040e42310485836c036f818ae85f80cb50cbf49080315d0bf0061e032d219a51b7c86840dc70cbf436c21b690d080d0f037181b800cd286450cb5049609bd0cbf4341a34390d080d0f036c036f80dca0c57432d219c8334c19a51a2c373a0a3a062123eb0638031c845a826f21ab50d5c8684034301b601b7c0da7062ba32d90bd0178a197e85e8031b019a50a3a0621062ba13790db086840d5b0684036c018880afa18ba197e869a469ba1a750d080d0f068b01b601b7c06d406e711a28266098f88da230fc197e86964697a1a650d080d0f068b01b8c0db406e2237308f7425101280242c32fd0d34869d4342034580db00dbe06e70315d0cb48cb643228335c334c1a59228e869948ce234580bd006e2196d0cbf4341a34390d1486840687834580db00dbe037281b54196c85e242f4018d818ae86210cd30cbf434b234bd0d3286840687834581b4c06e3036d01b880bc48c57465b218840c6c19a611ee869606df023b9196c84a2031c012150bc48d37468786d48306818307ef41fa01dec07fe03d801f700ffa0f2707ef245503e2c450436d410050bac854602a28207d0bcc842c0216815910bfc04e142712273c264c16b80ab886be436021a100d120da60370817890c7032da0d080683081d0c6e0ce104b404b38518868b06918200234380d48108d081d058022a30da60bc505860b27106a083b841fd0d1c86914342034581b4c06e306db90b182f121a106d34315d223c1b82191e178a18dc32da1a1e34be09480580112f0d2f46878d1f889c0dbf83420dbe86df21a1035a41a183654343c0d48131a0e08243a0ddc37fe0bac8bfe02ff067c833021c090e0c8dd60378839380e8a07610537244202ea418b9156e86da46878d7f881e05e284c7231790d488d0f0db5102c121d047c433021c101d1c0ebf0487243f82ea41ca053742add098c86c1468b06a68342035380d5a098f09bd052219ad10fa437710fd867b8a6e867b8cd6823e219810b9c049e066b229b90ebc8dd61c9d06ee1d1d05ce19ad0e8e075f8403c2eac17590e940eb702f32197517fc32fa0b041756080088f7420721215084404a1112f05130ce1053d15bd0400447ba219810ce112a197e903e08410c5e881f0669847ba32fd0cd28dce468b01a74087412160d0c06ae09b906d4468786e5828884f0823e219810e04070903af10b083af237583a2c19043c1432fd0d0690c920ef0cbf434d241a90d0806110309101782eb217b80be232fa0a3a1372207c062e4843229380dc886e6434301a240d5c06a9205b06bc435ea1a100d0c06d806d381b90207c422e121c8cd642360148c49f41001200823de197e868e4348a1a101a2c0d4e0356836980dc60db7081f04240212485e1066704261149c41360b80163221268c3604c7811100c44137a0c4418b20c44421a0a3427fa0800840a03bc108b825c04c68376071d865fa42190c24108148200669865fa18b10c5c8611067f0669865fa184882dc100111ee906d020721100112e905102518485865fa1a0d1a1c868a43420343c1a2c06d8037281b54830423dd209e1051090b0cbf434d234dd0d3a86840687834580db006d406e7040f80cd28cfe0820018b9187e178a11ee8fff03ea848582220897823e21294094c243a11ee9044197f04a1022108978251821b82264188831741bf91bfe8dd6037701d781d1c100f0ba90c7f0bcd0ccf090b08f7465fa120c334c33f8185c317a0cfc06210c5d0c2f18bd0a57112f047a447b211b808bc207e0c4404440316215e90db086840d8b05400ab906841b2f06860db3098f09b90dd60e0505e2420721b551a2c1a2a123c1756185e18b21bac06ee0375037fc103e846e08f504014376837fc103e846d08f506c5434206c286eb06ea836c062c8306098e8288852c822e881f828e818844df418680a26269a20001982080286ed071b01c78103e89d6022e84f68200223dd1f1c040e4242a34391a1e34de0d02335a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20290 24385 == pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 126) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20290 24385 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b126 : CertH5.Sinz.extAssign p w 126 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, false, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b27 b28 b32 b38 b39 b45 b49 b56 b72 b84 b96 b103 b126
