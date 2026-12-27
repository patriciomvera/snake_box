import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))))) (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))))) (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 110510650499207) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109776551452418818180)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183188135269071143044) (leaf 17043571204103)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 43433863667727) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 79724190736521) (.fork (leaf 97316511015053) (leaf 88520417976457)))) (.fork (.fork (leaf 97316510998665) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516339626117) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717087114120544390) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (leaf 12550660251)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811)))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 59926403964965) (leaf 33538124898317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 130303739125925) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 34637770711055) (leaf 61027123585063)))))) (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403519221927) (.fork (leaf 105015105904783) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766673)) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 29140480991253)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)))))) (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 136902151184567) (leaf 136902151184565)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 8657575997) (leaf 8657575993)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 48933703852103)))) (.fork (.fork (leaf 48933703852101) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 128106595131529)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 130305886871749) (leaf 121509793849485))))) (.fork (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 122609439695047)))))) (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 131406606491847) (leaf 122609439662223)))) (.fork (.fork (leaf 131406606491791) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843385361)))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327403610133))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400518164)) (.fork (leaf 134704738771093) (.fork (leaf 134705007206597) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 65426915254343) (.fork (leaf 65426780905495) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614)) (.fork (leaf 135804653068499) (.fork (leaf 135804116164759) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 48934106603545)))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 136904298930391)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 105180088500219139439820828) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 105785658228184424664121374)))))) (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 123710025212121) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))) (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))))) (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (leaf 65428391780451))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 147497805479605312215908520) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662957))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 70926084202605)))))) (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 62129856913489)) (.fork (leaf 62129722695761) (.fork (leaf 70926084186193) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 66528440279127) (.fork (leaf 69826975031351) (leaf 65427854778423)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 141303956300021) (leaf 136905775554793)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599003) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))))) (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4473221)))) (.fork (.fork (leaf 4505989) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4489613) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4473239) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4538781)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4489631)) (.fork (leaf 4522399) (leaf 4489633))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4555183)))))) (.fork (.fork (.fork (.fork (leaf 4506033) (leaf 4407731)) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4489661) (.fork (leaf 4407743) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4407759) (leaf 4456911))))) (.fork (.fork (.fork (leaf 4538831) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4424161) (leaf 4456929)))))) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))) (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4555261))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) (.fork (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))) (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 1794083)))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 11543273516)))))) (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382)))))) (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 112163608428616) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))))) (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe570044b703a7c1dee0f3703d2a3d3c1ead594a09108fff2b7b211a4123e074d077b01e351e3e0f26aca50488432f23ffcad5a852c0296814b814bc0eaf03ac81e100f3a07d103e903ebc0fb087da07db01f740fbc048e033095b5c0fa884fe1f36814a0a5160770459b816f1d6ac13f80cac0b860344014a0ad9e9037627f0df6ab5b8eccdad960b3f94fb0a56052b81f210f80b6f356740353d0d528d1703470359c0d3a56ba423f02418081c84c1142f090751f7a239d352c307c3b208d97434501ae00aa08c672b5722cfe5c75074c3eb559b10b7456a9474f566787ff95a851d6e0ec643b281da0170c55d30ebd0fff2b4aa3c380f1c8790079382e180f12861429e92cde013fc3b5aaba20fff2b47a1f990fd20fd7aca50fff2b3995a290c7056520ff90fff2b4203fd80fca55d302e107eeab2e1594cabd256766ae9a2edd0cbc8618030c818680ffc05de02f0813faa1a413f8a97e8b860fe30fff061783f3c1ffc0ff76ae982e187efd5964acd08fcf07ff5648ab32a3cfc1eaf573eacc48f0e0793d64887ff959780ff807e5ac91565b43b4565183f55652ab29218e2b28c3ffc10ee074c074f01d890ec80ecf027f54bf87ff959211d6e0f0e079f83f1c0fca8fcf03f55601aae72291c0ab2055a2ae79589d0f200488427f14f490c221d9046cba1b310d9a8d9e452b0295c0d140d1703468347c0f048780469b035380d7006b50350036fc1a3c40780dc1cdcf8244b586d0930076503b313cfd09fc0a56052b83ab90eaacb9b3b210fff2afe15849185e0ff74777a27f8a7a486149f9f56006b073539113fc1dd60bb88cbe6b00a18f00c7c0cd603ff01de513fc53d26291a18500b3355ba09fd51021ffe0ff603bb227faafbc3ffcaba255f607fb013f8a3834f4aabda8c2f027f14f493b208a56052b83e7997361f1aabd255ea47ebd5d2aaf455da87dfd5d282ee232f915ec4ee55580a1b910dca073e2ae9218f00c7a07fe1e8e813fa9e9557581fbc07f1027f53f6aae9a1ff809fd535609fd4ffe09fd52d60ff004fea9c904feab6704fe05dba19791ffe55b32ae015705185e0618030c818680eca0790ab0755bfa7a507f8a9c90fff2ade356e43c743ffcab708ff7434455b487ff81958ab688688aaed0656ab6507a899f504004244a3ffcaac085992ac6a106408dc08de024b024b80f1c879003c881e500820082729e92307c0c2807896772a14a03b20d58e021c21bb50ddc8dde437281ba00dd20f1643a081cc00e813a5a096b53f6176e865e47ff955b4a9c8557d430c018640c34076507db81fa00ffc05de02f0950d07fb41001a7a4d578441781da6a7343ffcaae807fd03f354ee82ee232f9a97e863c031e83359ef9542d83f8c1771197c8fff0617830d80c380cd7033601d981feed3d2430a1435c7efc1771197c8fff2a9122f7c0be00c2f061b8187019ae066c03b301e440bd80ccf07fbb4f49183e554c030a0fdf8294012250c221d9062918365d0d9c8d9e4777a1a280d1c0d1f025a816901acc06b2068f0bfa4aa6c86e806fb01cc1998c10011b9e0722039e839fc5602065d432e2161118fe0c96032aa15b00f8c8514041b292e80854040e5307bb5382ee35390aa2085f203b481e500ffc253a69e921cf90dca06e42a6f81de5aa228af61580cee5830a07f18200212251ffe54f3420c811b811bc049603c721e40a7a4861403c4b537c1dac85a4025a814a03b20d4f403c132c490dd00719073f8e6f94bb4a61a72ed4b9b9e050fff2a7503fd80fcc53d2430a03ffc0fdc85289de304006a5fa20bc9e7e8614029454c287ff81d840f180fee43fd54bf87ff953650eb80f0f03f323f5ea2f5535d0ffd2e96a992d3ff45dba19791ffe0618030c818680eca079007db817780bc2542f1fed0fff2a60014a0a984544007fb13bc43f741d949de21d7a0f212e96a96a8760078b83d1c1f8e07e407f781fe4a7a486149e010bb76a4fa103412de04b8025d01d380ef40f3e07a701ea8a0be07a069e92309c0a50519c68da8295c0f348798555c04d585dba1979a8bc85e6031c818e818ee0cc7076701e481f7c0fd62a3201fc10d103e5d0294151f0a8fa8599059b81de10fea84b502e08adfc7beea9912254a1ba0154c0556028081402943c16f2a344295814ae0f9f47c72f97009b0acbe4344a34590d18868a068b81a341a6c0d66035a81a8092b83b57428544b782e08eccd096a3e060ef10af6034402e189dcacb6529f04e86824435101102c043c021e81d601d6c0ec729e9218500ebad44a034402e183b208d97434501a54117c4f031d2d0599034402e189d6a9d9046cba1a280d2a53e0022f4e8685dba1979a82685e5030c018640c340f1e07db81fa00bbc05e12a1783f790d100b86059fc4e983441505508ba04b52a13a16641fce85c1a44f06140294018d56c5e86d4436aa1b590b74068a068b81a340d1206ae0354026bd09b0bb4f1e7c4452877722cddf0d550311e0e0fa607d394f490c2851bc0fab53fe457b15000a7fe8bb7455f02afc080a040805df82f180c294f6e08180614a7a553f6420614f490a501d9046cba1a281a6d09fe9e0a53e5460f94fc40fc13d62a2be868805c313b950cac53e942ac814a28ce41f890b443df755bfbe39a9e921f810cac068805c353df825ab6548294146710ab22bf50fc507e0432b14f4c0ee485282934a6e0d88de1b7a166ead160800848947ff94ccca66853a8420c811a4092c092e03a603bdc0f1c879103ca01040104e0ed669dd01e25a2320b3720d9939bdefe42bd81e2c85a205c313b950d104ba5421c21bb50ddc8dde437281ba00dd20e6603a081cc0a0f6f9e6176e8fff29d0225bc097004ba03a701dea835c1771197c8fff29c7a30d80c380cd7033601d901e3e0ff74777b4e48837a3f7e15ec3df428a587f487ff94dfc0ffa076203c681f981fdc077668e1a13b0a0f04590457b01958a1308a9f9a1f537443b003c5c0fc807fa03bab4dd50b744f64457b4fb6a0dece58824434d7508d408d6048f03c1c0f0c0f260407012300ed4868829b2216e8170c4f420f11535e03c433b95a6be44e40f1505a20f150b3784f505dc465f34ce4a688534b457b14d310c78063d066b01de5166e1d2d209881fd97bdc8a4784bb05bc9ec905dc465f33ecd9f64863c031f0335a85cc1d601d6c0ecf1edd23a590b320b37075f21d757e4c868889c905ba299b23b3e7b2d4b5d15ed406a08bb4cba08008489420b012601d3f3dce0800848947ff94b350d040684054f86e0d0dbc8dbf434501a341a9c06be034601b34a5f28419023481258125c074c077b81e390f220794025a94c3d0b740b861b17cfb2a98101e254c763a890eca826bd09b08780543081e091dfccd0202804efd8eca932e5135e84d8477f216649a04050019690f16a97b22bd8835af6721ffe52e907fb81ff40ec4078d03d281f981fdc07ee6975216ea7e5d1972778c12d4558c52de43ac03ad80ec007640767859e80eba8b86a00105dc696ca17c01e3e4efb1fbf52d4296b217027d953bcd1faf3ece1e0e0786078b83c980f108b8602d23e29a963a11a41e2e0f1f032b014a2934c100109128fff294da106408da08df024b024b80e980ef703c721e440f2804b52946012210f1285a405c314aa9148e0a56052b81e090f00ace81c879071e78e41a204618529c132a01771962486e80396839fc737ca5da5ee609f4196222f9e96261cd2197c8fff294a2335c1fee852802d0d27787ff94a250ec00f4703f203fb90ff4528a457b016f19bc53ed83f6d4a180a5149de1cff2ec21ffe05991edd149eca4fe459045a30fe682d202d1c0fd885bca0350fff03d2b417c0b481e82a4e4877a03ce03d3c0cad4976a3c40fff032b149a5a0548ff7425a81a200b793f3ea3a851e12932225b81d3d45821ffe525d43ac01e701f4c07d947dfd24c87ff949480ffa076203d281f940fcc4590681522bd80b75425e096a524b42af03ad81e7c0fd728fd502a82ee232f9a45c863c031e818f81d9e0f5603f5140a90d1005ba2099348f00b781fc6560286e443728395c0e7c253a432d2295814ae058103e823e3d59d0390f9dfd5215420502058a054868802dd03af96beeab7f14c889ae45bb4a463162f81ba01cbc8e5f4396839fc0dca0dce073b81bf80e7451f98beb0bb768fea2af8157e0bcf020281020177e0bc6034401704a4103e290fc107e242de015f90d7c86c0434501a381a7c069d1574147b223c547a883764f6442de51e396ed2918c1cbc8e5f4372837380e8206fe039281ce8a3da85586459443e45530155a2fbc2edd15ec51e344b7812e009742abea3394fb342dd502a87ff8205c08180ef6078381e180f1a8f262815212d40d1005ba1f14bd0987ff816647b7451cf42d0878da8e6a25ba8b0416841ffe07fd03d281f940fcc4590681522bd89cb9425a1ffe51bb1eef0fff052b829580f88c0930f9b0fa69dff5157453f815300a9a0540283bd1b4852b519c85dba3ffca334855e055f02afc1e1c0f3f07e381f951f9e07ea03e52195814ac519c03f029db40afa8d7f52d221a3409e20d2e08c10af605c34ef182ee232f91ffe4f77267d0460ca31a8c36030e0335c0cd80791286d8ff787ff945a8a232d187478793c103f34100109128fff28b7a11b811bc078e42080209c0f04d15e434402e1814ac04384376a37790dca06e90382838bc0e800a3e530d09a7832b13ed8a02285ba272c509882ee232f91ffe063c031f019a819ac079403feb42e688bc3cfe67d417027204100109128fff020c824b80f1c8b869dab05dc465f23ffca1dc861e28a4a187019ae066c03b301e441e9f437a0d100b86a1ad0bb747ff944ed081a096e04b7812e009740e9f077b81e701e7c0f47283307a585dbb42d0a22a5119455f02afc0ac00405020401f814eda3e7802bea1af91afc8d7f52d221a281a2e068d062f818a41a4e0d5f036f034981a5c06ba1f380f97908c290320447214a15a5533e823073eca0fd411830fe305dc465f23ffc15ec5106431e018f80cd40cd603ca01ff573ba07f6434402e1a76c43ffca1f4855e078703cfc1f4c0fc703f2a1958170c503d282550a68200212251ffe4cfa032b143c10832049604971423c3c753ed01fff4272a0ea5077287421a100a5205bd35ed05dc465f23ffca1a68c36030e0335c0cd8076603c883f3c1fee9183034403f7d167e0b8603fa293c57d1c96ba0e490bb7685a14321157c0abf03f5143240fc0a76d1203057d857b50afa67d0460ca18687942850078982ee232f91ffe50b5431e018f80cd40cd603fea1fc50d100b3f05c313b603fb542827d94100109128416024c03ade79fc3ffca140855e078703cfc1f8e07e545c3140f40a504ef1452b01f29752684ca21230fff267d142540f1c07e607f714224a0f005282336cef182dd4ef18200212259f688419024b024b808200827059f81a20170c50879dcb0a9f228f4e6f878b210e10dda86ee46ef21b940dd006e9073301d040e602c7c43a0099500ab33a5a0b753d0e176e8fffa0e50bb747ff94179081a096e04b7812e009740e9f077b81e701e7c0f4703d2a3d3c1eac505f03d021a20170c0528155f4a7a857b41ad85dba3ffca06a855e055f02afc1d6e0f0e079f83e981f8e07e547e781fa80cac504a459b874840afa9d18832907e0459f81a20170c4ee5681e814a094f88a5603e5213287a08ba9c135f0a9f0dc1b3bc50dbc8a56034501f291a9cd23ea0568a9f0dc1a79b80dbc8dbf434501a341a9c06cd9a4705289ae70fff2808a2bd8a02c5021423481e3966f050171dad048847ff9406908d408d603c6acde20d7d16419ec8bdbb459bcf4587ff810240e9807624767cf5787ff93ffd0e980e9e03ac03ad80ec0076243b203b3c0ebabdba434402e180b324ee562720ebe9f150e968200212250bb88fff27e5133e89f64cfdc420c811b408dc08de046f81258125c078e43c881e500d100b8627a193dc99ef005a4258921ba04d040719039681cd01cfe0782452b098687b982f9e1ffe4fd743f321fa41faf3c121ffe4fce47fba1a20170c4f430777a12d47d1c1fd2197ccfcb43354faba7db4fab824423ffc08d2046a046b011b01dec0f0703c303c5c0f1a8f1f079301e210d100b861d99a9c61096a05999d010fff277f8fee82e01360e72c43ffc0fdc87e107ef81fb40f1207f19eb14f4307ff819589f408fa703eca3efc0ee2cf645b1782e1a774c1771197c8fff27c6217c80c78063d03fea1de50d10362f03f8a2e189dcaab01534101b910fa086e5052b2aa587ff93e109ed6cf661b1781f988b2085c29edb0fff27bc01f980eecc5905b178cded1bec86e806e78ac040b853bc2096b3dca08008489420b012600ecd3cfe1dac0779077313d9115ed3bfe9dcab38e96c70fff03bb23b580ef20eef1d99a2e189eae07e107ef81f540fda07a103ae93d6113fc0ee7425a81705d99c17067204cde09e904f441ee401db01d2c3dc903ba8e76c0b823b33427f135540a5032b2821109fe059b8f6e8760cf7867ce21f860a50e2320910846a046b41af8200212251ffe082e0417821dc10fe092f03a681d641d8c876503b401da40b8204fe278d216649e568b379e0d048843af33aed0cac052825b1a295814ae0eae43aab071c75124b9d167406e0c9b1aaa9981370ebf678401d799dca85a2278501a200cac4ba5074ba14a096c6bd0602ac1080065623a9e096a4ba51d2f052822918f67074bc1f850b81360e9d12f8aa0f008c96962907ed45c34e58a6ba4d8d82a30ed243bec1225170c4ef3424c01d980ed24ee5556d4b63a77493bae6aad2d8e772c3ffc1fee07fd07f713b543f741fe00ff539621ffe07d943ee03efe749c1771197c8fff276aa18f00c7c0cd603b481e500ffa8b3f03fb21a207bf686e80396ab9c87ff93a1c9d9c852c03ac81e1081c61f62176e865e47ff93aed0bcc0bce066383b380ed00792079383ef80ff884fe275f212d673ac1a2096ca3e290ef10fff275aa1d940f200fb720718ff6827f0100109128fff27562105810fe044127450ec687ff93a409d4c078d03c701e96746410010912ce9442368237c1e2c8b8f02b4816b11cae872c4372837381ccc0721132a058485c78aec1f46d038d1e0e079c07d34e5887ff81d300ec4bf261d7d07d903f2c0e59f448ebf82d203a5e74342cfe72ec3b5c0ee40e9603b501de01ddd39620910ce77423502358123c079204070123084f41daa9ce88ece25b287788244339610878043d11a88e9682a682a78153e1b8350b901b791b7c8dbf4370a1a281a2e068d068f81a481a6c0694034601a866a5c3ffe4d743ffc148e04fe2291a6278244a32f99c808b8702e281718092807ed6727216883f9535691cbe8dce037a81c940e5807f24200215a416aebe7b42d623258084a11ea9c0c87d56706a16641f5cbf1a432b01a200a500488670992d8d0ab20a56052b81f250f82cb9d2710276410c220d974366236790d140d17068f834d81a9c06b8035a8347a6e84ea24838e36f35674035390d50af8c034501a340ee28d56036b10486343c1a1037068c672584aea2414ac1f260d100528229181dc5096a05a417c60faea6aa8e7749b4a052826e9a11747d1e07ec66f9215700ab2103766ab21bf10dd00dd6039a039fc0e88420582112c79437401bb80e680e7f15a7906f13b20868806cba1b310d9a8d9e56ed21a281a2e068d068f839791a9c06b50350034780dca07412102a295814ae0f9747c3301e227d43b9d096a4dac9b9540780483a11f008fc04915307c07b9d99b36c0091086882229a295814ae0f9747c332e74838e36f35674035399b1a868a02390241811ce06b40248a10390a8204cc02a82142028cc14040a0007b0661407b98ec821a2097422adc437401cd01cff0ad60a504b652071b36100cac068825b1a295814ae44ad26c88d9501dbe8ede5c7ba1ba00e684c91132a113643b7476417c520edf65cd8ede82443071c6de6ace806a7a1aa51a2e068e06b3bf0882ae3e348200217711ffe0561056383e9c0fc807e64209010540fc2cd5e077329eec096b359208e016ba0cbcb6511d6186e0463b2863446a72353d0c52068a068b819991b2e06ae0537c11d87e32d7dd0dd006f6039681a22225c117473ba37ef5bf54d568244a32f9170e05c47d1b055c59a30682054f86e0d0dbc8dbf434501a341a9c068c0366cd4aa680cd0c82ee232f99a668c36061b818743b201d9513a1898ec09b089af43dea3e790f8c84be0264934080a8c0f6744ff814e821aa13aa0bb88cbe6690a18f418fc1d900eca89d0c4c7609af47bf21f4150c204c91826aaa1d29d476403b2b343e3b204d030eca89d0c4c7604d844d7aa1849a044d0e268787a301dce8ee6076fa3b7996c8a44a58a34a517bbf04b50f44c48782442ecc4581e046142302f7fd9748048a049bc1b082de2f989f210bb782442fc4008c284605effa24dc2062ae02080085dc47ff8106812ec0977025e012f40ea0077c03cf01e900f4c87a903d60104408280bd705ef133710b744cde029402e180f42b37817cc0e4283b641850170c1e860910ccba4ec8218441b2e86cc4366a36790d140d1703468347c1a6c0d4e06b301ad40d400d1e221813221148e0a56052b83cd90f32c0780483a11f008fc04915307814d409aa8a2e142f1c99996f09af53a1c1ffa6442291c0ab0055902ad015480aaa0a56052b83cd90f32cb9d2053932441e5e8f465616013e10c4a4ca225ee076c9b79aea24838e0d4e46a7a1aa10d140d170346835580d5c06d604db018d1750e061e1490079682a0013287586100f04d7a15411a9c8534034524e783441320913ee09fe2243a12d43b6531700f42861402940317898ba076c59bc212d4885e8501028001e591e5eac9a457b815f063b29b81156e235391a9e9b83037401a281a2e0738073f8365c0da00d9f0617019750cb88c7f064b89aae09042cde291c32f915ec0f465efba1ba00ddc0716038c839fc986a8aa7055b012d412cc103743b6272600df286fa437e214a0974a8b36079b21b941b9c0dd6254890e101cbc070d03a203cbd13deb760027c219b50b2805ca7d1b442f45530155898188528261683cbd0a0010e209d84c0e426e93050978631d94dc08eb0c6ca24bea46a72353d3706062a03450345c0c688d5606cb81ab8187e0620208ead40c243a91ee18bc045d028121c410dd207315bb507964280843882c68b7691cbc8e5f4398a1b941b9c06e903a081d180e20052825f901e5913fe05010797a1db1974a8cbe628f10e101e6cc3880336a17293e54317809ba4be942760140908ba2bbc460f83ffe06ac3cbd0a00076c65d2b2a4497b4abbc460f81964147e0f3665ce92421751241c78d0f0cbe432ea1448183e0799429a025f857da40c32260813618d0e0d4e46a7a3cd90d140d1721c4035580d5c066d528fa1729274c307c3b20865d432e2365d0d9886cd43672325c0d140d17034681a381a9c06b8035a836fc0d641b8386a70b8f05db239791cbe86e506e701be41c9c0e77037f01ce98dcc14a2291c12212064045057a30a56052b83e5d97363e1a0d40a7b94e9b0d97436621b351b3c868a068b81a341a3e0d3606a701ad40d400d1e84bf0a4702ac8295814ae07c843e032dd5184c1d9046cba36790d140d1f034a834d81acc06d8068f12de87c521dc284bc08ff032208fbd74ec14327c5207705b79a35390d50868a03468349c1b2e0d2e0230223fc3dc023ef60e78133022b414a2297c40de243c100109128fff2584a21fc08800441049783a7c1d6e0ec6440f820980d100b3f032f232f9964e8c1f132a239990e6886e5037401bb40de20e5e039f03a18087084b50467214040bb48bb6428001d49173c0ea74dc08eb0c63b2b6510dc1835391a9e868a068b8365c1b8e06ae208ea2a5c14de0666433c018a40cfa866d464ba5f3865f32c591ccc8e67439a21b941b9c06e8039f0393c1d0c065c432eaaec0191e066d433f0b2fa5870f9ec75fce6f90dd02cf321bd060e1319a2d582c141c910e4c86e5037401d05f10c1001197c8fff257421a201a1c068503d281f640fca066d43a0a3a190dca06e8037681c801b9e07341580899500eecc52347f3216640ad205824433015d815dc043855e08211939641225197cca6a653fa14c40a640a660493812540cd20b3f020023eb995308ab602d802e3c0ad24aa6255e12b090dca072902d312b1915dc05824390a37380dea072c05aba16b1192d15520bb8abac05f3a192432ec17710e40073e02c12197515dc40be08008e664733a1b941b9c0720072f01cf81bde0706038681c600e7805825f46a197110cc0aee059302c9c0caa84fa9505040042c0099511ccc8735437281ba40de80e5722cc23958192c05a622aa05aca5492b3d91cbc86e5073309952542cf4225485147a14fc10010dec072a03968e6f90b4c0b8f0324815a40b58884662312cf6439821ba13e4c329c0ca809a737630b3f1f1a10731c7bd14a17c66ad5609aa8d4e434501ad0167e3e3403d12f7dd4d7206e812ed2e6f9192e37cf03cd223fd2dec3ffc0f4a07d903f2929410a9a0a9e0dc1a85c80dbc8dbf434501a341a9c068c036683ffc8cea1d90158081361135e9d9503bb2e9d97d210a7e1ffe4675158081dd91fccc52342ce9285514fe0aa6055392051948207cd64a2c9d187ff81518151e0a8e250e83ddd09108489460f876410c620d97436621b350d140d17034681a540d7006b003500355c0aa0ca2012ed21ba01bec049a449b0124508a4045e53a004f4820021950194f264a0e408e46437281ba41ccc0740132a0970e2ce526c193baca0a4390239190dca06e9073301d040e8026546beb4997460f816040b002654430b018548c468e67439a21cd50dca0dce037401ba40e480739039f01c180e30074906fb03a181c4e49ed432a0196439a485cc8b3104006464032dd106c842224f30d7a603041225197c89ff08b1816310ce8066d4316922a4340c3ffc0f9ac94524e88ea24838e274d22a1213b013fe4687248407b282002307c3b20c09306cba1b310d9a86ce46cf21a281a2e068d03470347c0d2a0d4e035c01a500d6a06a00359034780a0649b1464b819710e7c86e5073311d2c106c88669213431592bf0fff24d6a16747f343ffc931ac9a6158081dd98a46c9a41fcd0dcf4df744a0a4cd2307c932e8720472321b940dd20e6603a081d01aface91590288aae91f50400642c21950194e065215e0815a40cba85825f27c1fd87ff81f358cea2b0103bb3148d1fcc8fff24a92307c3b20c09306cba1b310d9a86ce46cf21f110d140d17034681a381a3e0695035c01a500d6a06a00359034780a06495b24b203ddd4ca684ca02a0011f0434285504537104282761257d192e25da5a7e49319da9010397210847c4c410720472321b940dd20e6603a081d000cb8c2260cbb0fff1d449071c4e9a4542636ba13b0155c468703e2324200f64c943439026bddf9ad24e9925c87424743237380dd0070d039a099523a7497690dd0070e2498a16040b004623437281cf8e71c19718e9ca5c50e7d04006491820d90848492723a5b225c733416000cb246234372c5418200232f910cc04320218124250b022654432c9188d1cce87354372837380dd2071403a281c341c4e489544fb214180c5a05124336a13a2062415a42c1523fd0802097f044381361426a8d4e435421506298484953d2e0a9702a081508f5ec3ffc0a2848301f9a91e190dd00df6038181c201c2e070e074701d28912484ec246201f1191a607b2429a025f809b08d4e46a7a1a281a2e0d56035881ab81ace06d904db092e84a3ea237143aa285d187e0b4f0c890400465f322e0106c84320218027d90c5a066d64642195207f521616642a6545ef187188200232f9914ec8b8041b210c8086009f64316819b50c900c47818904004244a32f90848042204238275d188e0c460336a73480c5a48584340a16000baa465a09350400465f226dc912a08364212122648e9cc8584733219480dca066d4324454182c01188d0dca0c968a8304004219010c04f7c12210cbc8fff07bba1370870c3ac31b28921400f88c86f03d926e0463b28d4e46a7a1aa10d140d1703468357c1b2e06ae069710475152e0a6e0537812450ccc845203148117909e884e10c690cbe6435a19500ca503fe0800c85842c0816004ca886152311a399d0dca0dce038a01c180e303e7760302cc84143e0836421104e98200219710e7c86e50717839986642474b106d04004244a1979197c8fff15f691ed8096c84a504ab841090a6a047202a822a1c0ccc866e0336a19480d028625229f018d10f64861e066f013a9097c0847050f220d90854989a1ffe074143a123a191d0e87444372837380dd006e906eb01c280e400706038681c601c4c0734162881c240df80505132a01f118e9c2bed22609030e3e443ffc8dae8514238f81f1157da44c1206191ea10aa80aaf15cd234380e828742474323a1d0e8886e506e701ba00dd20dd6038501c801cdc0706038c038980e680709037e014144ca847c8427611f6c0f64853404bf013611a9c8d4f43450345c1aac06b103570359c0db209b6125d0947d446e0a174286230fe0cac10010bb8c7d11826acc8409a2083645f3a1088108f04ce080086580e69215a8188c05824300a2198131c20da0800848947ff83ddd09b81de31b2891ed8093484a50821211c8120e88f6051f2148108640ca7134f0488432f23ffc126c04914543015410a68053603d921999089a0629124c09d6a3d1a3a190dd025da5cbbb9be8244a32f91ffe3f3523c321ba01bec0708070b81c748f188a7f02a881518151e0a8e02a8213700cda849a429a01ec9188e90c61ffe055d63c28299c1eeec7410aa10734894504004244a32f90de00df6038081c200e1c071a038e81c980e944769429e014f80944094704db819b50ca437604316810c809f48681441b216440848162a08008489465f2126908b8475942c0899511cce8dce03830ce7414fc867606770f91c2c6432f98e9c8e664733a1b941b9c073e038301975673a067514fd040063a591ae441b410010bb884240423016090aec0aee05f3a192483fa197608008489432f232f93bc63651054382a180ccc90424337024d808e4066d4483a194811ec25da4374037d80e02072603a5012690baa06814258a189408600592031a220d90c3c04248aa70489465f23ffc8de42c514374037d80e10070e038e83a181d1c074a2381a154414ec053a053b91a44093487b24336a3ddd0cf0065202ea8d9448a7c1a060912865e465f23ffc76908546054782a381eee866d424d2d9440cdc064802e7045848a8a746e0800855405578ae691a1c074143a123a190dca0dce037401c800e300734132a11b7910cc332142c1215a8e69410010bb8883662a0a10900c941b160b05040047ff81f35751241c713a69150909d8468703e231ac50aa80aaf15cd21d050e848e864372837380dd006ed038a01c800e1a0e26039a014184ca846b8021c210ca35ac1001108c08470a23040042ee221980860b12a8d5c8e8643744515a355a1ba00e69148609128cbe47ff837d80e10070e038e83a388d228a7f02a8815240a90066d424d219200b9c093608b087f890f6484cc026687a5d61f00887426b0489465f2157514ec053a053b81269136e066d422e251596740dbcd1a9c8d4f435421aa50d140d17034681a381aac0d260357034b80d3a09b61d43913b55ab4373d0dd486e806eb03a180e6c2b9a132a4493824423ffc14ac0a5703e6a1f11751241c713a68dbcd0d52868e047f81a74120ec61f423925b8852b0295dda3c12251ffe0926049b017348bda45df230b81f358b20859d1d449071c8c88ab9a43a0a3a190dca06e8039001cd04ca8160a0910a74d0248a150408f8461f231e21b96311c32f91ffe072003920395c0e7c0582532a218540e6886e80743118a48a6c0cb762cc21f110ca240cd0cdb065e47ff83258578287c4433c25fe873301d044ca83f350b05065e47ff8295c0f88b6f3480781999193c9d6e0968059e163caadfc0dd006ee039681cd01cfe45ee034402ed91cbc8e5f4398a1b941b9c06e9037c839381cee0741037f01c940e740de722f7b17d564588aa602ab015600a00050163952f372070a2a980aac05580280b1a295a7c1bc932a3dc58200217711ffe0ac703f3212d00b3c06880244ab1e5221c86e8025001cb42d6516bc8b9e0a5622c8212d076668688218722a988ba686e822d1bdf782ee239fc4b96a82f0cb945c9425a0168858f28688052b2b9782ce9039514ac45c05580a373d4bc886e807432b9a8244a31788b608aaf029f014f0094425da437401c981cec0e8602c62fcd40c4886160b0505b08b1d0a56032a0329c0ca42bac15e085b408b40903703440eccd8b4485bc73bb2c794374277aa2c8316710dca059d8b3105dc465f239980e82ae7e0e400e5702c122d5d4ca885a6439aa1ba472b43ffc82581fba8ae4458822aeb15891d0c8554572f0cbe464b0323c8b028554054786ee92ed410018aa42b9a22500fcd44bb485824374099511bfc0e67606b83738106c87186643048942ae024fc4bb486e807430fcd40b04a654473321cd50dca06e9072b839580b4c98c28aba874162ac21b941caf14c657340cb75f9a8aeb10c2a160a0e82c55243728395e29b4211823d4108858b410010e828742474321b941b9c06e8229aa1c601c4c043102190141452341ec90c3c1b8123690fff8a6506ed038a0e5fc21c419791ffe06250316818d11eee86200dc08666823c2601837681bf481ae10e281b63dde81b012260d1513f28a508b3f0344114950dd00734226fc4aea291a16640d11149259a29b367c69147646a02be284bb0a571cdf308992ed4319db46c9b350dd00dcf039101cd01cfe2654228a2711864b39be95bc113640f7485dc465f2cce066728e5e4372907290aa444bb447f9019d192e065a4647819240cda8be745d30315d254c1ba00e69137e0d1a0d2e76370488469b035380d7009075b79a11f008fc06111307888f809aac07a0923048842390239c818212460f2007a803f403f9d7e4cbdf743740373c0e44073456f30559081bae6f94bb486fc46eb3e2b9f1a010010bb8ab5e1366acce00dd03339439101ca80e5a0734072f21b941c8e0e4e02c30ecfc0b04886602bb02bb8106c85a683a306b8435d21a280d1a068906cba73f852b099500f98ab787d3f04884286a11c811ce0491483f234fd1a2e06b576a52bf50feb2b7f135c8f7dd4ca8f8e6176ec48742f302f381d9c448920e907f09cdf299452ed41771197c86e44375297910dca0dd60653819480e7c073605f3a9818336c1b911b9e86ea52f221b940dd00dd6039f03a180e6c9f4615ec3e5d83a90bb7622c1114d0abc0abe055f81d680f0a0f3f03e883f38080a040805df82f1809fc445e03b921f89168e35f7535c81ba00e5b11b20d1406be02de057e96ed2b378620e8e5e472fa1cc50dca0dce037481d040dfc0725039d0379d916411740fc4c26c03f029db40c28ad1612dc0f37079f106ed84d81e8a09fc040042ee30768887c856102b103ada2254bd097a35111076668fc642cf016f0663cdfbe183e1d161cb621ba00e4405827b8f040042ee30c3912ec0977025e012f41d3c0ef603d40104408280bde0e4cc42f830a39df9cb621ba00ddc06f8038b01c640e44073d073f9109083ca1e8615ec0489429411039370686de46dfa1a280d1a0d4e034601b343b201d951d4483cbd1e6c854621e8228f9095c04ac57ef43ba422e8fa3c08704406460f816110ad23d1a0cbc8cbe599c03d1958582cde16ed2397d1b9c06fe070b10f895936c3841b288eb0c1e6cc3880336a19b88620079658eca6e041a9c86664345018a4150e0d5606af818d10aa0921d121da30fda81c122109128f2f618b01269126c43cf21e803cd94e9a41c721d18124508f8090742380ea5075361e660a8c72621b2e86cc46cf21a281a2e0d1f034901a541a6c0d4e034a03478135e84d85c168241d08e0083e1d4a0f91512fc1e660ed8c36f47a32b0b08738439e0797adcc01e6ca74d1d449071c81a6434321a58920d866a865c42a8894450b0209ef422cb327869b21a750d14068e0344ad2f87ff8d94d2744307c3b20865c432ea365d0d9886cd43672325c0d140d17034681a381a6c0d4e035c01ad40d400dbf03594352832902a3c51fc1a812342768609941e8521bd026bd751241c71b28835390d140d5678c10c1f0ec8219711b2e86ce464b81a280d1c0d4e035c01aca18ac32f9868a8c1f0ec8219710cba8d97436621b39192e068a068b81a381a9c06b8035a81ac886a60f2f5285097c50e82af414372815181cbc065560db8bb6a1a70cbe865f2b0b086960f2f618a83cd90ca50c664a143730032aa3cd986863e4e866b41c221918f2f8244224d8172c044a0248a2ed908f80541072fa241d0aa08dce02380299d225c12250cbc8cbe5241a299c0aa2055044f7a13e10a8404590333212690cdc06f94336a1b9419feb096197c88b61b97215180a920548024010c5c55ec3dcd46478cce0336cb5616ed415212a3413280a80051a426aaece02a8414f4188e13aa8404427c42cc8e5b10dd00dcf0377038380e320734073f90ac485fe875d55690e96a0e501e201fbc0ee7429410bb118ce1b83436f236fd0d14068d06a701a300d9a1d9503dcaeff5116cdafa85d22511210dc1bca15a012210912c2b5210c8cce06672c204472f21cc50dca06e9037c8391c1c9c0e7706f381618668607b9575a0eb0c3bc642bd07cbad70c0aba8a6702a822a1885861da10248a24d80934937c425602e9c597cc4014f848837049b010e566344df211fe05401e8201328120ea3ef42a8214210d0ccce2102d0ac9665508160b1b070608ba0b3620e501d740f100fde03f62b7691cbc86e503a0814a0569e421b1d99af3fd3706b68c024422edd0a9a0a9e063386e0d42e406de46df236fd0d140d17034681a481a6c0d4e034a01a300d9a09af426c309fc705a0907441f0103910ae04ce022f217a1126e04c07c8b0488423502358483d089083a508fa0a5023500483a11811a6c869c434501a341a4e0d97036f01b583b2041b9766d05a2135c8e5b14ca806e81cdf297690bb8864905c7815a417ce860e7b8b407856ad0b777c71048851a80118508c0ac10160e06e0c84949d9046cba1b350d14068d0349034d80d403dff4818824dd5c4c1221591a3d061d9aa35391a9e86a943450345c0d1c0d26034ec12783ae81e201fbc0ee7429401fb146a02be216080b070370639dd16ed2e5b14d720e5e437401b940ddc0e7f03a08ad3c840a3d05766705dc5bec8cbe956901d740f100fde02940d5b1843885a16671420e0fd90734073fc2058244a38dd1c7ca48c4372837580df2073205db217690b929b126bee8b47135c81ba01cfe42051e83108006d1e1ee6183e9f4a0e680e7f4fa50af620f641fea0f9c116a0f684d89f3641e582ee21cf91cfc86e506e701ca41ccc072c02d3107405f3c6e0d0dbc8dbf434501a341a9cda1a76daf9ae0b320b371cb621ba00e5a073420f1816f00c28ecce1d7c8e965883a9cc05bb4b68f072f2397d629a1cc61d5e079d03e9107480fa8be6d02de3b3382d127f3859fc1cd9f118be7832485ae9ce1adfd55d04e5b10dd007341cdf2976966709f420d7086ba434501a340d12dc3e7a0d045a1ffe059c5b478d94c3dcc2cddf04cf429d99c1034835a1e821a6caa537d170cbe42e4017247c9c19b613fc3b315eeb1d259f0004568242275a209842edd1ffe096e04b7812e0097204ba03a703a7c0ef40ef703ce03cf81e8e07a547a703d3c0f540f5602020203c0bc00688030a4191823a86448244211852064777609fc418a454f86e0d0dbc868a06a72ac6a0a68aafc82d085281563235391a9e86a84354a1a281a2e068d03470349c1a7c0d5f036f034981a5c06ba036b01a7455848b370230a118118dcac2403caa27fc1e5c927808190ad29effd052c1daec15842cc81e890b82396c5883ab76959bc26b903740da3c1cbc8e5f58a7073182940ab191a9e86aa468b8347c0d7806c102de02bfd61ea15a2096a0ed7459b816f00910852804d7a65a11a9c8d4f435421aa50d140d17034681a381a7c0d26069701ae80dac069d1f2f21185584809377bff0c4613af3da60ef3059e0fed048842350235872dc1daa1ffe412203bb22cdc0a51048e7bfe848a049b8f801d8dc16f1d5541175ece4f18208b441a876c0b5030c11065e42a822a1c0ccc8620031a27e3c8354197959ae3ac30637a31b920500c4f2085a40a80ce43b602f8b065e43332ea01316415700ab20fff207e81fb982023d9c0eed0b3708c1bdfc8336a1731edbc12d459a29037437401be50df8872a039681b941bac0e5e03a2103b40fd887745675bdf6a07381698197c8b8f1f46a97c9edc41740171e2eba1ffe40c01fcd3b4b42ae3e9d820021225119e8468422d01160da443ffc0f9abdac7e9b093f4c0305cd0477a62e9b298167164d434d90d3a868a034701a241b2eb4be0cbc866e033323ffc126c3aa503d92311c089a16320b9833be1a7ca6420d413e74081d40b815cd014a081748559027f40b1827f0fece03841d051d0c86e5037401c801b9e07345f1d052807ff901c114ae0a5603e221f358126274d20532ea24dc1c122159d036f3435421aa511fe068d034701ae80d3a09074473811c8081c849142660150447de85080aa11d9043088365d0d9886cd46cf21a281a2e068d068f834d81a9c06b8035a81a801b7e0d1e0dc1901e0120e847e023e0983c208484d5429a828bc2a84122111ce0472020721245099822c8428484d59e8e0aef50dd00de606fb01c741d0c402b1f974065967521328f42c3ffc7fb2401f03bb2bcde02e410010a408a3f421a89a7820023ffc805207cd601d900fc8074856906478192439a4065c532a218541ccc8e67439aa1b941b9c06e9039001c180e300e270583214140a408a3f421b09a78244a2a98151c127f4c6b0c96032ea32dd4ca88616032a039990e6a9cd2437281ba41cae0e5602d3015a40b982d5e0e7cbd0f0e810fff2012891f84bb7008a1ffe0500028083ddd0f64bac37a093f351ef12be390c2c061507332399d0e6a86e506e701ba41cae073e06f781c180e300e27072b0f42c0800865e47ff816980ad20b0642b802bbc106c88371ff3032dd192c2bc143e2214140cf02bed0333214d87fda851405478fd31147e848142648269d094a09af42763e4087ff81f35090436f35fa621aa114fe578a1ffe065902d722d5d08e0047902e601f1139a407cd447f8dbcd3b9e241e09108bb747ff81534153c1b8350b901b791b7c8dbf437021a281a2e068d034701a481a6c0d4e035681a500d1806cd0356076544e860f7744db026bd09b087cd5da001f1136cc07765f480f77d705a0c667f09048845dba3ffc0ab80aa702ac82ad87a382bbd4374037d80e06070e07430cdec0eec85281f970fa407ef8854d054f06e0d7bbea172036f236f91b7e86e0463301a281a2e068d034701a481a6c0d4e035681a500d1806cd0356026bd09b09d951c16826d8120e883e02072133810ae05e8422f27e38eee4100109128cbe47ff8fcd47bc4af8e430b039991cce87354372837380dd20e57039f037bc0e0c07180713839580ad20b0642b8015d815de05a6041b220dc7e6e3f4c432c816b916ae893f023c81730096c87c44336a734812ac2bed129b01f351eeebac31e823a9387ff832dd192c07c44282814800f9a88ff16740dbcd081c8d4e4354a13300d14068e034881a7410be8907423923bd8244a12a8240c1c811c8c86e50374839980e8026544fa50c1f1ef121c811c8c86e50374839980e809f4a7e403e9f43ac03c1c1f4c04fe7e35079c07a381a207d38bdf742acac9c8244a32f90a503e9f424c814c414cc0fb707df01a21f87c319d607cfbd47dfc2bbc532a239990dca0e5e7d63069d0483a11f808f8040e4248a13040a6a0550428b0a17837221ba90dca0dd6039001cd84ca80584456b2c7882ee21564156c3d1c15dea1ba00e1c07301f682307c3b208d974345034d87bc487204390a39190dca0dce037481ca41ccc072c03a0019750cb88b8f02b4819240b600be742d30329c0b5887c942382b569f588be394ca807204390a39190dca0dce037481ca40e580740032ea19710bb88b8f02b4819240b600be742d3030780c180ca702d6213e00f9284701efca23fc3bc6241e08008e66439aa1b940dd20720072b83958171e056902d80fa35160c85a6058f82bbc0b58a43d7d1306881f4e21565f1b41225197cba1345c382ed91cbc8730437281ba00dc80e6603912f8e859b3b31859b3de485c7bdc185d7a15705d7434d97ba41a72171e056902c521c910e4a87264372837380dd00729073301c840e5a2b6e0b090b8f02b4858a82ccbe46859b2b0d82002cc8472fe20da0910848a044fbe3a9b178ee6832f21af936aa35fe0c281f527ba61d760dbc8dbe46dfa1a281a2e068d06a701a980d9a04d844d7a76507c3e267e13fc45be0c281fc21a9c8d4f4354a1a281a2e068e0344834f80d680d67034e8ed5d76a49dee108cd6920912874143a221b941bac0e5e037e1afe8211044e963e0f1682072223810ae117a0980097f4cbd0d4e435421a280d1a0d6f035d24708447045e83742bee848729f0c487caef50dd0b3460ab210375668a1bf10dd00dd6039a09769737c87444fa104b51366a1ba01b9e0722039a0ac05388c1924108c16ba4bb4a7d0737d0bb7442f013380afa85fa0bd13ddc42940185009d83dcf436a21b550dac8daf43450345c0d1a0d1f035281a900d500698593b0528030a016f0731837e4457fa1a2829b4068975650856120f04884248aaf3c447416f1ef8c12251becf79a1edc0f761668ac79830a016f1ef0c3f7d0b441fd27bdc1fda4e4839e81cfe39638244a1a20196e873e473fa1b940dd006f903980b34481dc14a162343738733c1675664ceaa973d0ec1e1a0c0d07054fbada85dba19790bc80618030c874c83de4365d0d1406957b8d06147b75068a034681b59ce6c2edd5906197a4c2094ca0bb88649131a05ae99bc0eef99bc0771830a07e19ee1846082d1071d02c14745408a2af620bb88cbe461b018701fbe85a25f1b33780ef30ec707672a7295d090db829e8323c22c28745474721b940dd0072903968436d0b4cae860dbc8dbf5d4481a280d1a36880f6b05dc465f218f00c7a063e07ab01fa87b3607f1430a016f1b17c12257aa0bd82439021c890dca06e806f701be40e5c0de603980f62c7a72849a455ba40082002122509243d5144338cc6908ca8ab704a30bb683440f5e97a8e3d6e080d294ac0dd0072d7a3d04895eb6a12b0095c05da439821cc50dd006e9073f8379c119e8558196f04004244a12690df286fa46fb21b941b9c06e806ef81bc41cbc0def06e781769176cbd55440f010d810ce331a4583211950a02f52e08008481441b22dbcd8a4b248240cf511156e0aa602ac0f521ea54162044f494e949401cfa4a748e7f437401cc1298412257a7486e4437281bc41cae04684d9922518094016b60d10f4ae080087204390a1c890dca0dce037401cb01bcc08cf42342c1ed109c04250b5d101a437401c880e5a332c42a90f4894a62a52b7a3d08cf4200296b1164eecde0b929516183e196a0bb886e44375297910dca0dd6039001cd84ca805844583a15a80c1c2f9e0dca06e90733039197c7415a564a4f4150b781e220dd00730204d3b65176f3b5879ff054002650154114dc05343fc506881e7e216f03ea4efe90b323cf642de0fde8f2921405da8416f00bb8bccd43010f371132e365104d7a35390d50868a034681fb11aac06de035d09ae458f2bc6005f3a1ba01f2e872a0396829584e5ef3420bb887b95dfe83b9d71eeaceb437409ae40e54072d05f3a16c00b4c064905c7aba1820022edd0bb8bc841db0017a109b089af46cba1b311b3c84be03450345c1a3e0695069b01ae00d8a06d1036a01a501a3c3c9603dcaeff41dceb8f7459b0b3ad705a06e8135c8adfc5bb4890746eb839fc1cbc8470041f01b94081c874103a4010a810ae04cc041b211791f2e84420214a2b7c78822f9e0cbcb1005a81810740f60bc895e46211790c4289de70b50ee742808d5b83f643ffc0c68862a0278011782ce417d078f804d8426103e1914ae38f7437426ec87ff835391a9e86a84354a1a281a2e068d0347034f80d6206b406d301b781ace0d2e035d01b180dac069d1e1caf1541dce96ff461f81fb10f6085016add065e4265015000aa0bc570333291ed0c52121d0c69100f0537a1a182ee2b3ad71eeadda535c81ba01cbc8be7473f81b940e8207481e2083e5d099405401d49a15410a680c3f3f1b0cbe452b0329c21b6865c52f8a2a3c174c455e0bb8865e465f21ee577fa0ee75c7ba2cd859d686e816ed29ae41cbc8e5f45f3a1b941b9c074103a30f04c0c688c56467b819e40cf005504336a1728782c0f97452b01518194e04d10df6a48f93ada9d7c08fcec6e176e865e465f21878187c05f6061f819990f60867804ff819b50b94053d0e8d8eff01f0c8f975277815410a6a275f4c9705005f210a5602a329c78244219790b780fde11a80eeac59783bbc53f801ec177ac8d4e435421aa50d14068d0347034f81b2e06de035d01b580d3a107f0637240a86d0006664773a33dc08c2846042a8212784c96abcf477b0bb7426c226bd4e841425025f02fbc09840f974207231bd50c20f8644cb010b40dac853a03dca1a3413fe0546034e06570120e8470064b0a2785dba197976c005e8426c226bd1b2e868a035c01b5018de8c6e5d3b03b9d6d00958c44efb85a85dba177477180c6e52d501b510daa86d65b288d9840d140d17034681ee50f6086a506cb81a900d5009ff026c226bd4e862ad11da003e5d1dcea86107c3215180a74aa8e09108bb7432f21814189e062604d7a35390d5086a9434501a340d1c0689069f035bc1b2e06ba036b01a74504c8c6f43390da000aa08ee74230a11810950054550e0264b85dba1814181e04ce12d5096900afa8420081d068952d52822d0d140605211f0bb746a721aa10d14068d06cb81b58364817a20b781fc2120e850d423e014d481a4239c2874133008fc96f66a323d9a14ae0a5603e2aab4c3e741a20167eed160a74112158a32743131d8f7f9c7baad780dd00722039a36ef93300bb782002177115ae056c05f3a20d9116e94b6141e140e362850aa20fe115a135eba7609b106881ba8ba749d8c0ebf8176eb7d7023021144114c2bd81d8da1a280da80c6e52a0a31381b7c86e142f42345c1a3e2a85034a01a85d8441a241a4e0d3e76110d070dc1a982c6fae06de46df21b850d140d17068f81a540d2806a1023021144114c3908081d052575ef0a9f1d6a86e0d0dbc8dbf434501a340d18ebe60d2a869843450347c1b5ee7360d2a06be75b90bb7562c8aa2154ba3adc435f235f91afe86c152d221a281a2e068d068f81a941b2e06a4036b01aa818debade42ee82fbc135c8857133f0bb7519da5ee857fae9f857f4197946a02c9b03332b04160e41221122e07d453f70eaec7582868a03448e9f1756486a8435521a341a3e0d2e036081185083c2bfe0d70b64f0d750692034a835380d7c046152f3088e90118eac90d12868a06a701af809b08afe426039bc9d3e210390d5086aa43468347c1a5c06c148231180153c28d4058202c1c37070488429a025f809b0a23e0354212450d1a05442bc31b1f0d750488449b0ea540922879642a0ab8b8226ba84853b1bb08265026bd1a9c86a8434501a341aac0d5f035d0136966d41b794e9636fe0cbc853404bf3a8285cb014f025241541446e8c361b7e868d4fe504615c880460826c226bd74ec8d2e4346835fd3f341185591e11820cbcba0945238e9650cc8079203bc227f814ac0a5707cfa3e395c7a3a62165f210390d529b74720506894346279dd0d14068d023e034d80d40337c206904fe1d1da166471ee86e806e781c880e683a431d26a3bd80f0cc43e7496077074410b371d22a1e740fa407d45d1e87d69aa18be61c4341ea00fd00eee459b83f9d1fbca65415bc2bb785dba197974628618030c83c781ddc8635436a24ca1ce9c12210cbcba224297029781e0c0a56052b81f210f80ace8171e8103908fc04cc47df3a0c1d0e0295814ae0edf59c48ede9d088e7bc6fc8868a03448365c0dbc39d3083fb88795dba9ae532a4e7bc6fc8868a03448e74dce6c3bd80f0c25ba621f39c042cc8e81513fce76e0910b9fe423502358123e0f1e03c927289cfc8980dcf6c293c57202b0055370bb7432f218600c320eee431aa1b510d140689029439d38dc1a4b9dbf24e771153e0a4f1cf0a16783eb41a251a3c868a068f81af80da80d9e4c0539db5cb1b9dd83d0a16887a342cfce95ce7680b3c1dd20b3c0b3f03eb0e7292114117d08471b36836b236bd0d1a0d1f034e01a61ce64b24463742439735c243e6fc8868a0344834f80dbc1b831bf307ec967408ee44c8c103a6f9c39b872eb0734073fa6ce85dba17a1555c8c0f21210488432f214b414bc0f0603e901f680fba077044ff39ab8230a118108386936730607d4459b81f5958f286e8073f814a04fdc39855cc602bfd15fc94da1cc782edd196ea5cb463f818080bd085fa026c2353d192c0d1703e02359c2864196421b685f4555706be436021b050d14068e068f81a25902c197572f01972091285281cbea1ba1c7b41001108cd23a0e680e7f12ed299500cbaa6754653819495e0ce5b50f0c0f1e03c901da913fc0528621f0b375551052872a5071d0398043790bb48489465f2abad225c868048990488459b8aa2123062a5d13920759908c2848a0818824dc62580484442b0103908aca61f1a2d0bb7432f2e491198e0fd605df017880cc0066203bc227f86a8607f555a581fc1166e37e4434501a241a7c0da61c98810397204b928069ba1a710c6a8d17034681b481a5c2bc50c4304884a6d0462123328aff4253035fd0922868d4a8f390252eb81a7122ca45be176e865e5c84a18600c3207e80777227f8722c0fde5c7ba1ba01fce8734568d0b37031aa1b59483e868d0a6d2420820f2a89869f21a810d14068d06a72747859baa78827f38f9824421245110c1031422f22cd822b41221121e890e442b010b45a2c89af449b8e20c3544e2301dcce3d209128df6039827dd97cc0c138176e876e5c68a2838579c3776076fa15185c7a38e20487279dc0d3a840e434701aa531cc23d871b8842d168b226bd08e47742081c86895366a1a280dd00d4e071301c64135e850502648a3e8200212250bb88ede5c58220dc4d9a8c9603740373c0e54072d073f8436d106c865d465ba17f40ee88b8f16ed2918c116e287e45aba397908f005a64372812690b6c0b6e038030789c53a1a250d140d360487a11c00ee88b8f064b287e85dbada4c081c88fe0487234dd0d3aad10068b81a383d18076d435201aa40d80053a026c226bd4e8604c4442f03b7d0bf4054602bf0157540e43b9e6a862f981c430b26c588c380471030b361c020c139c40c1a341a5c117a09108bb7432f2e1311a6c8d37434e21a750d140d17034681a380d120d2703528365c1b4c0d26035201b481a5c06ba035489d0c09b089af5c168e1650802041d0a12825fc133e845e4302811590c6884a80310a19c82a842edd0cbcad10020721311099c085705f7811790c68888e462b233dd0b3c2edd121e890e5c1ba1a251a2c868c43450345c0d1a0d4706a701a980d4004d844d7ae0a1107c042d0f3e0b4b9840cab611a9c86a8434501a341a7c0d2e1c142e05808e8ddae0910842d0207210745582117a0910890f44872e0490d140689156c2353d0d508d17034681a681a5c38160248a11d9094c041c08bd0488449b811c4349a117a09108695034c8353855b084d844d7a3459107c042d068b811d90d28048a43f5048855e70ddd06fea090f4487211c811ce2d160207241f90d1284a604a701a290b3434d90d3a868a034701a240d5298ee08008412020a83f1958f286e8037701c880870df524b34a72455290488434a834d808c284604487a2439126e041c042b0129883f419280c909f32166c08a708be84608200217710ac20562058307e195872dda8200217710834097604bb812f0097a0ef603ce81ea01eae0411020a01db113fc05281baf0de85154c055617cc0ded1609c37740797a27fc3cb41e6547dcb7ac0797abcc508e00f46567a85118276087ad6eb40f46479b22e9c08b82dda59e32397911ec42ce5f3037881bc9aaf38609c37760797a3cd90a8c055d471ba1b940e182546394507995091ade301e5eaf3142380dd7c288c152455d686e8038b212282a88dda80f32abce1bba01e590a78112e437401c646eec0f36451f223d8121c9e77034ea45a531dc9d3459d0ce1a12fc04d84cb4288f81a9c88e703450b4400d12aa6e5a2c103a197c8a7707a32b76958580e5e437281d040cdab1cb431684f895770716821c21bb90dd02c791e8d0f4656ed2b1e51cbc86e8037281c580e3207413b71040042ee211746c5e372d420d025dc09780ef603ce81ea01eae041103d0a16900a5004fe17cc0dced0a000f2f5b98b0399b9b2295814ae0f3659c48799982703cbd6e5c854613410f3697bf302082a30aa90e4c422d98034dc950f0c0f1e03c901e210b480528027f310f8200217716c8c371542b102b180fa407e813dd814a009fc2f981b8b8bf65b8b41400609c1ee26dc28a4702ac0dba10b4836546e1b0d970354274392ee294440dd00dcf03910dbd808008489465f2ac294b588ba705d3019b5172e049a437ca1b941bbe06f102342233d4a52b3060800b12e5b25ada584d7a1361099804cd4c1f040042ee2be3d4ca80aee057789afc2c241f501fbc04fe052b0295c1f2eb3891f0d0528027f0da116d0a07d407ef0da380f72850017cc059f4556c2adc445b01ba01c1c07191b530da4c6d7c8d4e4354a1a280d1c0d3e034e82439121e88f61ad603e5d08f8047e1325a11c420741001135ea743026483e5d0a8c35ac57e6210c40dca0836437c81c000e18074103a40c129089009f659cea23390c5a27a112933417824421a250d189e77434501a3411ec0d3606a701ae00d4035ac04d7a3e5d145e090f423e015410938992e1b2e868a069b0353956c4c425943cc139370686de46dfa1a280d1a0d4e034601b34ecac16913524d9f16d02b6650fa9367d5f3107b943f621401abccd9947ef4d9910a0005011b260d9cd0b32367418273668958487d48244219796cd2852d052f812380cc20cc603db2b2ac7af4d99c6cca1ee66cca2c9a0f6105a456132ad203ea03f79b3049fc1432c12252cfa25ac45d382e9836c8303a53dc01269609c25fd139707b9955b2b018362ad93c36341b510dac868a034681a25669cd50cd9242e580b10044908af0b25858342edd0cbc8639063b83f580fe085a415702291c0ab004fe052b0295c1f3e8f8e5ad00a1d40f7c87b45b182ac0550c4373e5f56929a176e85dc432f232f91ffe0af61ab5218e00c72063a063b031dc198e0664076701da00f240f2707ab83ef81fac07f907ff017880cc407fc425a8d7d913ee0ab702ac014043ca887b442e0814a06b40287507cfa3e3955b886e8039501cb41cfe05a1199c03258196e865d486da19500ca405fd02d309d18336c2d1d63cc14a1af9c19754ca2197209fc068802e08d5b16b3e35431ad18d7816aee35e86b030c960a0b0571057f21af90d80868a034701a240d3aaabe0b422ab61576a1ba00e320e7f1ac783e7d6b801e77199c0cce51cbc86e50723839386b860400530b215c00ae8040e441b8ba18106c85861990ac4680ca4d706151c0a8f1add84898244a23d86b708a8e05478cce06672a77a22730489423e823f866703339472f21b9426f8849213d3a87d50ca4cc86116c05460ee70bf314b9686e5032909e9c9be4219841b416640feab15655db05406ad70a56052b83e7d1f1cb543143a81ed16b20859903faa23fc112c32b11abda15003df4d62011fe357b42a0024396af68d3642a6ab729abb8d60508f81034429a811c857621436121c9e77034ea1a380d5206c06ae1090e55600a3685a38adfd662c34f90d40868a0346835380d7c068c12f30b3f420742d1c112cc4ba4e7ab3ca09947c8e176e865e47ff8d44d185e0618030c818680cca0ec703b283c780f2007a807db81fa01fde07fe07fb212d409fc35410f2901ef10a5006881aa3818d50da886d6434501a340d12069c06bfa87b82cc817041fceb110620f06d4565986d682760d4690d04054d054f8d4e40b82351b6a690a5603e721328135e9e1b13cd0fe7555b0b1f14d722c5f12318b7690dd00e5e472fa1cc50e5a0e7f0372837380dd20e7703a081bf80e4a073a06f38c74d154c055663a90b471fcf052825cd351608c621530ed3425fc59f6854e09b10fff19bc03fdc0ffa0762076301e340f1c07a603ec01f640fcc0fee027f0d3f50a00d242176e899704cb017a161f0164a1b2f349369f706e80e1d34bf1a7c2291d9c743ffc0a502f98153c23f990b3234e9167cad05d609c0fff07bba22d867ae33c30f650400424423ffc154e337b437ca1be91bec8df74372837380dd006e9037881c341b9e0709182703ddd116c0466444b011240f6489b7041b227bd085404d0026481f35135ea74d19e3211f01a9c86a94248a1a280d1c0689034ea4aa87ff81554155c055107f3214a0167c321a0244a32f91ffe2f98167ca1bc50dca06f907078c1381eeeb499045b0cf0c0cda87b25825229dc0a7c04c903e221269135e897e025281aa5447c068e082121a759be43ffc1eee88b603168b329678626de1ffe0fe65a468cd647bbc13284d7c211c513c14a0080085dc47ff822d8167c344f42ae02a9c155c08c719bda1be50df48df646fba1bf10dca0dce037401ba41bac070a039201d140e1a0734038481d1068a289b75a2e0275d097c0847026c265a160768d4e4215010c80d1409f64344818b0081c8be74473813183e241771197c8fff0623831180cda8be74316827d909a226820f9b05dc59c10cbe99c703ffc5f3033c303d92cf5c67cc04004244a32f91ffe3425438621c350e1c8e1e4372837380dd006e90378838dc0e240742038c81c08119cab9a0211011280abab03b424d210c4086404b142ea819b54d040a7703e6a141451f4100168203417046721088607684321824027bd0aba89b755cd21c250dd23a1e0de28de7437281ba40e82071e15cd055d820021771197cb3f7046721bc50de486e506e70383c1ccc0741182521c94136e0432027d2c0ed0c58062d021202f9d0cda86220677058c8200232f91ffe044202110c0ed086409ef44fb21364136e862d187681c250f8886e9053bb079820021be50df48df74372837380dd206f1038681c24119c89b70211027bd0864c0ee09108fff053f815180f9aa74d19e3211f009228a6e02a821ae10d74868a034681a240d50a1c63cee090e4ee7a871820021225197c8896046721bc50de48de74372837380dd206f9038001c140e18074103a401bf80e080e16039281d180e3c339d42a8815500a900549024d219b50b9c0c470677a1291607e09d744278144026441225197cab9a02aea14f00a7a049a4336a17540c5a04b14340a27d94890051e4a6d0fff052b0295c0f9a87c453a68b3a0579c27434354a1a380d3aaa6e09f4862c031682f9d0cda85cc607f0472121f048944b3812c824d412d40b42332d078b03af81f8c07f603c503d181f5c07f403f901f581d7e335d45238295814ae07cc47c3a13f859d0305002072af3808fc1d6a4e8704fe19ac214000f74852864c5332f4344014a00b8226cd437406c781cfe3338199ca39790e6286e5037481be41c8e0e4e06f381618668632620f7504004244a22d849d608ce53bd01088093488364433311a926e0cbe8244a1d050e8886e506eb039780df805da56770bb68344017057c8414a198ac94e94a5c406a0e8286e5072f2dda8244a1d050e8886e506eb01bc598c41001086204320a45040042ee21588158cc4920800886722a90724072f01bf169accb7d10ee074c074f01d601d6c076003b203b3c09fc05c1163caadfc59bc06e8073f81a205bb4ac5f072f2397d0e6286e506e701ba41c1e0e77037f038580e740de702002122565c43115588483a9909b830e94231010c008b40836424d21090108c084705cb0c5700948b203572d0aa602ab01561916c10010912b2af1944211a4092c092e03c201e440f280410041381a2196841df5112ccac6657e889603bea13f40b8232bc163e21ba00ddc043918280cb041dfc88b6194e08cf98fb86e0d81cc1704657089f7028003bf963ee1b8365672c7c437401bb80872329c08d13050607304fe63fb08b6194e08ce820021225105c082f043f811000882092f024c01d980ed22fed1947a15600a0205c1163e21ba01cfeca5a0de28de7437281ba40e82073148bb329346e70397c81341c940e74319405c78b17846721bc51bce86e5037481d040e62b74609fcca1a619eb76a08008489465f2c94d170e05c402e303c5c0f480faf03f201fe0199c06680344017651cbc8e5f4398a1b941b9c06e90372039381cee0725039d0379c64c03212593103dd9116c0596446722198d814c7dc3706c13a0bb88c5e02800140464b0058a458ba2ffc3124100118bc044904630bb7841b412210cbcb21b4296014b814bc079d03e903ed80fbc322643440170463de2dda53980b17c58f2a6b9072f2397d0e6286e80372837380dd2072d073f839dc0e8206fe039281ce81bce322b191622a980aac050063a9310963a70558052b0c4240f909ee00f6d321e455b82a980aac05580280014040b82c72a622a320c08032dd1834432028244a1d050e889b0a4372837580de206fc5b390e5e4398a1b940dd206e406f3b20683a0a1d110dca0dd6037881bf18844c3e820041a740d54ab620aaac65263dc8ef6078381e180b82c43e176e859a15418aa1815fca7ee54e706de46dfa1a280d1a0d4e035f01b345d00463258cc122663b685c117cc0c7a10a00304e1edd31e3154fa38f91bac0732204d0a57052b01f050f92ace81826211f80998c13e625605c163ab09af426c241e4132ec3e25f30c74a0a02c6e6628ac41e62ee8aa602ab015600a00050118daac138797cadfc58f2acde16ed2b17c0dd00e5e472fa1cc51cfe06e506e701ba41cee06fe039d0379c171e2ec458d1211258c04c5e063241026472f2397d0e6087314372837380dd006e9037201be41c9c0e77037f01ce81cfe0de7129d0c6505d88844902002122508ca845a022c01269106c8b960252210a15cb4420c22c6436e08c80b8f0813239791cbe87304398a1b941b9c06e8037481b900df20e4e073b81ce81cfe0de70200294e85d88842404230ae492d7a908322c7304e0f7b040042ee232f962d485f1061b030dc0c38310745c78ba89089204245725040058ada1eb008220414163cab3785bb486e80398a1bb80dd20de7021cb108829e04e982ee232f9620eade9163ca9ae459bc2dda4374039791cbe8731588481cb40dca0dce037481d040dfc0725039d0379c171e04004244a177118bc2dc4422482b78108c2b924467216292d7aaa9605ff011680b22059213e8092a50c48849a42a8a600823426c2d6d2cc48c5dbc10010bb88562056301fa41fae05c117a1311e82cd0aa0c607a2a86153a0afe8244ab37858be049a422d02e9c2cb42e3c21a4af430b590e5e4398a1b940dd20de760ff31095bb5048842350235808d80f1f07932718845b30898a1804898244aac2959f2a5ac45cb01bc5174e44e21b2e8d9e43450347c1a9c0d1e231508cf5236846885dba25fc098040860910aac64cb4235390d5288e6034501a38eba414d012fc04d84e6c04e48200212251cbc8731437281ba40df20e4e06f3823390892044a181da126910cc043105d38166126f88625053f82a3849f4875646afa1328848422d8611230c4437281b900df20e3f072701d040e90308460ef04004244a1bc40e48074504672112408940896181da2198086430ae43a123a1d0e888dce0374837580e1a0709037e2d858244a1771197cb09402eca2e98174e066d424d21be91bec8df746e701ba00dd2070d039a01c24136e04f944f7a16400c58055105f3a466d6acc32f90bac05ca0587819b50b2c8549031681ca113ec8dd61c3f073156c0a1ba408920de7119d0489465f21759682413110bba267e119e84684224811280800a52109130e870cdb0548096308b618388233908922d8216c085d98200212250bb88cbe4378a1bc91bce86e506e701ba40df20e6603a081bf80e4a0746039881765174e0ba6024d219b50a7c044a0da02c0fc11de05aa05f3a20d922c2062c02693041841baf308eb509af96e5b03982a30a3f8207220dd7574383c0e18b3d21c6e871e437281ba41c1e070c06f3add7870781c31314c466c0c4416320b342a8359fb1b10080126821f2f048845dba46313bc6068d035001ae80dac090e4487a11f4552684914344a34790938068a068f815411a9c0d9e04d7a1361132e09df498f040042ee2c0105fd4897604bb812f0097a077c03cf01ea40f5805c0034409b350dd0071617a88c031116cbb164d042dcb079b23cbd14ac054604f7a434d7e6410010912887f022001104125e076603b48bfb40b802dcb0753abfd80a00233a0de28de7437281ba41c9c074103988aa9c5b963a9e156e1006555108ce83fa2fe682e80b3d90aecaa2e080085dc57e121588158c0f0f07d383f5c0d100b8616e581ee10a0008b6134103e5914ac05460244abf310dca06f90727093ac0b2ca7a7207f04894378838dc1cbc08ce42aea2ed90bb4894612fe903f878b0befd0a00bc9e0d100b86065f2be905f708cd617ba2ad697d58233d08008458041b21b910dd486e506eb01c801cbc07361674af8f8378a37990dca06e80372039980e449c46560286e446e7a1b940dd00e37072f01cf81bec2f99172027df97ba253a8dc1a1b791b7e868a0346834d81a9c068c55b1251159e50b864d4d265456cb2f3949e30b8f05db239791cbe87304372837380dd006e40394839980e5807221580ab6f82ee232f95ee4863c031f0bdd04a748e7e46e701cb15ce4295c5c7a3e3e080085dc563caadfc4d722c2c037401c585e90897604bb812f0097a2f510244a2e3c0ad20bb6472f21b940df22f55179883cbd116c2d5856a6827bd095a126a08e008e70bbd232583ccc15580ab0050103cb225fc32d084700473814443cccac044ca8b1c2171e2f3645aba325823d41128887410010bb8874254df2373812ee04bc0386a9098392a41e05db4140123f42e3c0b80056902d6250ac86f4778c487c2bd85d5e8ab70553015580ab0050002808bc985b961eea09128cbe45c781704176c8e5e472fa1cc10e6286e506e701ba00dd206e40727039dc0e2a072c0377039fc1bce253a177e0bc145dec853207b72778c121e8470047381f05192c289a080085dc42b082b18158e07e905eb02d5d191e6db608008489443f81100104c043908cb040042ee232f95dd485f1061b8187019ae0791041b211605d722cba08008489465f231785db685c402e301e300f480668041b21160165e859642bc862e8200212255daa841802368237d73741704204c8e5e439821cc50dca06e8037481b900df20e4e073b839fc1bce253a17622b72c797c10010912a7f4441b211605d682eb902cc22e9c174c277a09350400421b0219826f8844a08cb05dc465f231780c122ded4b97068802ee232f95d2c85f002f8830dc0c380cd7033601d980f2207f4420022e3c0b820bb65585239790dca06e40727020d908b00866165d04004244ab9e510fe04400497812600ed208ce4378a379d0dca06e903a081cc45ba23afe171e05c11585240995b88add05b030bb74a1281361135e85e842100303c2bf410010912ae5c420c0106408da08df024b024b80f280f1645dba1771171e05c1086f21ba00e5a073402d6a32580c92078045f3aaf3811ce060202f42261ccb44100109128cbe5723a2e1c0b8805c603d201f900bb28e5e4398a1b940dd206e407270379c106c84580467a21982cb4b8ed1f5c85c1081321cc91bac0e3e154fa295c0f8288e702609968970a83d180fec0fc6020021225197c85c10d8f09b35106c86e8022c039fc5c4886e5072f02ed90bb485c902e402e9c174c6bee08008489437c8391c1c9c2cf142c3021980b2c8ba705d309a08093487cc452b277a8200217715bfa8561056302b1c1fae0bd6062f02e3c0b821026563ca397d0dd00dce039681c940e740b5742c521625191e08960c49040056f621eb00828048945c781704176cac79523181cc50dd006e903770379c087250c20cfc18ba0bb88cbe56ee218f00c7a05ea02f682e3c18bc05c105db21cc10dd00738073f830b832d4b7515b32b74e09128bb65231ac608467227bd112c26de5b8824d9139e8170522ec100108b0045a041b26c4969f412213bc6090e4487a11f4107c047157b304004244a177118bc0b8f02e08adfc4d720bb652318b17c106c8e5e4398a116008620866037281ba41cee0de70467211280934937c45d3815480a94059853eca182431741225176c9440472f21cc50dca06e9037c8379c119e84684457127f820021225171e05c115bf8b0b0176c8836472f21cc508640430037281ba40df20e0f06f382339112c044a04db812690a9027be0894b5f208008e5e56ac21b94086241de0800848945d382e985aea849a4219137f8244a1771197c88960225012690df286fa46fb237dd0df886e506e701ba00dd20dd6039201c340e68070903a2026dc0cda84f942c8018b017ce856e031105898244a39790e6286e5037481be41bce08ce4225012690a904df208940b96046721bc50de48de74372837380dd2070c039281cc409f29b6a42c805d98244a1b911b9e86e5037401bc40e480e5e06fb0126908940b960db5223390b2217660d529d0e0910ad100487a243911cc1e7c168b09a85081c907e434503479129c0d4e035c01b501a3e0550426c2367809c40a6f02600a09831a41221085a08f704d7a12453a2e353a176e8d36434ea1a280d1c068906cb81aa4081c84d844d7a130132ec2e580b94049a4336a1520233c119326f9059a05730afe84e721074272c11a1119e845849950b7f20792c7f0e2d09b713df05c855df2ced197d04895585296b10b9240fe5614a4da4b590b370fd905404e7d0b270bb50bb74344a34790d140d1f06a70367809b089af4261253b837e2918d1bac0744200d05400265090c11fe41b510dac868a03468365c0d50765609128cbe46fb01cc0206e8b8702e20bae845b240f820021611160e8ad64b892cae527b891f95926949a164e089e44270b0684d7a133130f42edd0d128d1e43450347c1a9c06d406cf081f826c41a280d1a0689034e01aa156c491f9496aa52b22bd2a5007ff89f9150ca06cc4366a31b91a2e068d0315036581b0c0b9f02c2a80c9309273a83742bbd88beabe28ec286e04370627f04fc908cf421a083682bb0b0685cb0bb682e8262d86cb81b792a0c107410ae103a1a7c86a04350a1a280d1a0d1f06a701b500d9a06e159050618409f1b8306372b1f8637c1ba163cc2edd467a88fa0e600e860803245d87432c67820021771160e8584457782bb80ad42745106d2bb755bf840190e828e86437281ba00e40073456cb1006562506e446e7a1b940dd00e5e06fb103b881c85da87272393d0dca0dce072f01d0922ec45f408c0848848190114057b01d9008452bdb82ee21cd01cfe25da532a0329c3b7219760b0489f642b5018b05f3c2edd5820235015f10118508c0ac1c04530114457b01d901619231384a8285e8504581b59081c868d035414258637296a80dac840e434681074c9a41c310e1a86e506e7039780df40742522d0e5e0bb50488432f231b918de84e104e38271848fa15420dbc8dbe46dfa1a281a2e068d06a3835380d4c068c03668764156dcb00d370686de46dfa1b850d14068d068f81a540d1806a10230aaf942304a76408c2846055fe876404fe0a0b20d9a8d9e43468347c0d400d1e57cb05da528209ef82d10adfc4d722b12532a01ba0576e872256f106de46dfa1a280d1a0d4e034601b343b2098ee091084440443a3ba8230212212064045015ec076403b42174148188491911f0491824421b351b3c868d068f81a801a3c04914818840e825321f686cba1b351b3c868a03468347c1a6c06a0068f2a9b8230a118108880887477b05dc465f21924191e733a0e449aee171e056905db2161136ce1cc20b4426b915892adfc0dd0072256cb2b8a121f0cbe432ea1971191e6d5a0bb8873e473f21b941b9c0729073301cb00b4c0be74324815b85abc239c483c19b55734260617cf0b8f02b48b57865f234380d0a19b60dd0976a0b18ab92439226bdc80342ed9213e1632121e890e554ca215848de34fa0a681542489234de3b20a9d906cba367908c0868a068f834d81a3c1a4d120f0dcf4b6ca1ba01bec0e86138d90de932a010010ad2058242bb02bbc220c6c0618dc868a06d30c5695b2a1771171e0569058328ffc0aec0be742d3017f05abc10010bb885844583a15a815ac270517cf048946e7a5b650dd00ba706fb0abbd4be0126a11fe241e0fc4ab4c02cf0ac490dd006ee0200221d9103c10ea0b4426b9568d04564277013c409e090c24ca89fd20afa86be46bf235fd0d82a5a443450345c0d1a0d1f0693834f80d4a06de069301a901ace0d2e035d01b580d541b830230a118118deab2a02942b1e82442197924f008a61584212450a700cde0310024dc558a2b17135f048844d7a136109e009c6022b212284474154109b0899f428a81434262437d80e600e86148a90de884b265195752229c48de361e0b4296de4618ab7a0cbc8614115a21af94b48868a03142478935104008244234f91a7e868a068b81a541a6c069402302ab04487415d80ba005da472f21b941c8e0e4e4a5f1bcc197d06e8039806bf04ec044ba114e062a163d0488452b829580f8487ca4487a243908e44e2e461826a4135da1ba01becaa8255a2136214ac27431d5d09af556504d8929d21de54ba239fe09829a960b48a772176e84615322098ec4e74841d02ee84c484872243d085a083e081d2738176f052505270267d5584917139e4129822b4459069b4291c14ae0a5603cc21e6909fc09ae46a7292786a7c1b911b9e86e50374039781bec9f7e098826ba5526243e176e868906cbaa8d85dba2b9c4c1898f213fc9c9a197c85a15543073e196f045913df05a14a371af70de324eb490b07304fbf0489465f214c00a621576121c890f4244211c811ce4bba0b900c8f16bf2a91121d0488447f12c982442243d11cc1d7625dd05e842ba840e82caa4254727410b02074a97423049ca4717ca9ed4c168c3e4b6506be46bfa96910d14068d06cb81b780dac950615fe8afe45671b6f94c582edd52fc27ee0bd10572204305720bd1048847ff8102408140816043b810f4087c087e024801d301d3c0758075b01d800ec48764076781008091a04fe54a30695469721a613a42868a03468347c1b2e0d7f06d7a5b3834501b78dc1c14a1527430fc098091ca176eaa1e434106e0d0dbc8dbf434501a340d2a0d4e06bb81af80d9a10a504d7a13611d2c84be025a8a8b80bd089970607813341d4c87564280029580b422a2f1449875d85c329dc85dba13000bf404c203a8a8fd40ea88ebe429d0295c168e089614dc216e8170c0aff0ebb298d03aeaa764214a0e96425a859e85410a7f003a8a8fd40b80068814d3031bd0dac868d03540136109840754452ba9dc94e581a2053f88d4e54e301a280ea28d9705c309f901d4ca9be53a1040045dba26bd09b084c905c30a7710aa40a57052b01d510eac897e0265013340ea28ea642f42365d0d1406d4063721894116c09f6438621c350dca0dce037881b984d44929a4d48230c135e101a834aa34b90d30868a03468347c1b2e06a806d7a342845b03af9112c245d4db708ce91faa14001d4c9d854fc927a749070bb746a721aa10d14068d06cb81b58506c17a208008e865281a1ba010de086e2851110545cb02ed91cbc8e5f4398a1cc90dca0dce0374837581c1e0e1606f3838f809d288ce5302055d85dba30f817de04d8475f235390d5085a2034501a3449ca0d2e07532429413fe0e96425a82258116c08ce43440379d22bc86e905cb115a94c0a16f0176ea9850637a58490dac85fa32bb0bb745f702fbc26e02bfe5210075142e0a97385dbaa5e90c08060522250bb74637296900dac8afe43468303c8afc1a205266a93d063721b510daa86d646d7236bd0d140d17034681a381a3e0d6f06cb81a900d500d76034c09f90135e84d8485283a99099204cd026223a5947ea07564507012d40a8c05a1045b029585296867809cea4709249a1ba0363c0e26038c814140800a7a7139b228f94948043104672112041b42edd0c08060504d7a353d0d548d17068f81af00d82a24e176e85e846cba1b390d14068e069b0351c1a9c0d6606bb81af80da206d40359026bd09b08c6f548a04c485a38225813ae870a470b21b941b9c06f903a08397c176ca71b0bb505bc057fa18850cbc8672066f015a108ea050d4242228b8282422d84f7c2edd0cbca8e7547f831bd18dca8360310033d920b42edd0cbc8fff036a21b550dac868a068b81a341b0e06ca06cb8371c0d7806a806bf817a1135e8c0f030282bf9163c0b9f433e10b1824422edd0cbca8b44204812401d9c040202030a30818de8c6e541b018802b1805e846cba1b310d9a86ce43450345c0d1a068e06a701a980d6a0dbf0359026bd09b0866644cfa25f80cf20cf70281a4ac85dba1b510daa86d643450345c0d1a0d97035e01aa01afe05e844d7a303d449c2edd0cbca85f1437218e818ec066402f101988510e09af426c225fc51240c6e544c010390d12868c434501a341a6c0d77035f01a800b780aff528a0568842f0a22d0d140d77035f0a0582bec1b510d140689036401039085a085e0b6b06c206c3836980b0a9fde1a9c86a9435521a280d1c0d1f034481a740d82a1f221a4856e2d7b05bc057f22bfd121e890e441f810b8207425f80a6804d8531e850c84d7a1361099875ee176ea8650637a31b90b7827ee02f4296750c0a4446176e86d4540a9176837426cd852b0295c7bfc12210cbc88d6046b811b0123e079204070a1091b2e86cc4366a76140d140d170346835380da806a6035a836fc135e8c6f46372a0d80c40099f4816a19e5396c2edd0bd0a836436a21b590d14068d036401aa0135e8c0e060785b585dba197918de8c6e4310018140c4c735a4c208c17064b248f85dba17a1502a0c6f46372188009108bb7432f217a10c4c060504d7a35390d50868a034681b780d7406664296814b82a842d382b441b510dac868a034681a240d5009af426c21338ebdc2edd1b2e86cc46cf21a281a2e0d1f06a701b440da806c406d383478135e84d84637a31b90c0a27f70207225fc310c215c10bc09964957059e135ca7d98354050948c6430fc098044f61b2e8d9e43450347c1a9c06be068f026bd15fca5e63ba30bb74835017a118dc89974c8b048942d081769174c0ba713b0049a881329b351cbc86e80372839fc0e82065c432ea1771197c8649064782f9d0ca019b6191e45860bb88734073f819710cba8ca6205f08fe4c8f048846cba1b350d14068d035c01a80c0c43b990b481f86234276424ec086e806e7838980e320722039a039fc4f5a2798135d8ee78200217710ac20562077326dc03f0c9e840aba8489465f214f8128e6c02197c8e37471f21b941bac07410399019b5172e2eda080085dc465f294ac4a22276c4336a2e5c0a7c0bb6472f2397d0e6286e506e701ba40dfc074606f3812914c3808cf4da626fb417ce886704d301414194e148611ce103a197c85c905db239791cbe86e506e701d040e8c066d429f0323c4c38436e452c1dca197c9b641288819b5172e053e05db215751cbca4f70372838d854b4913865f411f0120ea74e064f272d86a721aa10d52868a034681a380d6206b4035d01a744e5a85504483a1420281c34f90d40868a0346835380d1806cd4e8705c816af06ea4da70be7933c0bb784d7a5095352c26fc26d41aa131dc132828e4168526343b5d0a003cba135ea414133f096f025c04d6865f2168449b224c6128da44885db41679231c19512e5c15182aec150851b41ca80e5a05a60b5d06e50e7d0b3f03c4212114e320d36434e21a750d14068d03470365c0dac06c04c05048953570cbe854fa6a9937589be84d9a86e805dba9c114e1a97560bb8a6541385098a02c24295c1dfe84c22c09040051ffa99500ad80b0742bc083685dba12191a6c869d434501a381b2e06a902f429bbc26c42edd0ab210375257a37d91a6c86e80345065a11b2e05e842fa013081dfe8c9621b70bb7430109b690ab210375257a37d91a6c869d437401a280d1c25cb436401aa4192e26bd135f05dc5366a1ba00e680e7f05f3a97084da0848653618d3683c4219244ca8197609128cbe46fb01cc01d0c10de42ed217200b929ab20ba8126a0d1406c8057389a9c2da42f9d0ada20da181e16d20dd00734073fa65c8244a32f91ccc8734437281ba01cbc0df60743043790bb48b9602e5043ac24d41300187e2fda3706a5d30dbd0c974b9f2654160f04cc081d04004ffe821b934641a240d4a06de020726e0c08e8090f4cb4234dd0d38869d4ef18345c0d1a068e06c781b480dac06a904d7a11d1345c21bc41b42edd080214250210025fc133e8605031a296d8310c2edd11fe090e469b21a750d14068e03448365c0d5209af426601334ec8c1221176e865e4297029781d5e07c8447f824391a6c869d434501a380d1206b406cb81aa4146ca5bb464f81330ec8c13040984040e426705e882ee299504bb4865d4583a16110c1c060017cf1dbb0bb90540026525bb82ee232f9194e065205f3a3238336c12210fa8078803ae8491823a040e8228846088b006d684d7a133102941a280d1a0d4e034601b3531dc91246a7c904c20742edd4c3c89af426701361098417a2168c11a20bfa19760e828b3f0372a4f082b4817342d641130252415d82dcc19790ccc958c48e909b709f30ad717cf05a00eed0d6646b3a1a281a2e068906a7a61e82a08a36868b869482072130426c43238210633be0bb88ca7032e2305c290c16d10d90868a035f0afe92f721331030c435c2ee42edd098404c120431d871a3d065e4346296a90d1a06284b730c8e030b065d84f704dc82cf07f592d98c6f82e68b5f8226817342524403c333432f90df286fc4372837581cbc074402ed22ed9174c448a0ce832de174c0c8f0cdb0b97059f90de84d7a293808c289ae423021074477a844409890aff421004d882ee21b910dd486e506eb01cf80e6c1dbb0cb905a420390b4648750e7f12e5a185432e4114408a0315a0bd0a4b71b2f068a069b24af82d201ba080d42d9d173c25cb487605da82ee21cd01cfe0be7432e217f065bc1b9473342bbc41b4329c32e429580f0284cd04d7a773c243414750a9828de0a4c14660b3c1e2a1b7e199a0a82124649b22eda0cbc8cde033885a992ce8c6e8344a1a310d14068d036a08614637c168449b2176a0d12868c434501a340da80dbf4b3d06be46bfa1a280d1a06de036b06e0c63742edd15fe9d3e15fd048845dba19794a9c241f0637a31b94ae4257e434501a241ade0d97036f07545081c848a12c022fb8284405e8457f218981afe866642a2a44588c4221588ccc12210d2a0d36035f0957908c084614487a2bf90950042c049b907e85dba95a415fe8afe45f7018104aaa868a06bb8568835f235fd0d80868a034681a380d121d51469701a744380118609108692034a834d80d7004614487a1541138e7772176e868906cb810390bd0847e05f711998a6d02bfd0d7c8d7f434501a343aa28d2e2063045c13df05dc465f218f00c7c16b6176e865e4314031380ccc902a0bd104cd0bd105dc465f218f00c7a32de197c8650033f013504fb4195465bc4ea09be417245db416182cb41ba073fc15e40c582cba091284a0499904004467a8fe0a15432f91bce911e4374833b88ad41b900df24026091089cf4272a10f04db491a00aba9d71438f222bc0dd293560c5a13ea0910890f4dbc090e83a0a1d110dca0dd60378839780df8405e197c8549033f033f809f085da484a870c83a0a3a190e8886e50374037580de20dcf037e24438244210f4087c13d21cbc8731437281ba40df20de74887056936ef0e5e176d0488454b815080a88937e174c062d165f061e19df058d0b390d56026d247b832f2357c0dbc0666431482a1c27a41410092284720a1b0bb642ed21720897c1cc549a886e9022c0379c467c39790e6286e503748379c119e8468422d1b4c8250890e4234410010892044a369b1d720c69048943a0a3a190e8886e50374037580de20dcf037e0233d486e402a0910865e452f05048345034d8243491f90de4915e46e702e580894912e0910846a046b0485847f8a3682c70c56924f840e865f21d040e9091922034937d48d90de7488f21ba40b90456a0dca4df208e2243e0d140d17124ba359c0a6a0472142f061e0c690488469f01ad045901246197c871d07430913c2aec38980e320505147f0cbe471ba38f90dca0dd603a081cc80cda85c8176d048948a9812690a90114748192477080104a8067ba42d832f2357c0dbc90f20dbc199a119e846844579b02836f25588637431bd351c13960a8a15420d14069508c10458360504004467a8fe0115e20da0a90045902aea9020467c1a04336c1be50df886e506eb039780e881b5b197d065e51fba13591a9c8d4f43450345c1abe06de0357090ec0ccc8a6f446f053d0cdb0e860d9e10de84a3855d837f04a483740df6868b8d678200210d410ce27da0d1a06722bc304004244a233d08d088af022c9b48821288368333218a4840422582344379d36182eda080085a10467a11a108b0088f106d044d13ad065e42a828fc44f3412210cbc8620033321b790dc2868a068f81ab40d4204914222029b8272435fc57fc1b510dac8daf434501a341a3e068906bf81a6120941999213217a210ae11820ae82bfa081c8afe421604608467a13e921a61bc60bb4855d43992375871f41c790dd2379e0d7c8d7f434501a340dbc06d6214504ae0bb505dc4583230582c2412211a7c23f34229049182240468876ba14043cac3a590a021d461aac0d5f2da70629029c06668f428519832b077ec3f5489fe05dba1979476485e605e7018e818ee0664076701e481eae0f9f429308f69166e23b30fe123d103da28dc913fe07be42a0013283dba9164436323b303f821850404623b90230a1181088823bd434503538135e84cc0207288d91a2c847c02a08345c0d6a28da09108689069f0748820741a551a5c868a034681a240d50783240061fd64714078103e701e680eac07c803e503cd8471a052811c921f3140060f97430a08e5c3acc97710222011850d2a8d2e434501a341b2e06de035423468200216e8171e10de4f05142983d728dc913fe07b548c1238c859b83e5d40061f320910865e429308d6d0a5c0a5e075783c181e6e079d03e881f6846f48b3703ea2800c3eb48dc01ebca37244ff81ed9099421b1434522d5820028568244c8d9008c288870f4b81f593d0a05195001811f80fa8840e430a2208834aa34b90d14068d06cb81aa03b2020230f4b89af824428ce84604840a040b010f0087a0e9e076388d14117e8695469721a610d14068d068f8365c0dbc06a806d786e0d1a142cdc0ebaa0031d7d0bb74ec8013613a428c6e44d7a2fbc0c0a17a209108bb7440b8103008d408d6077b03c7808060907469b234dd0d38869d43450345c0d1a068e06cb81b780d480d2e035d01b580d521b83118d08c5c3b2004d84637a2fbc26242cdc0f10a0030f15065e4230a1e29400607884e92831bd138e062002a82150833341c810e448e46437281ba00dd20e6603a081cc00e807702176ea2c644b7025bc097004b9025d03d3845b004884244a8b640f2a84d546a721aa10d52868a034681a381a7c06b4036f034b80d74069d116406e0c08c28491449b01278126e07a2424d21541121e854002dd03cb913fe454e45a81356166e07a0500187a2835a1ede8244235391a9e868a068b834f80d6806ae11640124508880a6e200f047c02a0851985dba86d9152e054d02a0015080a822233514aa2af8157e0f3f07e708acd0d1406be10c2080e50c2815f609108489432f234f81aac06de0248a26d80ccc8936022201880093489ce437ca37d90df886ae437281ba01bac0d17072f01cf80e680744034b0770008c28b370fc10488432f2896044f41ead0f4b81355135e84c00ec8223fc1b2e86cd434501a341a6c06d8037101a801b7e090e4483a12450ccc8b77024e8188084bc122109128bb7432f218600c3407a8112da1a281a7c0491449b01110093489ce437ca37d90df886ae437281ba01bac0d17072f01cf80e680744034b0770008c28b371fbd06d40ebd22cdd0d141221176e865e441b8221c12fe224b449b012451a7ca23e434501860db9c1001091285dc424d21be51bec86e5037401c501b9e083644bb012f5091434f90d40868a0346835380d9a1d9009b1062009cb040e483f2777c344c86ec43d6040042442122543f021ee459b82cd841aa2174441b220dc098a22071105211f8441a868a069f0365c09229d90049b026bd093486a9437ca37d90d1c06e5037401a740e280e260483a141808e014461a9c21a9461309af82072832021201a2609108a2f02660103920fc8689468b21a281a2e0695069b01a50120e8456049b845e90f4a28bd08741070483c1001091286e4037c820d9093488373efd21d242660133505cc100142d617720800848945dba2af81e7e0f6f47afa81dd13fe061403f12157523328e37438e216e80dca0dce08a981b900dfc049a45c79c9f90d8a1a280d120d3e06cb8872d1e7e843a09109d9004d7a1aa10d52868d0347034b80d3a04614248a1221206209370207211f8483c1001091287a803de2856c7b3485390994219510d3079d0176e869506a70118509aa89af420e817d41a8e0d4e026204d5859b8868843428f3f407307a8430f1e73434503538135e86310ec821b310d9a8d17034681ac01aae408e401e8f3f03d4084953d0a097f026aa35390d50868a0346834f81a8c06b143070fde50018fe786df9b83859ba039836f01ae80a061b8302a8212210cbc8a6e0537812450ccc847c0229028d90cf412a60f60a0030f6306954697a1a280d1c06de06bb06e0c2a8425d8097a0f2f5092079690af8488824421a480d2a06b8022f21541093c223a093c093702a824680483c27fc0aba995c071ba1b940dc806f90388820d9093485060262823b8288c10010bb8a12144bb012f41e7e07a80797a84900f2ca12544bf8221c426a9d9046cba1b350d14068d034a81ab41aae046144db018c827342edd09b08d4e46a7a1a281a2e0d5606cb81ab8136c04e64803a30fc14dc05e842669fe28f4b9e8784ff86570192c144a0800a051108507f01421c2116041b220dc3d0e87bc44ff8f668244a373d41aa86e8030a037d83fc4893609350bb7455f02afc3f8681de176e84cc0266881f041fc8abe055f81014177e2039430a02cdd0344100109108bb7432f282e5166e0b36106408354106c8837020721a251a2c868c468f21a281a2e068d068f81a541a9c06b6035c01b500d280da706df8367809b09b8302f42154117de0634462b232fc0a72848a024f0115822f41b911b9e86ea437281ba01bac0e37072f01cf81d0c073602aea770104841001183e1d9046cba36790d140d1f069b03478081c8837041b27b650b7408ff121d04885053a76411b2e86cd46cf21a280d1a0d1f034a834d80d400d1e0230a10390838088609c589078200212254116040e441b820d90dc88dcf437521b940dd00dd6071b839780e7c0df6074301cd80aba9dc0024d224d8411c07b944ff87b08eb3216e80b92437a176e86894346234790d14068d068f835380da80dbf06cf01361370605e845f78c6f87f3a800c1fbc8614059ba06187b7a3d7d0fc089ff02aea38dd0e3a8e3e437281ba01bac0e6603a0839fc0e6477020afa8d7e4360a345c1a3e06a40355184385dba19790bca0618030c818d50da886d646d7a1a280d1a0d1f034481aa00d30103e081d200f4266204e830c863582002122540402037101c87a5d106e083643722373d0dd486e50374037581cbc073e06fb03a180e6c1dc00fee049a83f02800c3f142edd0c280b37101187a5d157c0abf02bea1af91afe868a034681b781a5c06ba036b06e0c08c28c6f44e3855084bf8221c3a161362176e865e42f2818600c320fe7500183f790c280b37031aa1b510dac868a034681a240d5075f2176e865e4ffb218600c320fe7500183f790c280b3704d7a44ec31ac100109128b860ffe820d93f9e782a0bb886ea4f6ca37580c2c0615039b0be78200212253fb4083643722373d0dd486e50374037581cbc073e06fb03a180e6c1dc0024d224d83fc486143fb9048844d7a79d91a9c847c03451eec83f622e58de6c1225176e88370f43a2af8157e1fc303f022e183c1487e245cb012690df28df6437e21b940dd00dd6072f01cf80e6807443b810614059b844442bec10010910848942aea65701c6e86e5037201be40e220836424d2141811dc09360288a12f809aa8d4e4345034f8271679ca080084894fc80157532b80e37438e21c790dca0dce037481b900df20711037f0379c09349f94041b2141811dc1b463d99048943b626ec1094011a213ee7df609da04c009cb04884fc1a18a427648634453701b510922868a023e1e72832f2199914de05504f3a06b8849b107e8f68814a0080084894f3787d640f0207ce07cf81e680f9007ca079b03b7d106c850003722373d0dd487b5437281ba01bac0e5e039f037d81d0c07360ee0012693dd68f97449b016e80c281d8e3b4904884f2287ba03e768ef6079f81ea01eae076c4280014041e5e879642a0013283d0e897f026aa35390d50868a0346834f80dbc1e72435d06e0c08f8055045370491820021225106c86e446e7a1ba90dca06e806eb039780e7c0df6074301cd83b80049a4f67024d83e449e5443f821500099406140f591edd85dba7bad0b741f18430a030980c2207e007ef076382f447c513ca0854002651eae8f67a7c00135e9eae46a72353d0d528a9702a001a281a2e068e0f2907a311aac06ae034e825fc136c142309c90bb74265013343ca41e8c44bf813611a9c8d4f4354a1a281a2e068e06ab0365c0d5c069d04db017a1187e50921a7c1246197c96d94dc410de8244219790a5c0a5e03e881f680fba1daa426507a1411fe1466176e865e431d031dc28d41b911b9e96d9437281ba00e7c0e860dad10de820021044f3f47914f65c78c50c281e220b9212923d781e520f2a07a313d2e1e87454b815080a821ebf428007af8773c1ee50c281ead135f0bb7432f2150009941eb1431d031dc0fe0851a430a0424035a478653d0e86141fbd08ff3ced0488432f235391a9e86a943450345c0d1c0689069f035580dbc06ae034e81039092289b60333211f80c400907449b89ce85dba1330099a040e4344a34790d140d1f06a7036783b20786a3d12076d44ff876e8280014043d6c79383b20785e0d6886b543450345c1a9c06cc0ec809af82e087838f05411f808f8040e483f27784344c6dc8344c26bd284e79ca0d1408ff035881ad00a0614663cca789a0cbc8689434621a280d1a06b8036a036fc370676ba0910840a040b010f4087c0ec7076703a590eac9d90428001b311d4c8d170265015000d6013ca0ef085000f7d0eee428007bc83b9214007b7c1b310d9c8d9e468b81a381a3e06b5035903478f08c1221176e896f025c012e40974080f076ba13550a000d4e479721a280a800d2706af81ad009e495b94253051982442235811ae078143b5214000efc84ca02a0026bd22da14660910843d021f03a590eac85000753213280a8009af4806a49e46a7476ac26c413280a8009af46a721a280d1206b1035a010390a06047e0a3305c902e41b7a8207213304d7c122521bc8bb64374039791cbe8e260372837380a0c06f9037f06d18093488ee094904894ed7812690df286fa46fb21bf10dca0dce0374037580e280e37072f01cf81bde0706038c01d240e68074402aea76e03bb66dc61a6c91753b37068a04731b15834501110e69c1110248c24dc447432f93b9a85dc43290774d16fe05d602409dc482ed2773032e421782074243d36e81aa6194e46160b9019b60bb8865202e8832dd0902064a02912305c5f3c1a050a44860d027b09a782ee22e18176c85da4dad218540c2c2f9e0c942f9e080085dc465f225d812ee04bd0289228fd0c906f220b82746a0aa08634453791b3826005e883ce81dc10f6c85003ae306890d96040e82442766c30188d3e435021a280d1a0d4e03461d95869b21a750d14068e034481aa4135e8bb744cb841e4364017a2176e86113851048846cba1b350d14068d069b01a80c064347c1b3c17a20cbc8d974366a1a280d1a06d406df840a0354a428a09b0897f081d0bb7432f218600c3218da08e8056636ed0d3e034e980c85f785e882aea38dd0e3c86e5037486d301bce11a20d529b74121d0d3648ba9d258244275450d140695034c834d80d7c116f4230a2bfd15fc842c020f0103920fc8d1e42530347c09088d9e0e950476824422edd0d120d3e06cb81b7809229b830e9e234b90d309d2143468347c1afe0daf057fa2bf918dc8bee030205e88244245bd08c2889f025301039083c041c057fa4658242418502114108e031aa59f8832446013a2874960b3c1fb2176e8aff457f2159415ce17a2176e8612030805e8844f8491834aa1a610d140d1f036f036bce1141920677c724d3a2c74260d7c868a1a7d059e1f8d08a608c10d974366a36790d14068d068f81a540d400d1e20c906a848b284618e6501724080085dc465f273dd12ec0977025e872610dd00730074301761394486e5038a0726828941001197c9ce5439f239f91cfe86e506e701ba00dc80741037f01c540e60083642ec223b839381292167e1ce2064b0cb782ee23178194e1cd245f3a19201ccc865d4372839bc6174353d1a2e1aba135e866649738d4e834a846182ee232f90ca40ca70336a2f9d1d0c86e80e6905dc42f482f5c0c941cc2065ba194837fc72e60800873e473f21b941b9c06e4038a820d911dc708e080085dc465f21975210605fe0e54820d911dc0a27438a21c590dca06e803a083a38c5e432f90dc88dcf437281ba00e8a0e8631790e2f0dd9a195051fc20d911dc0897094904260513a1920897c16787a341be00e320a3e451fa1950240c1001091285dc4e46225dc097a05b03771040042ee26f90384c855e02b081588158c0eb603c303cf80fa407e807eb02f580bdc0ee644ff071cd166e0fc643f0a2e58160c9b6721bd1c6907e322e5821bc8bb643740397d1cfe0dce0e1f9b6d8e2ea39fd0e8086e8037481c741c8c055d4583027fc0fc291820f710cbe4e19870d90dca0dee0382838bc0e821c3f0336a19480cb89c46458321c890dd0071d0398015750bb489ff02e88269cde4c3178185c9180039c21ee10dd009ff22410c5e032402e5c0cba90de437401c880e700b06185d0e3702aea27fce13c32f9183e0614032e219750fc286520324016090cda9af70e410c260bd111800f711c0e432901724e10c263c513c6e0c637c177121bc8bb64374039790df00719039a039fc0dca0cb7432e21d200c940be7460b8455d0a4485d109030cbe4df886ff821bc8bb64df6a1ba01cbc8e5f4325039fc0dca0dce084181d040e8c62f20bb88cbe45cb819b50e828e86437281ba00e28073e039a02f9d0c946f1e0bb885e902e49bed83740e86865f24379176c86e8072f2436d0dca064803a0866d8200232f937201bac02e484379176c86e8072f2373c21b686e5041b219200e82066d44770223c094886fe46e70397c174c17660b82437a1d0c066d43981afc824085228329066d8200212250bb88cbe45cb81284144e898f02ff020d9196c8dcf432901ba01d0c19b6376686e5038a03978203a6ec21bdc0e2f02408a3e82002177112ec04bd0a23040042ee21928373286e5037206d30106c88ee04c78289d0e2a8e2e46e701ba41cfc06ec032ea17f4214c12250bb88714072f01cf8176c865d4250817f8513c17711ffe0be603f321fa41fae0bd603441b8785cb912f864b01704218a8b8f1f8d065e4683106b836f236fd0d14068d06a70463112fe136209129137197d08e624230b8f0b130aff48cb090f8347069d835689cf834512b882e08bb685c31b698573040e8d860de7862f01c940e746d3e0894162a20388b0643740722828006cec467c38dd0e3c8e3e437281ba41bac06f906f381cc880bc45642ed432f90cba865c433a033f8336c1a280d1a06de036b019990c4031be0c4816261bac1cda366420da08008489437201be4106c888f09350400437301c54106c842602128511865f212910bb2853e225f0b970cdb0489422c8151809348a760abb07d603f621dd1166e4192091286e446e7a1b940dd006f120190bb7432f2357c1b2e05e8483501868278013d2176e865e430c0186431a4509420741a34354412251b9e96d9437402e9c1bec10de42e4849a85770be7869b090f82e0015b05834100108480836437221b940dda10e60dd21cc6172c457a08008741474321b940dd006f106e7811a1089220da171e65c6176c90960cdb05da42e9049a85d305da824d219b50df88dd60e8906e50e830bb74d7821010101e05e005e39a1485dba1979358e1ad20d6e06b050c32061a02ef017840c689a4c436a21b590d14068d034e02439121e847134650488421e810f81d8e0402020305ca834288c4f08ba133d824422edd0cbc86180d60a10f4087c0402020305ca826866852176e8abe020281020177e0bc6314f121704872243d354284710b9506931189e13300207210b4085c08560a222193035489aad43450357c3552279e0cbc86da0657a3378bc4c19791aac06de026d21880333418d10dac868d2319065e4d3526a30351a18b309d901999345686400c5621070107c1a3706ab0365c09b4906a04e7a18d120481aba347e12220cbc96660d40219c809c0121d46ab21a280d6c06da029ca2858657c1221176e865e4c598698d0d140d3e06ab0357c1b2e0dc70248a13690bd0906a054301298129e0620027aa1999181c19f634829a5d0c598698d0d141a32461f1a4b832f21ae00db405504657a2a1c8fa42edd0cbc86720d25a1a280db006da0657a28580bec06464ac6011d034989330099ea215820746880c37c1221176e865e469f01b7834648491433321774094c4a5a09109a3e49cb9211832f262cc276406664d15a19003464868a035c04bb00aa08a862c350488469f0357c1b2e0491483502a18965432bd0db48db646dba1a281a2e068d069f037180d74134c0aa10bb7432f2203c08101a15430c018640c6886d6434681a70a134485ca1342edd1ffe19a9455f015903402186f425c012e41d3e0ef703ce03d1c0f4a8f4e07a783d583230991f33d7048845dba19790814043d021f03b1c122c05e8490b84a581b2e86cd4487a1a280d1a0699036d036fc195e866642d4188f824422edd0cbc8fff0c37a25bc097004b9077b83d1c0f4a8f4e07ab064610914193345438673d33a80caf466f0199925ce5e261b6c9561468b823980d7815a2227a865e42cc866f82ac2090f4657a34d91a6e868a068b81b780d78066643208337c32ce2b3e09108470024e866e518fe66c20cbc8caf436d236d90d140d17036f0371819cc199a0f448b8f0b5ea17000f408b370ac41276824422edd1ffe18a744b7025bc097004b903a703a7c1dee079c079f03d1c0f4a8f4e07a783d583230848a049b0647c32668a7f0543815000f34964a0244219791a4e0d5f036f0199932de0caf46db255851a2e0470024e8371819cc87a242d802e3c32ee173f03d021688cb8c16640c60197103d02580c166e4d1e0b8005692d95065e463f833780c8407984295065982866243e166e4d4609108470049b865780c68995f0a19890e847b1954836b21a34c9a41c510e2a86e506e701be40e82071c081b93728278865342e7e07a042e002cfc2ef41e8a080085990c9a21a341a5c0d5e022f013941dae879543d1212d40a02053a05c784e29112c137c4b00043350dca08470378820d908b0233a0d5013620aa086b8435d21a280d1a0d2706af81a701b6e15b94487a32bd2ef094ef0238031fc0b3207a243d021700bbd412210cbc8a97024e014e0121e98f11a6d04884c85032bd0db486dd43450347c1a7c0d5f034f01245121c8a86025304f282442197918fe18f90487a34d90d38868a0346834f81abe06de035d01245150c09e649c68550832f211c0315818bb453382a5c142c18ed43450357c0dbc11b313cd0488432f21a541a6c06b6036a024390a7298db0333236f90dc28d17068f81ac00d4204f242530491824421225197c86780314818d113cc861e04e381ac10f448d1709d3834fc206e04914252812980934845e05cb03b5d089404a4437ea37fd0dca0dd603a083a3c200c0cef0cdb065e4c5981999150e062902a82279924f21ae2091086de4370a1a281a3e06b803509818832f219040ce006420c0f8476824422edd0cbc97470c4722058087a043e0763824580bd09217094b0365d0d9a890f434501a340d3206da06df832bd0ccc864103210476824422edd30de8abf0c33215f90d7c8d7e46bfa1b010d140d17034681a381a7c06d9035d01a740db8090e4487a32bd24228488432f2239808e4049c03232154119bc4dee176e865e420721a252388868a030c018640da818d20910865e47ff815781d6e0f0e07d303f1c0fca8fce07e781fa80fc097d74befa31fc305c983c0bc4a1a280dbc06664543861080aa0849c029a829b8121e8d37434ea345c0d1c06a403548131026c41ae50d748d17034681b640d385e1e0cbc8cde029c017002ef8090f434e21a750d1a068e035d01b580d5213740aa10488432f260590c82067003210607c08ec090f469b21a710d14068d069f01ae8c0c412210d32869a43450345c1a7c06b90248a2a182a8412210cbc980b033321b790dc2868a068f834d80d421211121d0a870314860150d1406da03268cae8244234f81aac0d5f0248a5fd427648634496321b59094c068d027a21aa009b484de09b104884bf5015410d74868d034e01aa0121c84a6027a241e826c412211ffe121d027a2129808a40454048721a710d1a06c60b390caf4ab0a11c00b8005b003f1215a4171e5b2a0cbc97c40657a1b691b6e86dc434501a340d1c06de035d01b580d520c6f4637240a00ccc867209b9855082442197918fe17840bcc85ed50d140d36036a02439205006664370a347c0d4248460910865e469f0357c0dbc0491433322a180c521028436aa1b591b5c8d17034681a381adc069c0354035d8121c890f42a821298142c04f4426c2137829cc12210cbc9789434501b780ccc8a87081421b591b5c868d034701a701aec090f424e0550869b01b60121e88e602390646832f2337818de85c0036b21a340d38090f43f1211c00ad20b8f2d7b065e4bb425dc418de9028066f05b48ba9c12210dac8daf43468347c0d3806980487a24dc230c12212ebe9028436a236bd0d140d1f069f01a6082a412210cbc97534345034f80dbc0491433322a182064867009d70d2f832f21a540d7006d402302118518de8c6e4278833780aa089c7213d0fff02cc85cbc2e7e17414ba007e58847040e859f87e085dba197915fe9612435f235fd0d808618034501a340d1c06de036b01b70205011f4195f0fff040b01d89292a05a11d2d0bb742ee81778177c0bbf02f0053fc23e611c404872243d2dfa08fe0244210392cee16d1421e810f8122c045d094b05c35190e0c860942211d90dbc868a0d33065e47ff832bd0db48db7434501a341b2e06de036301b5820ec8666461f018d10c54167209108bb7432f23ffc0bf00bee0a4d232bd0db48db646dba1a281a2e068d036f01a680d920dc6069701ae80d8c06d608f5018d10c540629033325b6c081c843c021e811780b3885652b210406047b961a83722373d0dca06e8072f03a1881841368806c4b9c33345a30b5cc1be51bec86e503740395c0e5446062d881037086f21ba00e54072d2d7d06f946fb21b940dd00e570395016982d642d7d285a8e57481110378b5801dc023e611c404872243d081c8471023e961a8244219792d42852d0297015410d7086ba434501a340d12069c03540103920fa243e091091f308e202439121e840e420e011c42c3484a6022f21a551a5c8698434501a341a3e06de06db836bc252832be0910843c021e810f809200e96422f21a551a5c868a034681b781b6e1284195f118d1b5f0fff02d0816803f743ffc0eba85a40ec504884b01853bc2ce484902b5716144b0c059b0081c8d16468b941b841b81070107c08e70238811d0b31c2edd0bec0c3f27590488432f23ffc2c34852c0296814b814be075903c201e740fa40faf03ec23ed8198c077043eb21f010b4204b50afca2e3c2c3e16494345141485dba3ffc1a4e0d5f06c701b200d94045502d282e7c09e886250b1c217d80c600caf495a8aff85b3a10010ae01415468b81ab8139c0f5e4280822580a741600041b21160119c86f1437921b941b9c0e0f07270385809b80b2e458709d682a821ae90d1a0db70adb0cae8244249ac248c1221091c11c408f9925f8b080582820742bfd227e31be0d12868a069b01af80db412b7090d0bb74ada832b9195e85f90adb050cc2434166824f0913f15ff06e446e7a1b940dd006fd0868a11e0ae6c12210cbc8fff0ad5a14b00a5a052e052f83abc0eb2078403e903ebc0fb08fb603ef0245c096a140e0ae6211c02bc08db7434681ae82a841225195e8c7f064381f01171e142d45bf04d6d0dd00df606ff01cc01d0c100602eca2e9c0934844a053b04a485dba504c176e86890207256d4195c8caf42fb017e42b6c0486469ba345c0d200d2603570108509ca111a09e489e64315045585b31371836e21b750d1c0d1f035481b000d3c057e4a0b826188b641221238811f3092fa10f4087c0402048b04a58121e959c434501a640db41292195f065e436f04a100ccc8caf461f036d91a2e069a036483718169c0fff023b22e380a6c339a0cbc862908352426433342edd0cbc8fff0a9aa25bc097004b9074f83bdc1e6e079c079f03d1c0f4a8f4e07ab01010101e04b50aaf05584195e890f469b234dd0d38868a068b81a341a4e0d5f036f01af00dac0568493c0190423664d1e0d141b520dba8d1f034f090f8244211c02908868a0693834f81abe06de0aa4a36d90dba8d17068f81af00d3c056844872239809228a8602531067832f232b9195e8c7f02d4015a10d788b8f068b834dc0daa090e493c0193408fa0666422a833780ce0136809e5065e4a992199497342edd2a30883f0a4221a280d120d5f06cb8103920d405e844cf05470263a94f7098e032bd0c6885a8036aa15a11a2e1af20910865e42970297c4f3412210cbc95014296814b814bc0a5f048b812380cc213bf49fe21a281a6c06be036a01b68090c9278065724f250c600b6615fd12b4462794f882442205c08d408d6048f83c780f244c962414243e0db48db7434501a341a7c131c036b04c0031a42edd166e1468455f0526829ac0ea6079701ef00f7c07b603bf04ad1266013274a6d0103928440856057f245988b7c20fc083c090f48b70461824425324297e843d021f012401d8e0ece0852a52551a5c8c4f08c2133d82008114022de9172434b234b91a2e068d035e036dca4142edd0cbc94a60657232bd0c7414a90487a34d90d38868a03468365c0dbc06d60637231bd205006190835233781e6e199a0910846a041f94868244236dd0dba868d068f834b80d3c046144872243d083c08d6290d0bb742fc02fb8195e917318df04884205010f4087c0490076384295252c0695434c21a281a3e0d97036f036bc83e452010d140d77036d015a10b5032be09108689069f010391e6e14710657a16a00ad086bc468b81a5820640461449b84918244236d91b6e8d17034681af01a5c05684819118982442197923329188457fa1298087a06be46bf235fd0d80868a068b81a340d1c0d6f0693034b80d7406d6034e81b7008c28c6e4637a243d195c8937033c81070111c89c702a8214b80a3004f10a8b0cae430421b690d141b42080090de43740373c106c8449023421bc51bce86e5037481d040e6243720d3a868e035484d88467a11a108b449fe21bc8b5f4374072d822c083683740373c41b41a286a7423f84874261826c413990838243e176e85750217017a1121c8d9743450d36869b835f81b6c12b7121d0b66083e848686a784d886a704d88345035380db40caf42fc84d88200850211abe868a035f015d02bf44f2c0afc8d7e43602345c0d1c069a034e81b70195e8c87064313e885dba4f9d0bf0056502fd02b38195e86da46db21b750d140d17068f81a241abe069a06b381a78081c850c023b13d285dba4efd0d140d3606b3035dc0db006da0976032bd0bd086cc46cf2345c1a3e06b0068f04f3c081c856842d40121910ac042d09e5083f021001598142e191a0858085e09e50bb74327017a1252086cc468b81a500d600455442b89e685dba349c1abe0d9702f4241a809e889e644cf0303808aa8cae48b992788543818a40c688dae4347035d82a8432bd09b486da43450d56837286f1865f21be50df886e506eb01d140e8810060336a1728677c19790d480dbe0333229bc0a6c13120cbc8d3e4350a1a281a3e06d4036d01b840c688caf4314819c0333411f0248c10010912937c437281bc408d088cf42248116808b0049a441b237d90dd0373e26da12260afc8d7f4360a1a341a3e06d60355018d113be26be200c15760afc86c1468f81aa826c41be40e00049a45d381168258c1221150c0491449b016c016cc1358027281e550a0208960868a1ba00e54072d02d30b5e8357235791a2e068d06bf01af40ad015fa1a4c06a20357024f909ca111609108a86054b81245093a339a091089e744f3212a022ac313c267a86da43450357c132e279e176e865e4657232bd181c064c04f3a357d0d60868a068b84bb11b7c47d20cbc8689434621a280d1a06da0976236fc8fbc1a28344c2edd0bc44c92242e121a176e931d4301832b90dba8d1f034f090e8905090e832f21a241a7c06de06e384c002414090f48fba12210cbc8db646dba1b711a2e068d034701af00d7406c0090e01245129c094f02a8219c80ccc864c0cfb048845dba18100c060cae46db21b710dba8d1703470347c0d7806c0034f015f9121e883f090e0103911ee1246176e86d4036d018d10c0632ba0d141b7a09108bb7432f218600c32061a076383c780bbc07bc431a21b510daa86d643450345c0d1a0689069f0357c0d78069c06bf82439121e921c0248a2538094c13d2081c847d02388491832f24ae10d1406de0333224390d38869e43468347c0dac06dd031a219e4657434d8487415f916cc32ba232a1b7209108bb7432f217a11b2e86cd46cf21a280d1a0d1f069b01ae01aee06be036c01b680d400d1e0657a2439121e921c0248a253811ee05504207219c0142c04740c8d0a870314929085dba46d832f43218190e11da176e84f446afa1ac10d140d17036a01b680d9806344657a17d82f442edd0cbc85f60320049f83334112824d42a1c0c520634427a21b510d14357e0c54059a18dd0e96076b81dc00ee40eee03bc01da80edc921709228471092fc2edd0cbc8d3e435021a850d14068d068f81b500db406cd037091b8824422edd121c890f492721b691b6c8db743450345c0d1a0d3e06cb81b781b8c06ba090905e885dba1979195c8caf490aa1a281b2e06de090a05e885dba1774189e120004872243d241c048845dba48c90d140d77035f01b6824380cae4248a181811ee484209108d5606af8482d1b6c8db7436e2345c0d1a068e035e01ae80dac06c0031a2487009228a8602530154109e884e009b504710473010390ad0042e0afd11f34627920a823e91e2832001934333447a808fa1246081c883f0afd0689434501b680c9c32ba0cbc8d36434e21a790d14068d068f81b780dac06dd23f1065e469f21a850d140d1f036a01b680dc206344657232bd0c980cde0ccd0bb7469b245d9176e869e48d92347c0bec06dd195f0488432f21270093a05504543819990c80447e176e8d36035c035dc0d7c06da0657232bd23a8868d0366817a10bf00b660afd0488432f21a801b7e04914487a127008e208e602a821039150e042e0333215f90c8015a2176e865e4344a1a311a3c868a03468347c0da806da06df83678195e85e842fb019000c6886290ccd0bb7432f234d90d38869e434501a341a3e0d97036f01b580dba05e8431a232bd0c5206400ccd068d0d9b069c434686ba82ee2424d18ae45c20bb88bff23290b37048722bfd0d3a868e0d81060019df04004316816610d02843602dc057a868f8698834601aa020f2103a11cc1246166e116f48b30aff8268852283468db7859b9180830a118082d30b5788298418420c88695434c21a281a3e0d97036f036bc83fc17a10d14365e0c68913a1b6f116f48b7090f83070681859b846088b2869c88b20d4e82df032b922d013620d1c1aa60d52868e0db90d7f43468d2e834506b4865f2317884a4311c677c1a340d5026be1bce911e4374817280e622eda176c85ca225f05dc430501824340c10c4467c32f90df286fc4372837581c6e0e5e03a201575176c85da42e510f68244a12c021ea855d42e5038f9176c8dd60e6506d643468d7f826c231bd0d50868d0dad0e5e4811049a824d21be50df886e506eb039780e8805da45d3066d8244a32f91bec071d039803a1821bc849a42ed212c00ba8055d4677066d837401c742aec30f867341225197c86f146f3a1b940dd206f903a081cc40934866d42ea05da857f226bd0d828d1f0d55040042ee21584158c0fc645cb02ed9213e162a108c20da09128cbe487682ed90bb485ca087a812690df286fc4372837581c6e074402aea1a00336c1225197c85d40258019b50aba874143728e37887504898374073082ea066d872f21cc50e6486e50374837580df20de7071f01269119c895e0abb07300743040185db417710e680e7f05f3a32dd0c14197609f0870a4372870c834410c58244a37981bec100a119d0a27438a21c590dca06e807078385c09b813a6080085dc45db239791cbe87304372837380dd00e660396039fc0cba8cb7430502f9d0ac20ac716af06e5038004b185dba42a92158057d42fd04d882d9016c433ec2edd0bd08c0f02bea2dd82b4412210878043d117d065e4814041ac637c41e0392c19790ccc86de434501b44310c1b350d1a36fe0c8a339a0e8286e51cbd0ce70c490ba6062b8598836f21a281a9c26be176e865e4344a4218830c2edd0cbc8d3e4829a1a280c300619202105dc45fb82ff832ec2a1c4f3440a083b44014244420f826c410281d9c41da137c136a132c26be1b9c397e0dc820da176e865e48382186420d4902a0ccd0bb7432f218d518dc86180683866685dba19790c32410e176e84b8025c84f2882b0103908a01182176e865e4344a1a311a3c868a03468347c0da80dbf06cf10488244240c420641246176e865e469f21a810d42868a03468347c0da806cd0370840a00ccc8d070815031b9189e17a209108fff03ec049185d3849a8230a107426c417402ed41769176c8ba705cb049a8244a25980968126a0910902e0cbd045208c1088608c310060bb5064917cf066409230488432f2247c3334341c187c31be1a0c062918dd0b8f02cf0bb6868b86d5826d09e6837286f982f4210391b3c8d1f1a3d04a1176d0e860803037981bec073002342233d091285da45db2257c128c126a0da818d60a6c05240aa104fc09e50df60467a116824d41269115c20da09fa1392200232fa081c8491434621a3435041a181a1e19b6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18186 22281 == neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| pos 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| pos 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18186 22281 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| pos 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 65, 76, 87, 90, 113, 152, 168, 193, 207, 213, 249] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| pos 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b32 b38 b43 b45 b56 b76 b84 b96 b103 b106 b124
