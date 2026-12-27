import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869320014209028) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 43432789794823) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367)))))) (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 114908697059469)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 47832447049751)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 48929945346069))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18143619768329) (leaf 48929945329673)) (.fork (leaf 48932092846101) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987)))))) (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (leaf 10671579283)) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636696870935)) (.fork (leaf 34636696870927) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 87046200935750735069642768)))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 105015105904783)))) (.fork (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253)))) (.fork (.fork (leaf 64324987412501) (leaf 64325524299797)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 99517816152213)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 65425170161715) (.fork (leaf 65424633258007) (leaf 65425170161703)))) (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841255) (leaf 100617327796375)))) (.fork (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926090784102505085681668)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 47834057990151) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57730333745221) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128106595147973) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 51132727140421) (leaf 100344827939109294114947140)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306155323533)) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130305886822541)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 52232238784583))))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 1712209) (leaf 62127843434573)))) (.fork (.fork (leaf 62127843434569) (leaf 62127843418185)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 121510330785941)))) (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)) (.fork (leaf 135804653068499) (.fork (leaf 122609976533143) (leaf 142057860602721072089546950)))))) (.fork (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))))) (.fork (.fork (.fork (leaf 103972048137830297584173080) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 123709622509721)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (leaf 123709622395033) (.fork (leaf 138003542139035) (leaf 138003676356763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718491165) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 1826911) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150)))))) (.fork (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 141302345490653) (.fork (leaf 141302345490641) (leaf 123709890961617)))) (.fork (.fork (leaf 141302345474257) (leaf 141302345441489)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 876496006111077417330701516834)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627415068771) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 62129856946225)))) (.fork (.fork (leaf 62129722499121) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440295513)) (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8255332411)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816747)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245757) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728959) (leaf 69827243663423)))) (.fork (.fork (leaf 141304358985975) (leaf 141304358985967)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358772929) (.fork (leaf 141304224555201) (leaf 154751987681179281534091488))))) (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4227353)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4211023) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4276581)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4227445) (leaf 4211063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4456839)))) (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))) (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4424193) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))))) (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11677319187)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206)))) (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 98967723868206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 117659824472116)))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661435084876))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x8008fff2b29a205c12ee078e03ca01e590f304888a61b091747ff95925115c0490039c03ad80edc87700773d59c87ff958f50f1807be07bf01f181f1c87c92b1f01f0590823e7a15fd4372abf2d638473b83c780f3955061ffe5632474703a7d0b7850e80e930fff2b1621d981dbc85bc2a0d8768ab14a1fd009f553c61ffe562447d7a3ed80fbd56721ffe55fe2b0fa18b8ab381fe61ffe561207f781fe81f5c0fff2aa383f191ffe0ff6433a813e81fff4f66ab64560f43aa559cab06a1f3aace55818ac148afeac0304fa2a7621e11a8903ffa0b7c560107e381f9809f5522290820ffe251a54ec87ff81f640ff0d40502de07e485dbb566cabd485e902f5018481d4c077203ec81ff0ab920f066a0281f9109f547d61ffe55e243a701db40f2a07d503eb1559c7f343ffcaba28e7a03ae01e341e3c0f2e43ce153edab9204f8027c81de11e1c8976052b90b4649941005ab9a882e03b354f387ff957201f5c0fafa02f08fbaafd040144bb156f9082a0e8e03aa956fda1d050d30e9355880e75040145dba27ecab688abf056302b1c0f8007de280fcbecaa7a156c50fb95672ab5c87c26420cbd2aad42148414ae559c4317155e43c242edd0ca2d59c4317018c40c640c6607fb82f180bcc3f802ac40784827d54ec820023ffc081408770737839dc1d0c074603a683a790ea207542a76213e009f20e7b6a7a01d21925f24c21ffe557e474701d981e3c07d507d721f640fb804faa98904016aa021484aa8254fa0200a3ffcaada8415024c83a7d1d4c07562876a3abd0b4048410e930fff04df155950fac0fe643fa01fd897c354fe08028bb747ff95565158c0ac703e003ebd1f6c07de2458a2bfa5f65405daa9e87ca07cb01f381f3ed4b86420813e497601f0aaa8c861207fda19d490824ae5459b813ea7f042bfa49d5407c9faa0fc703f3013eaa53c13eaa7dc13eaa9f5406c3f1553ecaa6c5538430901d480ee352eea8928c0faa6b07f4a9e304016a99220baa7c42edd0ca28fff2a85a17a40c280616032f03a980ff0cbb307fdb2104149c07e4658f01ef1aa3605a02a7b827ecaa2e91bc2079055d02af01680aa1e040164c5236d90d9c06f0038681395783c40321b2e86cc037c0bf2984e43ffcaa080e9f07fb219d490820a4ea62350184200a19d490820a4e030714ba90e928415a165079993db082e049781dcaa79c10050ab849f397630afe9fab541b27ea876887ff81d380eda0fe643fb1538d0e9a076c03ca01f540fac0fe703fa9406e98a41001a9b0881703ad01e381e6c4888078fb434c1dded4480f3d0bb66a67a17800fba54d103f2b21043ff42bf83fa92f5e0800d4c44204010280e8c54c503a423ab90cea531ea75748411d5d0bb66a5c22ef81dbe07da2a5d81e09a97250d31f8f54b92a240ffaa4208ffaaa53a1d881efe07c02a24b52b111f654a807cfa19d40c1c0a4ea5b5077c6a5401f090b7d400a90823e7ea93a8afe2a4f15281157e545c43068fbea42083efe51bd24b03bb41001122ed488440b022bc08b007650403810181d9ed4496a481434c3ac426f8a916867906b707f243bb41a080d1251c7a5c95484455f83efd0ceb4caea8c28c0f2a3181f4099c0d478447d826f8a8f48675a1f550fa452752e383bf212e81f9caf3c433a8183814ae0d6e435c219e40cf80d3606c7027ec90b8900642ea81cb92a0c0d9609d08f46a8d2b496e7ead51250fa08fbe433a9505a8ed41f411f7c86752a23b5058148e0525029083be91ede87ac425d1512d0aba1006472fa1b3a146427ec0b391202a88d51120ceb4c7a0ceb4daa0932073ca25b5432433a83bb8a878879e1af7a2d9c97a69fa61ffe0ff643cf03ab81ff607762a1a216f28dbd426d0fbd46e21ffe5425445701d940ed8076e43b8150981d9e85a028698ae229e1d21043bb410051ffe54154417024bc1cde0eb7076f21dc8a834c8411ddd0768686981d651ddc8a4ea6d50bb74328a3ffca80885e802f4819740f3007f86a0281f910b4053c347fda2938a3d63c1a90823feea7fc879403eb1406ca640d31e1fdd0fff29eb94f0d0a4253f243c701e5991100f1f686983bbd149c1e7aa7bed3ea43a30c2540e90d0d3039ca293875754f94a36ec8411aaea2d9e5e942bf8a7c00fbf07cf83ffa1f954c7a8ed43ffc0ff40faf249d22bf84fd2d31e28ef878187ff82cd87a2e53c729e7924e9167c50990fd305a0059f94f256aba8b672458d01e83f03209a873c3ffc0f2cc88802d00f1f87ff94ed8a754875a078b81e380f2c8798244403c7da722d0d3298f0eef820023ffc08100e8603a303a790ea25391642094c78925ed0d30e7353a543b281f001f6c536aa7230fff29cf22d9ca38ad36b69b5216f03b754e650ee00776642093f569b5d4da81ff6537f03bb14e4912ee0e77a39b0f9f07ff94de112ec0fbf29c423cdc0fb851c545b3bd08875703ef8a706079e288fcfad857f01e78a3708b67a38b0b361e8b81dd8a6f48977a39b537207ff81e581f5c0faf249d3471515fd471e0b40079e29b703efa8e2c2d9c1f7c48b1a035492c020022ed91ffe5343455f815800ac4076607bf81f541f5c87d903ee025d8a6888afe29aa22cd888ba0efa5bf88295d77ed4d1516ce0b6e156023be98b5e1b971bf88a5758b06055a022b2167070aa04424ab5059c52b54a490fa10fff242094caca66c877203fc21f91a67452071e0d05a021f822cdc41954c921ffe533103b403f190fc54c961ffe532e076f532ca996224be86e54c7a991c3ffc1d9c0faf47db01f45a63d4746a63d12a2904d42d21ffe51da28fa878183fb147783f143ffc11f60a4e298921d340f2807d607f323f9c0fec07e242de4ceb88ce83ffca618878e03cb3437078fc3ffca5d607fa074f03e3c1f5e0fc644df14bb53f928d6e435c219e40cf80685069b0351c0d90068e034d0363822da4fd545b3827eca5dc852a029401ec5a4c83ddea45d4a16a38c8b67a02109be2971a3a180e8c075403a4225da524c10e95bb42edd0ca2d2da45eb019700fcc897602d0148c1e84425d8a51050e2267022d9ca38cd2514607930fc1adc86b8435ca19e40cf80cfa0344834d81a7c0d47036081b200d1c0d8e034f045b4a57c09fb2950d2bc8294016f03dcd4a140f7287ae62058fd0c1e8cb48944d7815100d9c04e5472f83779200c0d96055f21be80dfc0a6704ff8c4b93f7aad9b431f023580c9a85060909052a294281ee5a51a0f46694c21b380d9a06f098270db6072f8401888e08b36022aa115927428d96059b8c5643f04d225135e474c1b288151284441f000f8485bca0050fff292c9496ca38cd2514607835b90d7086b9433c819f019f40685069b034f81a8e06c1036401a380d340d8e034f045b487e407b1693203ddd7f0886ce21ba23ffc87dc4e110fd306506599129850a940a7e02a0027380ca886363f2d0fff0fe78fae87ff81404a4a0916d4347219f00d70524e0fe4d1c687ff9493587e43ebaa38c9fc946b721ae10cf2067c069b01a380d340d8e291b816f01ffe0f77691e01e999490e4ca1ffe4bc1436710fb899da1fa61ffe3f84436710fc89a82c3ee26a687e987ff816f03fd43ffc0962522a44bb07fa87ff9489d12ec3f9a1ffe4fd545b39488912ec3e3e1ffe521f44bb076e87ff9487112ec3e3a1ffe0976074f03eb80f02d20a290483ddd148c520b03d8a3fd9a38cca61453f0d21597861e9a9b48d2160ceb46ee690a961c7f090fff047d947e4a400861207f39434c7f7c3ffca3ea874503b201ef81f5c87d9a3b50fff03fa81ff0a1a61fe60ca28fff28f4a19451ffe0cb603aa03b9c0f9851da0ff5065147ff9477d0cba065e03a881dc00f9207f842df12b8d9767470aa3b6874d03b601f1a8e542dee7ead47510b7c51d128e913f550fab473a0f000efba1b90499a16f0e8f076701f7a8e641fda8e543c7a4f6d2fd10b7c3bee1ffe076d28610fe685b3cfd5852751b0a8e1a2bf9aaec3aba8e0c2cde85fc1dd893da51b747ff03bb81ff60fff07fb216f097e933ae1ffe0fc643e881f900fc4076803f35125833a921046e6e31fd28d2346a40fcd44b2176ed1a645eb50dca870816f267043ffc0ff40f8f07d7924e913f651856808345dc1adc86b8433c819f01a6c06bc036083638193cb93247ff83218510e23e647bba73bc166c3f844367144d0a278d13a0f4d09fb2808345dca2f286bc46bda19e40cf80d86064fa32796134e4ca7264c37da2dd0fff055b0d2151b8e86ce0391018946cd834890f4d0fff28b121b150cf206c10a4807f381eee9cef1fc221b38a2689e7a08008fff2898a1b050d848679067b01a300d400d37249db45410a500f77446f832186e98a88941390fff28a121b380de007221fc20d9b01eee84e55a448237c190c04ce1c2207a687ff944d00f4c90a7459b144e81ffe4366a26506ca4368236580da20e461b3613a187ff90fb862221fa60ca08c9f464f270e8b9ac3a9a87ccd2040fa207e403f101e400e9004fa26703447d166c0b3f03f03209a86dc2d9ca23687c81a4087c1827d0d7bc1d9e07d103e101e401f8e0748287e223ec12ec4a384527027ec6328900643972397d0e628d96036701b440db206cd0372853b86f88330307a3242a8a1b61f82947086758c930f9f9471040147ff81050082a0e9f43a901d54a1d48b67287722bf9a40c16f03a4c3abd90824fbf0e9350e828590749a4208eafa87023a3c1d9c0fb603ef01f450b792fd2a1b6876c03b803b3d0b793f56a1442fe62868224bc0ee40768686901d650b7d3f569faad0a71ddd50c803a481f900fcc07e207e7333ada14f1926a14cd0b4285c943010fe807f603c0216fa675c16f0a0044fd54783212e80b404fe09ff50499075301d580e7485be9f9950a7284ed0b183ab4fcc8328b4008a1524ceb432e825d89fc009fba1090651465bcfce85b3d089875783fb81f3e0976949b0675077703abc1f9c85bca137049907534fd5a8011402a5d9c3ffc1e5c0faf07fb219d49082493a57f314231149c501745b38a1adc9943ffc0f028b7ba02f0a4ea10f06ce888b0c9e42dc88f98fe442edd0ca2d017680f218500c2c065d032f1407c0fc885a027fd245b4958a8a4e28152279840c4504145578c4459b3a4d37166381af11af486be433c833d819f40695034c81a700d9206a604e71415c0f78afca46f7a1be11b2c06cc036c8365d0304245d176c9c535823813f8a08e893702e301249332ec341453f9262d172c0bff15ff2c2fa81621b651b2c06e206f78b02849b50d480bb485d957e5017180f78b111669b8d9f10d7885b6033c83f7d0d3205ce04e70714d126c86e246cb01b6408ac844258c30f4e5c06a1af11af486be433c833d819f406c5036481a9a80ad21067d6d40690fec4ceb64208feea809321041f3f3eb692748afea021484128011402e808533ad9faa1f9a1ffe07f803fd03f989f983f1aa01087f403fb4ceb9e84130d10fc8cffa48b68293a7ff43ffc1f1e8f9603e74e70861b8dd500c48443c0aab0f0661a3827ec1ff6cfeb031283d399fc486ce037013f58870607bc47b32291dcfcc303c0c4a0f4e67f12fd800d9c0916424521c35f92c36d81b8e53ba0a424fdd052b8f06847d814a80a504ac547b321ef1987f270a135e411e0ca28fff27e6219700eac077503fd2168012ecf4221ffe4e5f27e2214b01d0e0ec607c732f69c1cc3ffc9f7e875503ba12f5c3fcc3ffc9f74875203b892fac7f7c3ffc9f588675055393ec51d0c07440763939c07c7c9fa51ddc079e07df03abe562c27ec09f4040147ff93d6510ee087e043f8110009300738039e03a381d3e840e020893d710a420ab6055b82ab80ab04f7a4453a2edd0db286da46db236dd1b2c06cc03670367c0e12072006eb01bd80de0070d071f0d9b00bb4858a42c4b3b3c0ad8059202bf213c4181d0d321d2ccf77052b873a8757a229d0db28db646dba36580d9c0d9f06f781c800e50070d071f017656cd8052a0294016251cfe8741673b02cdc13dc3f2f039f245b414fd2f92114e8db643674e9387ff939b49dba076e076f01e581f1e0fae2738a1b381b6c0dc7277a83ffc1fecc39d07ff81fa59e8807815fa2c94985270d2149e724f3c460783ffc9e5c4f0f1eef0fff21ec8e9883f7445b50d18868e468f219e40cf8067e035e01ae01b1e1fc99cef0fff277b81fb90b6c3110460b07f251adc8d6f435c21ae50d748679067b019f019f4067e03448351c1a9c0d5706bf01b040d9006b20347036380d600cfb249da168a78242edd9314cbea436521b410adc0d960368837781c2e0e4697cf0400446f832189664048445aba193516acca40420d016600ad40b2f5da10fff25cf43a087ff81484156c052a02940295c9cc48ff643d8a3ddd0f02cee04fe4a35b90d708679033e0351c0d90068e06c74ea887ff90f8887b21fba0802ce79445701168116c08b7075b81d98103c04120493812549d94433f0ed50bb7617021b380e1a072286bb0b1704bb03bb99d7485210292829381d7c87595fcd24a691b7e86cc036a837e8483e225e9d700b379d4d1fc946b721ae10cf2067c06a381b200d1c0d8e274aa295c0a54052803aca3af90ec0916d1e869b589c1c13a1c0eb2916d24110dd751af486be467b033e80d9206a6274aa14a80a500ebe61da0760a749a1b3a74542edd0de0070d03910d9b00b12858a4272a15b9b36c1b581b6c3e5708ad0489494d236f91b7e86e046cb01b300d9c0dae036a836d8112e8455672d8450a73812f69b4742cde48b42edd0ca2862803380181062741b3673241d881e2e0f7f99d70fff073783a181d3cc8a425ed0c0907a2e8c0f945d070d03914ce987ff933ac1f1f0f921ffe0b36272d2168076f4295e671c13e81ffe4e5642d00f8e87ff933e40b400fef074f03a7c0edc079607c783eb81fec8b3e033a81fa59a6e4e3e4290829380a4a0a4703c0a1ec51eee89fb99e9065047ff936f90a024def460787f251adc86b844fd819e40cf80d47036081b200d1c4e1103c0a12e414ae1508448ba3ffc0c340536031b019910c4a05c203d3212496912894f03670371c126c88c7048b236f90dc28d9606cf81b280e4006f18739065047ff845b40c4a07a66704815550a6c54220ca08fff1e8683ddd0a503f8444d7813950d9c0dde472f836580df406fe04ff8c4b90c7c15084328a3ffc0cc00636065fa19350c8a05b60fdd0400448ba2ed90ca0ab371065120986222b082435e235e90d7c8679067b033e80d00069c06bf834fc0d9206a626e0245b40b6c1b5842a50f4343dd24dc2267ba1951544e863602e1019310a1084924643ab6680902083e025502ffc17fc042d0819065043292c2a87ff926183c0c3ffc0f62cdab03c0a12e414ac0fff04fd9369099de366c031281e999b5c8dde61a506f185dba13994c444b1a13f6052a26d20d2149b38916d57afb13c86e3a1b910d9c0d9f039105d156cd8acc20c1d249a1ffe09be04fd814a89a600f775fc221b381b6c0dc706e78379c1bdc06f903830393c1cbe4d4d24130c4450d788d7a435f219e419ec0cfa034c81a881a6e06a613cf219410ca289e602a2026bc139c4d6202aaab0a90ca406600543a32fd129e0936429d011a0157c866d04f7a13d908a209cf44c7013897f3ccd501bbf091743282194514ce0abe4537819510cd249374332813a06c7a09cf02492dca5129e0451209e09368366126781bf4287e182c1fc946b721ae10cf2067c0693834d81a8e068e034d0e6d26a043ffd3cf43ffc0aaaa79e432822798139c41d7032a22a1a67d41b151b1c8679033e01af00d701fc9622304006689a15289a228679034a81a701adc04fe0fe48832862228d7a435f233d819f40d0f03530189470522f1c4326214e00c841997426aa10080854046190574d09433c834d80d7831114fe4a1ae10cf8068e034d4ced834601a641adc1fc91888a35e90d7c8cf6067d034dc0d4c062502aaa273814fe363d20f50fff02d007f98328234fc0d8ce1767f08c95503670371c7e8a4c120e40c9901c8d0c372494c8cda67032f843f14d9b09460858a42ad0dd0515beae16122c8dbe65dabf878328b329d0a6005310299029980cb407c2666aa2cd8166f2c9e137c0f9f433a818940f4089f7265781df109740a572658333040b402ee0436712e541edc8a471cfc932b87abc2edd181e05a01fb00be95122cbf2102c52fc950d9486d046cb01b441bbc0e4602732988a4ccd0fbc7c3c293a651c36d808aa8456422704afd0d980dbf66e34bb3261a22cd80b41328a0c4b2f46987c0976262b22abc0ab20ab702ae833b80cec100645d312b150e5c8e5e472fa1cc11b2c06cc03670367c1bbc06f5039301b780df0070a038c01ca40e5a06cd039101bd0990037f10efd08fb262c8df9d709a8b3f03f02b6b86222c826189e01af11af48679067b01a640d8a0d370364931ad186e3754887f091747a3227388c2e34895b1e8273c70da049256d6213d970de094f02270136411ec0c8f057d8b668607930fc703e1ee698a6077e452bc998847d926610a54052803d721ee5987e0b3f03f0320886222c826189e01af11af486be433c833d819f406c58f6b0c0f963d052104bb027ec933090066562a397d149c06ce224f077ea5ffa23ec98024a3a4527130880fc0897604fd91728709a33031bf3a4018181e4b1e24cc214a03dcc25d813f64c12460792c780f72852824cc240190e5c8e5f46cb01b381bbc06cd0391381f9bf3ae135372e38662413045b4958ab84d66042803d46f526618b06052a022aa1eb99366471f1e8d09be0312cbd5a5fda2ad809744bd90efd383903bf2295c933089fb21a384b1d7f941005176e8fff056302b1c0f8007d607d7a25d9b5ec1f2a5d941629931490331c2f05ed4272a30382c4c14d00aaac8ac7e37065145bf02dfc12ec05a0259332ed85d742ad80ab82ee1976307cd03facbb2a5e8a29381fdc0f9f958b4bcc43e001f586e540976915d4bc643e681fd41e9e89f725e2b839a5d84bbe855b041dd1b8e86ce036681c886cd8d2220ca2cbb245bf02dfc736e4bb41c76b2c990e38a3e46cd905a05f630675945909767073055e5fdb06514298014c40a640a6603e501250195e065a03d0227dc12ec05a007cfa19d4972a0f6e427d4b9785dba1b290da08d9603688385c1c8cbc22964e8b17970f062802940fe11135e06ce06db01be40e5404f646272e1b44c44c98a48198dde85dbb2d6c6cf885b61c19a1f150d9c06d606db0115908843111459b81af11af48679067b01a641a6e0d4f035601ad4139c4b674b9f21b290da08d9603688385c1c8c366c5e110bb647ff8225d6c7a0c3716308ddb108300b87058fabc710be215aa3f92cb584fa306b88fe4a1820182c0d6e46b7a1ae10d728679067b019f019f40d27069b0351c0d900696035081a380d340d8e034f0273896624b3207aba14a85dc086ce036b036d81bdc0e4f022b2b710088408975bb6210602634f436530c19410c9406491bae21528965284fe481795088517ab00851750d7c7c3c168013f64341438e21c791b2c06ce03654a30848bb2abd16ce4ac5430707f250c1005b60325019241adc8d6f435c21ae50cf20cf6033e033e80d0a0689069b034f81a8e06c8034b01a840d1c069a06c701a7822da4ac604e7027ec95be88d60237011b011fe141a024932b846eb8055542888142095ca097625418fd5870720f4643d721f810a540b3f23a632a085dba17a40fd4bf8286ab054a029a9438820032b5d0a940a2f428cab08809aa842a120d091743282dd700aaa8540053f8195109249f9602002245d09fc23ce426aa10a8120c849e94c70a7e95850ffe07df83fee51d4245d3f92864906b7235bd0d7086b9433c833d80cf80cfa06a381a840d1c069e02aaa14d009fc1e742175097602002245d949a9fc9460b035b91ade86b8435ca1ae90cf20cf6033e033e80cfc0689068f8351c1afc06c1036401a840d1c0d8e034f033ec22da4a764237011b00818849265450155594c205389481065042a5015000a281c3b432a21988326c2edd0ca28bd60318818c818cc0c6702f3019600fe287e642dc81681de6c1001122e86504243212110834040c4215129890a940540053f81951092488be024f013f8479c86480314866489faa245d0ca09fc946b7235bd0d708679067b019f00d120d47036081a840d1c0d8e02aaa40bc0a6a06544fe3849287ff03efc1ff60fce42de38398fe4a35bd0d728cf6067d01a840d3c04fe94790650432a218e80c80193611be0c86217509761c1c83f39137c09fb0312ca31827c013e413ec481b0f53040165098bb78200b28585dbc1005176e8ce609d221b151b1c8679033e01aa419ee06b807fd83ff81f7e49fd04bb12841181e13c907e7227ec0b401049436701b340de0070d039136859bf3b28181f9c89fb2491a8239709a916924f79172c3f64168013f61049436701b341c2c070d03128dfe43d4c2cd812ec09fb02ce03f39481086ce036681c3485c8df1e0d9c06cd037801c35d58c1001932e2eda08028bb747ff825f812fe0e7a03ae01e340f2a0f2e43cd01e7493aa8c0f079f321040f2085bc02d01267d0ab40ab61204243204e3d268c939e852124cfa3cf9908324c61e7c8675242081e41934cc9a742d01267d0a54052803c421e29166e313c24130c4450d788d7a435f219e419ec0cfa036281b240d4c3d0d18238e0a578e4e0350d788d7a435f219e419ec0cfa034e01b141a7e06c903533f439ba749a083bc2295c0b41267e1e7cc84102de0790a19f879284bb10d285dba19450c50066605f70c3e85fb05ed83b4498c8311018a80bc28ace0583215d8801410321b2c06d106df01b41789427ee491c11b12efc115908aa9efe581d39fd87ff823ec929a8b36059f01fa5707043e817f3012e41ffe0ff65ce1827ec92ba49745fc2325555f5c3ffc1eeeb9f91b3e21ec55eb40500023302dbd122c8c8606df236fd0dc2864c46cb01b301b3e06340390037e86cd82b30143d091747ff824dc0924c95607bba29fe0f2c57c11b7c86e146cb0367c0d94072003788d9b1c0fd0e7c14ae2e2e04fd8115908aac943048b212297464539a1b7c86e146cb0367c0d94072003870d9b1cfec45b649443ffc1f8cc8411fed06514314033bd197e92641cdd48a30ef105a00f2109be903704004205121043a441001102c48411d9f054a438905b6184d890e9888a2cdc566ee02a923a8f1e079f321040f2085a06ef10400648aa205c0f1c079e64208fe1478fcbb78328522bc9162490743df01f601f6e0fbe43e8219d40c1a490845b7013ea167cf9a477d523110cea484107e381d201d9e07e503e0813e851bc89e61b2632315149c0b3702740fcbc186e116d2468214f80a9448e1460787f2569128d6e435c21b380cf2067c06f381be41a6c069a04e7887107e8c1ee66fceb1115f9b0e1350d788d7a433c833d80d3206a2069b8871040ce87b95c0d21304135e4326919a1fc91f9b38678328235b90d708679033e0351c1b1c39b30aab48900efd0eae03bb03fe80ffc0f9e07e72167009f448b90312922c83d4d22d9183c476655ab37e742da8e1358427109e91201e16157e484f0fa30afe9155040164538bb78fe4a44ec6a3c1005176ebf85456302b1c58604c9e162f0d7e176cc89045df02efc0f3207da07fb83fe95806867524208303c0c1c0fc761f8ad2250d9c0dc71fa63f8882003221d102e097703c703cdc5dea0f1f6420879ea426121f9157e0f1e1ab60bbd40fa487d042ceaef98200a2edd90da897f026002f3c278c86f04378a1b381b3e06e1048b2231c204c2c184547c83da42a8bbd4137c2c0346078d2250d9c0db606e381ba41bce06f90383038dc0e3c072a072fc85b8274427197140f9f8908086752138b1c5e3bb41005176e8ac6056381040909cc8411f7f07d1561836ba85dba194517ac0bd70318818c818cc075403ee02f180bccfe0215fd1c5a1f7e2ef5240d8fce8200a2edd12fe04c0041304f191bbc86f146cb0367c0dba06e206f781b8409eaafa551f80227847d4245d904c0492423610b88483434797070867e06c793a486b721ae10cf2067c035e036382748c4461ffe477f429082ad8156e052a1c21282390eec0eae03ff03fe81fec87b542ce01001176cc79523b622d9c708ec7ee433a04e910d8a8d8e433c819f00d1206a906ab81ad019ee06b808b484f247f6209064237010310c440acf02f0a2c190c31002a8f5a47e942c0845a509f4dfde080089174328213e88f1247bd460b84f250b000d6e46b7a1ae90cf20cf6033f01a241a8e0d5706bf01b200d220cfb23e4214d80c34102f5bae229fc0cc40492458fa22f8110c507a080089174328219510c7005401bae214d40924846c05cbc7829888a1af11af486be433c833d819f40d6e036481a98176c8622123a217850a6c0c6f6eb90bb6432821a310d1c8d1e433c819f00cfc0d3e035481af019ee06b806c7845a42792311142a701888188e0c5702f0a195118df189a154c116d434621a391a3c8679033e019f80d7806b806c784f2585c41b151b1c8679033e01af00d7013c96ebb095642260b09848343ffc0eec0eae03ff03fe81fec897602ce013ea3b442af914ee0936444f11c6108a4888e04ef0e7812744139a6bde93c9435d2b0a17a2d1d988e341e168e9435ef460784f251adc86b8435d219e40cf8067e034481a3819f6116d08b491c640f6ac74c221003ded148c3f9f42432b6540fe485b98e4710065a450e5f85b3816d4709ac723467302abc0ab21006433b033b80e5c8e5e472fa1cc10e628d96036601b381b3e06d1036c837780dea0726037c01ca40d9a0722037a01b9429dcb8481a44ae1b45b5c0c0f1c472e1bc148c3dee837c360b22c1811553e7e089e02eca17690b9b18a616f4fc660a48b67a5b2c58be151ca13208008bb647ff819d40c1a46ed44bb812f012f404be073b01cf01d6e0f16078b81e380f280796479781e601e6c0f3704bb11bec1dde8b6e027d46f7847d813e88dec8b6704fdc2cf82ce11204859a85210523814940f128f0f44fdae82832823ffc8db0862e065383a9c0eaa0ee603ba01e700f9a07dd03fa81ff00ff2c6dc23650f07852702db8634609766fcf0fff2363a18480ea4077103cc81f280fb40fe707fb83fbd8d963f830f0508fb025d0d7bd16cefe261ffe3f8323261193c8ca4c6bf44979192476f419451ffe468145bf02dfc197c074d03a701e540fac0fe643fa01fd8097435ef45b3816d00fda859c234581fa113f604fa1c1c0295c622286bc46bd21af90cf20cf6067d035b80d8a0d76036481a988d248a47029283dd90f6088ee02330fba999d4fba8091489164477011981eecc5e50f610b3f05d721c710e3c8d96036701b280dc0295d42ad303887ff919240ff007fa074f83cb81f1e0faf1af7a12e416ce05b403f7227ec14ae23f617170f3251b7c8dbf4370236580d9806ce0371037981b9c0e2607ff89e790c5014ee42d0b196808a4889e21f6a24d90ab2a07e0802888f022501124105e89cf049b22a396dc43ffc0f0287808c930fff03e3119247c743ffc0ed8076e6254225d80ca2c62a4296014c00a620a66074301d101d8e078d03e003e580f9c0494024b01df187e64634427c462c9a40a16d00f8ac62d455b8167009f4fc1a14af18ae0b38fc667dfeb68609f5181e0ca285c502e31268820022ed90c4405e1456702c190aec05990206213140a148be6420e035dd255a42e2155e05590677040190e5c8e5e472fae1201b2c06cc0367037780dea0726037c01b35a31d17200e72075803c201ce81dee0f0603bc01d641df643f31bf3a81e90b3845cb077f2e0e013f645e4221d214840a54369243bd2c4450d788d7a435f219e419ec0cfa036281b240d4c3d0d83cb0401455781564156e1006492101cb91cbc8e5f46cb01b300d9c0dde06ff01b340e4438c0570801494105e877a4264811a4143e8c7a71830b3f04fd8cc5dc2ac10058b4c457c420b020b808b408b6076301dc80eea059c21f99169d167e076a5888a1af11af48679067b0295c667489fb06b7035d9f75419451b7c86e0483aa36580d9c05cd0397209a852bbf978200a1050082a087e043f83a1c1d4c075602ce10fcc690285b403a63164d0aba10064397236580db2114a13f64584459f83a59622286bc46bd219e419ec0d6e06bb0295c08a48db6436741bf822a219450db28db746cb0367c0e5c0e3e6cd7454522a481005176ec5524563815940bd80fb602080209c178e0bce1af7a2d9c7b928a570314027ec895e44b1103c041250d9c06e006eb81bb80de007241608a8fc1091486110372a23b809cc86d1026f213350e622de80c0f9ff082ce0d20516ce040145dba295c7e32897f03cd10d285dba2f5817ae43f37a110bb74328a2cd888b4453545eb02f5c0c620632063302f180bcc348145b38295c13f6fe028a40451d455b840190baa072e4398adf9d1b2c06d102da036f80dca45224200a2edd158c056505e3c2dc9f5328fc0793c2edd0bd205ea8953451a43c603dfa254c1005176ec50644bf025fc0bc80bcf1a40a2d9c0b680f27452b827ec09c4ac114378a1b381b3e0dc70370a3f08200a2edd89528ac6056381594104e0bc705e70d7bd16ce3dc9459f83e995fcc3111435e219e40d320d6e052b827ec895e44b122662279889c086e246e32371d1b2c06cc0367036f80dda2c114245223b826f418a047e08dbe46dfa1b851b2c06cc06cf81bb01c5e0716037881c940c2204e5426f223b80b6485b042e8be5483d122738896407ad4233024591b7c8dbf4370236580d9806ce037101ba01c5e072e038b108640b508b4e43dc218d00ba20a470326218f85afcb0c85db41c11895a1c1a0e38871e46cb01b380dc406e047e143f37e33074803bf21f900ed0079003e881f980f840749025d449a8523814940f72c28c0f5d09fb224491235156e100643972397d0e628d96036701b441b7c06e56ef50a57224522d9d779ce4cdbf3c2cd889088b671bf88295d601c295c6f8a100688810b677e2d119d020022ed988e084bc04bd012f81e6c0f1f4306911cd149c0b6e63670eef567aa2d9d762c2ed90ca0c45c4306911890bc00c5e062f818c01dcc35d845b382db87e323c1e88b2c45d077d2b00d16cf0b3e16dcbbb20fca07d088b33f180e91443a05dba13a00c4a0f4644d781510888a86ce036681bc01bfe3489613aa13890c0234b55897a3658142c662e1b8e0de7037c81c182562c1d684ec1dfa149c3f1b43120e09d188c76360c1a3f831a40a2d9c0b683f19103d308686e9486ce1c2a83bf9622286bc46bd219e419ec0d6e06bb41bf8ff20e1540fd8a14410a90c4f022d3027e181e0c1709e4a35b90d708679033e0349c1a6c069a06c71102c8818062503d4a151069128abe4367014e8aac5101210a41c110e0c8d96036701b280e4006f0703f0650461b818940f5289ce04d7815106abe8a67053782af92ec886544382219a41b2c42cc696b0b67690305bc7f0b4271851b43550fd5059e86bf0b3e3e450401422702278105ec39b126d0bb64328235995a2a359e1ffe439d0fd30fff052b814a00a540ff643c0a3ddd0f6285b660cb0fff21e281e0513f643cb1ce1897a46e848e174387236581b3e06e20370a4128365236581b7c39c302452e8c848b43ffc166e3111589e0e0e01af486be467b033e80d9206a604fd90ecd0a50052a07bba1ec5608e91d2176eaee04367036d81b8e43a1436521b411b2c06d106ef0385c1c8c366c0273216250b148bf64c430fff0a77279e855b015721cbd0dce1ccc27dda41c1724119e9afa13f64394577021b381b8ed2165dc086ce06db10d9986c286d046cb01b441bbc0e17072302edd6cd8058a42c4a13950ad8d9b6091489164232023187464208a73c1116d42db01a310cf206c1064fa327918fe0641371b3f430f4d055a055b10da10d9486d046cb01b441c2e0e461b3602b5c2c54be790d9c0db606e38100508aaafc04f55045558aca7aaa1ad2126a19fc16290b12856c4c43435842ae2fb9a1ab0bdd17d5c15757dcc3ffc0ff08976869b0def437c236580d980dc674a309fb61cf052a026689c786cb0367c0d94bd720d94a3cb02452245973c4855d74650bae42af05d6a19c23b380f803f565b97a1578264abfb60ca2c30e4298829981d8e078d024b0196812ec09fb188522adc5dc086ce036c036d81c6e071e13d521155111e431a46cb0385c0b880ad705d722c3d62043af108a10401436501c808620882f5b360387910bc06d1037904e5836501c81788c1005176ec2e744bf025fc0eb8081f02f20171015ae42ff42af02ad80ab81ff25fdb2f9d436701b700de0065144fd81389156e0a570295017690e38871d46cb01b301c3e0712072702c5865c4a3e349940199808d4489285ca897661ab09765f573303080336918344a8320345419450e3c0e5f1c2890e18677040190ba8072e46cb036f80e2a0e56048b2169908cc31ee0cec0cee5ef10afe0623c2c4852b97348328a1b290d9a8d96036701c101cbe10062a530fff215fa1e600fb234810ff142bc42ce10a4214941001176c865047ff90a680ca886c5433c81af06bde8977025e025e8097c078e03ca01e59855213010f230b3f198190a80200c078945238bb0514ae2ed41ddf3303080310a6c1dde8a4e5da905293e070c36053781001176cb5ef425e025ec0b3849360800a077176d06504354a4b9c355416f9601c2edd0d9a06e00378037fc0e4412ac613f2e07d08ea04da03008451123901222176e86cd037801c882558b81f42f6a136881942de9601c2edd0de0348948192c11860781834182c0b7a2133a2cd884d2bf850fcb425a427d2efd8200add296fd206ce037001bb80de007221a448be95122c84e55c0fbf1aa12c0fe1546f42798691286ce06f381be40e3c0e5f04e78fe141d9e074807e381f0409f43f2f0fe4a35b91ade86b8435d219e419ec067c033f01a081a4e0d3606a381b200d02069a06c7033ec139c0400448ba19410ca2b64c461b81880188e2c0e432a224dc0cc00a6f0249232fd614e355f45478103110ec05251c20813d908981ee603f0a13380af010b609f5084e0a880abe4b44824d9113d04ee167e1fb2837c3f191fd101e150e720ef703c103c1c0cea060d1bf3a2cfc1dfc89fb1c1c0c4450d788d7a435f219e419ec0cfa0351035b80d8a0d76036481a98837e86ce038301c781cbe41e942a68325848e88651433001868197ec1c00cc941d8077b307910a98062573bb41df02aaa299c157c85445c0d0650429f0e0690a840654430d0e23dc13d072e0eb41869aafc19450c4406250623891d13b1a077943300dd71197e8a672b9b0bb64328a2a780c440c47123a217853b1a06601bb7232fd0b82916a0de0e48e81ac8c0f060b818340eec0f9e07fd03ab80ffc13c946b7235bd0d7086ba433c833d80cf8067e067f01a241a8e0d57035a035f80d90069106a301a381b1c0cfb08b684e9022d20400459f827ec0fd8c13902062213c82d240e8048ba371c0e0c071e072f905f41ef6846e048330615129e0492445f012740c72dd72122ebe67449b22e58126e04924226029fc4ab4245d0a20417020b58f99d126c8b96049b85a2409248abe4226014f84ab4245d11ae0492449b824d90a8a0625703504014523014901ef687b560a1020bd099204690273237791bbe86f046cb01b300d9c06e20374038bc0e50072e039a037380e0c071e20a58f99d126c92c402e8a7ea83140173808f20545209dabba525620645151fa4598365236581bbc04e54273226d9a8d411a04a74173808f303ee08300acf209421b290d9a8d9603670377881e48400448ba107008bc08bf024921ed5129f039a0802882f609021c811b2c0dde0272a136156ad03c481e686ce06e381ba40e0c071e072f90411148c052407bda1ed5703e847a200a037791bbe8d960366037e8820e968902e30e02520cc24d962ae05ce23d7091744832235881f40492449b824d90b9c044d1f328baf8863a11b014ce0f7b455f218940a881ea60de0401409cd0400448ba107008bc08bf024921ed5129e40e643670d22556ac19451ffe0dc7038f0397c1cce3e67449b217342d120cbf4330018f0476e8b8706170b1f9e8b8df9d16dc384f03bb03fe80ffc040045db22cfc0fd8ad20189e0854822d209fb204fa1cb91cbc8e5f4398236580d9806ce06cf837781b4e06cd039110280622286bc46bd219e419ec0d6e067f81ab00d6a0d762051817850bdc061805670e305160c84c102bb010318026ff5a0aea0b064567bfd582a93fd385db301a90aa40a4602920120862228f7b43daa1af11af48679067b035b819fe140b420022edd0ca285ee056702c190aec040c420c1005080da05ed44db101c90d948d974366a36580d9806ce06ef01bf00e38073506e3827197f420cbf453b38099c60a37791b2c06fe031290de8390236581bbce3060800840145db300f10e4087214723236580d9806d1036c837780e3006d0201b217700bdc061805670e305160c84c10573815d8081884182005020bd62228d7a46bda33d80cf80cff035601ad41aec068a200982419084288d602210ffd408a49efa586304006018010310aec0b06456702ed9806493a4566e0d8e85db284a1888c100108040acf058322b9c0aea400942f7018608014311146bd235ed19ec067c067f81ab00d6a0d7603451004c120c88d62002a38bd1b2c0dde1c60a1305feb410010ca08fff020e01178107c0b1f45f3219885c3c3ffdfffc2ed90bc2aeb94a0e06b885dba3ffc0bdc061802f6affd50ce813a44362a19e41aae06b402cc8414d0b1c8886170f091745db2e0e06222a0c3035e235e90d7c8679067b033e80d100cff035601b240d4c3fdd0249211c9110c0421458fa17c40940dd720ca2846c07bda191848e88b66433013068443842182002ff0c5db41001176c867409d221b151b1c8679033e01a241aae06b4035c0fec4120c88d61fe10fe9020641005176c8bb7420c02b3c105e8b064573815d40bc285ee02f6a9775180c06250433211383d4c1001176c8fff1fd2810310838045e056782e1c160c8b1f42ba904a85db215d851002c1a7e321d620b9a0546224f3f9c0d7504f258500452833f0b09d8654100508b409160eb304014328a1168116c0768448b251ad2512b45746df216d01b2c0ed7439736699bf8be6996ce236f97ea01b8612ecd8020d9ae07a0c1af4260fc8859e0fd50ffe43140f43c7a1085a007eba2cd80fcc860d175b216d00fe2bcc951fb036f91b7e86e146cb01b301b3e06e2038401c580de2072503088fd917bcc139a0b4c85a842e88903d21ac10051b7c86e146cb0367c0d9406f1038701395783cb6be08028bb7456302b1c0fac0fb67ab10d9606cf81c800de2fce60d9486d046cb01b441bbc0e467e730620292d04b404b709368328214d00aaa8542053f019513dd20c36031b046dc28442edd4c441f0909cd0d474353219e419f40d6e036281af97aec1a310d1c8d1e433c819f00cfc06bc035c0363c3f92bd760802858a42c4a10951ed410051c3caf9c4368810900de4139a6ed0155620b2cb5a7e2cbd1743068eae8328afa990a5805300298829981e2e07ca07cb01f340928049607cfa19d40c1a0a571f7d8faac1f0eaeb642da01f1527768706530aa1b3808ca9afe0aba348142da01f157dac8b171888a1af11af48679067b035b81aec3ee746cb01b2852ba86e146cf81bc5c91c1b500db20dbe14aea1229122c8d97423b0119408cc06cc07aba36bc7d5e89e602280f95c22942edd1f0e85c4059f8cb987d5c86ca46cba1b350da08d96036601b380da206d906df01c441b5e06f803880391808aa848a448b22c5808ec0466022823d5d13cc3eaf433c81af00c5a86200617013d90b2884d966832c35176d04014417ab6e19f0417107caca443438e2b69c38f4f9846fe20401452b827ec7cd2ae2e176d0303c0c1a2e281f3f0fa180914891644638119473c08d9606ef0139509cc84300417a1b350d9c0dc7049b2a0bd12ae284944ef045286df21b851b2c0d9f036501c800de2348355ab267f12f48f325557a8dbf437021b850b8c08c713f8a5a240d9806ce06cf811180890241946eb01c201ccc06f14c8b0a5704fdac0386e381c79e87417140ba2244942ab04b085dba19450c24079803e481ff00bc405e5065701965f27c13a044bc2c5c0b88f6fe175e85ce02d7024d9118e2d3a1ff6867503068f7440fd4aeb657f3016d01fbe840143140295c5c5c23f61e64a36f91b7e86e04370a36580d9806ce06cf81b880dd006ec0703038bc0e5806d206e7037580e020708038b0395c0e0c071e037881c940c223e0642e30d920126c847402e70f8380bb289fb0273213957bcc3e1542570151450f03de709bd04b05efa02af908a2315744c78477053dc1005155e055d02ea012c108acb157442304e69ef222abc0aba3e010a77309c85d30f7d0080284e64272af7980b528c7b5ef7a1324148e082f426d07bc846381194481e093658ab84b08200a18d018f6864c4264818f8105e847602190b668200a109857342ebd13f605ce027321395126c88c71eeb82af9129c92c44f7f013602a4c100514ee053a105281335084c16a67b94bd15455b81574167e23f617e4bcc99e8c0fdf855f81d180f1c07c003eb03ed80fa88fbf4306816d1bf3cf635181e3dba5eaba18347ff410057b68887e02208f5c90c1a3abe176e86515ed7217a80cba065e7a2b040145dbaf689158c0ac703e001f587b4807d143068fbf82cf04efc5874f6687b383d9e57ba07e29eb081f09e98c1e416e9cbcbe0c1a208e079f03fb8167e05da438e21c791b2c06ce037101b801f3eb6920ca2bd7a45bf81e500f2a07d503eb01fd00fec07ed45d7a1c790d9c070d1ebd81f896bde85b41fdd059e5fb504015eb6a21f80882073c074701d317ade0749456b816788774d7bd0b683abe7ac08f1703c683dfc0f800f9603e701f157ac207c25af7a16d07cfc1679884c1005176ebd3d1ea18f55c7aa08ac605638dddc3e8c2edd0ca28631063301f995e48859e7797040145dbaf4c5103e082605e781e416e9c0ad70870a1b381c2c057e6d750bb74328a309c0c2a07e442cf310b85dba2bf87a7285ea7a2b3d3544bb81e381e6ef4c67a548abf078f01f70167e35d943670c2d90dc0055a1bb589169e8e02cfc6bb285da436701c710e3a86e00717036580d9806e2038903939914418b81fee07f147ff216d1a40c1d401d4eb42a176e865142f48309c0c2a0b3f64970b3f7a111282175f065042a601500608e195216dcd582176e86514317018c40c640c660633832d80ea80ee7079b81f300fb80ff705e3017980cac06581e6201f9979a83ce904fd840f11ffc86ce030681b806bde8b6e17d287848200a2adc0aba0ffe43068d7bd16dc05b403c221fc50914a4355717036f90b9c0455422b236581c5e12c4442f85b284fd8e8a81ffc860d1af7a2db80b68078443f8af321156e23f652bb103c436701b3414aea57615fc3a4003c22ef3511ac3c1d1e52a385d0e1a8d960367036b80dc40db6038f0f2c476ac893642ae947a8200a24987952842e19ac222990aba04a50bb512c404532115909f8114278f63c9e44fd840f1411606ce07173a859e4b2255c095a05d9471f2367c1b6e09fb08ab0401449b21b891b8c8dc746cb01b300d9c06d4036c81c700dbc06cd02eca176978fe840d0218810b866b08b0f4453227e9de64100511ee882f45af1279867302abc0ab20ab702ae83ff9149c3c6246cb01b640e2a0455422b2cd6012ae3c63049b237190d980daf036f037f811ecb12f08a104a2750b0401436501b740dc406ec06f3037bc0dfc0e2f03940f140126cbc530417a4b11d84c18a0189c14f967430400448ba253c12ae04ad022aa1b691b6c86cc036701bd80e2c0e4e03780f0c5109e0478047781fc51ef485b60a482dd4c0d828679033c01a300818916d02492117824241005105ebc1e5e15811f1625ece8616be847902c30bc9008028628061f016a15ba0042404e7813895b58137a760a100608028c0f1dfd21564156e055d1e082249812ae3b56022aaec4476e4c2ae780c8e174386a36580d9c06ca06d701b881b6c14ee29c304015d888edc8105e86ca5d19051441b2c06ea06ef01bf076f0139a0802bbe444930ef940b1284311df7236580db2071c02ed21295df341b74258808f745af017651c7c8d9f06db827ec22b4e7a0386cef8913f6ed5a0802858a42c4a10c477aa8d96038e01765095a0b5e049b223dd2398371a080286ca037101c24105e89365d780211c895c27edde542c9844bcc34038b4ee790d948d974366a36580d9806ce036c8385c0e2a071c06ff01c280e300dc7081e2115508ac8ce6055782adc147c0ffe47bd28330775c84a502510b4f8aac024d90f50844d04af013e40b620bae43f8a15f80b6c0b0f42c4a2c98181e367c1faf040143140ec0519cc0aaf055b83ff9149c3b491dab0edd0105ebb111dbe83f5d766086d946cb01b880dd00def037f01ca062ae0936451f031380960ba6102e703de90fe285b66cf904015dbb8115510be0ad7161f050e099b06da436601c5979241005081aedb608028c0f02c52211c084c81f276c086d9436d236580d980709071781c5815bc05a842d32e90d0ba416c6080284564423810880b50871546cb01c241c5e3a5b25890401470ba1c310e1a8d96036601b380e2c0db6022aa115962ae88477521040144930ecd51c2e870d46cb01b381b5c06e2071781c681b6c071e0a770115508ac8450442f812940b64e8ce0802bb0a0417aec44765c0455422733a1836ca1b691b6e8d9603660367c0dfc0e2f038d01c581c7c0a3e07bd2bc90750a85c607eba117408d00bae43da2ebc40b6407f142db0237c6ea63065455304848200a303c0b12885f021901155238a1396088c0456436d21b300e2cec0e0b14842609cd0ade02e305a6881e21b380db806f006ff838580e1a0e2e038c8eaac1ffc867505270eacc757e3aa975cf0af60ba106d946dba36581b3e06e2071f024d90bb285ce74bd0401579203f5d75a40455422b2eb7d15bcea420802882f58aba2178089a044e06cb028fc09c489364a34a1b5013bc225e08028628036ca36dd1b2c0d9f0371037bc0e500e3e049b231380bb285ce04af0257c0fe2ba5e1d5431108200a16d80fe285b142d922bd80b9c082f456f016a14116042220c704014607816290b1284e54273210c8084c20be0a420aae754f208b750b3a61105f3a8b4371236580db20455422b2e7f5181e0ffe433a814a00a540f7a43da2ea5c09f4ea3e080285b603f8a16c915ec05860417a10882d44189460ca07a84c0c8fd79d28a36581bde07281d298ea110b8c82d608028628049b2313874b68db746cf838f80bb28b9602e7025780fe2ba5e0417ae9845e480fd75d322303c0b128ffe4573814a00b6c1fc947bd235bd11be0c86067b01ac82d643ff90cea05b6622104f903d4213604f7c1005081a057e24f30401422aa115962ae895e02268211c0b62bd9641163a4f126d06d9038e10398200ae91d1c7c8d9f06db8115508ac842262af05d942e70e90c0a5411aa0802840d0212af65847d8295c73ee8ce60557815640aba0ffe5d10ae8a8122cba32171714e682e80bae836521b351b2c06ce036c8371c08aab7c808ad0dbe4370236580d9c0db6022aa115966b009572589048a46df236fd0dc086e146cb01b300d9c0d9f036501b880dfc06d506fd036d80e1c2fc9051f053b808aa845647eba3de90f508b370523813e473fa8c0f1cfc81ed10a1a850e521801324118c225e0802858a42c4a211d7dd4bf987008d9f273ea09fb430939e21cf48245973cc091644fd8539941160db7449b2367c095a7af60dc086ce04fd903c8371236580db209fb29cd06ca48582fa28200a1b280dc4ad8a62228b370fee8dfdc0d788d7a435f29ea40cf20cf6067d01a640d380d6e06bf81b141a1e0694069b834fc1aec06c903530273813f639c1736d0fff052b8781852b8da490a54077a523a22ed90c6c064c43210af742f0c27dc3d2ce6c80aaa8650453795088328212c4153c39371cd02cc990b6839a11c97891d10ca4061a1cd1a18d40c6cd57e0c988622190f143f708d0fff1c9f2e6651fcc87e25c76a168170fc3ffc71c00fc643d32e644622007ee52f4b9488200219411ffe394942d50e40c3dd20f7742a20311c0ca88660030d0e59508ea08e71cbd2a89d0c6c14df42e101421107c11821ffe29a803d8a24d9205a8466029d01b38122c8dcf06df236fd1b2c06cc071381c802588071605a302539505ae0ea0ca2848a46df236fd0dc08d96036601b381bcc06fe071381c800e5c071605a3032fd72a2866e03360a07dc2cc2ed9176ea43c42902119809ba282d18ab05ed87ff8b6f87ff8d9b0725e0f7744d7823b809ca848a4378a367c370c3ffc0f02877943c001df90b40200f5f970b6718880cc9872648b7a3fa70fff07e3216e83f743ffc6cf88b671c6fae40072308fe65c9201f8971da85a05f3f0afe05db21888188e247442f0a76340c3405ee056702f990982e306720a8afe02da0e44d7180bbce1ffe062803f721e995c5c23f614aea36f90dc08d96036701b881c4c05a129dd0fff05b7a3218188e062257cb0fff06ef21bc10de28d9603670367c0d9406e2038f01b84091489165c730e3b45e24380403d8ade7c3d7419451ffe0b7e05bf83f990fc485a0175d05b41c71aa5743f6c3ffc481e07ee5bf8aef385db23ffc0f0287801c1c81df97180207a43110311c48e885e14ec6819800c3405ee056702f996edc84c102e08e3051bbc86f046cb01b380e5c071e120ca5a257814451190bc1005155e0559055b81574200c867606770dfc470b8072e472f2397d0e60873146cb01b300d9c0d9f0368836f80dcc0dde037a81c980df00729036681c880de806e51c35a1750711c0b3f16d7018940ef2b483575f8e1b4139e09ee422882278089c09364417a233c4a741888ec6c2db8709e07fe07fd02cfc5b5c07ec589e0e0e0622286bc46bd21af90cf20cf6067d01a640d8a0d3703530e19d0a94387307bdae07d70da386f55ab065042a0019510c3487125d7e09af227b0bb74314377f90078e1a00c4ae15e16dcab566ea81556166c386142ae840190b38df120b3809fb059b8ca803f04537c32a4dfc40eec8b6e0eb1356a04e7ac0e8a830bfc83bcc19453fc83266185b21765171c4c1a1f3c8b6e0f83384a45b7016d43f943f390b6c1f86167e803e70861ea6186e363e0c5b0a7e0a33356c0fd905281ef706504334817340ca88baf430d018d8a6bc7634a6bc1681c1bcddd43284e0cd0d9c0e5f08032b598200a2edd0d9a070d03910d9b00b12858a42b702b79784c194170401556122e865042a5015040a840492576e865486632474961484e6837801c882e8ab66c58530dc7038301c781cbe0abe4b448299c126c855544a781738150e86695dd3062d430c018688f84ace9b1f417140c780baf450fa17388fc419411ffe27a91888a2dbd0d788c86033c819310d8a06362a1104fc0a83369f833c233ed0cf2067e035e01ae9baec2adc200c872e472fa1cc51b2c06ce0368aebb8366aba01bb14dca119cc0aaf02ac82adc0aba1006433b033b80e5c8e5e472fa1cc10e628d96036601b381b3e06d106df037780df00729036681c880de806e51be122cd86f5a2f786f8d04a241190b370fd92f361af78cc0c166e1f826f7a879c03ee8d7bc6c001f96080089175bd9222bc08b20490075b01d941dbe080702032bda9bd721e640fb435ef6c9304fa6f5704015bd38bb78200a2edd6efa37a4456302b1c6bdedaf65ef0379e447d8d7bc6ef485a05fe9379b1af78ddf83bf4de606bde377e1f9d0a4e18fe8de4522d22b74112ca8bfd1f3cddf84194308203d72de280fc08b3f66070bb743140d9f00f72862507a32bb34691089af04e7813d90c00313a0b40bcda0f180f7e1af7b64d83c80b6903bf47fc9ba543e990b3cbe0a0d188d1e55fe819e40cfc06bc06c7a0958835a30bd5efc30dc4eb4171057d89c460bb50d474353219e419f40d6e035f2c378365251d5243e8d960256a67b8feb0bb6848ba19410aaa8a7f02a0012490ca885c2509b0a6f48e90d17433f01b10193cb738193f079042cf079285270dcdc24241c180e3c10e142eca19455db691074338970c9b362fde8200a1b340de0070d03910b288105eb66c189404e483211e2c8344a345d3dc60679033f01b10193e9edd3b1b040145dba2b18158e0b0f0fa309f70f4509f76875040145dbad7bc6dbc897f026003ad80f18079903ce01e410b40371a5815b38e84df010011e7c89fb033a890213fc806ce037804f19155c0a570294014a80ef0878a43c427b710c4a1c5107872dbcd154c0a97184a2d9d5085404291b2c8dbe8193e9af4193d06c14362219e40cfc06a0068b8d9691e5419410ca2b06503c92bd3c403404f5427b232fd113c06690338019510bb28636038e2327d1b2c20ca43710b08449b4245d6d86849003b283b7c1dcc0ecf42d00db505fe61d6211f62b771b6821485af8427ec6be0a408436701dd90d9a06f0038681c883db8b66c02608da002c4c1005176eb5fb1b5222b18158e2c3003e8a27ec993c2c3d264e8e17438621c350e1c855a04fd036580d9806ce06cf81b880e5c06d506db01c7821c286e102eca2459128e4eae6ca6852102ad0d9a10b40da3a0802865150310c43c0bb485d94417a171415bc1279465fa51e40b9a15fa0a503bda0802b2775b0330b68200a2edd481086ce036681bc00e1a07221b36016290b12b680421302fd9784c10056ce609c74219082f9888a2cdc3fba06bc505b2327d0cf2d47a0800883628130bb75b36016290b1289c7456f830382f6c91cc5dbc17690bb285c5260d07c107e38d9910cea3f3a14ae0528029503f390efc87b943d7218946c9884fa60cb0a0709090d6e46b7a19e419ec1baf0350a3ca9b00813e9b1dc5df50a72098e022430a49b0007c187a321f8109f8d5b26c003f1e47ec295d46df236580dc406e8049b22a38113c05ce690d2c39588d0c37053721bf9b0001f041f8e0fce433a826f813f63632102fa8de859b02cfc5e0a07e056dc8bf9854508c9f435e235e91af6a491033c833d80cf806990687834dc0d14360d03bf245b40c4a09ce048bad858624e360f121d0400515701001122e940942148121108c2849d27f308fb140fa9148366a1b385db691074547971285c782c98111e113117dd8b0f9affa1681af843f39149c09fb1601877e83ee81f950b4035f042908156809f42fae07eb22cdc186e81ba13f6bb8a176c865047ff82bf86ac0862e062f0317c0c600ca7075381d541dcc077403ce01f340fba07f503fe01fe512ec09fb6bb10b3f5f3b35c142908d74d6ba20b7a1e0f35d01abb229383ff440190e5c8e5f4398a1ff91b2c06ce0368829380a4a0dbe036681b941e0eaf121ecf04005acca3398156e100643972397d0e6287fe46cb01b380da20c9f46df01b340dca06c146c3a19e419f406780358835586b3c35a01ad203c1d23d2859c6ac52ff2533f82cd8227c1fc263462da41e0f11af0783ad5f40fe08b774cff07fe433a8327d0d828d87433c833e80cf006b106ab0d60c6af0b58b48d7b584820021670615205854206220fc23d20a571e0f31a30783a2ddc0fe0b57d02ce113e8200216700ae8058251560b579abaa46bc58063c1e0800859c03128c2a40b0a8f4f420622b3c1fac8b3f17912fe286db0371c0e0c2c0e449b22278151c291508a505855854917488ceb55d82752c29c26343ffc690207f803fd03a781d3e076e076f03cb81f1c0f8f07d783f9809f409fb07ff83fd90cea348b1aa4212e5a57c3ffc6a448a6702ab0d2bd1ffe08fb1a9f01ec50a4ac2121ffe05011a9c83ddd148ecc9a691c840047ff8167042a43326595f8d3c80fd28c371888a1af11af48679067b01a640d280d3706a78b91c5c9289ce041ba10f9a5722abc696088fb6a39064203201d8d84df0d459a4741005176e84ca0264af8c820023ffc0b382152199321534148e052507bba1ec569e407e95888a1af11af48679067b01a640d280d3706a78d3e40f4cae4102c1221585d72adb2430c2186820022798139c17e0461b820d8421eb926176e8fff031281e99135e34da0272a13890bec098e0f7d218040c0034e0095621b381bce06f9227b047502270148113de8dff436706f98200a37791bbe86f146cb01b301b3e06ca06d301b881bde06fe038481b480dc22f125a5a8d304105e847502270d2e80a40886642d68afa820c0223c08c82db24427215d80acc160a176e8475022701481180e27be080284c904c7020bd089cc4b61ffe34ad0f0334ac4527332687ff81e051ffe33264523814941eee87b15a4782edd0c500abe438221c191c1c8d9603670367c0d9406fe039001c90203892ac559821328566a0475089a061182a2279e82ce08548612cb5d20a42cc9a0d9c06cd037801c89a41c11d0258425bc096a24da09caadc709cd09761a2ba2cd8167e2d0a175b0d0501f4c0fd703b481e481f0e07ea03f403e181d2c345d4673040190baa07ec43972397d0e628d96036701b441b7c06e5027d346296d72ebf999322938148e0efe578987ba83f6219d409f433264290827ed158cd04868283216189c83e981fae076903c903e1c0fd407e807c303a586878852103f6219d4664c8aa6052b814a80a5031f447af21ee968349c51683309be04fdb43982a2139c83f6219d4683c07ba5a17a14040a4a34170803013e9a0c43d7909f431ff480321cb91cbe87315a0ba36580d9c06d1052701b641b7c06e5077f2b7389564291c682e1006027d31ff88b4b094999986509840a41c8a8303d1d09f2cc9a1cde31390ed5040145dba2c5c66ac852102a80c25467d68416041701168116c08b703b901dd413f60eee452701494148e0759475f21d8166748dbe46dfa1b851b2c06cc06cf81bf80e400dfa03788cfb828a817b6176e84ca094d84e68328acee50a600531029901d100f1a07c007cb01f38092ccf7e0c4a1e821f3e8a4e02928291c0ef88f5747b7227ec67920b7a0200a40b50d9c06d806db0606408aa8450442f0cd600a3a92915f4b0bb743652365d0da08d96036601b441bbc06fc06ff03918677405ed44db0b714272ccb745dbc2edd0ca2b3ad432e83a980bc405e507fda291c0f7889fb19d0309c85dba1945673e8cb703ab02f180bcc0ffe452383de913f633a0031287a884d7b0ba99c3a15740cec0cee19caa3a3c0fac0fbf42928291d9b4410050ca2b38b065face3110fc087f6257077845270f3e997d330383a703fb9149c30380f01338043a701f586702078045270fee84fdb0388200acd9511f63370443f021fc13f604544757a36d90a4a06ce073fa1b8016f40466122d336742928291c66d03369475b01e319b0c2de95b24cd643d6c3e7813f6c82e66be0758077b81ce80b3809fb46090a4e04fd83abc0b380f9e03bb23a189dc87b88200a10b822acc2540802b339199aa22b808b4092e049783b180ee4077519a3a33981ddc84fa664d0eee433a8ccf466800759599f332682b805ed852b81710a35c2a9999a4cced09f4ca7e09f4c86e14ae12220e700e87027d0cc9c757c13e9995c16716a6419e119f68679033f01b040d740c9f4fe111bf9992a1db00f8c0fee433a8c7f990dc245d0ca0b3124296014b414bc076103c603df80f9207cc06530cc590aba3303200d31e4077bac7cc14aead9265988ce6055b815740cec0cee197cacc2563fc3e7e65f433055981a1d9596d4cbf163fc3fee0e5c87314939236580da206d90372b0ae88032c7f87ff41e697bc4194565be8eb603b101d940ee00ee703bb232fd0e5c873146cb01b440db20dbe0372849c95b9c30990eb1088f0232811592252245a0c500595585b8594996dac86c7cfc13282ea8139a65b08fbf42ce22fe996aac86c7fdc10c026f4167042a4309602c2215d40c4a22bc03d4a3ff9007cca79653e32be43b101e340f8009fb07cfa19d463fa116903be2295d92bccaec5db4cac90eca059c6573143f56b7ad4484fd8cad022d20efb452ba30492ec230d914ac2edd655e85ea64d3040145dbac9a512fc097f03ce81790179e2f9d436701bc00e48062804fd818444e3c171185b4c7c99054c9c80eec328447cf8ca141f7e329643cd3218984f8189413f60ffb0ff2040f164cc06ce02eca17690d9a0b8e07ff019455fc40cbf42e687a485bbb14185db2c9d5274886c546c7219e40cf806a9067b81ae00b38058456952277822b249d585b4167042a42d6d0f0b067519300c98464d8326b584c8efb98f932149934ac2643bc427ec64cc05c40bb5071c471f236581b3e0db762b730990ef9325345bd017100bb48e3f43688383c13f60a575b432da1438221c195c38383a176e8651591b217a40bd40c27030a82de80b8805da438e21c750e3c8e3e46cb01b300d9c0d9f037101c480dc00db702ca216595b48857102248156862ae115616f405c402ed21c710e3a871e46cb01b300d9c06e2038901c581c9c06e019128c86014aeb69208028bb74563015900aca0bc702ca216550b4c844a2267059c184b0c75515e41e75815c7be82734b4290b3a1d2a16f4073903ac01670612c215202c2215d445781e160eecc82663e6c8220b388e86640c8b7a0eb1320445bd075998ff03fb80f0a89fb052b8167120e416710df419e119f68679033f01b040d740c9e464fa70e88cc4c4e477f42de877bc245d0ca088fb18dea14b414bc074203b083c580f7c07c807cb832980f828f9e433a82ed90b3831c618e8a19e40cf00d6e18ea817855a5491e206ab2c5548fdc2ed90bb80575175285848200234f80d520d7e03608161561520c9f48f1047105ae01032176c9169433c219e40d7806c10316a327d17bcb5c208008bb658d7212f01d6e0f1703ca01e601e6c0f376363079e433aaed483cf219d413f66ae2233a31a947538b4290b381d22176cb19442f003b980fca87fe433a89881235e06c14362247a50cf2067e033c01a301a2e116d02432b6540b721fc262a607d0076781f080fc407e403f301e400ed007d107e7219d413f6318303f0216e462201f860b7205c403f0ac58851bc84015031054183e4485d8436702e580d9a07220417a6065089c06d946cb037bc62ca07b9446f85241190c06c1433c8357c0d6205a216ad0544026e0c311896c223c0ae2132a422b21b651b2c0e1f162d0455422b2223c0892207e080305ee0bc30cfa05ef147698a2210d010dc314c189f81001627010320800881603bb2addc628c05b91dad059c184b286b989f8c5000b72309f0fe5067561330fbe433a816717764155022da93c16223059d5d6d0678467ba33ed0cf2067c033f01af01b1c06ba617109af02a2051e86f3037bd83ac1574200cada308a904320b130400432822cdc41942a2857828b6e4193e8d7a46bda45b419ec067c035601ad40d14090e422f01070107e0b1f43312e75859baa28859ba87f9031011380bb4ae2f08ab30d13e7305c402ed21c710e3c8d96036701c800e1abc5661ea86ca4366a1b411b2c06ce03688385c0e2207100723051f8162c7ce6080286280417a6065089c06d946db236580d9c0def039401c3413dc9479189d0bb74328a17a8184e061503b901f913e7285bc056b817100e22871246cb01b300d9406da03862fbe8200a116808b80775619f0712485085da82e2016f015ae0b4e48e490e186b721ae10cf2067c034481a388f1c2edd0ca2844a10f9218740c3c05ed465fa19c40c4c27be3e4486ce5823059c4145044a187f05da48eca1c711c7c8d9606cf81b881b6e0455422b211348bb420bd20661b660b3805760b09040044eba1074275491f10d9c06f003912ecd844f2edc82ce015d042a416120c4a3d3a5b2a121a18fe81d6612c0c9e42ce2ca882ce20ca82ce2d0a83282c2005e8a0c9f4db5818d80ca89f0846c72363d0cf2067c033f01a2419ee0d1e5b3d059c14ad2c8292488c9f84fdb0788360a1b112ea68679033f012c80cf00d173e890fff183a225d98334273c27ac3ffc24563068474783b380f8007d607d7a3ed80fbc1f4c42ce8fa687ff8c104166e1fa60ca09c510e1ea245d0ca086c14361236190d888679067b019f00cfc068c034e01a800d9206a5068b845b4608e065442a0019000aaa85350249211b00908ac22145f0917431b014d80c34066442e1242e981fa2cdc3f54c0a511f63028181c0c081819438790da21bca0ca28b7e05bf81db40f2a0a575c43059c05bd02cdc0ed4079207eb8bf9c3f0410055fea2ede604e8b371d2d3025459b876a9811a2cdc3a54c080603e8b370fd10b371f0f301d459b8fd78fd822adc6028301602ce01df960207b720ed2859d1d9f0afe17fb27b713c601f304200218d8193e86c146c3a1b110cf20cfa033f019e00d180684068b845b43e888836021d210a408540484445f0281c332e0b37029407ba859b8efe84bf929297f92ef584fdafe7855b840192590848a5045072e8328a371c0e3c107745bf02dfc2eb4295d7d042ed90ca086c1568a8d8697e727cfc3032afa34107040145dba162956a216260ca28b7e02e00176915ae071c438ea36580d9807200389051f8f9cc60653d5aa08b226304fc40bf0544292d040146df21b811b2c06ce0371036d808ac845542248223c805c2c3d0802948e022aa217c417c19455f5c8b7e05bf8bec45ee88bae455baf9f82af02ad85f3e175a5f568ab617bd907785dbabde55f168ab7060f818415a4c12e814ae122a171e176a0bb284ad28eb2f3658b12ee10e3d070d5ea10e5f5ef9040145dba385d0e1c8e1e46cb0367c0da206ca039001b840de4082f4245210c048e61396581220be5e54af22080321cb91cbe8d9603670385c0e44bc3e161e8e174386a36580d9c072e08032f0183712bcc86e3cbc897b2419450f1a079503cea42c8328a2df816fe079503fa01fd80fd08baf42cf01c710e3c8d96036701b280e40bd820afc2c3e5e6c2f0155a401b380e1abc460d1c914e3f932f5b0c5b06e15e252f510ca106fa46fb237dd1b2c06ce06cf836f81b8e0d9e57db2f48236507225e230def437c236580d98071c06e30397962442ed90c5a862127b50d6e435c21ae90cf2067c033f01a240d1c0cfb5b3d0fff0fe484f241fec878542df0fce82ae840190e5c8e5f46cb01b381c2ebb7e0b880ad702ed21629264a1c7a0b3c2b481780abc880d9c070d5e1f05c4056b85a68366a487d0d9c0dc7072f8ad94870c19410d788d7b433c819f00d8a0d86509f0ad70a3f23e38294a437852b2bed85dba91cc08028bb742c5216250ad8056d15ae05ed82c5216250adc98860d189941433c992b86e3ad0b86e381c781cbe2c4721c309fb177903be916f42ef503e823ef90c1abbce0b402c1950ed2c5859eb2ee603e82bbb90cea3efa5dd40fbe4527018354ad42db87df419450e3c0e5f29550afe02d007f3c5dc2ad66209286ce03868b288ba2c8f3c316c1708332429dc49b4b08c883c1c710e3c8d96036701b880dc0b69208008bb6425e06ae03cf419410c3406620b1b0bb744c70451009cc84e242f6a26bc0be8b0065d828a4e0777a9514b9845cd035703bbe08028bb756e80b854417c36f80dcab692176c85751037aa2884df0b9d10a580e8703b083b180f180f7e03e301f240f98097604fd813e85d340f9e433aae9e85db21aa51aac8679067d035b81b0e7c52176cad264354a7f6835543e79176c86751745245a5149c0678467da19e40cfc06bc036081ae80c5a8c9e430c14a5877ba295c5cfe8525052383d590f6c8b7a167aa40b5277a401a5cee8679033c035b8525e8cfa06ab01ab971841a481a8e7bc21ffe2e1e080089175725222b8115e0459039c03ad80ec4076503b601dc01dce080702030b93511f62b7704bb013e8176ca3d942ee018600c5a86bc46bda19e40cf80d6e06c301dd9149c0c9e5162a8f983f840ed64e612d7283ac212e814aeb5c65c7ab6a20b0485995c81040042a68b9040b04885610c32db2856711ec8200216095c6493025c2c8aa709d22b4800d8a8d8e433c819f00d520d57035c2e30820c821596d9488485db41718dcac1b651b6c8d96036701b880dc0afba0e2a871646cb01b300d9406e206dfad9c85bd02eb90e38871e471f236580d9c0d9f036501b801b6e53a25b76b81609b0044e1603a13950c0027be176e8525106621de909b4047a027121481099406460bdb06250ef304fa020022ed90ca0ad19151421af11af48679067b035b81a6e06ac035a835d85bd28aff042b015d45b6485e1420c820d80c300b1f45f321988433e13b251022eda0cec10064397239791cbe873146cb01b300d9c06d1036c836f80e30072d1608a1b94091489af023a0323c126c8b5f422402e9822b4263c111c13ca08028456422aa1134085c0936425104888200ab0945dbc180428f42edd0c50098e0278230f95b5c8bee06efa4281218445a509f4b4820c30a1e6089c04d8023b013d50914a3cb1bdf0400421ca501820641360417c18a04fee30fa0c5004f544f721364627413e96c9436580d9c06ca5b450b7a57dd12640db306e052bb06514298014c455f412195b34243a48841006135eaf9a08008917445f022fc8d342a3905e41001122e88de2337040045db2b4805b0293a44362a36390cf2067c035481ae00b0a8584456702b3c0bc28aef0819040045db2b4640b0a8584456702b3c08188aef02f0a35b90cf206bc2601058442baa2bc82dcabda85bd2bda96a20bb696a7850fd6954245d176c865056a80b49d0cf2068906a3835380d78062d43110311c0bc286b8435d219f00cfc068e06c7033ec22da065448b482439090c8cc70f73045cc2494b5354bb08c2f452b11695a550bb6569e8b49d0cf2068903548b50522d28cfb433f01ae8a05c1001121c8585441f91dd85db219410bb82d30433c81aa40d820c9f431a817c00b0a8c470ec71169833c045a45a548d56467d0361d5ecc10010b0aa2470b092126176d040045db216150b088ace0567ad0d914aa18680ca08cf752f0219f00c428af6176c86504354a1aa90cf2067c06b701b141af6062d430c01869067415d80aea417e48dc24da0800891747ff810200812040a043b810f010f6043e0248839bc1cee0e8603a301d341d3c875103aa0201809f4b3d2503eab5212ec2cec454f84e910d8a8679069b018a84ebcb33859ae8b67167081d210b7c0b76075721ce51d2e8a4e50ff2cda120e240190baa1506292f067c035c140b8290872cd59043aba59468afe16682295c0e728eae45b72c8496568b30039cc27dc1cf6ac610913a19e423e086bc20d306a04350a19e419ec06bc06b781b19051427ec1d5cacbb08030a07d594c1cb91cbe8731533f836580d9c06d1074ba36f80dca05b41065090dc29201d0213f62ca74312839ed594a803e56e8b1c21d5c8b6e46c32c4e430cac5796508748964a0bb785dba3ab959228ab702ae840190e5c8e5f46cb01b381c2e174548ff0ae150c200bf60b1509fb08ff090210d9c070d03910b20459082c624ba2aae15149c04ca58d705210e59a924519bc2edd58e68a57039ca16d858d48e9742f70186458ca05ed43a5251e50acc930258c4ab8542f72c6a91f3a9030176ca2aa05fd927d8fd80e7e82db03a5d58ca074a43112c5e88eda2b5c15ec4c9e58b01ce614de2b3b461b168b85db217851adc867906a7084b9624ca07d430c2cfc23fc874a485c22b381aaea4c0433c81b149d242ed9167e074a523a21869094c15a92604176956ca1766176c86bc489e210010d788d7b433c819f00cf00d2f02702138509a24f3a0c3209862219062d430c9097834c835b8139c2bdd2817085e09cb05a00fa30917434601a400924846c12ad0a9748e92b3509cb067e067d9169845f840c826c01365598c5c68328c140827f416700f208b36059b81e49171e04490a6b27aa904592c883140371c0df2072a049b23138151c13da0c5006f00392133886e381be4126c8a8e044f09ee836824b142f6c2edd0de007220f8484e2940fabf9823704d586fb037ec0a001436089813560d18abea433c81860b8e427ec565a900643972397d0e628d96036701b441b7c06e515f6091692198916904c243d95b0048a85db21a390cf806b838a505440a3b06bc46bda19e40cf81d8d06c3064c86bd291d83324186409880534249b04fa57ab0650464f2327d0cd47636176c8bb755d581d6156ee2bac455781574200ca3d943bb21cb91cbc8e5f4398217700bdc0a4e10c9086711b2c06cc03670367c1bbc06f8039101bd00bda8bb748a2213043986075e44c70acc1139e06000603013d80c481d76573e8f6657448ce6080321dd91cbea67f036703b5947d6a1fe573e0776433aa3d982f7026f856e62b9155c60ae49571487764527014940eb0875e44fda3c582d00ecf95aca1b38570a0ecf55c5a19d43bb4ae2447761dda570c07584527077691f587768200a2edd0d9a06f0038681c880bda9479460f8162515ee0c0e0417a1098272415495a6c241d0aa21216149cad6e166c059c0767a1005176eab66436701b340e1a072202f6a307c56bc51e613f69022567c194613f6281f50fd09364473082f83670239c89642b780b128af7105f11e2111e11fb8328a371c0e3c0e5f0870a17650b8a05c65679057a057b017b515be20be0aa813a44362a4718fdf417b50ca287204391236580d9c071c06e38397c21c285d945c782e3821c424da186c275e08008867021b040c92ec2186914ac1005176e89b6026d090742f6c2edd099204ca504128611594a2cd850e8441e55a82abd0200aab84561a09364371237191b8e8d96036601b380db20dbe06ef01c100dbc06cd048b21229157c84650820820bd488c042e02292a985424c82610d9c06d606db01ba41bce06f9038101c180e3c072a055f2a1f855aaa0bc044f02ebd0960845242e28239c55ec84ee2f4f040145dba273c50920897453da13d513dc89164423018141b7c8dbf46cb01b300df4072006fd014000bda8c7a143d14c4049b21b891b8c86e546cb01b300da2071c071b01cc4509806250f530675155e8ab391e2c07c1555f07c4820022ed9558684bc04bd012f81e5e0f36078fa3c990b685cc252b8aac0027d2aa583e8216d07d3c16d14ae410050ca2a5e9133f88fd852ba8dbe4370236580d9c06e20374038bc0e68071e0883a24d908e805ce0a5a02ebd096085c515220cbf8200aa73854c009364371237191b8e86e546cb01b300d9c06d1036c836f81bbc0704038e01b781c0e0e36036681cc4122c848a54ae8119808ca29aa14d604104105ea44602170a1f854e407e043f0a1eb90f728c86153502af90ca086515420a83280a78064c465fa18d80cd2a0960b680f5f47e7aa9a854d82849157d2a6a153104529426015255064066905d7aa0990b82053654530abe44ef04e28200a1945129e2098436701ba40e04071e072f81cd8220ea9eb1417a299c0aac2a3852f488fd808e805ce14aea12c1175e8dbe42e283658197e8e2f151f8113408a2082f4232aa3b85dba19100ce4860416cd0bb742f6a15c907bca6a853582a1e4cc9214e40a780669123721704545807e0551487ae82da03f3d1ebeaa271097062d832821af11af48679067b01b140d920654430d26b8848baa82d0b680e97076b03f3d186e062d435e235e90cf20cf6034601a641a6e049242220275d0c4a273a0800891745db23b3c0e9007e0461b818b50d788d7a433c833d80d180699069b8353c0d58049242220275d09d889ce54f7aa4190b820b1f4210017c82b5429ed0f5c8660026211f08200a2edd0ca285c414830a0e448b0a46e45d7a12290a780cce02e7036f91b7e86e146cb01b301b3e0e270390037580e2c06f105a3016995046842502b820b082a681494148e0c9614d4024d9413086ce037481c080e3c0e5f039b0441d537285c4148302ebd0f5c85ce02da0f5f9417a1558535e9992429c81eb90f5485b404738a0c47afca6045354299f43f2a16d03f843f1d0b683f7a0dc48dc746cb01b381b7c091642330119420821eaa0ca08651504c2a0bd0d9c0556037481c080e3c0e5f039b0441d5302298e42da01eb953141f820ca0865147afa3f3d520c8a76061b81704197e862d433481af1249035ea0ca2a3f6023a0173852ba8baf4258236f91b7e85c506cb01b30197e8a7b437d01bf80e120e2f0369037e808cc040145dba113408a2082f54b0a19140a408b6643392181457dc140023b884c902d20a1e88340401944a0a3e14a741001176c865042b0015840f7c07d803e8216090d5286aa4b858d56820022ed90ca0a914549ba15800ac207be03ec016090d5286aa46ab219e40cf80cfa0362835ec1b0e0c9f464f213e82e0418b6525a84fa143f03e19186e062d435f233e81a4c06a63de10651548ca1198122c8dbe4370236580d9c06e20397024d9520c85c5065fa19a452368edf027d2361827d093885db413e80800a41c4403a77882770abe83e083f1c0fa0290e03d7213e93dc41198122c8dbe46cb01b880e5c0936427d29049237229d922c42ed90ca2a87e1417a1f8114ec1fdd065fa32790cd2244442ee22c58328a15400a4a052605238a2f051ba07d00767891c90f5c87b943670371c0dd20706072f824d911ce0545055f229d8197e8b9e025824ac40c4a3d1a08008bb643282a30d0ac0056103ec01eb11ede85824813040b50d5286aa4367019e40cf8062006e381b141af609364316a151450d412280f430400520e23b7c100e040613bc28f151ecc1005176e865147ab21ed908cc10260816a24590d9c0dbe46dfa371c0dd20706072f8441d1b2c06cc049b21b280e4006d2047381514157c8a76065fa91b9173c05c4025829af508a2044d0260820bd09cc9144093b11dc85db2194118bc0c5f064ba36190cf80d7b143f03f5909f44c0210ac041a08190650464fa32793f9c8636063f91ed82c122b38a05c8f991f642cfc220ea1844964244c520dc1868f8f412c1214ca0c20b4024084964286110d9c06cd037005399410e06d94a45110891f30c9e84d781389208e86ce06f381be40e0c04f648a40abe82d00441d0d9c06cd037001c34122c848a4200a11944130082f449b210c40dc48b0f46cb01694f9bc19510c8019320c3419920ca28a8f141914aa8328a11985082a098541ca1b38199e070214f709364371237191b2c06cc038001c701c6ca0de095a23c9413106514233029ed0caa05c52781240d0ca3064548790545191f244b42e2a45885dba2fdc0c8205ed4326215b80c6816a20ca08654431120c38328a3338199e2d3e4bba17b60ca08926049b89f9119ce0674033a82a9c4fd027e943bb03e780ffc0ffa03cf03ab81f7c06544362a19e41acc280107e7257c10dc086ce03830168048b8246a157d0afe1146a9fe848b82462055f291a8af843ffc4fe885aa0b710bb745f3817e02734231c0b8c276b122d091646dfa1b810d9806ce06e701c782d12253a1ffe3fda1ffe0b3607fb291713b0419454ee689460253014e814f404a4048b236f91b7e86e046cb01b300d9c06ca03710387c1c4e072e0369037380e100712038b0395c1b6c0e26038f032fd0cd227a3457f013e84f828b3608ad27bd13dd23ffc4f763e3a1ffe07f94b44a7a793dba168122e4832924843ffc1fde079607d701ec51ffe20ca07fb214944920a7a742d509ea45b7c2cf822b435994190359e168c0b4e45a7a15b863dc9e412d120fff058b09e740c4a1e9a29dc840145dba18a00b4284524227020bd0ae205a94597221390bf031ee1ffe0b4613bc83fbc0ff2079607c703eb80fdc87b147e3213e84f048b3649010fff13bfa16d07fb43ffc1fec8bb6429288b150bb88dca4d3691721dbe07764767a1d790a4a8eee4baca6e213ac29d84118e05c6048b251ad1b7c8dbf46cb01b301c4e0dce038401c581cae0b46415d05a04eb70b36123102af948d4208b122d2462055f29964af841005122e8bb74328a3ffc1fde07f9074f01db80f2c0f8e07d703fd90fdc85b407e32231c122c8dbe46dfa1b811b2c06cc036701b281c4e0720039701b480e2c0e57073301c18168c0abe429f09b900fd28b37138b020bd08300ade027d02d390b5084a502e5018d0109c8cbf42fd02a3c0a8c0c7b43d323ddd0a0210aa09112291c190c0492426908fe1226e1932109e04fa05dba19410ca28fff1382a15180a880cbf43d3219800b94263f02f6a2fdc418642d2122e865047ff83ddd148e0c861373219a4151e07a648550488909248471061b8221c0c5a86bc46bd219e419ec069c035001b141a6e05194517a1951203c89a60f7984fe8328a91d465fc2b5c0b922d3a080285aa12f4899fc4d588476136182af94c468462048b236f91b7e86e04370a36580d9806ce06cf836b80e580dce06db01bc44d1c86514547832fd4d6ea68402e5094e8383298550d9c046203700916844b094e848ba19410a5a0a5f0bf00f86831b0664933b21188122c8dbf4370a1b301b3e0dce038b039980de29a3609148dbe46dfa1b810dc28d96036601b381b3e0dae06e701c581ccc0db6038301bc44d342afa118e82ba176e8651446389a4d19be0cbf42e5267a8200a9a35151e26174206811192ef41005176e8651465fa99d90b94094e531f82118941c1005108c1144027121470647c1cb9480e8d96023b036f8245498fc0bda8601030304e58200a19454c4a048a46df236fd0dc28d9603660367c0d940e06071781c680e5c0dce06eb01c200e2c0e66037881c38105e8cbf4330046744caa0fff03fca65882d0246a87ff8994d1f1ca46a42d0264a85dba98f44c9408c702e5098fc0bda857c05cf8b6682e40991c118e253a09440448131f882c50c7805a9433422c9c5734453418ec16a61ffe0afe057b02d99118e05ca05b7a25391acc86790362819410ca8a62a42a2098b10b40824e1ffe06240f4d054945dba2e7d4c3826220bdb0401423b08fd8417c1364828c15e82f6c2ed90ca08c5e062f864c85dba45340b1085f405f39f318328a337d309410050e0890500e0d04014328a97e009148dbe4370236580d9c06ca0717836d80e0c0e26038f020bd157c867105b32217c15ec25fc42e30baf83140114908aa84490b430401423b020bd0d948d9746cb01b300db20dbe0382036bc122c8abe425102a3d2ef41c810e448e4646cb01b380da20dbe06e381b41209450585db429fc517c1140229410051b3c06f10417a26dc272c1941446233de0800840145db22edd0ca28fff0463824591b7c8dbf437021b851b2c06cc03670367c0d9407200397037381bf407160733036d80e0c06f1038702af90a7c254442a8015344b008a470292896081fde07f9074f01db80f2c0f8e07d703ddd0f62854402a301e99197ea58d09eb8963d098204ca0264817b5105e8bf704db0213c0bc284e5491121864183e062d47e3235e944b28cf6020ca15d8271228d828642edd1ffe0b36124002cdc1f8c87e942e482539257012693dfd246a459b257f83cf24cf85db219410a4c0a47029281718129c844212b4895b518bc0c5f064ba3619167e067c07eb235ec98042ed94a8a256145df24eb848ba194114be0b3f07c3230dc0c5a926213af040045db295650ac0056102b1092f449821f4a129ca419433002cfc4aa2241c02d0091d03f041001176e8807020308f650ebc8ebf42f707bf90bda8c1f11e28ecf8b0c14e9820022ed91ffe2538425e025e8097c0f1603cb23cbc1e6c17340f3d0fff1267a94601fde07f903b703e381f5c04fa124681945494c2521065fa19803e3c91e202e503ffc129c84421269011243f4c3ffc0cd20546054788b151eee87a6432102698a1ec91a9166c04fa020022ed94a18856002b0815880f7c07d807dba4c69284281b9186e0b3f1fad24ec448ba19410a5a0a5f03e4093dc4832a4fe059f8f868fee8327d0c6824b307ab2287d09825f820ca285c805c7832fd1f0c85460fee81ed9193e8c9e43212074927423b7c483824081f8f0bb64328a93810b900cbf433488b150bb891f6129ca4194221019803e3c91e21269093550b220668431a233783b48907048101f821ffe06180944062d87ff81dd81f3c07fe07fb23ef848d48b36027d244c925e81f490b8c094e4221030dc0c5a858e48fc8d7a82cf02e3c0fa0894e520ca16090b2206600f98a18d10b8c2ed9176e86340637019a1185c05a94316a45340d7885ed433c82fdc89fc3ffc1fde07f907c703eb809f424904360a36190cf2067c06b7035ec0c5a86190328a3ffc3e3c90970330043bc3d3418d8f9b4327d193c8c6e48890bb747ff82cd848d4248007e322cdc0fd28ad70a3c816292efe05c90b530fff02ce87c803f4c91111f6436d81bdc070602292277d13ce2afa19ec1b260cc0212c0ca1061024d30a47029289081205a1eba0ca2871e072f843885d7c19451b7c86e0483aa36580d9c06710397171983832383d0d9c06d10370038fd04a42518094c51ae0b9a2ebe189e19ca48a086ce037001229095804ad055f252085d7c1c180e3c0abe44af8baf82d024219224a1b3904c419450e0c0e5f32910401421808fa92062429859f85da848b2122908ca082f44730231c49b412291b7c8d96037d01bf8910424594862122a0914a3cc0b6314c8046309369208104184c7014e4286c124914fe40be197e872e46cb1fb185db21941482605e146b7219e40d7823c80c5b241c1f9d23a10f73053904c7050c84cb082f857f23a1836701b34a73419450e0c071e072f82af921d62ebe17f42eda122ca40f091508e747f30401423b23fb833885d085db236390cf806b8294b05a02093040143972397d0e628d96036701b441b7c06cd0372824590914882f423a0118849b411c014fe4fe20d9486cd46cb01b381b7c0dc7048b21229118e0474126d20ca193d0a47029283afd205a1d7a478e19420c820c7f458b0d960e4105c4056b817690e38871d46cb01b301c3e0712237d0431105f0bb64311017851adc86b8433c819f00d780d8e1147862d8623a2dc828d22a5828c438bd1b2c36fa148c145a21c62ebe0cd446ca458a86523e3d23be030c818b523f68d7b421ca19f0683c2b380ed28b3f40f123b61162a83283dbc327a0b8a19a2176c865042ee07c79474c861a03308327d0d848d87467b033e81a9e0d56056b02fec2c142ed90c5a8d7b433e036188d142ed90ca2a3614298014c40a640e8603c681f000f940f9603e703e7d157c8675038221c191b2c06ce037f01c800de0238211c4217711bb41941458a86520f8f21864437c8966176e8a4e05238149446d0077c47b723d5d0bda92ac44db011d428ec2edd17ee05ed51b407c79186c0bb64316a35ed0cf80d86064f22ff8437c49f6149c0a47029281df11edc8f57493a12ac82002245d176ca304421e021ec087c075003a881d50100c04050757219d4465a85dc119e018b51af48d7b467b019f01a6e0d4f035601aa81b0c234442a689d785db219413e3c8c9e464fa198817fc0b1e23730650517fa8cd83e3c866110650c9f82a6829380a4c0525021ca341919ec0694069ba32185db28c58464005e146b7219e41a4e0d361180215340a4c0525026304e9911e047ed23c48ace0527014940e948b3f039ca81e073f48c340c5a8d7b433e0341c1b0c2306032824611162c1864176c85e146b7219e40d04230045270149821cc8ac50fb40fbf433aa2fe8c959f1e914fa2aa906501888176ca2bc516d88b9c0c5a86bc46bda19e40cf80d6e0355017850b04a1be45670291c0a4a0fa643dc21eb5167e4ee60ca08c471162a291c0a4a07b843d6a4ee5167e0fa650618186832a42bfc0aec057402002311c0b3222c4020621064458a8a47029281ee1430007ad49dca18b5167e0d7a47d3233d80d58163a432486720ca08678467ba8a550cf2067c114c8363832a4311c456c0bb6493ea16114478860a0ae8225950c028a7c148e8672176c86504613228d820c820d84eb410a4106e1032176c865045fd82fe80c420584432a235590cc20cfa06c38c978362a36390cf2067c035481ae1068c19410ca4192b4523a180833c233dd0cf2067c035e0506c316c1941186c5422176ca228111e889641e7c0ffb07ff089d844fe13a40316a49f50d78857522790bb64362a36390cf2067c035481ae00b0885750bc30400513424e910d8a8d8e433c819f00d520cf702c2a1611159c0568112f07ec8200218b524fa91fb435e22b380ad0067903f6219e0167e040c442782bb823b61fca08008bb6433a818b524fa91fb435e235e91af68679067b019f00cf00d6e069b83618448c05e142b4139b820022ed915de0bfe020623279083c042002a684ec9117a23785db230bc17be0bde10b88585861b01864176c865042f0a1ae10cf80d8e2a110bb643282188417f605844354a19e4931c2ed9431221be079f03fec1ffc220949d221b151b1c8679033e01aa41aae0cf7035c045a40f0a8b7a10e5a2cfc0fd8940b420021860159c058242cc821580b1c84190819065050f5888100c5a950a0d79062203282880042561fb2176c8b3f02e2018640bc291f0035d21ea50cfc2062067d8176922d20b7a0f0b0456436ca1b691b2c06cc070f81c48a45c1888186c040045db219410c5a86bc46bd235ed0cf20cf6033e019e01adc06ac06bb01aa822d205e143c2a2de843968b3f03f622b380b048856020621064106c0b1f43310be6881e24b210d9c08c7036681b80372a8236122e8a7f053f01249139c044413af040045db219d4435085dc0f8f22fec17f40c9e4361236191b0e8cf6033e033e81a9e0d7b06ab018b50b04861a041b8ad6832828648433886520f8f218640ca0862d4ca18d7b848ba3ffc09402e1e176c8650432a264ad0cf20d6e0ec681785193e913a20d70bb64362a36390cf2067c035e01b040d7011780c5b055202a6885410b3c1064106c13b220789128091505e1489d86a985db2194142ea05e146b7a1ae119ec067c036003638190e85a2176c8c2f05ef0486464bc19410d528d56433c833e80d8a0d87032a219a864bc45a864bc100142a68419041b018880c4a215c0316a35e919ec0d3709d90bb649ed235b90d708679033e034d80d3409ce09d3214f4354a8320355485108b4c100142360f3e07fd83ff80f0a8b7a109d8160910ac040c433c233dd19f68679033e019f80d780d8e035d20a2820022bfc424a212a509702b590fd88d4e459f8171023b28679042791478328218680c440c4741a50bb64316a1af10cf20d6e2817040045db21770159c14a203f621031167e05c4042791d98200214940a4c20e5433c819e00d320d6e03628103110ac210b0b05210c056b21318bf0483e45db42ed941fa9097431204275244e8bdf02f9035e919ec0d37035a81b242188407a176c89ce03110178517be05f2249b040145dba24591b7c8dbf4370236580d9806ce036501c800da407010383020bd0bda8abe48a3084e820022ed90ca0868206a701af01afc06c1021ca18b510ac058245ef82b590c34063a064ba19a817f420c30ca90bb642c2a4f2c2c2417850c421952149c0a471ded06c146c3219e40cf80d6e0362835ed05142ed90d8a8d8e433c819f00d7806b8221d0bb7431402e7812bc199204e7989e85238c9e85dba19450c620c66169f0bb742f6a13348a241005176e8b4f45a7217e4414a094e44238164057341945199c053a18f70bb643282311c0c440654483585e186af81ac4f72443850b8a32fe080286cd037014cb9044065488290916825101294122c85da487186e0852b87858a73048a84ab893682511f0586cb01b64a7341868316c4b21091489460a73219451b6e90fa46cf8333c896c1b280dc4402e09cc91c508ad0b6e02da0eff823312c982b0015842c141904ec6c2ed9186e124d4316a17c422781af2176c8650462f0317c0ffc864e433a91de82002245d09d884ea421e09ce838e240ccf9fc3718a774412526401fe4036701b340de00714071701c880ca2a0001016032fd151e0abe5021081190e3a8e3e43660367c0e020db7053da129022b417690bb284a605cf2001898b814e8126c90fa037124c4408ac8d9605a301b500e3805da4200a2edd0b880897440f81088108e084602d4231e8941c10050ca2a01a09e307cfc0bb48ccf0f9aa1720157c86e246cb01b500db20455422b213d028a4225e171c05da438e238f91b2c0d9f0371036dc08aa8456444f11768200a2edd0c500aaf033b040191cbc95064366025fc09800bcf037c01ca49bec7f4849b47fe5278c1f3f0b9f217690db290603e6b0651465fa2a3c157c8a77087d04f18b9f41b380de04f1a0ca28cbf454781734157c85d9453b81c7121f40d96022aa1b88aab41cb90e628d96036881b640e3806e520730bb64360a36190cf2067c06b7035ec0c5a8618281705bc0fcb05bc0efd06e2453da3658380416f03e842ed93f920c9f464f231b889cc7f005db416f03f0c190008d8064d424221410517c2ed936d68c16030405e18f3d8758848ba19410aaa9fb5032a21500150c09fe329f06360a6fa19350a2427fa1bbc4f1a0ca086250f8fa19480cc00536031b0327d0d8286c246c3219e419ec067c034c835b80d0c0d370364835ec3f32861a059b862d8fc8839ec139c0c3604eba13a9130e10bd088b040145db22edd0c4405e142f7030bc20d6924c42ce017043efe8ac602b201d181f4c89ce0fb8932a8fb801d280fc089ce0fb921b651b6e8d9606cf81cb81c7c100602de05da822b211084ebc7c890d9c06cd0fb38115930328442073b827384ebc19450c5006d9436d236dd1b2c06cc06cf81b881c3e072e038081c481c9c0e0e071f02c58200c0cbf42ec22a3c173c0abe449b27d2014ee0c3f0b2d040145dba2b18158e4cb20894044914f7067c0347116d8200247a5090c9753445f939e838e238f91b2c0d9f0371036dca7742b5c0b8816520e38176a18dc7c7a0ca285c8066785ce849b429e8d4fc19413e3c8c6e064fa1b051b0c8679033e01a300d8a06a508b68195119ae6d621b6c1558422484568f8682ed90ca09f13032a21b151b1c8679033e01b040d7014a5193d0bb64328218840cd405e14f7a0c9e8328231b8193e950a0d8304c80bdb065046b701b14e23c251c29ac115a08008bb644bd012f82e3c1e7a080284e64272a211880642edd0c5005ed4308a1c811b2c391e226e35ba176c8d6e026205e1848ba19411ffe052e02468247812ce50ba122e8650452f09fe848ba12a08d3c16885abc2ed91a2e867e05fd01b1064f419a83284461c32841001176c86504557073653d02874503b201f60101e05dd0f5fa45b50d18868d468f219e419ec067e036081a581b1e0c9f464f277f50c800654431b014a83d647af00a503dbe1c7c17663d1c1eae064fa1b051b0c8679033e01a540d4a09be026aa14a814fc1b580f5909be3d4f1819436d244c50d980b8f02249700829501eb10c6c1e95453f07a74193c8d86433e01a94dac419410c800515032a21b150cf2068906a39d048328213553a040696464f233d80c8045d60ca084f904fb013553a04069642950327d193c8cf603d6219000d8c46fe3cce0c9f4360a19e40d1806953cef0400448ba22bc08b01212176c9e6b02ff1e728236047002aac26f83cdc116d03129d028200210140c4a135608008917445781164e6241001122e8650431a013e83b0e9e1944578116008b2091f075b01d941dbe1e2603af2293c1d7e899e0268078b0090a8484421c01530153c0ecf42d0078bd0cf20d36035e01b04193c9490032003b5916ec1e39032a21984387486b8433e01a68139c13aa176c8d8e433e01ae00bc285ee05ef018b525020b370ed306a00ec6a1900517c1a251a2e8679033f076350d88681a0ca086360e7082839153c04844344a345d0cf2067e06b701b140d88711e3bc6119d0200277c43be61dfc0f06245b50d1c9426433e010a8086c4eea08009e0742150215c279a138608009dfe433c834b8206284360a2001031283026ba0d2a0625135d040045db22ffc236204d1064f210311b0e84362819074045278e7e820022ed90c6c0c6e0e66840c5085405fe05db217851ade8cf6034b047c04d74267c09a0119d0eeea18d839c2747e080089174ee221530153c09660259077390cf20d2e0818a10d82148843c043d9dc5834e01a803b1a84fe032003279145e8d874240140c869b04e982002245d176c86504ed2a10f010f608060246076b8193c851503200289c3b1a867903448351c0908855548fb83318a5242ed90d8286c2433c833d81adc0d3702f0a2f784eb410013b380c9e4360a361d0cf20cfa033c01a60ec4c10010ca0851503200289c3b1a867903448351c090c8555421b03318081893c20ca90bb64328235b80d8a6e160818843620631d560e59873bd39841d81429507b285db275e122da868c433c81b04193c8bff03201b8d85db275a117fe0515032001894080086504e7d218d40ca8918f4363210a819ec069609ab0bb6464f21b051b0c8679033e01a300d3806a00352813f83ab48a7e02ff1d02848ba1555145e846c23810bb64328218d818dc119d0e708747c3a721d4245ff832790d828d864e75a19e40cf806c50352819510a846d6208008bb642f0a35bd19ec0696026a213590854498208008bb6454f074843a4e867903608327917fe05e146b7a1ae119ec067c034b01a3809ac840522db0400434601a5422da840508f609a782002742c48bc1001122e86504e28819510a800640064f21b050d848d86433c833d80cf8068c069b81a940a6805554e84a22bc08b2283a0800891748b6a10f010f613a60aaa8505090904004360a1b110cf2067e034a8345c39c6135608008bb645ff814540bc28d6e46b7a19e419ec0689034b1ced8294014a83d5413550854121a080086c14362219e40cfc0695068b8269d08540857090d0650469f234fd0cf20cf606b701b140d84711e080089174e60a205808b20edf0e62873090a500ebf4dab87144837419411a5c8698433c833e81adc06c506c39c478a881cc28a7e9cc2863714fd8295075e82002245d3870840a021e021e8087c07500403010140918048e0e24272c80a5439fa176c865047ff87110388a1c510e29a19482a208636029b0327d0d8286c246c32361d0d888679067b019f019f4067e035001aa01abc06b606b70343c1a7e0d4f035601ad40d9206a506bd81a101aac0d170285271b1152e1c844643019080b981c750bc30bb647ff8146511be08fe02e6071d40bc28c5708fa22cdc176c858e45fd816102b542ed90bb80c2f09012493123e88ace02c6015e42cd47199185e106b4901249310b1847d2176c85e14321071540aaa851102432716c0c5a91f442ce843a85db2186815ac0c5605fd8160821d4153008fc14662a1019420c421786176c86c546c7219e40cf806c1035c0327d35e0327a0a501d0236d6195221601b8a13ec26fe0ca08d2e434c219e419f406c506c38327d3738327a37201002176c8635294b0bb64328226f80a50052a0dc8a4674384007aa43d6013f90d38869d434f219e40cf80cfa0360836380d720c9f464f219080c806e16122e9ba908b68703d140c0502029a8327d092486c14362219e40cfc069c068b827f908d8121238049c0a4320015003736327a1ede09fe434e21a790cf20cfa036081ae4db5c194137f009fe434e21a750cf2067c036083638237e327e0800891745db21941375e8679033c01a400d400d6e0362819510cc00636064fa1b091b0c8d874362233d80cf80cfa033f0343c1a7e06b5036481a940d080d56068b81429117c08bf0249229fc08d8102f428ca12190c7c0c86032106f150ac005610407810e90b04859d031611f4820022ed90818916902f0a10a0185e0956492622e580b8206200dd9236580e3805d845d7a16e40b401f860ca2872e039a1736834481b04193e8c9e428202898242419410d18868e468f219e40cf8067e036081a741b1e0c9f464f227f90c6c5a321b0c867c0352813e82aac51250b9c487e1b6e90fa46cf81714896c13e8dc24117809428419121d0bb6432821a391a3c867c033f01ae01b1e114f0bc3091743282467436a886520dab83dbc0f549b66433c81a301adc116d0db5a1b091b0c8cf6033e034fc0d4a0534050721555117c0a8609250bb6464fa327918dc0c7e0bc30bb643282351c0d820c9f464f231b819ac0c7e02f0a1ae10cf8068e08b6814d02aac15000c80105b2d210bb6432826cd90cf2067806b701b140ca8951003d521eb0332e85380a05a1001122e863506178327d2404924c4361247890b18049e067b047a51a9e1169041b856985db219410d120d3e06a381af01afc06c1064fa32790c681b12431a85440198c192b43d521eb0166c11a40a48017851ebe86b842dc819f00d1c116d02aaa14500908859c059b811740f5c92241ebd09174328219510d8c8d8e46c7a33d80cf8067e0350833dc0d3a06b8068f045b435e81abd024926be80f549abf429a822f82012155624588a7e028a06bb8090888be1e7f0bb6478f01e210f148c6e032105e182002245d176c9abd0249224dc357e9490032106b4c0aaa8514024221219083408be031d23d7d0f5a07ac05ef010310c5a884f059b0476c166e3d7a122e8bb64cb7812740f5a07ac04872178522d20bde03d7218b50b7805a0081e22cdc0d9c0f5e4366844c4c0cc5d390a6a1eaa176c942807b781ea918dc52960800891745db2194112ee097a04bd812f81cec075a03c703cbc0808080e02ef0664d126e1aa04294014a80f128f0f4ccba5440d23c66f8d4f417203344194134920f0f427d069d5349e1a734533829e814ee1a8b032a21b150cf20685069b013a509d48c37088b06514334832fd1cbc8e5f439821b300d9c0d9f037c01ca40de809cf0d3d81e253494665e176e862804d78663909ec8c07189d0786429a1a0585dba1941349e0abe438221c191b2c06ce037d01bf80e4006f004ff869700ca899e4433c8665c0f1289af0cc7213892f341396122e86c543632363d0cf20cf6033f01b040d420d1e064f212490c7c6206122e865042a20682c34861e260cf2681e0a7404fa347906790360832790c80065443632363d19ec067e035083478cca41005122e86504d01868140f0c9a1c032a21b150d8c8d8f433c833d80cfc0d47036081a841a3c0c9e48b6812490c7c05554a14014f80f128abe4bb2226bc0e08898e026499c6848ba682c157c870446cb01b280dfc19e4433c81a30332e116d024921e25150c09af0bbf19ed8cff215100cf2078943608190064f4536c22da48ea0a9419e24cfe267f90cf26792305412270f0d0abe4382236581bcc0def0cf2219e42d20122703c4a1e19135e04e804e78188027b41005193c863e063f814811e4c847a0417a1324bb2419410d824612080289174328219510d8a86c646c7a19e419ec067e036081a841a3c0c9e4249213a00c7c142803c4a48650c4a07864b0d826bc2ec88abe426481c111b2c06ca06f3037bc0dfc082f44e7853d8290419802a200f0f429d029bc122e8bb74328a13e8333207894ca3219e40d18116d0249266680aaa853e02a082af90f0c870444d7836581bcc0def039001cb8197e976444c701328139e05ed431304f68ca506a48ccba19e4ca34245d0d1806a00a140492827d198a8328a1c181cbe1732157d0df606ff827fc28f41c1055f419413296994d0cbb22a780a941979433c865880ca88d8f4294014a80cfc07894787a3478cb7c19410d8a19650ca9195e03282195132c486790cb1a1500cafc245d0a9405350b48212490cf2046c034481b0424c2121232c486790b48195f8360832790c8005280f1309174362a1b191b1e8679067b019f81a7c06a1068f014a00a5407894787a50a0141c88be0925151002950f0f8ca294e9867b034dca0fc32fd0a902afa1a6c507e13cc180c3281067c06c311848c7206508c93a1980325a1107487d01b380d9a0c360c9aa2cdc30321e463254062d46bda19f01b0c0c9f432821984926c2cd8325461522e5c19420ca08cc7066311df848ba63a114ce054a0c75a2cd8323a86790346060a8c864245d0ca086c1064fa32790cd40634031f019510d8c8d8f467b019f80d4206c0068f06418157c870446cb01b88126c894f2381091745470586c0a8817df4b6da24d91e4c8c8742e8823580dc48dc646e3a50a01b2c06cc0367012490df8071806fb014d40b6285000787a2d1c287460780f228b37309106504c628637922da868c468f219e40cfc06c106c791918c348245d0ca0981e03c8a63343060867903448351c0d82048642aaa327909520514066b174e8c28a16742e889320033e02af90d4a053e0aab0bb74328219450c5005560c348441d0d9c0df606ff861f422da1894433c81b140ca886690c4d83c3d0a720a76065fa1cb91cbc87304398a36580d980d9f036881c700df00729037a01b940bb289cf049b2257813dc84f543028c4e848ba61a10b8a05da438e236580dc46176122e8650469f0351c0d820555464f233580c7c06544363233d80d42187f0787a27fc141c88be0249250a0301a1e2614ec10fa302106504346234790cf2067e03608363c193c8654431f0190018fe07894793226bc0a3c852044ffa11e4262224da166c614e122e86504328a1a300d8a06544334832fd0e6286d10372824d9129e0492445f028391a7e8cf6035201b08a61c30d8926c5f80167e1e46220e86ce036686068303c07914bf02152814de09174328230dc0a680a6e0316a3c3d0d788d7b433c819f00d1806c50b48036180924865443c4a3279129e0c7f02a2024d926223c9a0ca086c5032a219a4304e0abe429f015102d201e260ca287044707a36580da2072e071f832fd0b8a176a22480936454704460a424299cc0c45ec0200c5f800f22913102e2017690e388d96037114ee869b013a50884115a135e147a2e7e17cf45d385ffc0f0c8b3f03c8a19412fc08c370537818b5244c1af22fbe0401459f81e452fc68d96037101be80dfc0720049b222782fc20abe4382a1c191c1c86cc03670367c0daa06f006db85e9908a4977d0bb22211844bc1c10157c8a67061b924d8328a14f80aac0a8e054781510126c8789437121b951b2c06d1039901cc4197e86602d3104014a74a55610d9c06cd0378037d81bfe07220bdda2a38126c86e246cb01b6408aa84564227013d028a420be080297a64bcc214e414ce124d461b81e452f5a8d96036c8115508ac844e24d506e206f3037bc126c89cf044f018804f742edd1e1e89ff0a88016e41e4c966003c4a26bc09c484e5428f217d80c0217b608028bb7455f249080e0887064707236580d9c0d9f036501b880e4006f006db824d908aa84564226820bd108c042208a201399143e85f40bdb11410aab0bb74328a14e4131c1764454702a3c0a88093643712371d0dca8d96036701b441bbc06fc06fb01c880e6211440280032fd0bda8c770a1b0bb7455f249080e08870646cb01b380df40720037801389228804e644d7817b50a0005f40a1b09174360a47a50cf208be28090650432a21b150d8c8679067b0351c1a8c0a870aab1741176f0d070697826fc21d41bc00e4449f20b785372080284554a3601138417c2a38113c0abe4a40045583390cbf863f86548b95054e8b98c14f065fc27ec29d28b7a2d0b06bc0360818b50cc2327e124c171d42ae840190e5c8e5f46cb01b381b7c06cd0b08217542bfc53a613f65c6e0d7818b62e3053a61cbe12b321c3171405bd05bf409f45b0a11ac15ff2e0306ca4366a36580d9c07040870a129855f419e40cf80cfa0362835ec1b0e062d464fa32790cd445aa16f45bfe1b9c253a2dc216fc459b1615827d019452d9e0f0f4a8805b6c157c89460253029e814ee091646df21b811b2c06ce036e837981bde072e038f0273c197e968905d7a19c0292c23ea0e08870646cb01b380d9406e02c210650429f015100f129690428b219e40d4286c1067b032790d8c46420ca288c6029d024591b7c8dbf4370236580d9806ce0397039980e0c5aca0ca2848a46df236fd0dc08d96036601b380df406fe0397039980e0c071e0b57a14e8157c96a0454790ae8328a3c3d13fe15100b5021558094c0a7a0b4482ebd197e8f26466f05980147c1e260ca28abe429f02a3c0a880cbf43c4a17202d208679035e01b040c5a8c9f4617018d0334419410d4006c505172190032a434dd20c818b60ca284a6053d04c185d7c58b82c980f0f4a880596009148dbe46dfa1b811b2c06cc036701b880df406fe039601c040e0c071e049b227fc151c0abe4b3403c990b9c0baf42e2813a053dc19410b54166003c4a28f9292a863e033491a1832823218292086c1433c81a800d8a1429145d0401446b057fc2976093643712371d1b2c06ce06df01b3420ca245a0802963f446b057fc2976093643712371d1b2c06ce06df01b34204e245a0ca2848a46df21b811b2c06ce037101ba00e5c0706049b22a38157c8a76065fa2e78113c12c20a4a0a470787a1e25135e104742a2040980d9c0dc706f381be40e0c0936455f2239c2294889f251f06ce1b8f053e02a2052a03c4c14941e1e853a2afb16130a9d160b84930500c258e04014245224592bfe0462105f04014883a1b380d9a06e00245224592bfe082f423203c3d0a4a550e08ea54be0ca295744493057bd16ce15f046df21b811b2c06ce039701c1821c290062b9f08c7122d15070328a56cc1e1e85250aefa54d416f4048a46df21b811b2c06ce039701c182b9e43862b9815bf05bd010050ca294030245220bd1b7c86e04231036580d9c146b439701c18094c05c821f70a8f157d04014328a2ddc2892082f42310245928d68dbe483aa17201b2c05cd2779040145bd0500c105e8462048b251ad1b7c84a606cb051780dba23ea118c053a0abe8563c2b4488d60ad402af90e0c86ce03701559829f015100f129437428b22ddca86c19452aaa84884367036f91b7e8dcf03830397c1b2c06cc055f21be8151e0544065fa14000b9012bf129d06514a9a812211b7c86e046cb01b380e34072e038301c78157c8a8f065fa17200bb085da45bb85d0852381e250a880abe438321b380dc0102d42df14f58a9d0549c2a8c9558436701b340dc0155c4a9a2113816ee0455479321b652aa08d96052381b880dd0072e03c4a24d90a88047525b104014417a119016f4245a1b6c0dc7269b089e126d0401436681b80105e84640911152b0227011550db28d96037101ba00e5c0936454712d88787a149416f404014883a1b380d9a06e002452245908ca1535105f10064398a1b440dca14d4126d04762a591107436701b80205a048a43c4a11d8148e0f26446b011d4a5c42af914ec32fe08028b670883a1b380d9a06e0038681229122c90654200a239808620476049b23c990dc485b406cb03c7d0e380b0f42d285da831b0537d29f6327e1e4c86a0489b9490833c81b14188e1952200c872e472fa1cc51b2c06ce036881b640d9a06e529dd0c9f4284a1b0919ec34fe08028430021709ef821704f582928291c1e1e8789446304ab108ea122208028455422b21138113c4b060c4a1e1a091489164200a115508ac842e0211082f8200a44a822ac14940c6c0536141f059c1e3f0650468f219f81b1e42d20b8219921b6e92770bb50401480321cb91cbe8d960367036f80d9a0b7a02452245911cc41960802848a448b22398813c257ca5a419410a4a0535064fa32790aaa8636066b0654823a0239c1e4c87894a4823218226c14620ca284ac02a4012291b7c86e046cb01b380e5c071e065fa17145d7c5241190c13fa0d830bfa0bc30654485905e185db219e119f68679033f01aa40d7806ba02c1218b517be17860c4a39ee135e13da176e88e7051f214750c0c323a148e0c86193d088f02cb246f422b42c582cb4441d0d9c06e00245212b4095805d9455f238fd0da2383e1c1c8d9f1b6f0bb742c5251e417ce17b6095a1766176e8b0f4301058a86c38c9f836521b351b2c06ce06df01c701b8e091649fd85da84470456848b244a0870c19450dc48dc646cb01b300e08071c070382af90bb286710a9306514231024591b7c86e046cb01b380e5c0706095b10e184db04ae4272c211827141b290d9a8d96036701b641b8e0456422409368328a1b35243e86ce02e68371c1cbe10e149598936899204008200221bca05432790d828679034e01a8009fc28ba080294030417a119027d0891646df236580dc44a0a122e8650429683e790cea15560a80195208d80a7f0a2d068c4347219e40cf80d2e035c04f64270c30d82754103108dc241a0cf80d8e27490bb642fe04d5833d233d834b419e119ee8cfb433c819f00cfc06bc06c701ae82748443a227013860c441786086a10320800840c421d219e10cf21a0a0d18124a0d9486cd46cb01b381b7c0dc70870a2459128e24da226a28ba0938275e0d3806a0027f05168200235bd0d7286ba467b033e80cfc06a1034f033ec081884fe023705168870a17690d9c071c438ea37d81b2c06cc028001b881b9c12bf049b223384a7418642f0c2ed90c144efa0ca08d6e435c219e40cf806bc06c701890236442de098410320d30939d090d0bdf05fd85e185db2305c0c12178608028bb744bf025fc271442886c7447a8346417405d7c4c94870c18302f0c1b3872fc1cb865fc27ec55f433dc20641005176e8fff056302b1c0bd807c007d7a3ed80fbc082705e382f38260a4e6a0ca2893644af02e78114c8cbf45c7089783282339c84c436586ef419410db20dde26f708d708190cfa1a2d09af09eb0576081909fb09be22abc0cec10064397239790e60873146cb01b301b3e06d1036c836bc0df00729037a01b9408aa845649c184b3c49b418a0124c044804e781141135e0c4e09ed1378259d0456427321108966c19450c50054404d784d55124c053a055f21c110e0c8e0e4707a4c811b2c06ce06cf81b441bcc0def038d01bc00e480db7071f8139509c484564308a2638094a0b7604e78176109ec86700ba1134b055f21c111c1c8d9606cf81b881b6e0936444f045589a0a227808aa86d946db236580d9c0de606f781bc08a5418a0126c9337437124c451b2c0b7606ef0391c0c221396126c86e246e3236580d980dde036f037f809c488f7050b051d83e8a16f0993c1159237a16560892165620928b0f4367070d821b0219c246291b10819070447072383d1b2c0d9f036881b881b6e0e3f20730926044f011551b6e90fa46cf92d18328a1b890dca8d96036881c100e380731055f2176514ec05cd197f09fb25ff091642452231895941674186e18b60c5012ca09782239c126c86e246cb037781c2e0e47097984ba4964418a0121e0b0f25d10628096fa36581b7c0dde0723812290b7c061125c30679033e01b141af60654461b062d8272a26bc96741b880dd0072e049b240180a8a12cf0328a115509608db745cf0367c197e8e0e053b0abe844f018943d1413040c48101e0ca908c605bd0245922504126099417b60da2391a080286ca0371020bd088c24da08028d9706fd020bd108c04220a190601147f0c77030e066882e402af90a8c32fe0b9032fe11ce24da113c0544049b214e855f419f0356c1005176e8628036681b800de00dfb0392020bd0992046402732451009c484884308a28dc0be8287a0802845a045b0122513f606e04367036d822b4295c869436f91b2c1bfa080290260245213891b7c84c9213f107509150d7a467b01ab00d6a0b87163f11440bdb05c6126d0ad702e20489108d24852222218b609cc9144030805ed82de02b78587c367c71f417d42f6c2e3c898c13680994138a0802872e472fa36580d9c06d9036681159111e20be183e17b6126c8cbf4372a1b44398c365839741b148d94419069bc141464fc1001176c865044070203c184c0bb642f0a45b81adc8d6f4243219e419ec08de023701b040d800624238f12430c5b0650464fa1b050d848679067b01b140d9206640ca911ba1af506fc46fd236580d9806e2039701c1420ee46ee0ca090b4448ba1b151b1e8679033f0351c1a3c48aa08008bb6432821031184c459a14dc1556166e1f4a092485410aab0624236512250ca10679036290b4856b8171090341001215a103213fe28fa0d9486cd46cb01b380e380e5f20df0650432a2321d0d8c8cf60d81040145dba43850d9c06cd038681c501c5c07220417a16990bda8b4642be0b0f82d4a472d0e2a906020ef0c9f45f321b0919ec35da1ffe074842d00e9e82c2a4440316c33d8356411a049b434380d821179193f0fff0230a2e180a6c19920ca08624084ba42c832a435b884bc1514258419e435e41b050d888679033f01a301a2e116d121d0bb642f802f7c193e913a0c5b0d4e15ad04c9109d05c402dc8100521c286ce0366820bd111e0456436ca36dd1b2c0d9f0397038f886fc1b3036f443850b5286ce1c5d0a17147f0c87193d06790d1310c81b6d0400441f81080141c18ea14dc124a0c6c1952162c165221d81b6a0d9c1b36200c2afa19ec46e215ac160a1a6e13aa122e854102a501249093c1992186c19520cf0867923490bb64328231781dcc0c9f48b4a1b050cf219e209521556081888d709250bb6436082fe864f432790ca886c1433c86c585db230983284103108da045e09250650433c233dd0cf2067c036083638193c866a0ca9065048c1a19e40d1806c508b681951090c8d17433f01b100cd4327a0ca08689036081219193c916d4335034790ca8867e1b1f0c6e08c30c9f45ef05e18224893683630654841f840c82002117808188ad602160b078623115b848ba25980964124a0cc21952080084340437040c85db219410cf08cf7467da19e40cf8067e0360836380d74454a176c86504344a345d0cf2067e06b701b140d8805e1464fa18900c6a19520cf81ae2176e8bef02fc86688271213d509da273e0cf010320998099714f70bb742732301827141a950cf8361a1adc17860ae81612139e13da0bc286791add11091b0d06410bc30cfa0d3106790d8306c1433c86a0830085208328a18a0857c36dd21f48d9f05c7038f82ed4371c49b4255c453410b8228436d90d9c1b82176e8601030006728328a1b890dca8d96036881c100e380731055f217690bb28b8e21d7095f087522af9171c0e0f42ed21b4471fc16111af6867c0d5505e1430c062d8270a18b51a5e867c1af71060126d065146e381c180e3c0e5f0870a24d90bb2895f05cf02af9199e32fe21de2afa0ca286d946dba36581b3e06e20397038f8126c8cbf45cf05d985478cbf82ed242cc2cac1b30389419c465fc1945173c095f065fa2af90e5c8d960e0906ce0e3d0b9e197f071e072f840182ed41005176e8fbf03d4a3ded0fe4882f42f6a1510135e047a032305208200a2edd12fc0e7a03ae01e340f2a09fb0824a13890d9c1bc2122e85554254890685db23ffc0be00ace085e82e1814de1992122e893e049f8664853f02918517c2b382c7419410c4810980c5b06240ca910a10e2506b8433e0d8e86cb071c83330c3f83300cbf85db21941184c4252176c8650461310898312109d823a0152025841001200a245e0cf833de0d981c760d9837ea1b2c06ca105f0bb6432823098212e906b0ca906740ca90bb643282309883dc2ed90ca08678467ba33ed0cf2067c033f01af01b1c06ba20fd0bb6432821a310d1c8d1e433c819f00cfc06bc035c0363c0c4806544835831182f0c245d1ffe0f8e092504b6025c093686df21b811b2c06ce039701c78200c1766122e865042480654833a030bc316c1864316c1229122c84760232882f867b0d7a822b224d90db28d960dc505e1420621ae90cfc33ee0cf206c1193d040145dba26dc180c082f421204e6830c058d84a385da860f84e586cb01b380d9406e00417a11d8245418602f0c397c200c40f2080286e0037804105122c842409c50401436681b80105e847509150db606e381c7808ac845542eca176912bc04a5126d0d960d9505f609c50526030704e1829b014882aac10050d9a06e002452245908ea0464105f0dde4378a36581b3e06e20370824d911ce122a186c0a6f09d9040145dba1b340de00df606fd81c8809c484e64603017b50be80a1f4286a11900a0084da105f09364226882f853f02a5813fc283a2002194608188492467ba19f0347419d819dc32fe

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18014 22109 == pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18014 22109 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 84, 90, 111, 113, 136, 145, 155, 169, 193, 206, 213, 248] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b42 b45 b55 b56 b68 b72 b77 b84 b96 b103 b106 b124
