import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9866109059)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108312969388163) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 91818818592899)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))))) (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43432789794823) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 113809185431687) (leaf 113810124972175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 79724190736521) (leaf 97316511015053)) (.fork (leaf 88520417976457) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 30238650327047) (.fork (leaf 84023517546408279781031942) (leaf 118208171532423))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (leaf 13745439023113))) (.fork (.fork (leaf 48929945346057) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))))) (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 121506572230805)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112224777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 59927477723179)))))) (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460010125)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 61026049810471)) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751766697)) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018)) (.fork (leaf 33538661834773) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573477) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 1499191) (leaf 34638307680279)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)) (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023577)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 46734412128261)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 43435608825863) (leaf 98531217821735768226848834))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 57729259970569)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 50033081294923) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 59929625468997)) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 61029271330891)) (.fork (leaf 61028197556239) (.fork (leaf 61029271330887) (leaf 61029271330831)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 113813078204559)) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))) (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 51132995510293)) (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 135804116164807))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 136903762043081) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053652125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601378972) (leaf 1826911)) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 1843297)) (.fork (leaf 53332690018385) (.fork (leaf 53332555800657) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425509)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 62129856913457))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 139104664461493) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 2039929) (.fork (leaf 66528306077785) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 141303956300009)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905775456441)) (.fork (leaf 136905641238745) (leaf 136904835801273))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816731) (leaf 16846315739)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)))) (.fork (.fork (leaf 141304224751809) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4260103) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4210967)) (.fork (leaf 4260119) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4210975) (leaf 4292895)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))))) (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925)))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325)))) (.fork (.fork (leaf 4211023) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4243813))) (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407731)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (leaf 4407735))) (.fork (.fork (leaf 4456887) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4424133)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4440557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (leaf 1990691))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512)))))) (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 98967723868206) (leaf 100067235512366))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))))) (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (.fork (leaf 13691740236) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 113263388508236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (leaf 1925235)) (.fork (leaf 37850546188) (.fork (leaf 37984780302) (leaf 38656098346)))))) (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39595999320)) (.fork (leaf 39998783592) (.fork (leaf 5046837) (leaf 42149421623)))) (.fork (.fork (leaf 5227125) (leaf 5309055)) (.fork (leaf 5390985) (.fork (leaf 5472915) (leaf 45639508545))))) (.fork (.fork (.fork (leaf 5653161) (leaf 5735091)) (.fork (leaf 5817021) (.fork (leaf 48458424905) (leaf 5997267)))) (.fork (.fork (leaf 6079197) (leaf 50606170703)) (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6349397))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32698ba187cba44d31f9d04498308c13060b831c34c33741a8608529834c337416860d1c9fd4c31cc2c952fa986d287fa4192a3ba98b95822ac17660c730ff58592c65520c3892d4c2f8c6652099a94d4c2fe43e5d31a985d985caa43532ba10b954faa61c3a0b489754c2ecc3f66094b0fa58aaa63d720c789954c7e7415fa21c89e54c7ecc2cd52ca98f75827ac17661fb30435859ac17ea0d0c9f94c2d242ea20b809b94cc4243fd527298f758d7c417d52b298f3282ca266530c73052d48ca618e60dea9e94c35943ef12d29870282ae26a531ef51294c7b6c150d39299e088ae0252530c3b1894c28ec3d8e2b809f14c3004510216889b14c36cc170126298bb18234a745308010fce85d6416b20cdd05c08286c48531e730b394e0a62fb60ca719084c0a610ba0c3b13e4828ec3d8e1fdc93e4c324c2db60bdb1f9887b6c2fb617630f138329c11a61fa30f894c72672420bc890e4c27f419b93ec998088292a5d9316890649832741a520bc90578820741bca09650fe98255249931feb066e4e3261766169a9464c7f34125930c985e6883261aa216b09fa4c200412d20c950b95822ac17660c7306d98592c2c7235498fd08598417013949860082174524228891b4487f142d5e3189138082ae46d820d7b05bd87dec3db60ddb041d85b6c198e1f27060382c9c3fba27b105e285d0412de32110631820bc122631e10ba283084170931899d4487a643db61e3b14384da2610ba0add11984ea262db623310600826643d3217410b5785b641b8a096e9444c217463e233b1180485fa442121e3b069d87b6c2fb60cc70f938349c3fba321104de829b43e25310985d987baa421336c113d88ed841a9e09691050832542f061f2b070f87ecc179a1f4b0b5885c4418f1300993808c6046d822cb105e68373412d20e1f068f832542e560cab1af8c2ecc14e61feb06cd8c48263e3083d157889c0415720d7b0f6d85b6c6f612af18600821742fd235710f1d834ec3db617db0b6d8331c3d0e1fdd04ec82df42e820c990b108353c19ea09830fa6882826ae30c01042e8db0450e209d906be820bc63c20a210ba085b6c17b61edb0bed8789c194e32111238c29b42e253871929085caa50e3085d0fee87b1c14760c3b1bd8caec4596127b1906082ac457630dcd1fa04cec610021f9d0bde87b6419ba082f04b78206c3f661ef30565820ac786136b18f4c85a6475631fdd04ec85d0265630cab0611829cc1b352cb1860082ac42d620da10ba08294448220d4e9f98c5b6c17b61edb0bed8789c194e3331990885c4a46630c01042e82f143f8a096f0b5785b643db21fdd066387b1c3db60a3b06bd830ec157216990ba04f0c6198609f9062287c843da13831990887c4a50631741062882f2240631f9d060f82b3412d2086d1490820bc6da20cfd0f7e833743fd6081b05d987ecc3dd60aeb05ce8330c1a3936d186008217460a20c9505e287f1412de16af1ea88353c5d2208990b2c85b643db231811bf085d04107a0a510fee8b98463c13d51840087e7478a2225105d9836ac2e860cdd1bf08206c3f66084b066c821843d421e749128c8e843f393c5184c18308c4142169b058c82ecc54c13051840087e742e5608ab065582ecc18e60a7306d987fac2f560d9b061185d0c19ba0d3d04ba8864610c21e6105c04ba462d120bc50fe2825bc2d5e08990b3282ce41af60b7b0bbd87b6c1bb617db055d833ec3e4e09fb0f83836e464220b7904aa879441bca0bc89a88cc84412a925118fce85cac3e560bb30fd987fac19e61f4b066e85e4413061e789908c324c136634109e08cdc042d8d2c11900882baa68231eb30469490462e2216511cb08848260231fb30fa5480463f66081a9ff0c5a643d323d609bf0c7e742e860cc3066e820043fd6081b05d987ecc1b561ef305658e28263c317310b5882d4413f20ccb056582ecc3f66169b040d8308c4b822f409a70c5a243c76093b0f6d8376c157609fb05e48359416f127618b7685e7276c30c01042e8326415323d618ba087f746ac30c3b051d87b1a72c30e1f0f4d85e0c3f661f4b0f3c4b9863c7636618f6d8331a4cc30a010bc84e9861a7616b09530c20043f3a0db30ff582e042e860cdd04c18308c4142099b0f9e831cc2f560a750b90825d257430bb30ff54ce863f660bca91d0c7fac7d813da1863c829e42f06179092d0c7b042f2139a184008217417f20cc304fc87b441b861f21053c8353c153208990fee85abc3db228a104b74e286764209f89450c3714188930a18f6d835ea41430a79061187d2c6e431fb30f4d49c86127a0be29d90c7b44194209210f3a48c8617923d2186dc826ec107616fa9290c2ecc3f9539218f6d82aea52430bf904174c48671821f9c9090c29442ca20d4f070f85fe47b013a218661820ba544309d90fee4c88610ba0d03050187f72584308010ff58286c17661e730ba5836ac2e36169b0b39825d418460b810fe082f54106a0dc1063c87e0a4b831f9d04e68387c105e1e831f60c5d0c19b92ec184e688a026d831f4d0466833341a3e2281070f48b063f3a09750f3a85f5449830c7d066e4e30618460b430f4183372418317d11fa0c20bc5e830cc3068f4dd063f3a08fd0b7e8337256830a890449879b412da0d9c96a0c7e7418462941069e8c502528317ad04ba4c50619ba0c7d0bd6879d25c830a89044985e4c3f260b489520c2a243dbe0c1f05a44f10610ba0cbd042c4d1062d6227810f7a4e1062d1216b105588254417a20bc897c0c2ac42dea2781869d8ee062fb61e8695c0c21741c0608030fee4f606199a178306114d606179a16350f7a4e60612060c030fee4c60610ba16db061d87b6c14760d7b0f6382ae412061fdc9140c30042d120ab10b5885f443fa228818b28825444103174105e482f6c6e0317db0f5d49c0610ba1e3b069d87b6c2fb60cc70bbd82ae41672167d068187f726203080105448227c1abe08bf05c082d2410e6320186398222a44030a8906a785b3c16913401840082a241b66170b05c08297c1691) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82512e282ecc1896172b0b4d878e42c720c23059e829f417060879066e83254183617331a6a493d63f5a25d49c7ac354412a209cf12ba8213c6e6a0db30439859cc17660c730f3985a6c1ab60a1b17a2495d61c0a3619193a82cfa62eb09b50ba0485d63dd60beb05d9829cc3fd61e5b06cd8f35264eb0c01054485a243f5a32b50f75827ac17d60bb30fd9829cc2e161feb0f2d85a2c1b3622690fbe89ad41692172905e48f8a415761edb0f1d835ec15620da1065c49ad613da1fa504b8824a2656b0a8904498bc942f3a0b9d0f7683874143a30b585a48214c19162f358f3985d6a6e6b3549040049cd610020969186a8f0d43f5a25d507028b3526a6b3201060d494d62e8608c3149ac33742d060852909ac322c143a1e730bad8214a4c6b0a89044985c2c3cb622359d9282d22786b08010fd6897546faa16b11f748788417021661120a8213a6fab31e5170c85a3415761edb0bc348f5672422e189eeac200414c217a105c0497561512089306d9821cc17660c730f758222c1ab62f250bce82e7445ab272505a44f3566e822268966acd524109d34d586398356c10a538d58f768a35616660852986ac300415121689064e88d94151a168d0f1a82bb470aa3b450f7582ecc2e160b490be4820743e8e08c70f6d8376c2db60abb049d85d04179231e505e887cc268ab0b4904b88322270ab251504e789254768a1eeb06f582ecc18e60db3068582814692a084f1f4a8d65610021fad06448222416e21ef105c04fa5616061fc50537822642ef20ab9194ac27ec1bb60b7a9e4ac5bd477ca094c9a4ac20944129249584e289c54109e3b45104ac7bac17661feb19548aa924e2b0a250f778ed143f5a09f106f5822246a2b0c730685494564c2a08551b0c82cfc1c3a0d9d170acd3141a4a084e930acaf94482a084f1a6285e74175a28150fbe8d712482b0e051b0c8f712502b0d9d060e83874167e0cb50b2685bd477cb252906234af9659ca1f7d18f28d794104a084e9af2c38142d623ae505e287bba63cb0c9d0bb48b864103a0abb0f6d87d1a75cb0d3b1f7485f6c2db23ce58bbd832e259cb08250427838146c320b3f070e836747ecb1eeb05f582ecc14e61feb0f2d8366c44d123658bc387e1c3db60ddb055d824ec5c3216b10502838143e5e09cf04278d31470ca346505d987fac655233a49a32c382c104a23a49c32c2a244f4a32a9060d831cc11162f2505a449e9661d2169b05d98ce96104a25c491d2c2a243f5a2da58444832a4173925a5860082ae4197216990b6c85d027d4b0c950fc2824126d4b0b490f8882e02754b09ed04944aa963f3a0deb05f5831cc14e6164b06cd858e43c720c23053e82cf419b92f258fd6827b42f3927258f768ec96123a08529592c202c5c493325840082a243fd60c1b050d82ecc18e61e7306f98222c2ce62e258b18878c411220a911f944a89618020de1067087b84109e174104b485b6c13b61edb06ed829ec3df61787052388d14139e34c51ba28f716167e0cc30f974d71649d225c5840087e741b661feb0f2d889a413360c730b25878e42c720819060c82e043eb20cdc9a62c7bac17d60bb3053987fac3cb60d9b17a2ccaa444d137459e2c824c4768b168d05768cd163f5a179c91a2c3544140a17790fbc8599418b13945860085a243e9a08cd066682b342d9a0b3f051f8377c42f22e1911c28273c1aa20a051b0c833843dc23ee90ba0832c42db61fd10f6d82f243df63d2891c2cca1417420de10427825a4104a17c3142c820643c721e4b053982c2c3f5a0b7106444ca1610021f9d1b0c838143e5e084f1f0282c543e2a35690b858222c17660c73062585d2c183632a9143c8206418721e3906ac8230419ba098304bc4f816180239f91f74820942f8639b90fa0820642e8216db04ed87b6c1bb61787052389fe43e620d4d0b8e8f8a24ff32bf90b30878e257f30c4b052582ecc3f661feb0f2d8386c58b139f98b44878842fa216b504a68311c3db61e3b0f988254417921729041285f0c15123139040c859843c720c4b0b258792c17660c7305398302c2e1608ab058582d243f4a1671064a82c243eca17f090bcc3004157616bb0f5d87b6c1bb617db0bc38291c17b63ce91a3cc5d042fa216b504a64a1e63f3a16690f3487c546ad231010b858222c12b20bb306398312c18360c39060c8fb02737308010b448224c104a31d9189c8fba476721fd105e485f243f420b811880836cc10e60ae505d9831cc2e560d5b179cc325410ca273984618214a76730c010f98859447c52174104ed8376c148e171d06a64a4e62fda0852989cc2004151216890449878842fa216b505c0825341b660873062382ecc18e61edb0ba585cac11160d5b0f1d87cc42e22095105e485ca416921fa5064a85b9410a60b8314ecc2be43cf131d98400830042d121f9d04498e16417021e2104ac8fba42c720c4b052582ecc3f661feb0f2d833cc3e960e1b172c85d042ca21f310fe882f2417863269046185f2419ba08530bc88306410ca0978972cc5b6c13b61edb06ed85e1c148e2c591e2cc32d412992c598fce8224c1a623d189c2ccfa643f392859860082e841bc20ce10f708213c2e8208250b6d8276c3db60ddb0bc38291c3e5e08010fce8d26417023e9986d9859cc17661e7306258286c3c721639060c8356419b934998fce8224c12b2163906258292c17661fb30ff58796c1c360cb504a6824c47a330a8d05e18c9a4118609d5066e8214c18320da3045e4b866603216889b0cc5a247fd217d10b5a82534188e0a470f6d8376c3c7616bb11408c06616d2176905e44ffa6180216891f7488a0416d217691f1482f2415761ebb0f6d85f6c2f0e0bdb0546887a63c6a17409f74c30043c76093b0f6d8376c2db61f870ba08f3a63c6a165105464d3a619320ab89274c2ecc3e5e169b1874c308c13060b8317b4c7e741126174304618ada619ba336984298306c18e60d5a96b4c37b42f3935698544859a43cd20b4894b4c5c2c11160c8b05d9831cc3ce6169b060d85d6c44d1) (ReplayFast.packedGroup 6 0xaba9709c7bf418453613840482b124c270c01042e882f4553a225d0ba082eb42db609db05ed87f6c18761edb06ed85f6c10760a3b06bd82c1c2c8e0a270f138341c148e17470f5d82e1c194e0d470f6382ae4197217e91db0822641532165904be87b642f7a0d7d05be8f28c56c620e38fa68333411620ab106a88247c5c312b638b448f18c4ac62d230ff78c58c10bd25638b4487a7c2e7e316399088b8642e620d510f28835e42fea0bc904aa821a42e993c638fce8224c131a3ea30b118788c12460d230f4f822bc13de166f170c87d941b8a17310522835443f96163f05d985dac2dda177106964fa8e13860c9d169187fbc5c3217310558835447a453ca38b448270c193a097719088b8642e620ab106a8879441af217f505e48255410d2174d1e91c29b42f992d2386498f88c1aa217310f2a8b8645b3a09129f11c5a24192617f511218b70c18a61e5305b2826cc5c3209550ff2820b45047086905d4836b240470bb307054ff0e10020a8905088305c2dda09691cce85e7247870e0b0f844f70e7192170a96e1cdb0c7d860cc306174e70e62120b9c94e1c2e742f3a0e1d12364fb0e6422166304894db0e2d120c9312618f30c15ce20c3070b4f30e65fa300315a189df24987168906498335c146e20c384698b86453ba1731044e8ed0e3ca20bc895a1c224c528637830b418214c7c06175b10368d5a2528708930b4d8366c17660a730b858796c17d63569195e8214a44870a890449879b412da0b6d0f8f820fc3d3a2e191cce85c442e61378393be8cbf473061e57051b82fe4129a0dcd061187bf42fad39838fce8e20c14d21669044a8d5a42e620c230b8585c443dfa163d05d98a40c14d6246d05864e20e3f3a3e03195e87bac13d60bb30fd9821ac1136166b05fa892f417f20c230f7e858f44f9a29038fef82b7c1b9a094c9f01c224c10a61e5b04ad82ecc3f661eeb064d82e74497a0c1d05fc8bb746ffa1fde9801c324c126608c306178234a6ffb0a8904498214c3cb6095b05ad82ecc3f660a730f7582b2c19360b4b05ce85e74497a16b9123687aa455fb16a904fc4cbf615120893059285c943e4a0ca5046b8312417260d1f170c825341b9a203093bec2a243f3a0893066e87fac10360c1b05d987ecc18e6174b0f7587bcc1596082b064d8222c1a960d5b13de82c942e4a1f2504528329411ae0c4905c9820bc5c3239a11ca4880c24f7b08930b5c8e6f43e860cc304298795c125e356916b44e6f6100224bd05fc8bda4657a1669070a8d5a413f21f010f684caf6173a179d060e837b45dba1fde925ec324c185e0ac304998234a417b0c010b448324c3eda08ed0fa983324447a0d7b05bd87b6c1bb616db067d827ec2e820a51064c85cc42f2a263d86dc82de2747b1f090644834841701223d86008217415720cb91db0832643db20b7d06be85d0413b60ddb065d85d1c14120dac99eec30043c760d3b0f6d85f6c2db6177b1b364a77610ba28dd176e825f419712edd8600821746eba28dd055c832e419320b7d0ba085d3413b60ddb05234a37613860b7b16ae8376c3f8e16429baec217476c21fdd055c8c284198d235d8f75836341b392d5d8600835ec16f6177b0f6d8376c2fb616db04fd834ec2e820a51064c8a9b264bb0a3d0be9489761802085d06498aa742e8216db0f6d835ec144e1e27055c832e476c20899054c835f47e620b1316cec794c2cc5359d8449896763cb627389ccec7e743dd609eb05d987ecc3fd6166b066e87a0c1a192a9d8b448324c14a20c99055c82dec7e3a0ddb055287a9413f60b789f8ec30041af6177b0f6d85f6c2db60abb069d8ddb27a3b0bdb061d85f6c147627ec9c8ec7b6c3c8e0b47041682ab27c3b0d0d170ecf2a413d5361d86f082e7a4c3b0c010470837842dc20a1f04ef85f7c102e17411c0ec5b6c17b60c3b0f6d85f6c14761e2713f6c329c3d8e2dec95f6cdd0418da23ed8ff58c4242f392ded842e8324c7e6232110fb182d8c3e263eed8fee87e8c11a536ed842e8324c168e0cc70f9387ab43fba321105b182a6411a60ab90fd187dec3e262f6d841d82c9a6edb1741170c829442e612b6d86008217419260b230b9182f3c16261e27059387b6c107616db0fbd8d9b669d217409336c5d0413321fdc9536c23e42f2a17309136c37843fad3c6d866387f7258db1edb0f134d1b65c3217309236c2a2411260ded05f68c2d240db1e7306454feb61bb609fa97d6c2454102a094493d6c274c10a53bad86ef82f34631933ad8449836741c3a0d8d0686829ac2cd61e6b05d987ecc14e6170b0f2d8346c15b629cd04294cab6151208930b858796c10a60ded06ce838741b1a0b490706828a43cd617d3053982b6a565b1f9d044982d0c3e860dc3066e8214c2c7a0ded05864c4b62e161e5b05a48214c1c3a0ded06ce4e8b615121f9d0449838741b1a0b4904458322c18e61e73060d85d6c19ba08530b1e89f361bda0e0c9de6c360c10a52bcd8f2d8356c17660c7306f9821cc7baa16309ce6c219414f129cd854482d245b1a0c6514a685e726d9b0801054487e7411260db30b85821ac12d61e5b05c0837d45f1a1721042687a6c143a0e1d0fd982d0c5b1a085305a48236c19ba0c6512a6c5a0c729b0da30be94a5363f3a0dc30be985b8c147a1ffc9b26c2004151208d105688da92649b08930fa187e3410a617ed06ce491361be6080b05d9879cc3cb60b9b17c6c7e7411260c2305a187d0c5269338d854485e747b1b0c2906444b636151208930b858796c52720b4898c6ca8944e6a17111b868215412d20d511b0c8273c167e2e151d864b2361b6608730b3982ecc18e61e730b4d8356c143622689b86c25a4561a310c9d86c7eb465692b0d970c885e47b89230d86f987fcc5a1b0bb3053982fac721b1fad17928d832621b38f5127a898341aa209ce9b06c9fd42f39260d8544825444aea2bf504278d314104a32a9179287fac18360bb306398382c111637f59aca82d224feb1eed1dfac98d417392bf59efa8213c12a225749efac7e741126))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27290b1e828f418ca246a94bdc30043dc20ce10ba04f9ee74f60bef052f899ee7f36341a9d3dc2a243f3a08931bdd879b416da0df715a089ca413d6216b0fd9858f42cd60e0c9bddc200415121f9d16ed823a419d20ae90bd3879dc1a021e5d05ae8ec343dd609eb06f582fac2fd62eeb05d987ecc18e60a730f39837b42e16098b06b5833cc3e96166b0fb58236c1a16164b058d87fcc1b360aab05a48e73418460e1d191d82b8c3ffa263b1eb58c3aa6c770bc5152d498ee16c20c75151dc2e441619323b84498209410720d6105c882c341a1a0b8d0fd68ef6c102a1ed304d48382446d53bdb854485f4c192a162d045487c225bb73a21040082a243f3a355b1bb58ec343dd609eb06f5885ac4e522eeb05d987ecc18e6163d051e827f41bda0db30b85833cc2cd60d0b123582d24161a0915043288e2c172208c11aca4d56e10020a890ff0828447cb6341a90adcf3ac11253e5b8fce885ac5dd60c5d06f68e67254b70801054487e7419d216e90f3b837dc169208e504f88311240b70bb31a004fe6e13d62eeb0fd9837b42cd62b2a95cdcb4ac655232b091cdc7e741126175d0fae8588c3c4609230bc987e4c152e08b7052e825744036389b194dc21b4453716ed1a0d83754693709eb138d878b27137331b05f68c26e3f5a09711792834b413d6271b8fd987daa76373c1b05c04ac6e75e60a86998dcd06c3dd60deb05f582ecc18e60a7306d985c2c1a160b1b06cd8b90418461ffd04128dcd46b29221b855d82f2278370b5906f887912683716ed19a24906e13e216449c0dc300413c20ae10ba04806e15120c6d06128278c18b60a5b05d9831cc2e160deb05ce85e741c3a0bed05a44a7ae53a6089298f5c324c2e4e0aa716794bbae65d608929b75c206414320a649d75c371455d70da5064a4cbae3dd60bb31e75c796c63652ceb85328325269d73981042e493ae2db617409c75c2d6412b209e49875c5eb41baa179d170e82c326ed72b6b10b58ec3276d7296b06864adae3dfa336b93948ec3246d71fcd06964f5ae15121e891d1582e424ad70d87051d823ea52d73ca90f4d4c5ae198608ae90b5c7e743dd60bb30ff58ecaa4cd708930b4d87a6c17661fb30f2d8236c2fa608529235cbeac1c1a166b0fd9827ac56823b0c97d5c224c13ea235d1d8682ecc13d61e5b0fd98236c2fa631b292d5c2a243f3a08930bce87bac13d60beb05d987ecc14e61feb0f2d87dac11b60d9b195487d0c168620cb0b1e828f44f261e2d06b68214a4e572ba11ba04ecae16860cdc9595c20043f3a0b550faa838325a570a89044985c943e4a0c949495c2e8c2f4a0c849095c2174198e0dc70fee87ad42ef93a2b8568858c2545708e318144c8ae3c8e0b47041687ab258570ce313c54d0ae16f60ddb06034e0ae11260c8b0f3985d6c63653fcb866185eda5f97089306258592c17660c730f2d8266c18461f431de64d72e1b460cdc92e5c2e74143a29c294e5c2584170131cb9b9a878e24397085d06bd89e2c3db61f631e364eb2e1afa1fdc9565c217415761ebb06dd87b6c2fb60a3b0f1385b1c154e37f29065c7e7419ba1ffd0ff582ecc12353b4b86928987256970d251e8e4cd2e2d120cc7056385b1c3db60ddb0bed878ec18f61ebb15c582f243fe20c689325c5acc11a53a4b86f0833da54970ab9194a82de244970c0113c58fcc415720cb9064c836842e81304b86638ddcc3db609b30f1385c4a4f170d7b155987dea57172e190f2885cc247170801054487e7411261f4305a18370c72161eeb04f582fac17661fb30539836cc2e16098b0ff58796c2cd608db0ff98366c19ba08531596837b41922364d0b4889e4c1702163105a48e8b4102a0d2104d44e42e3f3a08931a05833742c7a0a3d1df982ecc14d633b306f6891b410a60ad115e64d02e3fd60c1b05d9831cc11160d5b1e79886cc4b6537f38fee8c84450e53bf384498796c655a085306f68ceb25be724f51af9cdcd4412925f38600821746b021ef50b7a87f743c6a0db50ba049bce113208f89d79c7b6c168d2af38fb187f7265e71eb50fee48bce5eda09869e79ce3cc15112cf384698c8441ac617129c79c2b44649a0b489879c328c3e2520f38f7e833f419b92f73866185cba6ee70c93066385b1c3db617db0f138329c642208d305b185c4a72e70d3b18398cf742fb609d91e724b9ce10ba0abb0f5d8e14c3db617db06bd85b1c15720cb9054c8a88270e70d511a364a1ce3ec617129839c21743c760d3b0f6d85f6c198e177b101987f7267671f9d11ae838341686163d066e496ce11260d9d06f68c6ce3e86085290d9c37cc14d60a310b4882d0c1b863a2c9559c7b6c10761f2705938ccc259670801054487e741ad216310518823045466263317c68308c3cb60d5b05a182ecc18e60cdd047985dac16d6093d069e821442c521fc91b19c7f342e5926338b4d82ecc6d992a3385448224c624227290b4885a6c17661f4318964a0ce78a631d310a9480ce15320ab89fe9c2fe43c5d2fd387038241c3db60ddb05838229c6a2123d3939087e0a7ba7169b184982ecc5b1925d386ed85eea73a71eed0bce4a74e143a085298e9c330c3c5d21d390a987f4478a60dcd1aa985ac42ed22d5314698a94c56da16f51ac082ad46eb928d3860082a1c2d0e1edb06ed85b6c19f609fb0ba08326466252353844987bb44e712d5394a985a226aa7168906a88794452a70c3f048f82f2242a70d3f058f87f7c2dbe2653970c8c32274a70bcd0b584a94e44a60a6d0b6f4894e14da3c53856f8277c143e2453970c8bb0270a70c01055d87aec3db617db06bd82f6c6cd927938fce85a0c64ba0c2299c9c7fbc2cbe085f176085e7a6b2708930b4d8c24c17660ded10c9c796c10a53e939ab482e725d270b3305ce4da4e3d062e129349c224c17f2089505ce82ccc15860853064d87ecc12b53893846082e42512709050f824c24e2d360d9b05d9829cc2e160beb1ab485e7256270bed131a4cc4e2d120c9306e685ac42f2a0b790f52836e252271e55170c8244c58da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9d1c8682ecc1b5609750f3a85f5418fa272f85998bf1a765f179d184987bac13d60deb061182ecc3f660c7306b587fac3cb616ab0fb585eac3f9a3a2f840087e74112622c111a7833741a86085306c182b4c3c5a0d2d0be0828d25f9f0801054487c443f920b810f9085c22479f0a89044982ccc2d520d1c92e7c2ecc1b561e7504ba831f42faa35569767c2004151235d71c5b87bac13d60deb05f582ecc3f660c73053985c2c19e60d0b0ff982d243c6216310f94821443d82170891a7c7e741a7a093d0f164d53e19260e070f93898a41589314f860085a241a820b410bd887ec410e20c71056485b243d921f370b5b8a43c2f3a228f19c787f1416ae29f70b3289bdc2cad3b8f84ba834f41845338f84098284c178a1fc5041287d5c16ae0c571a758331c158e1edb06ed8201c120e0d85054a82b12451f1fc5041282d5c18ae370f1a7582c0c158e1fd706ed85d1c6c6d370f99878595c2cca0c051d3b4cc3e721a0bb30b4d8c3a412ad350f9eeb82ae24a1f086306318da1a521f1f9d0f7582fac17660a730ff58796c1b360c231a0785a0c19ba174304ab4d03e1126085304618255a501f1fc5041282d5c18ae166505818e9da4fef1e5b1e0b4efde3f3a2c1705d985a6c18b60c2305f18378c73ef093d177b4a7de175a20f70b2b8fd946ded2ef7843e8d55a6def179d137bc7e74721a1eed05d9836ac2d360c2305368260c3fae3557187bc31f43ce920f785028e9dc76ed2f7786858b2da6eef0c7306858322276ef0a6d1cbb87f5a66ef0e0b06858f5de17660c7306f58e4324aef08990f424e5de726e390d0bce82ecc1c160dab0644830b412e93a77842e82f143f8a08250fab82d5c18ae08990f428201c180e0a070f6d8376c2fb60cfb066387c9c16f617070493837ec64222d290b9c87b643fba0db9063182de412260b310fa282552556f2b1b0b564cade11260a93128b4f2de3d820b80965bc2a246b2a3454925bc25c4169138b785448224c2f3a0b9d0f76827b44c6a0bb306f98c21c2c6223378b548d4da7a6f1fdd169bc218c6ee535378599894de688e0b489c9bc7bac1bd60bb3063987fac2f5622c09b1bc5e74173a1eed04f6830744c6a0bb30b56836ac166a1e749c1bc26f475952837844985e7471aa0b9c9febc5a6c1b36309305d9829cc3dda33d784f682fac77e93dd78f4c87b643fb935d7840082a24664a3cd711348796c1ab6175b05d9831cc3ce60df304398322c5c493cd7840082a242d360b9b05d9879cc1b66170b15924fd5e3f3a089306118da4c1b06355706a1831f410a6254716834d55e3f3a0893066e8bf1c3fd60b331ce14f95e16fa1fdc972bc5ad42fa22f80932bc7a0c1b063868952bcedac184532578fe882ac244af3b0d04fb4f15e3fd60bb306f94d15e16920bd30f548325250af1f9d06cf8a9047f2f3535066e4be5e192616db05ed87b6c2fb61efb057d8329c1b7208d3052187de2732f17e504694a65e112608530fc18796c1766171a9b4bc20ec3f752697864987c9c3d4e264a994bc7b3411e92297842e8324c2e061f0304418320c2dba0a531dd64825e3f3a0c4b053e858e26e2f2547042949c5e13d6370705f54ac5e2f3a309304f58308c3f661f1b0fc14945e1512089304e982f4c18460d9b1ee9829cc19560beb1f2383252642f34c705444885e690e08009e0bca35411252c178f2d82a241126179d05ce8d79c10a633e716c64bf9e3f3a171b0b4d8316c47a60c2299f3c7aa42da624c7199482f8a6bcf0b3304494979e570216f49cf3c27341aa20cb098f3c312c2c7121e78fce82cf42d061e391fa382ecc18952ae7840087e74112609d31073823a4141e1e3904298951c189520e784498c59c2c720c4b0b2582ecc18e6170b0f2d837ac10a609ed05448b9043d52230698b3c200415121f9d0449829f42df22ea70f1c8312c14960bb30fd985c2c3f16094b0435825ac11361e5b0fa587c6c15860853052e8a69c5c8208e50f5482aa415b21ea113534a69e15120bed0b148e51c3f052ea78fce82cf4554d26a78426820341be92aa7840082a244f8e262705a482fb4185239270fc182064764e0aa11c7582c244046092a9d93c200417020db30bd982ecc3f660e0b05058bb1a724f171b0f8d82ecc3f660c0b04958242c5b8d2627840085c2c3e16088b05d987ecc18e60e0b0505834ac10e638eb05c082f045d8d2fc78fce8ada4112527c7854487aa411521fad11e3c22246df60b9c96e3c2a24169238eb06148bb1a538f1edb06ed87c9c2e0e35109763c2c24108a17f09363c2ac42dea3929170c4cb1e10020a8904d8836c4161134c78f5483472498f089304558266c192a0dd306114fd1e3f3a08930ff58796c10a62d2b15cd822ac167a0c730b25878e24a8f0bb30f2d4e51e18f20af90f5c4c51e3fd20da504424f91e3d520b9c9723c20b413593647862585cac2e36169b0f1c83254184608790fc14d11e2e161f0b05d987ecc3dd60aeb068e82e725f0f08010544836cc3f961eab0b22832a417e20b9d05c0822d41bd61fd5063985eac2ce93e87863187f725d0f178d0f3a4da1e63d61fdc9343c256417013a8784ac8bc1a550f08a105c04ca1e17660db29143c5bb41baa349b0bce4d21e18c229ca9243c7ecc2f6538878fd982bac1a39308786f987e342c613f079a758b9ca5e0f36eb05c04dc1e3f660a730f8d8366c3f060c229183c7eb417393d078f6d833ea5a0f0dab0f75829d4181a179c9483c5c1414c93107855082e02420f1fb304854f81e1b721f789703c25a4440d36079ee18d5a24c0f0bb30b854e81e3ed60d2c9503c83cc3f39320786ea824b2440f0801054488e6c4df61e8104c0826c41b620a490b248c7ec122a1fad0b7687e742f3a09eb10b58bbac4e521fb3051e8236c2fa531fb8b7687eb47df71f09177dc5e746df72329068549bee15123e7b06c482e242f120bed1fe58edea69f71f610644493ee2e120c8905e285fc261f716e1047085d027ef709c50492821dc4ef71e710f824edee4cf61f9d1d86885ac5dd6) (ReplayFast.packedGroup 6 0x7261a1d094986118617b6b130c217417ba17dd064b97682d8c3085d06318f4dae8c30c01042e87ba413d216771615822e2d0c370610fb490e82e0c36ba1043682d84cf4140618bd5825d2ff431689055d821ec18d20bc8bbd0c5b6c3db6163ab3d0cbc94100275a1044088ffad74373a104bb90e82e7431f9d24d082d7487432f250fd69d682bb431f371b775b6863f3a1fbd06115d6863dd60beb05d9829cc1b661ff31eea9c00293431f9d04499fa84c343162304918ebfafd431f9d0449998843cba7ca10f75827ac17d60bb30fd9829cc3cb62d8d046d8366c4f260852be50d69041a120a890fce8224cc6420dc3051e9bc8417660df3048d87d6c3c6252010b1483674529a4e20b790c224c19d61e5b16c68214c1b3a17d3068e8236c649a1fb305f994802c64335d72c9082ecc19d61feb0f2d8b6341b3a0d1d12268c9345965592185448224c1be6169b0f1894804184616290b41836749c4308530fc68e21c12b566218fce9108419ba2fc70ff58206c143617ed05d987ecc3ce61eeb0575859cc1b3a3dd5184383472884308010fce823a415d208670bcb85ddc17ee080f070787adc14ee0877047b87eb414da0b0306718e0744f16381b12d2830141b6e0a91063c85d2c3e960bb30fd98796c13d67a80a2e0c20043f3a5e810fb4823a419d20ae9043385e5c12ee080f05078383c11021e5d05ae94b041ac25ac1841c9ab062c960c7306f58bc92a5831eb7342087eb47ba648410449969043dd609eb06f582fac2fd623ff05d987ecc18e60a730f3982e8412560d6b044d8796c5b1a1f4b046d82c6c3fe60aab0fe68214c59de0c6506db83254180a7541061182b4c613575418fbe8370c3ffa17d33ec08328c3d460cc3043b827943c4a08990bc282ae41af60b7b0f6d8376c3ff60c0706828d77ab4830a890bce82e74f502162916c68256c17661fb306f982bac4dfe0a30aa20c2e943f4a087706db8301466bd68418fd69410290830b6111ff99a02a083089327c08ba4c2fd61e73055598e029f030a890514878a42f3a1eeb05f582ecc14e616f30ff98affc14616381844985ccc19297d8186e182b0c2fa61ef90fb287a8c14620a77043b85c44144a08990b3282ae454960d7b3f40cf41c1b715e81979287bacb9020bb306d98f752cd03086d05b093c02f50308930bce82e742fda28d4b940c31b46e82206f1dfb50a0611260b33068e5720610020a890f75837ac17d60bb30639829cc1b660d0b0ff9878c4a4021f110fe482e043e420b08b780d50049e030a890bce8ce342c520d0b0f18831cc2fe56b0185448224c1912338d0614820a4119a267eae80c2094658d6d01842b8e0747035750185e287f14155d650184008222419121f211e5b5a406a40208891a8a85fcaa203381d14bd5840612d222ff0bfe82f7c3fce0d9f047b85f5c65521feb050d82ecc3ce60e0b0b3998802a40316cd0b1858806104a74013e00c25c43f5a0c88b600c2a242d3a3d8cba00cd6544c7d54018f7582fac17660a7306d987fcce001480184e9898d2e0030a890b18878c45f9e1629177d4bffe3e5217511e5b85c2277ff2b6f15034affe3e8608c306e848ffe15121eeb06f582fac17660c7305398302c1a161ff30f1887f2449f526ff8fc68347275ff09ed184d4abfe3fba32ff8f6c85ce245ff38ff048787a7c1b7e2d3f06274e3fe5efe1fa705738225c5a7e0a6697bfccdfc3ed2097704078b4fc3d6d337f9d3f8377c19ee3b4b04c74d5fe3fd60c1b050d82ecc18e61e7307058222c2ce62cb6933fc84fc13393a7f856687bf419fa086d129f89efc172e0cd70b9b8215c71de09c50fe28d0fc54be0d5693dfc92fc6d7e0b2506bb82fbc113e2a071a1f834943fd62a5f05d985abc2e561fc516954dafe10021f9d1a5f82d542eaa16751e5fc36ac7aee17aa9a5fca2fc540d24bf86478b8fc517f1feb060d8cc7c17660c730f758222c1ab6179d05448224c5e4a22d4969fcd0fc1a4a381c929fc297c3dbe2b411b948a81a427f0c950f99834725c7f098f0b478a81a4c7f09fd057e85ff417be1fe7047b85f5c50ad343f987d83002487f0acd15ef85f7a507f0d8504c2829c42fd20c890f1c82c2c14e61e4a95efc2c4c3c4e1edb0b6d8a5ea5bbf1eed1e574d77e2cca089904c24e77e1112338d065482d2243bf1ecd1f6fc32d42de92edf8f1a8c5d26dbf085d066387c9c6422345f0593820ec130e1ef50b7a858d465e528df8b44821743ec609d905be87b64155a09ad0bd48282266bf0c01042e8f97c78be321104d987c9c6ee61edb06bd8ea7a7cbf0c01042e8789c633e0b269d2fc26f43fb92a5f85ed8e0a44f3d225f99088917a78bf1f13169b8d17e4b3e085c922fc324c2e261f1305b18218c11a53f9f8b8982d8c6f3f1f631f7649e7e10ba16db061d87b6c14761e270f638943c3e25259f8b8987c4c3ec63e8698cfc7b6c10760cc70fbd8ea7a6d3f35811f2b85bd2753f0ab91b58832e2653f0c010b448217419aa0ad50bf382f5c173e1f9f0f4782bd41c0a0bcd1a2082a1c12a231c8998fc7fac18360bb3063987bac11163e929c8fc7e74173a1eeb04f582ecc3f660d6b067987d2c3ed61fcd1df78e7bc10021f9d0fd28c7bc41960c3d051e878f42c7a167912d082cb277df1eeb04f582ecc3f66094b0f2d8236c42de1eb89cf7c87bc19ba31ef8fde87e7243df1f9d061e878f414f136ef914b828fa4ddf08010fce823a415d20d011ed04f3be170617d29677c7e9415220c789277c7f24191138ef840082a243f3a1e8104c0826c41b620cdd0f848adbe40461fea99b7c974c1651236f8f6d820ec2db61f7b12d2495be170639cc9cb7cb9cc72e62e191140485be3f3a089306e187ef411860cdd0429828f43dda08650be94b1be3fd60c1b1237c2ecc18e61eeb06ad8a0da40df1f9d04498308c13a61683056985e7419ba0deb043e831cc635d35af844982a4c1b06359306114c6be14b61ee290d7c224c3cb608530461878ba4d5f169b16868366a555f1f8317b485c6455513caf8fce8224c726e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61a104495dd263f3a08933af882f14c3424348ada4c300410ba2d29065c94d2615320c991d5850d2610021f9d272482eb4d8e262890474833a41a02088104b88bc941bd60c730bb98342c2c960c890fb082ff418714e49a9849c224a711564986f087e3c151e49b0bd24c217413860dcd3ce8832d4150e0d870f6d828ec188e0827047d859341972097d0f61511265dbe1ef4bc24c2174150e098706c387b6c10760a3b045d8791c168e0cc70f9382c9c11f6082d19088b4a4197228df1d2f87c4ae7130cb524c454e265e4a24f50f75827ac1bd60bb30fd9831cc2e160d6b0fb585dcc1a161fcd3858526262d12085d06498270c1b9a79d1054387b6c15761e4705a38209cafe20bc9041685c74155a1e7d045987b0ac51308930636962243dd643d105d98b6347ba61feb0f2d8afb4aea158898449831b4b8e24750b844c20041a020881238450226150e1e870f6d85f6c15760d3b05e48b86464ad47099792837ac18e61773068587d84f8015309840087e74b6c208e90674825dc17ee080f0707834043cba08f72d6082e845e4a1eeb04f5837ac17661fb30639835ac2d1616ab0fb58592c3f9a0c3905fe96024f3a21ef7044987eb413da09710696824b4146a26fb050682b4c12520ba528d856026150e09870f6d820ec3e4e0b270fd6827b412e20d2d19088c3caefe32e191cf355fc62d120abb062382f242e3a1fd105a652fc610ba0c93059185c8c162543f18fe89f7c62e3a1e4caef8c32d4556e79d0a6f8c2464170175f1b8b89a5c4f2e269f13cf8c2094b6c159f1960890a02d3e3657130f88277ca3e30a1f2b98587c6a1e24db10f8b82cdc3fee095f065f826fc2dde261d2ce89e7441a7e4af18fce87eb413da0971179289abc3dd609eb05d987ecc1ad61feb0f2d87dac3f9a2f8d0696828f442d550f18600821743dce16d705bb8207c193e099f06b789874b3a279d1058f9b5c4179a35810f7a85bd43c6a1eb504da8f582dae3091f11038ec341b862728b2b8c7e3c151e4db0bcb8c25dc17ee4db0b4b8c7a7c3d7e4db0b8b8c7e7411260bad363883094c34208010fce9a9c417fa5b610474833a4b4e36ac1061c5a9c6100208933f6882a4cafa20d0104409df42b8e30a932be85b1c63f3a08932ed885f6414da0bdf047b827b412e22f25127a89abc3dd609eb06f582ecc3f660c730b85835ac3fd61f6b0bb98342c3f9a3aff3858824b43f8a173d3908946c2bb630a6d05ef9ec429b63089331a88364c152654312c9894ac43f8a51b0a4d8c293c109e4d30a8d8c7e743f5a09ed04b88bc943dd609eb05d987ecc1ad61f6b0bcd87f3475fe092d0b9e85e8aa5632f250f75827ac1bd60bb30fd9831cc1b66170b06b587dac2ee60d0b0fe68d7cce16308010fd6827b412e22cb71f7d824b42d827731869087d82ae631f6f04c7833dc173e08170feb8377c2fbe261d219858cc644da261ca198c338c703a304b13c595a429a6309b70f478315c2cce5100a298cdb7c4a5216f4ac98c20043ed208670bcb85ddc101e0e0f0440829dc11ee381d067189e2c6096297b2b4887adc104a2f250f75837ac17660c7306058342c2fe209710fd687c22a86308010fce831b4184a57d10474833a41a0208813be882ff4187235e70b2588ca4173977d1aa688bc92afa30a89044990f44173a179d1dfb87ccc3c52374110d48325287a308930f75837ac17660c730ff58296c6e820d3306f15e7461b9a3edeace8c2a1c1b0e1edb051d85b6c198e08fb2b485fb4611260c6d06128f74c95a247510f7582ecc3fd61e5b1ba095d4295a30801068082204a9a2179d16c682ecc1ae60e0b3a68c7d84671954d18f75837ac17660c73060585dcc1a1617f10fb082222c1a30bfd061c8312c2c960bb30639837ac582d575190378214acea323d5054351d4611260c6d06128f74c2f3a72810bf68cda2c6a31f9d044993f84c3421f9d04499e4448aa21f692488515461802085d04499a244f0a268510b208239c4c3a1fad04f6825c45e4a0e05067187bac13d6278b182582ecc3f662d29065c835ac3cb61f6b0f6c87f3410a61fdd069687a6417461f66bc28c3004f822085cb428ce074af221f6f053b87d5c52f6097107028cd7c155e750121b055e4610ba0893067189e2c60965e91113687eb413da09711792838145a521eeb04f5832e417661fb30f6c835ac3cb61f6b0fee87f3410a61e99069682e8c16ad5e918fce8224c4c3a7291248855a461802085d07028b4a4b5230cb90f6c85b644cd97291840087e7411d216e92a208381412e22f2512d2827ac10ee1fb30fe282f2c3e096891bff092c44f6225711278882094e7c217973770829da9e23088f062b9bb82ae2308670b3382094edc17b1184c7823dc104a46e0a588c20043f3a651139f0823a42dd2087704b88bc94174a58110f8259446104a1fc50f875e4463f3a08930407924463f5a09ed04b88bc944d5e1eeb04f582ecc3f660d6b0ff58796c3ed61fcd0429834b41b46721185699b68419b962118f1388dbc164d7c11866a82b54173e176f1b0e82bd419c60a8715598261ab02333a104f55a0463cb60d5b05d9831cc1b9609cb14495ff862eee1e8f04129cf829fc31689042e8324c1646172304518265c2d6e566106f75cf86d6c27b6134f058f86112608530f2d8356c17660c730b4d8306c6552209706118879c5f8d69e1a37099b84adc276e1277096d84111e084f3770c338cf5c14ee1adb08315aedc35b610b3355b86b6c21e8eb370d6d843e1d46e1adb08263af5c316893c7082c4c44be6c6106318229c194e1eb515658376c2fb60bc90ba38251c10122e46bc70c5a2411260c930f1387b6c15761f2725b082f243e3a08d306698214c3cb60bb30f758bc92f6c309b72db0cb7cc5e496b618f3890d8296c31689055d8c8ac10120bc8a1b0c224c5e4a1eeb04f582ecc3f661ecb0f2d82f2c120a292b04295a58616121f85064a5c5868b8209c5048a82094178a1fc539309a1829cc309df058187e3aacc30b130f1387b6c15760e0705e4837946c25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9d06f582fac18e60a730bd58366c771d60058fce8224c2eba1f5d05118588c3c460923069185e4c3f261e97045b82adc121e1e9f046f87afc1b7e0a5d04ae85a4c1b264e393a3c923e489f2082520fc85f24de72716104369706283f30801054482d242e16088b309c82ecc18e6364707058312c1456172b0b4d821cc7b021e390b1c832546dd60a6505c085c1415420b08a27cc2a243d121fad04129f6e291f30ba10fd6969e42e520a890b44820946e6a176106d982f7c17662b81070585cac3dd6169b066382b1c2d8e179d05ce87b6c1bb617db0576830741c3a0ca90f548250c17760a470f5d85cfc3e120c9505e48b8641b9a0cb5053882694a6320b4d069882ca2b4f30a891b9a835842ec2087306398222c169217c92e0c5b1e63fa21edb3fd05d1e63f5a082505449b2e43d127db905d08dcd42ec20db30bd982f7c17661fb3053687bac10560b9d060e87aa41c3a241b0b9f827bc196a79d106718e474150d7db9840082a24fc3242b905d9836cc113646b90639878ac11560deb064a82e741c3a0ca905618222416160a730f25878e4750e1638a35cc20041a16164b0644822243c72163905e08c41a85730a89070587bac5b496cb9ba9c9bce45c82170b309c82ecc1c160c4b051585cac2d3636470644878e4192a3d8114835bce6100273390639821cc1a16164b0644822242c72167118835cce6151208ab06f58266c2f3a0c230f148ab9c1929753985448dcd41ac217610439831cc11167138a49cdc584a271713985a4944e62f926028b09cc5c2c17660c4b0f1c8989c2c714e39bfec8313aec730ab9065c8e0dc2e254639976092864b1b21e3b1cb982ae419721edb06e7822bc2cb216db2b48827bc3eca70390b37836941b8a0c951c3882912e0730c011b5882172c07308010b90822d2ffb340d904e282f143f8a09ef0b3787eb4b7b147d985368a97c66bd5bd98b448324cb9b21729067195b641c0a343f0b6d82f6c18761edb0bed828ec160e1e270f5d8329c3d8e2e1905e48c84469d61e6504898255410c60be5046955b661c0a316b0b9f94b64a9320bdf208c9cb66a9b2085ca96cc2c0c69d60bdf250c90462b9b30a891d7f82d2462d63446aa6cd2864b1b22d291eeb832e2b1b30d7b0bbd87b6c2fb60abb069d8914a81b33aff06929e562beb30a8929ac82d242e16088b05d9831cc1be60e0b043992d663c626501290054d661512555905ce88f1c17d61f29053987fcca40155598544832a42d526900bcacc3814ae32625905d08378417be086d2b0c8263415127a5905ce894dc15127e1906549be62f4b31eeb06f582ecc18e60db30b858bddac4b31fad05449a264ac32098d374c95264fc320bdf37cc832a43de20b9d0f75837ac17660c730f5585eac116a1e74b7ccc2004151223c7044485aa41c16090b068582c2c17661fb30639829cc19961eab044d87c6c11560deb04cd87eac192a179d0611879d412ea0ac3045a830343d421f830fdc827e2dd330a892a4c82f7c9c32086106d985ecc17661fb30705836ac3dd609ab0bce82e74116a0ca9053a830b43e115499853683734196a79d12ce8998a2d1330a8905a485c2c3e160bb30fd987bac15d60b9d2b0c826348501571985818d3ac17be1ec70436828ec1876343f308c54c66151216890b9487aa41c3a0ca905e4832542e7e1f0904d29286414e2163f05948f6043ca20dceb08cdd8648233229b0b1f5f86615121ea9045488f1a9c33219104005d8669432561998b585cfacc331ebb0bed82f6c2d8e343f1f8352866198e16c7290cc7b6c2fb61e3b0f5d8914ab8331f9d0449980a43efa61a1220c59066179a5e68a20cc5a2413860c9d2fb4833dc173e09df040b87f5c1bbe0a1f047b85f7c85d20adf05f69e7c4131e66e907028d3ac180608cf066382b1c2d8e1ec70f6d8376c2fb60a3b0f1d8591c148e0c270f5d82e1c18760bc9170c85fd4687e77290be687f442e3a46e90b9859ba67eca70a8a374c300413860a510ba08cd2c2f6a17e50f6185d3285d37f6904c78381469d60cc70b6387b1c3db617db051d878ec3d760c3b170c8d0fc5d824af10b6f5fda62fb27b10afb4c20043f3a5c690fb4823a419d208670bcb825dc2eee0bf704078383ca2d20af705f6955a4ead20b030f5b5d5a6104a0c38aab4c312c2c962fcb05d9831cc19d60deb214083672a2d30bcd2f3487adc104a5a70af34c30041c0a0de119108331c2d8e1ec70f6d85f6c14761e3b0f5d830ec5c3242698b588e1048a515c698b4482174a56208252730936a4db5275a905e682c0c10060e0305478293c109e09b70f4787f74198e16c70f6387b6c2fb60a3b0f1d87aec18760bc9170c8a5ecee520b0f1fb28bc92db530b03062b536a616061666bad4c5a2410ba0b0304018380c151e0a4f0427826dc3d1e1fdd066382b1c2d8e1ec70f6d8376c2fb60a3b0f1d8291c3d760b87061d82f245c32297b0bfa8363c17da44a9139482e3c1b9a0cb521f8512a6e1520b0f3b9483734761a0b8eb854cf6041b2217830b4d8a95c1766086b1d8682fd2ee530c01050285ac415620a5105e885d02d6530bcd047a82a1c3d0e1edb0bed82aec1a762652b694c78ec3c4e30c90f2a8344aca5316b12294c59442e81792986a88c3242f2a0b78a494c5a2457020cc70b6387b6c2fb61e3b0f5d89b1c3fa20bc8ab14d02242d1166298600821742dea0a870f438261c1b0e1edb0bed820ec14760abb0f3d87c9c1a760b27047d8b86464220ab1065c85c4c1b420d7d05ec580a6ee9209c5040087e74a3920c6d2de4823a419d20a0f30689cf22b7931f9d044998684c51173c9840087e7411d216e90680822043d6e1e25043b879c4174a1f0505e587ecc16e6090b04f59d342a3936f4927649fb2283930d250f5b5fb261a4a1eb729c45bb261a4a1f8ea764d6d8410021f9d0474833a42dd20b5d04928589410ee0a7705d28fdec1b960bcb05d987ecc3f961f9b052587cac13d60839064a833945b1a09630bce824243c897f498b1285bbabe93162506b75bd263f3a) (ReplayFast.packedGroup 6 0x179f254a82dbaf5ab16ed0486838342f060b90b96ac3734baa952d585fc85edac5ab0dcd346a9335452f55cd584f6825c412594cd585368e074124a09af282a85dc46eee0deab46ad75542caa08550502828bc2e9e17830bcf829b4f3a20a8704c387b6c107636df0593826bc2e261fe90671820e43cb20b6ebeaac5b9419295d558600832d414da79d1272296914150e17690f6d8b95ced2a16b0b8aac20043f3a08e9067487adc3ff20838b72ac312c2c961e4b05d9831cc14e6170b2e8a569561a4a0e0506f095262e4ab341b06c7549569362625584929c1543e1d7c55842e8324c164617230f9f8349414da0b1311799e742b0ab70152c6c94e54f0297055bd2c94156721a177105d98382c19115f958b448324c3eda0ced065f8254c1a7e1f8f37649398414da0de13d2454e563d8e4a19051d830ec687d5d95b74a91654663d4d9584498972c1b067c04b2cade964761945958ffc9ba54412a1feb060d82ecc18e60e0b04459e512fd2b08053e7257a566e820de2b74ac7fe465525944bb4ac314449d5569584ba879d42f8216a105c056a563ff27a14b54acff2c11694a9587029cb62e52b08010fce82d542eaa1674be4ac7e74697e09750f3a9125418fa178d278a512563f3a089304ba879d418fa4f15059982b0c11360bb3070587bacf2894f15840087e74173a331f11e387bac19ba16a105d9820d46c5153158bd587eac18e60a732e8ac37ac16166c14a68ac2a2417da1fc90686594563d762e730bed85b1c6441691585d990ae2922b297b149494402a22b2217230a5845673ce0d510fe8836e4a48a3d2906b29261418860c58a30ac2b34f42b17fd2ca2568562d36099b06cd82ecc18e60a730b858342c17d66c15bca282e72982b4e193ca25d0563fb216610bc8859e2882b17110f985e056c8321e25340ac32e4e0720ab8b80ac5b6ca4320bdab00ac7bacf4b20bb306d98dcd2dfcb0a890b95822ac17660c7306d985c2c1a1637351bfa52f96e0720cb8b9f2c5c2c11160bb306398382c10e63735064453796156a0cf4baf2c5d2c3e960bb30fd9836cc2e16090b30f25279616920ae5064a5479618e617cab0f2cdcd4596d41e58f1d8e5cc3db60cc71a7553b9611820850bb72c200415121f9d0b4087f8410220cdd1e2b828c2e5cb1f9d052f8ad046e520cdcbe72dbc04beb15ce584368d2fad9cb3c530b6f533966e6a46b8ba72cc8846ac2381ab272c7d34199a0acd070f979a4183d48e585818d3ac183e0cc7056385b1c3d8e0acd043687b6c1bb617db051d835ec100e0b070b538241c3d760ca7061d8c844caca16af2ab28b8644061556584029d692cacb0c010b448324cc8ca0b390bf485a641132174106a785fe441420a830bc18387c98ca6265054a82f941bca08d305e48218c3fda1e32b132c324c12aa0965046985d8ca8c94c658f4a8338ca8cb0c090f6259196180216d9069c85d04105e1f4105fc85d0c5c325fa4a032c2ecc1b567904afd2c7e7440620b6135d2859941a9e3c5115309e89419b96ba586498255417ca0d4504698218c13097da5a85297a945c32083110185d69610da0b610fe28b4ac2e5608ab065582ecc18e60a7306d98342c3fe64b58af52c21d412d2292133525da9618e60deb1a0d59a968fb216af0fe28b4acd54b172b0f95822ac17661fb30639836cc179617730685820043f5a1771391287c143e123dd505609dcc2e14b093d0611542961802085d055d87aec3db617db06bd82f6c2d8e5a91055c51c961b720bdb0bed82bead64b72250b578d3ac198e1edb0f7d93494ba4b0d513692c59944de54d2586a78260c44a2082eb292c2ee41aa21f83041e9c494178a096eb892c2174e44a16af0b328226411f21efb04fd87b6c1bb60cc705bd8abfaf44b2c2105d987d441be65200b912c7f142ee22d2b06448d45411555c25b2828e06c4b4a621106bd89e2c3db61763047194614e4094825b1a293f12e04b0a89041482992c04b089326a282a4c40de2517184953f16840a3b2f0f7690d1415da16ed13578bb3c4baa0c2305419b7143dd60bb30536886badb8b0801054485a24173a390d1d868a0dc1766095b05ad85d6c11e60e0b05c585d2c2e361fb30539879cc15d60b4b064590a04596e1729065482714122a314f0fe285c2414e20b7105c085e44555e1e2104c1829b4143e0b9f0bef8377c102e09df04c7833dc15be0baf04678f8a41c0a66190b328226411f20bc9170c82fec6d2e0b28b1a2c29b4d60943458fce8e4dc173a25cf131a5351611263bf710ba8bf9c87a23716bca2ce77c151159458fd698212d28b1f710ba0525163f3a25350449545161c0e09070f6d8376c3c4e7284b722c376c12754e458f1d834ec3db617db066387a1c4bcd5a45ab14924a42de94a45859185c8c1a2552458600882042d114245855d9d1143db60a510f1d85ac2e88b0c01055d87aec3db617db0f1d82f6c156217d10ba0541162ea66260b022c2f34808b5b8518648b86415761ebb0f6d85f6c150e0bdb0b639f612b70b1e3b069d87b6c2fb616db066387a1cfb0b2b8112f9576163c726d858b1c8386414323a28aac2cde7c2e256585862582ecc6b39798585578306410323a28a4c2c28143ca20b78a8c2c217419260cc70f9387f7414c608d2a742c2aec3d760dbb0f6d85f6c14761e270b6382a9cc509728585638229cc50b2b81112f50a161b321740be42c7bec13f61edb06ed82aec127677f0b242c7e4412514485860085d04ef420be0b442c7e743f060cdd15d085c6ac10b08010fce9241411d20ce90f3b837dc14726705ae029cc128e0b0de506345ec16152a0b4506c25ac16568239370f6f5cc1611260c4b0b2582ecc18e60deb04cd85e74173a480106115941618763129152f5e4165d0e59f111605a4163ed60b2ca482d2814ec0a0825169585cac11560bb30639836cc8d7176058412882542f3a0b9d04498cadc166663e0a502cd25456817205866387c9c57023830a102c27b4765d7c059b8b87baab80b0c4b0b2582ecc18e61e5b06f59ea02880b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x521d85ce830741c0a4c1d1d869b0761286498ca60ec300410ba6fd53ff69f7b43dd209e90f9c829b411f60a3b06c39e74444ad7fed860085a243f620c7105368ec34bbe21636a3f6c31b46e8208fd0b7e82e7418362fc706398222cd5e97deda876937b4761a768ca6f6c200415121f9d347687eb4173a263505d985dac683625d51d868b1bcd31a174304618bda4506e163d051e8256c1ab61fb30639820ac15d6085b05b590a04642e09630fe6832a4165a0b710bb882e04b29a470d25465a3b6151e0a4f0f47983b2a1db09fd17b4583b6161e0a6d1a0d8ec341b1e0b8f04e690112aedb08cf04ef8377c3fae0b9f0bef833dc102e0a0534b687eb4173a6fd53ab69e5b4131d756d931f827f415fa091d17e35e5b61a4a66192ad65a5b610ba089305d098404175a08c317b48214c107a09fd0f2d85d6c131e0bb30f3983494687e0e0b0f758322c2db60c3b05ce87b6c1476794506bd87b1c3f8a0bc50fee82ebc3ede0899197f5c1b6aa1a5d0d2da6940b4bf9a5fadb2d698b34119e09df06ef87f5c173e17df067b8287c102e17d9070283494cc3255ad05d08d0fc703a0bad2412556b672e672ccb2d6c7eb43f3a089305ce9abd410a61e5b04ad8356c16b60bb30fd9831cc14e60a2b0b9585dac2d360acb041582bac10b60b6b05a58308c2d7209430ba18330c5ed21e83069e824f49c5a17d907029c2b41bc240acb856c324c16a65044b056decd43ef140ad840082a241a3a23cf190b8258ced1a6fd50fe69a634931a0ca904fc82cb42cb20a7105b885dc417020a65059096534192a09c518a7832e416f60ddb060397c342d120c93055285a94169e25770f57538b615127b4d06c782e3c151e0a4f042782c3c136e1e8f062b8599c3f1e0bcd05028bc9416925d55053682e84ac9209c5215c560b63efa550d2e8696d34ff99502d86368309477ed402da9ca8d3aaff9b4fcd2fe6c21b49c323caea7e6d0b34119e09df06ef87f5c173e17df067b8287c102e0a0531668349469d60c03330c8331c2d8e1ec70f6d85f6c14761e3b0f7d82bec18760db91a1f8a0cc1512168905f68cdac169216df0b9482f241aca498515c585f4476c172cd9a0d8ec34d9c962cdbda68263a859b0b033da693984db524da905478293c109e0b0f04db87a3c140a2b81066385b1c3d8e1edb0bed828ec3c761ebb061d8b86452f630c9392a5ed366e6a5944ada6c224cd69b087306398356c4e71534d844993534aa9a1f7d1874914342d354d4d84368d2fcfa19554d8fd695c34dfaa16ed24a656536178a08d904a25253610020a890fce8224c4d5e25d518749b684128608c306618bda410a616fd0b1e827f4147a1e3d0f2d8256c1ab6175b05d987ecc18e61e73047985d2c2ed61eeb04b9820ac13560aeb042d82dac18360c8b05ce8258c3f9a0b4911e787cd4165a0ca905b885dc42f220b810b3c825e419f22fad04d091c341742768d338691a34931a4a8d05279a636f8aa17dea4c6c30042d12091105888245c102e0dcd065a829b47929768d8fc78277c1c0a5f94a346c30042d120d410b6496c32951b7c8d05bb8207c151e77d5050f5f236f11a2e3f056f85b7c3ede0baf05cf833dc9529788daf8687c3c1b1e0b8f04db87a3c179a0cb50536914c2be1b4f0d05369d1829e1b0e053dea96f52ae1b098317b459c36a08a0c92a386c58941a4a088ead86c315c3fae0e052e1a5cc3612421ed0a986c2a2493ca71f514b45f4364d5e30e8ae86c224cda1b0c8b0f3985d6c4e71550d844987bac8a1b0bb312ce5e43615120893040a836943f4a09af05a4898d42e520cd1065483874123a555905d98217c10a60ba106f98382c18b60cb504ad828c43e121fb30b8885ee43d220a71056585e7c145a09f904a187b3413c616590f319dfd43d321635045c895ac19e977f58b448217442561edb05dd8aca4179216bb0f5d8376c2fb60bc70b6385df43fb96df58f75837ac17d60bb30639829cc1b660d0b0ff98f75497a971f58b858222c17660c730ba585cac3dd6169b060d83254e5026da1057c887bc41956af5854482474bba972f585448224cfd2a3dd506d9821cc17660c730b9587bac11160d5b0bce82e74c1ea0853048e9c584169160f585448224c2fda3456afbac20043f3a0d810474833a415d216e904338383c1a02088105ae974d4a56a5d7507029e5d2baeb09c505128789414ee08771b1d82e944ef5797584499cad41526413506db94b54d0ea0c150fe2821dc2cca08990b44820c4f66a6619170c85edc198609f905a887b442e520bc90f28926141b720cfb057d87b6c2fb61e3b05ed8d0fc2e61687584189c6d4cc322e1906e197ed47f960ac2afdac330c3dee0bf532da82bdc139a396f05d08d0fc191216db0f6d9aa543c7616751cf3858b416a21eed0be98205413f165b58544837b459520e0d05c8831d449dd71b5847b87d841bc20c8917398e5cc1b862e19186482bdc1bda17b7066182fd459524d1505c85cad6f96a0892a95ac224c9a6a5cb53e5ad498410a55cb5a09a836dc83927b35285a85c543f8a0c231ad7821dc15065d25057b542d6112652d506118d6bc15060ad306e982bdc110a0d513692821daf66b1efb04fd87b6c1bb616db066382dec687e5b48be9ad98645c315d358fbe9a4d49a6b089306fc83014184617b706db82e0c4e716935bf1a82bdc69d653951fe587bda826b17f912b75f8d6946a3fcb045a938d61baa0a74bb1ad80e414e95635840087e7416aa1755053a568d6656e27f6b51ac37b456254a358581823dae46b25291b6f548d6703a433119af9d402f86b0a6d25f8570d61802168905a087ec410e21ec90b5b9e0d63eae0b57042e829b419c6514513c58c12c6a1e16c4afeac29b4a2016fd5854487a24927177d586b782c7cb3a247d585369e742f7ab0a6d3c2856f56b4aa47d90fd752f5610020a893800948043c622fff05a45775692720b48b6eac7bac47fe205abaeac7bac13d60deb05d987ecc18e60cf30b358342c191208890bb8825c4135e34013d6a8789413e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edb041d85b6c198e09873ec25508e180216db06238d1e2f04717d10f265608e150e1e870f6d85f6c2db60abb069d90f0aff870bcd0f1a85944f93a16b0bbe1c9cbc112557c386288e982cf87092104d451f0e1802085d0bda82ed47ac14bc38fd69270ae7877849219891124cc5143c38b4485ac4ee523b42b6e1c331c11f675c386008217419725349055c5e70edb7a0a88ace1c21443c6169c3a42e8308a93876705396e99974af063f6514b485e74173a0c1d164697e0cc08670ad37c19410c2fb2734307029730cf9860b0334615f30e9b520816ae61dd30c102e0de1360e5d30eed1a68c306f09c30c16ee081f21a15a30e173e0cf721a15c30e1802085d25a190d0c19aa0ad50fcf8317c139a5743867a87a1cac5217db0bb48254474c14b43bfc187edae687226d0feb9b6a4ffd94343bb469450c133e0b1f050f834941bc20b0323ea967441ade0bc5195b95534185d5143b12185f7c15be16df069294e5469d6464305d092094bcb94643b80a96364ad221f6f0f1782f14656e534cb121c37841a4a0b033e2a82a24721a2f2505d982d242e561ea934215610eb4aa1fdeb421c29b4b7aa523515755410ee7fa4042b021cf7546bad40438b879fe0e3dda534cafc1d38645bbd6f83854483874bcfa0b48abc1d6174e15a7d8331c19cff42cce0b0f062b826dc97f963838bec8381493057d8386008217419aa0ad50b6a85f9c17ae081f04af87e7cfa061f4ea4c1d460c12ce6082a8c1c300410ba42830f74827a41bd216f7067b8e92c16060d2506a8822e45496177b0bca85f6c1a7630c8a141d5c0c7fae25d53f3e8308c12ae17432c4185e743dda72fcac41c7e743dd6550d05d985a0c499160838f6782d3c179e165705db8233cfcfa593cab81c300410ba4903066a82b542daa17e70bbb8207c12be1f9f3e81d6174173e0a0506a882f34d206361d0581833d4cea240bcb481dcff43d1d4903860085a2497fa0e11048882c4410ce0c9704cb8285c140a585d040b9a80ce7fa1666b501c5f641a4a6802b901c217411621e3b069d87b6c2fb60c47066385dec69d60cb91839825f416fa094cb401c21749b520de105e6822c43c760d3b183987b6c2fb60c470bbd832e412fa0b7d04a69f9f4122d4bfd850294ff2e7fb24f53da654ff62d121f9d064991ef494fa0c5d041e999747fae25d506119a1741506168338569f9f4a6fa17d9397e83494d5fa0aa50f528267c11920a1f330c8d54c160660acb57ed6df4a1fa58fcb97ec224c2f3a0b9d141b82ccc12b6175b0fd9879cc19360c8b056193f34bf5958fdaa8683494195e6fbd0497543f6137e0c3f069f9bb249cc209df0f66907945ce60d51045885f4443a55b7d85d092094acfa0de135ee54df6b4fa465d3da682e3c149e0d8f0fc787b34f4fa297b0f7085b6c17b61edb0bed829ec3df60afb06dc88d12fcfb5a9d195a579f615121e890be491064dfa9567d86f08277accfb1eeb13039b7d2f4fb0a6d264e569f6f69a0a8eb53edc9f42f394a7da13e9caf2e4fb089306118274cf979427d8fce8224c3dd60deb05f589c5c17660c730539836cc1ad61feb0bd58366c19ba0c23063e8274ccf7a6b3cb7ded0794fa6a661917608854acf7b4e190f3a51ef610021f9d0474833a412ee0bf7040787974ead21eb726de9caf2db7b1e8938b0536f63dd609eb06f582fac17661fb30639829cc2de6170b066587f2c3d56086b044d8796c19e61f4b05e5859ac11b61773068585eac1b365f74b95ec5e747fae1eed06119f2f6532e0893054982ccc4e2e0b9caa5ec2004124209d0a25ec5a2419260a9506b282d94179208d3044e85aca817b16b1049d8376c3f0e0a8d064682a0c15da309306115ecf6179a4c9cad9ed14f410016b3d8fe69b0f42f3a30930f75827ac18460bb30fd98796c3ed6513d11a78ac5a8a7b0a312772858c2b27b0b0f066782b3cc8325a54a89ec200411261eed0bce8c24c3dd609eb06f58308c17661fb3063985a0c15a61feb0b5587dac2f563a2f0f168330414696c3d84499577417661e5b301e87bb42f3a309304f58308c3f660ad31d03580f6dfba0d9b1849829cc67ad6fdd8fce8308c506e09eb138b87ecc1a7a093d34825af7610020a893aae826c41b621737065b85f5c14ae17ad04b498b72abbb08930bb585a6cedba0c230f7682b4c1a5971dd8fce87d0c1a860cdd301c85f5414e96edd97c690a029dbb34eb15a55db763f3a176b0b8d85a6c18461f83049e834f4165972dd8b769de742f3962ddb5ae82e842ec2085707028349483ca7d3520ae87e74112608371760828dcb53a179d05ce87bb4143a08530f2d82ecc1b56169b06118a65c2f1a0d3d053a5ad762e120e0b068582c2c17660c73053987fac13361fab16a05d576c8ba465d04b4834941c0a1fad12ea9a174119e17df3f2e90576ef3a341abf2eda974bcbb343f061d828ec3d8e34eb130e59976184a449ca32ec25a4f0ba24f531665a97683ca0969330c9f17478a631d30b6f5f1762f5a505d3ece87bace8bb0bb306d993862c8bb0ddf04b49e17610da585d92ea9a1769c32505ca42ec7e744cae0892a82ec5eb4c73a39373ece5fe7610ba0c8d0b4682af41269779d8fce8224c3dd60beb05d9829cc3fd61e5b06cd8995c1845639d8b768c24c7ead7d9d8fce82e742f3a1eed04f690d144c6a0bb306d585c6c2d360c230fc18a0dc18ba0d3d04ad829d43f66178d04d5980e2ad3b17ad288a836cc48de0872ad4ec7bac17d60bb3053987fac3cb60d9b17c65f2761a763b81047a5b2763efa6100a64ec28148089749d8f6d820ec164e7204a24ed3514c04a32b711f65a27610e60c1b2d8e5c27610ca3ceea84ec7bac13d60bb30fd98252c3e961eb9209a5dc7610ca279310b559c763c86088ca38ec36cc3fd65b1d99549ed32d63b534d2c169c1b4b9ca550d2bb691fb4a1da751d0b769c2b2ea3b1fad37ea94474a43a09b7062b8599c161e0a053ef65447618020ba106f0833843dc209b7062b8599c3f1e0a8f052787a3c2e820a6d1c0e82714a4a9) (ReplayFast.packedGroup 6 0x1fb70f2c87b6c1bb617db041d859dc3e4e09270f9d87eeccba61f13046987fb410c60cf105945242ea2160d512f055442e176e1fb72085c7eb4966676b2af05dc82c16f21f9505b28599494161edb05138789c2cc61f12a505d7ecc2d11720b8b4487becf90a420b8f6d87f4444355c0b86b2926143df629c704fd5502e1b2a09250b12831dc2cee723305db8354416f209fb06ed824ec3f6e30c90f2c82e842c721fad259951fce9de609c5042a831541b2a09250b12831dc2cee096925e19b74c3f5a0ccd067b92ccc2dee723305db8354416f209fb06ed824ec3f6e30c92f79c796417421638a779d43cc14d21e950bca91bce14aa0825170c85da4157616bb25e187b6c1bb60ccd0b9d87bec100e09070b7b823c4a5a61e850b3b87edc18ee44332499543ce2d12082504b492f0cdba61fad0fa682334199a0cf704fb85bdc96665c730bb282a542d2a4573275982edc1aa20b790f7d9f2143db61fa9110d515ce2f92095137f283254c2e60bb7239987edac2e70c932b5992614174217750f7d85fec2c721edb051d87edc3e4e08470f2c859dc17ca08d30ff68290c3d195c73af5982e842c7265b30fdb98acc3cb20bb70b3b828141aa2607306b2944cac0e7168933d987b6cbf670abb070387c9c17921fd12f1959ece2d120c930f1d87bec144e1e27065882de43fa21f9505b2859941792166306dd930cc1a2565b384d287edc8e661e5905db859dc140a0d51309982de47f5a1706af59d5acc176e4eb38fdb9dace8e6662b2ab59c28141aa216b10f1d8d3843db61fd1070387c9cbc6562b384009d2cc6e6a31cb0b1c820644d0d74b38fce8224c1b6608730b3982ecc18e61e730b9587d6c1ab60a1b064a85b9410a64f338f7682e0c2fa617431ae551cce1126086536999ad3463954b3386258792c17660a7306d985c2c161661e4b699c30645ed14d338b1c9648c13f15533856695a72ca671689064982aec3e4e399705e4524ce176e713386a882de2a2672fd32969584ce12aa2fd30ff183312bc670c933e4287edc16f209a5054a82d94f3a608d30b3b85d8c1989723386d29e74c3f6d62338ff4836943c720c4b17548292a98671763051d82a9c11a564338fe88e79a88671f650f2c8bea2b06732a90412976541436503392148dcd2c0676edd05ce500ceac6a0dab130394c52dfa71715041285a3c191e0c4f0f5b85e3c131e0acd25e19cf4e159a17fd06478313c3d6e178f2e725b74e159a17612d4a5d74e17be0acd30025974e3d6617630b895e74e3cb21f651fa45a74e2d120cc7056385b1cd2464a190f6d8376c2fb617d1052a82a1c148e1ebb0f98823d412a21f0d3ef882f22a5a70ce3066258b4e10ba0c9305ee85f742e061f0304418320c112e0c970f9b8203c113e394533865c34e112608ab06f58325417a6099cafa9c2a243d521ee5057282aa4173a1eeb05d9825ac1136084d05615cd4e12d20a6d2ea991a4ca5260b9caea9c2a242e521e890fe188c34f326499332c99564cb8a6390d0bce82e74761a341b05d982bb43d520ca9042f85e7c1c16172b064a87c24f3a2738904d2829c42d0e176904a88cdbab8a71eeb04f5837ac2fd60bb30fd9831cc3ce61ecb067982f2c2cd60d0b05559eb542f3e0bcd2dc2932742e9e7b9304d782494e7257b938bb883694e6463ea50f845ce4e2d124e851b6f82f245c321edb3b118789c2caa3c5eaac9c3584a6b165938b479a64c3ff97993848d8f5dc16356993a8c99724a93270825061287ff2a3271e250512826bc16de177104d1827c4165a1f09108387daa8d271eeb04f582ecc3f6634010fb597352a5270a8904498cad45e4a3536ae49c2a2411261e89328985e743dd609eb0bf582ecc3f661e7304c58252c3cb6178b0fa5858ac3ed60aab0f16824b42d4609a322f1898d410a6171929ac87b941c120c9504d49c0941b8608c3061887ae42cf16513844982bb42dda1eed0bcf9178cdc261eeb05d98796c10a608c305175b84e15120893195a8e434173a0bb3060e824742d521ea90654823cc1c16172b062d8214c14625b3d064a87c2412b6175b06d285ee4145a1fb30f39826bc13c60acb064d8322c12861e630561827e4f21a0e050b2c879543d2a0cb906bd82dec3db60ddb134b884ac138e16350f4c8210c14c60bbca2f1dc78c721a0bb306b987d84857171e386f5831cc2ee62eeb0fb09d75410bd6ee3843a85ff41bfa168f0692825a42f5a636325b196d8c2e9e0c0517398e5cc10627d3539b187bac13d60bb30fd9825ac19e6166b0fb59038c2dda7ad504b88c81a81c7179f19c98e1cc5dd60b510f7682134125a0e1d04b88d002b6c746a32ab18217a96c70bf905175cd8e683632b519c958d8e1742729506d582ecc2e164ea30b8a94c52aac74ea33f318e0742f5a6c631c8682ecc2e560e0521988cd7c84c57e6385d69b18c4ec2390d0bcf82ecc2e560e0529ca96364e02a2d29065c95a44e0724263851782dbcca4609aeb631c7bac13d60deb0bf582ecc3f660c730f398302c3cb6166b0bcd8236c1a160aab070291e8c9432179f0bc185bb41c1947a3b6d182e0c10ca1eed159585f4c2f3e0ba32c6c9c054934609aeb6d1c224c10a671a304d785e8c450e179f2c6c9c05493474be516945c68e1b4a1fc50bb8832543e120ce50f7285fc29d470ba1364e82eb4797e7294a351c25a410da32b504f587ecc2f1608db177582e0c10ca1eed0be98330c17461719284e5928e19ca0852a251c224ca1462eeb05ce884d4e1475b2305445428e3dda25aab051c2a2411263fd706119748c17061f4304298796c17661eeb2d91c5e74173a09ed1f545cc8e3fd21f04a991c5e74173a1eed14f55f48e13da2234ae91c308c1706382aa691d09a41801752385c1821943cf165238fb28ebaa8a470dcd3c91cae04baa95923b98682002d2470c01066387b1c3db60a3b0543830ec43d208f4b711c7e9475494e23850290f0aec4709511d295588e3db60c86b311c308c13060c2305c187d0c16862fc6b911c331c3db617870be399c72f847))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85506ca824942c4a76bab8ddc23043f2151bb8600821743ef20b7906219692add770a7b0f7d98452ed774bc336e987d34119a0ccd31699516cd2760c5f0fef87cfc3f5e0cef0b6f9046caa7640bb04dc833ec15f61edb0bed829b4150e0bdb0b638a5ecfb0940bb854482ee41aa230c92ced832c41742297b0f448239416a216db05ed830ec8a561edb0bed828ec3c721efb065387b1c96b5553b8f1d87b6c2db6297b2c9dc29b4b709693bbc6d984ec2ede65db0477584eef4760daf32ed85ebabc770cfb057d87b6c2fb61e3b05ed8a5ec45017a3ba08d950ec13720cfb057d87b6c2fb61e3b05ed938ac52f622813a1ddf72c199d543b854482ee4b3b617290f4493f6c3f3e0d5124ad832c42d620b5105d09ad6c2c5d4fdbb2ed878fcafb773db2eed878ec3db616db06638a5ec8a4573db8f288d54c14a274453eedc3384a4895ddb865885ac416a20ba135ad824bacbb7495b114091c9452f559db854482d243ce20ba5396d9c56c14320e191d14858e47e920c4b05258339417661fb316c6833cc2d166484b96dc224c6e6a166106d9821cc17660c73047982a2c2e560d5b0fc897d6af1b70adf05d787dbc173e6a5b06a89dd6c1742495b114057d6e12520c950bf69928aeeb7695b0be49256c19620b510f179ad6e8a567f8aa5adc2174192617e9050c8386411f23a2906218290c7e921fdd046985e942f7a093317e35a56e8cb6495bbf40878eae2b71e3905258592c3c961fb30639829cc179608ab05859a5843e09465b8b44832c43fa22320b52dc26e4119e0cfb0ff4910ccf3561edb0f38878ecc0b60ba111405516e90d6659b056f85b7c175e1f6f05cf93e6ca0b76c4b04675816e10021e3931198312cd3d61e4aa7cdc300410ba0d5139459c82c3ef216bd2ecd82084890a0c590be8859ecdc8a39e6aecdc5a24848a0bc90b949186c3c5d659bb5f59da6c18be1fdf0f9f87ebc19de419b05369011283370ce10f70949142e52461b06975da6e10ba6a9b2d8d879bc1b5e629b0bd75aa6e10ba176f06f7823bcc5370d5139459c82c3ef216bd3c4d833843dc2634b321994912f1371689042e958a4848a4a19354582f2457021fdd0f1d87f44156a1edb067a8250c188e170d04a656c6e1802085d3a0d958a4da360cd5056a823d41c260cf4b68dc5a24848a0bc90b9487f448c360ab10f1d87b6c2db60cc705369d1aac2371e4b0f1c5046e2e16088b05d9831cc1896087318e58dcd4db09461b854487964f3a60ba50bd282d246b3a088b05d9831cc189608731b9a858e2e8370c0105d0833843dc25feb292285d043fa216db0f6d878ec73ce536b049757fae2d12085d0f6e87e7ce5160c5931a5829ec841639e6b5f5c2004bad60ba1067087b84bdd61f4f06d785dbc989644333cd58312c3c9662330f389a7ae17660a7304c8836cc16160b8106f882c22bdd70c010544949142e8217290b6d87b6c3c766b6b26258312c1496164b0f2582ecc3f660c73053985c2c2d160bcb045582c2c16926c010fd2832549ed61faf067787fa43ce21f050fc282c229ed71fd1065885c4412521e7105579e74c2f9d6b6b84a78793c2c9e536b8f2c9e74c2c7217a532c2575ae1802085d2c359a5ac19aa0ad5062f958a414da08f4b4b5d79ac14da646b3cd58333c179e7bab0567579aeb4d60ccf05e782b3cac524a19380a829b4fb095a6b8fd29e74c14da0d2f2b149b1ac3db61e3b1140824bad8d716db06639d1ae195e7d850497591ae3cde17af3dd587ebab0d7094f3435d042c3f9d486b8b4485d242f92694b33e59a0accc5654ab2dd585dbc1bde0cef04779eeaeb70a2280add5d32ac2d621e3b069d87b6c2fb616db066387a1c8b5679ab0fa78333c179e7d84a2d5c36bcb95579ab8400836943fd2443323559312cc4660c4b0525914ac17661fb30b79833cc4cc209d0a355cdcd42cc20db3043982ecc18e608f30ba58352c2f222aa8ae55c79bcfb0a17aea655c254487960cceaa55c2e84a156171104a88333c11de17af2219988caa1570a89399582abc129e0da526258312c2c960bb3063985c2c11560b49064a82b943f9d732bae95878ec3db616db27158a5eaba570cb105a8914ac989616390f2c8593a8a570a8906258792c17660a730b858262c16160b4939a5827c4153a0888a715c7d3c1b5e44330b17598ae1802085d24c29c92c3df609fb067087b6c1bb616db045d82d1c2d0e297b05048335415aa1ed50fba8304c1359682b85d787dbc3c5e1e593ce9910cc2f4a08cf1ace9c92c17660ba118f359f2e2fd27ccb35e59f12c119d6bcba4e59772cec460ccf047790f2e2f5e7dcba219824babb97085d049d834ec1bb617db0b3d87a1c3f320e0306de87bd293970c01054482e8410421e390bcc8312c2c960a7b05d9831cc3db6170b045585b6c1692297b0fa7836bc2ede42cb84728ebaaf9971e5122a587eb4c9960ba12599878e2c9970c01042e85ac43c76093b069d87b6c1bb617db0663859ec13f61e871e9485af418b208410b1087bd457021e6f3f25837bae69708e504f8826a2c697085d0f1d824ec3db60ddb0b6d859ec52f61edd062c5152e175e1f6f2ca5c7eb4fc95694b85d69892c2fd20a6d05d787dbcfc970a89259985dc4639673e506d982d24176609f111e15692e18b21fdd0b1093792e4971e511a7085ac2c497644b05369f12e175e1f6f3625d10cc3c5d4c4b8b1c878e43fd27984b225de12c14da0adebc25c254496660a6d046787dbc69c216b12f79878baff171e590b1c57e2e1802085d0f74827a41bd20be905cb835dc3eee17f706078243c1a1e1f8104ee93a2c12d26dd30536833daeb1708010449858e43c720889070582ecc1b66098b0f2d8214c3dca0c9504d48dbac550d4e8ba3f996a2c14d21e950bca831548de55a8b841294a2ad51709cd106452a2e199a69c2b945dc82ce265528b84b492f0cdba61f4d04668333419ee09f70b7b9e22c140a510abc45d502c3f5a4b33248582544a2160c932b599702c1aca0ba104ca82de42c721efb04fd837ec17f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc730ff585eac61ee0cdcb9cbd01943f3a0ceb0ff58c1a2fb2f08931fb285e747fae0c2304e99081486894597854487e7411260c5d308b91014b28a2b410bce82e74d92e098331f38308c194a169b0f4d8266c79ae0bb30fd9831ccd46a0cf30fa585eacd22e0974b64bc2a243f3a0893282e835dc2fde089f0b4f8312413260b9306a78323c180a531706118da4c15060d3d070f825d41b560bab05d987ecc3e366b25329254c5e1002169b04cd82ecc18e60db3067585eac3cea0975068e85cd4106a0b80b48bc7cf4106a09790b1485e42c22f7e173a2e85a6afc2f1f9d0611834f49c320db30bd982ecc3f660dab0f75826ac14ea0b9d0bc6980e2c42f0a89044991f9c3cda096d068b878dc3d3a1eeb06f582ecc18e60db30ff585eac802e0bf905975005e3f3a4e190f3a9101449814fe78fce8260c19ba1743059751f9e15120893377385c943e4a0ce7046b9579ac7cf1f9d04c18308c4142099b0f9e831cc80c155e79490825a4192a172b045582ecc18e60db3068585eac9c320c8921a382222ddcf1f9d2653837e417f217f90ffc82254e1ce0c5d397352b9e17ea0e0cb973c359c3cae42672c7382ecc3dd62693044982a4cba8e7367064d8921c9c3158e7a1339a39e17661eeb1d865c39e112643a705499d19c1ace6b672bb399d9c49ea4e18abb3d1d9ccecf0b431c7751d9e3f3a7d4705a18fe5ad6cf596705d09cd9e10020a8932b3836c43f124d4711e3834741c160bb306755959efa8e4267348a8d11ab2cf170f20338255c185e162f0fdb83494acce172f06578593c3e5e7d34ab33c5cbcf4ce0a3739335e99e125e2ec13633832dce4cf426705d987bac73a5426786d985c2c9c327d46b633c593c3e5e41e4ba33c7e741bda179d0f75837ac17660c730ff585eac19ba0c7d271a5019e180216890f20825041c22091105888325c132e0a1704b38245c1a4a41a6b9d3c37b41b063e1d0bce50e9e11267ea704298796c1ab6175b05d9831cc3ce60e0b0f75821cc19160d6705ce9351c982941a784e69c80afd4f76a705d987bac6bce0b9cbb53c7e743fd60d43066e51a9e3f3a08933e538214c5f8e1e5b069e82ecc1b560974be53c224c13a639370bce5329e3f3a71c73813831742faa75272de39cc9c9e4e0c230b419fc9cae4e4bc2bf93d6a7470563569385153c9e2d367dc71feb55c9e6ad2170b0f8582ecc3f660dab04d59d8d2e64f393704ba836ac1766170b0ff58796c6ad24c46ba93c20041512170104249649af24f1eed12a65649ebc4e1eeb06f596a7417660c730f5585eace28d5e27a9138308c2d06462704b49e51c1739462790ad82ecc1b560a750bc6825a417395227844985a6c13360bb3063987aac2f560a75045a8856c15261eed25a38368c2d06266ab813c7e74bb8e66c72be385bb4ef3a4e350f4e831f4ef8557c7b5e399f1e5ed20d66a3e3d286469d672d8ade3d8a1cb08d6bc7b9e38a5a4db8d73c7a3c389c5c184636073ece5f71e4c0e3568aee3c7bb49b8d6dc79ab492f0a9b8f09690fce85e743dd60bb30ff5833742e860d6725e15c71e10020a8904d8836c4176272c72b6387bb412d23efaab63cbda43cad66c78fce8224c1b560bb30ff58796c70d172c78fce85f54ae8e44c705d585eac3f660c730fb58266ce14a0b2ca263c224c12ea60c706118da4c13067f472aee5831e1126169b3fa3c2ecc3d561feb0f2d9c77410a557478f768368c2d060d2d06118dc843ed54b47844982c5417a6179cb1a3c5eacec694347ab4a82002fa8f53153e4a5751e11260a9305615351e10020a8904d8836c43e114547b28a8593af28f283704ad87ecc15d64280b8a3c22d414e951478fce87bb42f3a1eeb04f582ecc3f660d6b0ff587dac11b61fcd066e88d3c72994a47856582bac193623cf04fc82b0af88f0e1d04d45711e11321665131e5311e2f5a7d9d1feb889a2c88f08d32223c2c7416c60aacac23c5eb4e5b9684785d083784ba020856a823c382c1a160bb3063987fac3cb6099b34e15de1e19d61feb0f2d9bb728f0f688506a18a65ab70f1f9d04499461c2f3a0b9d1af39161c1766169b062d8308c1bc60be305698e7da8b0f08930ff58796c10a616d312d4881baa30f08930f7582fac87a20bb3053987fac3cb60d9b2ba859a1e1512089304528329411ae0c4905c99f694191d6287aa438d5a2850f17f90ffc82c3ab90f1eed04f68214c3dca0b48aa43c5c2c11160c8b05d9831cc3ce6169b060d85d6c95156087860085a24bcd232210fef8331c2d8e1ec70f6d85f6c14761e3b0f5d830ec156216b10be887f4450617d0786008ff8410b96d07a79987e729a0f1f9d0ba185be415f20cdd060c829e47d920c38a483c324c19a608d33083c5d8c128616b2bf03d94cc14863e06b703c324c1aca095505f2836e411a60a431e945681eaa665ffb28039201c97861f4d046687f7c3e7e0a6d30228a5ec833616db208d835943db61e3b205d5201e2dbe08cd25e15401e978608cd0567910cc1a5d5ffba9fd878fc15be0dcd3a1d82a2417724bc3208d9676c2e521e892bed54fee139a66fb0bef9dbec17720a8925e19046cb3b617290f4491dec2d122ec12122824ec17920ddb06b2827ec9fb649850bf49652aedf70bcf2219832bacdf74bc3208d983eca0b672fb2c9d8bb02e5f70ba12ec28312c1496164b0f2582ecc3f660c730539836cc12961e5b0fa5822ac1616607b1aca9676ac1f70a8905dc83544b3b617290f4482394e2f6437b23bdc2e8452f65d85229585b6c16a21edb0f1d8e79a86f71689250c8bb04b046424515c0824ec17920ddb06b2859ec13f64fdb28dd5c5ee2d12727b05d08bb04848a1e3b049d82cec17921edb06ed820ec1aca0cfb0f93827ece0f5727baec2914ac2c960b5106398e79cf90a08ab0f1d82cec192a1edb041d8269419f61f27383dc221c642257bab03dc224c3fd244331d7587ae419ca4135042955eee11260c9304aa898f42eca17e906dc878bc3ef21e590521830e4775208d306258325412660bb30bd28864af377) (ReplayFast.packedGroup 6 0x1e5b0b2d9b93adedf6a2f05d09153c2d120c930beb825a4b55e08cd066685b7c15be0e0524a7823842dc2343f29ca9763c2db609db05ed87f6c3db60ddb0bed820ec3c760a7b06bd87bec160e1e27065d825ec1a0e174705e38269c3d760afb06538351c5c3232113198820b4ff5e0d511cf3836e43fa20bc906b29261412aa2f97049c8ed8415660b6305da85df2ff5f08cf0f179e6bc175e6baf048987d8c19c67d0705ec85ce2d75f1689042e85f8c18c641af0fee91f0c163a16c30bbe836b42d661ed905d482822f35f1fc506d285dc419126d8f05c187bb4d11d41af8b448324c11a61fa305198218cd31e47c304aa8a08c3fc95aaf8fce8217497861f7d117f82eb41c0a094306e187ef44196083d12ea88c3480ee4e0f3bdb82b7c2dc2343f0b6d8276c17b60c3b0f6d8376c2fb60a3b0f7d8289c3c4e0bc704d387aec15f60ca70f638c8443fba6c710fb18244ca25e0d510f178330cd2da16df0669912f42cc60899131e544be119e1e2f066185b7c8f86177d0f6c87dbc178a7a59298685e7410ca6b1cb517c25a4ed9e0bad3de79e53c2fae0e0525e187df4885e08cf27079953c15bd442fa03b9383c15be602f0b6f9c0be656a754f1775580bee02a58d9250c878bcad2268150fb79d404175e1f6515755ef3e119a0ccd056685b7c15be0e05380a9636494326fbd24a7878bc15725691340a8233c2fd21f6f3a8082ebc3eca0da51d7585cacfd9f0bb30f2d8224cf61e2738bb67c224c819e08cd066682b342dbe0adf07029c054b1b24a1937de9253c3c5e0ab92b489a054119e17e90fb79d404175e1f6506d28ebacf61e450d0b955033ef29e17d7070292f0c3efa1fad203b9383c15be554f28f89bf54703a335f05d78369485963aeb22518a90419ca3446baa7c2194a145554f84679953e63a66fbca2a7c2b34f29f17ad2ca7d04dc926e2a06a4a7c2b7c805a16dea8a7c21d4c61e1f4d046683334949d6e4f844997a546e820be33d27834cc10a57a4f8fce82a8c10fa0cdca527d313c644274e50b6385f6c3d760e05170c9821a989f0e0506f0829b4b4ed644f86009463c10b9784f84008796c1ab6681105d9831cc1a320e0b04398e8f2bf1f085d055a85ad43fba538f1a948331a8f1f080105c0836cc17660d7307058d3eaa71f0c01042e878d42c6a3d60aec7c2eb44c396d8f84498382c1a160bb306398796c11567d5504295a63e10ba1fdd052c8cbfaa31f5395380a96364ed1e0cb90f1a858d47561768f860082174a72a70152c6c82ae4c51e0cf5055a85ad44cd9628f8f43958a42fb61769069d9d88a991f0a8706c387b6c147616db0663823ecd029688f8bd285dc43f8a0ba3064494c3c2fa57f0f93148244abe1f0ac70b638376c2fb609a706539241a8e1f0d3b26915ec3e2ee20ba32dbb82a14a3ca0cdaa987c841c11b5630f8581825a489ee1fad30875b43eb21e0ab93ae18326415320cc72b11834d2b21f085d06bd87dec43961ebd3a4e5843ee5ba4df727075f83e3f3a0c3d0b1e838329c1f3fd70b768d06c49ea1eeb04f5999f417661fb30b858262c10d60d6b0ff58796c19e6166b0fb58236cb01e0b71061a8a322b01f0801054487e7411260b8125fb8214cd5ea6fd505a487b943de231ef04d4833742da20c3d0b1e92b9a97ef1f9d06c19b68419ba79270b1e8319410ca2a3aa6fbc2004151209b106d882ec412021f01053687e742dda341b1f7d827ac1bd6091505e287f143f660c730bab8355c2f161f4b0fb585dcc1a165c25069685c24180a0a3d0fb08295c2e3217830f48825e289ef4f77041b943dcd1ef0a6d387b523de184a5b86b87bce074d6ed50f785369b402c1ef0c25063683224b70e272b070553ddec2ee4bc2bbbbcdd7476c21635055c895ac3de95b778f7692ddad6ef6d7739bb52dde1746709cb9bbc3814179a5b851ac08ab2c5c324d22b6bbc217419260a8704c3976dc3db6083b0b2a8331c3e4e0b271fcf87c4ac2ef1fad1186893d4ef6e667737ea829b4c6624676b33bcb1bc6e8146778702949dcb4ef0c012c2182f34703a73c2a93bc2a242d1232b50f7582ecc2e161feb05a485ca41c3a0cc31c8f9151c5c320bc9049782f34b70a7622a03bc5cac15560bb30f3985fac721977b785448224cf386667d1eea8ec34173a233729005cede150e0d870f6d828ec2db66dc2aedbc2174150e098706c387b6c10760a3b045d8791c168e0cc70f9382c9c11f6082d190887c4c15720cb9146f8e97aad6f0a89044982c942e4a1f25045285b9c11ae1e7706bb82fbc113e0a9f0b4f8312417264d3706929c2dc3efa0b03060f85eb4826d70b7a39b8307c2f5a4137150387fac10360bb30fd987bac15d67936a39bc21d41c0a0a6d1c0e8e06c8fb266870b57825bc178a09693552832529a6f08cd0566993941a3e5a55060f5e4de12d20b9d1d1083472926f096916375c4de15120de704eb82d22826f080105449885c138a17150f8a83054122a5dd70f24825242e0208490fce95f5c18ba08930bea980dc173a5227141b9de1c1666095b05d987ecc1b560aeb053a85e341a3960378f75837acb53a440505d9831cc3d566346abebd0f5c3dd60beb05d9829cc3fd61e5b06cd8308c928a0d66a1ebc5e743dda67c6aeebc200415124b570f58826c41b620bb1052485924174e0b97066b8275c126e1737065b82094178a1fc5042b85d5c1aae58473963820dcd9ae7f5705d0838148f8e0a372d4e9988cd4f96cd78b4d8266c1b360bb30639829cc3cb60d0b05f585c2417420e0523e394c8c146d7f578fce8224c18467ca73dab83174880a2e9323535ed5e3f3a355733638c3da96af1f9d04499165cdcae1e9315a09cb943dd609eb06f582fac17661fb30639829cc3fd61f1b0bd58366c18460c7d271a93f9c3f056e5785448224cb0ae0ba125e182c94194a16e7056b835dc2fde171f044f85a7c1892099305c982094178a6fd304b78381491ca6686ac2bd415ca0ba0a893fcb8224aa0af0a8904499f65cff2f0c4905c987e74e72e0b9d0f75837ac1766))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010fce8224c12d208256a4082d5411aa1ed70580832042f3e085f0fd6a0a042eca08150fb282b942dca0b6f2349a2a0410a60cd305c187bb4133a0c1d5f4085c2c176608f30ba585dacb9aa179114ec6fa061512168905a485f2412e25cd50fb5823ac3f660c73048587a2c19b6609f384e85bc41946f881170cb820417926c790f1d62a0615121e5b0bad82ecc3ce6176b06459735416918281ee40832541786a080ee40c2a2411260da5043287e94135ea701368682d23a903080105449042c13620db1410061206175a7388fc40c324c15760dbb0f6d828ec3c4ed080e440c7eb511030a1b28198d5fb610337357d8074206154e32113f87782065c32737ed040c5cac3e560bb30fd9833cc3e961f6b2e6a8d0042f22172904bc829b43fd25b8539c9826bb4e0317292c9d829b4e725fb018fd28dfd3760308010fce823a419d20ae9748085f0cead1f301840087e743efa2b81066382b1c2d8e1ec70f6d8376c2fb60a3b0f1d82eec134e1ebb0653830ec6422e1010474833a415d21e773f4f836dc2f6e75697480c224c18960a4b05d987ecc3cb61f4b12b789ce3c2030a890449996fd540217250f928329411ae0b893f4f825a4104a0d4f16958fd24105e172b04558356417660c731288836cc2c96081918e56a80610020a894200826c41b627e9f04b48209544030a570f2ba08063f5a609f07058242c1a160bb30fd9831cc3fd61e5b046d822ad8802081536839b63b88032f3904496100612d208252d7f87eb4be3e0c7305798222c3d160d4b046582cac11560deb06ad9d7fc82167fff840082a2411266dff064a82b942dca0b490429879c42fda4c9f049482c2c3f220a730b3082704c2356dff844985e944e7175ffa2ff9fa7c2c9d65ff84729676a8bff0da5303d9c7fc192969ffaadf826a293ff09c10fc85c7fe15120893214f826743e661ea904f25bbfe15121f650f2c9c5fce1a609f90b54934cab5ff2e193f4f87eb4be3e0c7304f98222c3d160d8b06a585b2c3c5608ab06f58356c91fe1e4f208585f3a91ff517f05678333c2d724a190b2785a54e6fe0a89064a995fce2fe094f3869831943cb22afd11005cdfe15121689040a90a7c15ca0b490be4825c4179269bf0494595fe1926717f06699c34c11a60c1d30835c5fe4e720892a8bfc30041512168904498324cc0fe410b04979348c2d2a0b9506979e1fc192a08650fd28214c169209330b948234c179209510ff687cc4165217d134a25e1fe1126429f04ce830743e665f0f0429581fed0d6410b054485a241a5e4b3339df8325411ca0b490be4825c4dc4669bf05e45cefe15120893043287e9410a60b49048e827c4e69655bfaa5e9d62acb7f179f042f829b4b37f0cb534e95a6fe3fa24414a4dfcfea4115571bf85448224c3cda096d068b878dc1bee0a5f055f85e3c3ff2082504b496afe3f5a6abfa54f826746e5232a8a95fc5f641a4a0b033b4f9a3dcc97d6cbf84619d48c10a574bf85fc85fe42c9d64bf870282a24112664df0fa69d77c14da5fdf04b4984fc3cda0d6d068b878dc1bee0a5f3acf8ad043dd609eb06f582ecc3f660c7306d987dac2ee60d0b0fd682004703a335f043785dc4c13e092d0644834842d823dd50fb0584fe10020a89391f87f8414221e49060b87eb4e74e341b0f7582ecc42b60dcd070b5c8fead6e1fad1c0e8cd7cc87e630f06cb82bdc4d5e47ef1a0d590fe10021f9d05aa823542f3e09af0b768d06c2ee209eb138d824b2bfbf1f9d044985d743eba1623049185e4c3f260a97045b8297412ba169306c9858fc12d27fd90ffe9da94163575df85fc85fe4100a0895050a85c541b9a08af0597820bc1ace0d2f0bdb824bc14da0a2f336f8295cf53d66dfa0f29cedc703a6d0f057a87ad4136a26131db08892c157208ad0f96832b41af61edb1b765937e151248df06a48339c524244eea46fde67ce8be09693d2f9997c10620a6d3daf87bdc15ee52d52eaf9717ca33d7b5f85369d57cb8be519f36af9757c2f3e0c17041b93ddababf178317035b57e10be0e1731875d57e17f217f9050a85c54125e1fad1a0d837ac703a5db7063987bd41a166d0f26a385d3c3cce7a9f05675997e119a0ccd0fef5e97e2e7e163f04669497c14da625ea92fc2fe4115d625f970385e0c1b9e5c5fb28a90794703a7e9eba2fc2a2411261e6d04b682db41bee0abf049f820fc119a0a6d04b48367413d60beb0fd9829cc2cd60d9b21cf85b3ce76e1ef504ea838343d060b43397250e7e2ff217831ec09b684fc1e72e4bacfc2f143f8a0aef2e12821baf33f0a6d24cf5667e11820c3504865267e196a5db70b7a5467e2e9e1e6706db9453afd3f2e19271157a7e10ba09c3391187f72ed3f2f733b4655a7e4df61e8318f78832af53f3b0d0fd69347ad53f0ce5190b52a7e12d25f1f119482672c53f3893040050a7e15125c8704495727e14fa0ac2b64fd37c419b94c9f8400824a4e3760c88b24fc5bd46b025f8ebc4fd60cc9385589f8bca8b8647a420b78b84fc306413061678b04fc25a43e11409f854487a24d6015f1f843993392de3f085d046282b141afa0dd8b38fc2814d515471f844c859943d0a342b055c52c7e10020a890f84833043ce20b8105a482484f88d4d1f8f75827ac1bd60bb30fd9831cc2e16098b06b587dac2ee60d0b054485bb4cb2a1fcd29c482d241c3a4cef350f824b4186a478eb50fc200415120d21049087c24135224b6be0fc5c2c3f96363ab60fc25a418da0c25247b9cbbc91de08fd0b7e8dd04edca0c1b0fb0831cc1c0a60f706ad94c8c2ee23fc3070b961542ecd47ef8f75827ac1bd60bb30fd9831cc2de6170b066587f2c3d56086b044d8796c19e61f4b05e5859ac11b61773068585eacbee951ef8fbe9cd4ac3df1e5b04ad82ecc3f661eeb057582e74642e4a46b377c372c17960bb30fd9827ac72194aef87029913ae5df1eeb06f582ecc18e61feb0f2d8296cdc9d4cef840082dc41c1267c30fb0513be2fde56b6bc77c7bdc3e864d951103523be1ae61f7305d9829cc3fd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef7057b823dd44230de1320c8349495ddfc11854485f643ff2efe10fa682334199a0acd0f7b82bdc11eebfe105d082094e2aa0c4b0b258792c17660c73053985c2c19960ceb0455837ac16160889204f82d2411521f2904fc85edb7fc30ae366d082155f281efe1b6e98209411eee6210fbe82ff54fc20ba1372a9c5534fc3cda1042a8589414ee6fd5396a9f07cd1ce1ef6d5f0c2a241126bde17af0879b412da0d170f1b8297c157e178f0ffc9aafb7bc30ce7046b82fbc153e0c8f0ffca03045a55f5e1854487e741126b2e10bae8788c1a460a97045b8313c13de166f0ffc829b5d5c260050fbe9bf552dc20b4904f88239448361fcb0415830ace5aa0bb30fd9831cc2e7e0e0b215c85ecc1b164b1ecb70c20043e16088b39f287ecc18e60d710415821cc7635eae18fa682334199a173f5ed0858fb65c308010544be3842d021fe106088299c2ece1ff90536ad3843e9a08cd06668385d7b420c16da70e93843cce7b3d59508305b49c30da50ff4b070418f1f8e1cc7082fe43ff2170ecc70c20056ec216cd607087b5c16020c810b479564c1ac26dd51c5b7038610020a89397a824041312085726a3b7f0575420e0b5dc09411b6ec308016eb08260410ae0d5726a385d5c14da0e0b04858342c17661fb306398252c3fd61e5b0fa5822acc0f632a9052b9ecf4106e0ccd28237758732c2168f0f87829b58ac249c379d087df4161e72d506d29128c171dc5618fa682334199a0b8f5ed08363b32c3c96144408caa4ed75c961840087e7416aa08d5058083204135e0b6f0536bd9842ee23377321f9827c179a5b8504f891a4ce6c5f6618fa682334199a085f5ed085e7b4cc371bf66d085a3c3d6e0a67042b8323c189e0a6d04b4a2987c742cfa1583085fe4100a0a1521439ecf41b1e08010fd68cddc4baa16ed1a0d9ea7cf4b21eeb04f582ecc3f66170b04c5821ac19e6166b05fabc18417026a1f29c4898d4c53e73a6f830d667c1001b061efd092f0c3f5a0bcd2dc29ecf4161e89a1381782e3bbf430d8f25e187df43f5a4e0ee7d0c5c54ca220bc525e1994149d0a088f0fbe8338c3f5a8ba105e696e145c324d2376d0859542e258ba1a7078363be74349c30fbe9383cf67a0d8ef1d0c7d34119a0ccd05c7b26841b1dbda1b1479c05494327d84f6d0c789cf8460b26e6d0c7e7411261ff9775085d743eba1f93054b822dd63421f4d0466833342e7e163f0536b2686b70a89a1cf90966fc5701b1a18536bfa842c7e0969300287df53e425618ff50c25a4104adea18fd6980546835eea1d760a548556420969040082095e042e2a104c08295c14dab2a13d9e820db75430d612e808242c1a161fb30639833cc2fe659c2d950cd06da5431eeb5dc09de73c54308010544b52842d021fe105088799c14da7b3d060b85bb46836779d057e8e673a94308010fcebef0416aa1f55046a82c041902174f0536b2284f67a179ee450f428468361fad2ac991a4ba1430a890fd68d06c13d646930fd987a2419e6166b3d6a67c8610ba0c930f66832d51e820a8704c387b6c10761e4705a38331c3e4e0b2704168c844e40a44472ac26ac8610021f9d0474833a42f4e0d970f3b836dc12d208256a9087df4140a1fad05369cb54c08a78ef057b6348611260a930f728b3abaa431fad73106548610021f9d54108360411d20ce9057485ba42f4e0d970f3b834043cbabe210f34835a4162a35690b8582ecc11e6174b13776f886104a1fad3377b98843efa0831461082bdd94420bcd05d9a9883cc436705061c6988611e6174b0f758bc94761a26ef0f7b836954a820876e510c35ac721a09eb06f587ecc18e60cf30fa585aac3ed6179b0b25904d4146a08397c108370ce8298c2184498d06c3dd609eb05d987ecc3cb61f4b209a9f2d3f0431fa504f6825c46c6673230bd16a086104a09695010bc08619ce08d705f78b4ac6352471cd010c20056f8209816fe087eb49a8ddfc187058342c17660c730ff58796c13362f44dbe0c2004151287c10b4087f8418228ac0c3e0f6f05f7834bc35de0c7eb4b065dbc1840087e7416aa17550faa8235416020c810b2e835756b821f7d15c08331c3db61e3b0fd689abcc1463d81042f85e7c3d9a65bedae0e67043f5a26af28f78f604c146179f042f87b35b9020a2ecce0c224c3f5a51ef203b89abc192a0c232fa985ccc17068a810429707062e961f4b05d987ecc3fd61e5b0f4d8bd135d830801054487d34119a0ccd0b66b6304150216810ff0830443c920c17070ba15043cce09690412a2b061ace08937e6087fac18360bb3063985d2c1ab66cbefe60ccaa5e98208150b729341c170609830ba18bf1be9831f9d0ba183374e13e174b0fa582ecc3f661e5b0f95b1003b1830a890449bcc055e8217250f928235c3cee0bef04b4820943f5a0c954060c5cac11560bb3063987fac65525f1ed7a0ee505b682d740c7a0c7bd42dea16352fc775d07ce820a377da079d078e8208377da071d070a820a577da0c25a4104aab40eda0c2bdc3dee854106db6ad076682d34151a0a15042c9db341f1a0b4d06ccbe7a7d056778d070682a341866782814e5a98341c2a085d3c3f5a8881195497c7c18e60af3044587a2c11560d5b3fff8793d4a830a6d391a9e7430a830a057ca0d2864f245b941d9c0825a4104a1e570bdb824bc1512e641042f87eb4ebca601544408caa4be3e0c7304458352c165608ab06ad917fc3f5ecf81064a87e954e020b48f320c28bd4882bc411954aa904192a08ab063987eb4be3daa418544836943f4a1fad2f8f831cc11160b490b9485f3c14dadb8139c96f10615121feb060d8286c17660c730f398382c2e56088b0b39ac2041929a4418544820559f020823195487fac18360a1b05d9831cc3ce608f3070585d2c1a9616730f5c8dcd414f21e79040c85e442f921fc94240832239f031fad300a97c7c18e6088b059585bac1ab6429f38ff9aa7c953dbb8195d08caa3b7030d3b272285f6c156a16b50f4394e3c3de9b381dd8085f0dc701938184129042bc703) (ReplayFast.packedGroup 6 0xbc50fe29e0d30ae3ee712707901dc186e0bcd37eabc5c416ae917104ab7c5c74662a5413817858db22e3089306d285dc4a61a0c9505c187d942dca784f04297b9c62caefa7151388795412ae0a6d0661858dd466279d105438d9853461fa71842ea8cc43c760d3b183987b6c2fb61f270bbd8349c64220cb906be891c344e330c92707830db04e308574fc87f1c6102e17d76a28771c610ea9c71e9d885eb5f0e2a47159d885a3c3d6e085705338323dd521a4718fb4835dc3eee8890fc38c7fe510e21f690fd382e5c1aee1f773c4f621c610021f9d5198a5ec41aaa0b550baa87d5411aa08dd04f382f9c3dae0dd705f78597c3ebe0b01064085975b52197b1840087e754662f7910474833a415d217a704338365c2f2e1e770bbbbcec617ee8e10d9d8c5f654761d3b186fb8297c4a7eba30d1d8c5eb5db620ce7056b85fbc2e3e29212b5b7b6c61002f5b1054085a051121f5b1d198ac44511220d5505f387b5c1bae165f0fafba0c37363e331043a82b354362eeb10fb487e9c172e0d770fbb85fdc121ebcb0d0d8c2c9415ce0cd704bb87fbc3e3e1e9f5e587bac78e6208e10b70b4ac52d6208df0f5fb72c32d639ab106aa8379c13ae17770bf78797c10daa850cd58f72c42cda0b17049b82fdc2e3e165f4a5874ac62fc20ba7043385b9c17ce17170f4baf2c610da8250ee58efcc5c9621eb106d385e5c15ae0dd7069b82add2963086d4428792c6180217410b6d830ec3db60a3b0f1387b1d6e620bad6b98822bc105e0d670400a8cc56222a89104c09351c77fec050df98c288c2d2e0cb7070785a7c3ebe16bf0436bc1436e63a331276e75cc61bee0a5f055f894fd80a1c731d19887a3c2d1e1eb705278215c14ce178f0b338313c18ae1f8f064785eb53521e331f88885c3b4663085d064982f742fba17030f818220c19060b530ba98225c192e17370f9b8203c113e0d5f045f836fd42621f4d046683334159a3945059f828fc1bbe0df90ffc8d8641bc2084ed098ca6a412d2bfd106ef82b8c97861f7d3169bd8c41bc2bbc104277d8c7ac620d254b18758c63f5ae0d0cb18c5f655da20e052b4f82eb565a20b3edd18c21b580a1da3186399a2733463085d04c38361c10760a3b0593823ec2e2690d11579788c619260cb510ef87b34150e168704c387b6c1bb6083b0f2382d1c3e4e1f870593820b4888e08d33902820cc1866168cdc18d453db063098f0692a00c3d0631fad4418825a5af2188318fa682334199a0acd042f85e7d44220d9ee018c5eb5ef21803186ef9bdbc131dbfd18bd6a2243bfa30d550bf38275c17ae081f04b4bdf463f5a0ae373e89e27d50a1e7d1f06885f641a4a889125e1aef461802085d0fbeabb4419aa0ad504af82d7c19be0841052087b741bba0b9f0702829b42d120af5054385a1c3d0e098706c387b6c1bb617db041d828ec15761e7b0f93859ec1a760b27047d8b86464222d29065c87c4c9c1e329f0fcf82f34d6520ab1052c836a43f52168504318d53c17b1aed1ea288217419264e0f385694afc1646172306a9878fc52260e0505e69f0d535a31e27069387b6c2fb616db055d91c3b65a30dcd3ce882a1c3d0e56290f6d85f6c2ed257c32a11773461802168904a08384412220c9704cb8205cf9864bc307029383c142e0bcd0458878ec1a761edb0bed8331c2ef61e87065c829b46d3e085cc868c30144065e0d1bc4fa22442cce0a4f0f478213c18ae1f8f76487bd463dce16d7040f8327c133ea7513c4f82a3b2ea316ed695085e734ea30d2544488287c16060de125e1829b49c1e091f1feb901dc1c0a0bcd7aa8a15442dea0b1f195a827ac5dd61fb30f768236cee3a0b4f04da87ad4eeedf551ace89cedc991e0c2f06b782d3cca461eaec2a8c7b351e81f9518feb82e7dc0a1d9518600821743dd209e9063387e5c16ee1ff706078343dc4a2a2514448833dc1c0a4bc30fbe87ce41af6177b0f6d85f6c15761f27069d87c1c5c320ae306928c8442d124e0f0b7b82f34ec460ab105e487ea43fa2095504fb826948945e251e128a8946f13e09b6e128e22447495825185fc87fe43f6ec4510b1782d9c185e0ae34fc8baa4528a2d4518febb814328a30caf04ab87cbca57dc451c028aa14510a2166706f08205c3f86c050d428c7a3dd522361cc428e7e45e0a31fc36028889b41bc2e05186ef85f7d1f21c051843a904db00a30a8f06f08287c3f864136cfc8c293c109e0c570fc7a6a431f2309df6bc87de4610ea17fd209b75e4610021f9d5448a6a4416aa17550faa8235416020c810b2e85a3c3ff2da9106cf82b8c11268c9105d082094b42a6e5540c8878e41846859105ce85e74166632b72d1a8214c1766175b0705879cc19167944c2c8c27ac1bd61fb3063985e2c1a160c8914bd830ec14761ec715c098b5410be60a30bb887c6303231f7d434887bac1bd60bb306398342c11120c892fea824942c4a09af05b7879c413e23400c348ccddc506e23a5454076a472e220892cd48f2a45d52308752e72904db95239c910ffc85c54131e0ae3464882e8466ee25d5165b9e96419162f35141b6724615c6ec91e248a3244f13e098ec648e9984138a0855062a83654124a162555f0712461742789f04c792f0c3efa5fd504e298953512317d95988bc243112308752ca77c24615c60d25404882c0dba22381b6048c29b470398091840087e7411266f6f05aa85d543eaa08d50580832042cba0d9f4b88fcc44ac6a0dab0bd582ecc18e61e5b06f58266c173a179d061182ccc4f59f3118fbe9bb8b66230bf9068a85c5415c69d116e88828bc3c5e5ce5310b7744610ea52bece88c2e85ea220de10fe1900cc1b3df51185448224de2226217067e8a81c3fd60c1b198f82ecc18e61eeb04458356c2f3a51473e917c4461bc21e2ed888c20043f3a0d810fb4823a419d20ae904338365c2f2e09770bbb82fdc101e8e11870782d743f5afc11530887adbcc232a2b1f9869846a5aa3fd7044991fbc506e3b0d05ce82cccc3ddaa11a95f823db94231f4d046683334159a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2a9a4ff82003a5530801208d9761418960a4b0b258792c17661fb30639829cc1b66094b0fe58796c3e9608ab0585981ecb3b665ff04f88325416120d71058282e0416b20c44e454e8cc5145188a98600821743ed21ee904f487e9c18ce0b970fcb835dc3eee1ff76794826dd1f925f8ae794e8ca410ea0d250b448e92c1c0a0b3906bd85dec3db617db055d834ec5c32bbf10fa682334199a0ab104fb85bdc3fa2762305e468ca619ee0acd5fe860ca617f21ff90b8a87edc18021689429482d04159216b7062bb14a41bc2e5298692a94a614dac488e294f24a43fad8529c49485b9c2fde169f0647b58a4183ec9298566a71c31253a33140948219c2eee0bf7070787add9422ddf0c094e8cc5ec520d5504f382f9c2cbe1f5f0b47a20c5a7e1f62985b38359d2c51d629d198b1dc32c53b9b1519882b8de4520d2537648215c149e1e8f5df882b34131e8a298fd6a3243e4530caf0b17a8cc5385209370fc7b8825ba229ff105d682b3504a19c29d6148795de851ac29d198821d5ba22a660fa14e90a4131e0acd2ca782eb52fe1a429f104878bc175a0acd2ca76e0a68a9e0a1eec14c7fe5d5920bad78148287c159af790f814feb243e9a08cd066682b342d9a16df056f8205c2fbe09df0ff385f5c173eb7c947e4ccaa4104ac880dbe4ecf242f8a75e5300a97c7c2ee20c7339f282bcc3d160d4b0595822ac1ab68d4979e4e4e048bfdb3c9d19882ebd3d92bec905dc828141aa2671f0b32878ec12760b3b041292cccbe3e1edb06ed820ec18e60cfb0f93827ec110e088b0f15822ac1536321104aa898f4fc0e17e90be49b81cead22a410fb785d651a421e5905616fb26119ed5890f1767b2614aa2e19380a82aec104a1edb0f1d87bed4d92b549046769b261802a33106a8bbd23f5938871040b87f9c2faef950f564f2b25aa921fe6e564ecb252592d5490beb6cb26173e0acd6fe864b261802a33136e982094102e17df04ef8287d77e208310fa682334199a16df056fbd524119e0d5105029c0549432e5890fd697c7c18e60af3044587a2c3c5608ab06ada3524175e166547a485da45c32720b055d87b6c3c76ef49845885f44850a589ec7a4c300410ba0c9351988bb043c76093b059d87b6c1bb6083b067d8791c168e1f2704fd8221c105a321104aa898f42eca7e0705cc83664192a17c90fee85d0414ca1fb506699911b1a937fff0f177d527cb12b549a085878bbaa930acd601865526180216895198821d5851271bf514487d34119a0ccd0b66aae243d6217b10fd8821c43d920da70bcb82b5c2f020c41062b858dc186e1ff96dc4bd12514921fad0b2b8a03d110232a92f8f831cc15e6088b0f45822ac1ab609573fffa312394930cb5272262927ab12a331041287eb4ebca601544408caa4be3e0c7304458352c165608ab06ad917fd1893a54105ab7d12746621f7d15c08331c158e1edb06ed878ec14f6080704bd8241c104a1fad25999d794c02a5f1f0639827cc11160d4b0b6582cac11560d5b4bc482ee52702cf811e20832548bfe09a50f4282d5b2f1316b90b2b99c7c3d2a6f1f04ab9bbfc3eaddb8985028595dab120956d5c4c5a241926a331533085db43eda0ced058b824dc17ee171f0b2987e3c1a7e0c3f0ffc96e158b120a050f6785cbdab13082549c0b96263f5a88811954716261802a33147448200c1c062b81066382b1c3d8e1edb06ed828ec2f0e0a47061da7a241aa216512f4f85d041aea7822cf44e8cc411620c8d0be894e3b1d130c015198a1544150e16870f6d8376c2db61f870fd682095110232a9694487b3c1aa208b1064685f4443d1d289a08585cbb25130c01172b994a34513bc894e4470a2746620dd70b2fa9983791317a70f3bac44339138c890f588369c15aebbf0c644e8cc54cc20b17049b85c7d77e1e489856b834dd77e1c489860085a242fb2e2090f5885ec410e216c90f648369c2f2e0ad7069b85e041882bbf1042ea8cc43e9a08cd066682b342c6e0c370feb9b6a41c0ad909458482a1c130e0d870f6d820ec14760cc70f9382c9c11f632113b1c9c8131613085d0649a8cc42dea3581055a87f74198e0ac70b6387b6c1bb617db053d835ec3c4e097b0653832e415723211052c87c4c2e260863046985d8c17b1d909842e8324d46620d51238fb98242dea3581055a8c1cc3fba671f066385b1c3caa17950f6d85f6c3df60a270f1382bec3e260db90b31820cc3ef1e609842ea8cc4150e098706c387b6c10760a3b066387c9c164e08fb1908832e521a23acb0b897882780120b2505738335c12ee1f1f5df8a8cc43e9a08cd066682b34163e091f050f82c0c1c0a649f06c396744e76e4c8f051d9d404169e74bf061787abc11f6f55106d282ae42e5617e93f677002746620ae36e88a7fc5bfe30acd6e3867fc7466209df550887f9c3dbe0c1f06cf8ff4cdedd97f18b3387e3c2f5aa33145308263bf7e30bf906176efc797e2d3f161f882ddc3f5abdf0e5f8f71c410daa4710ff7af7c3a7e30d550fbb87fbc3f5ac8f0e1f8c7eb53be282516ca86f7c704a2ef50eef8c5e9d62219df1840082a2546629cf10b4085f843fc20c1106d38379c162e1697070085c043fcea9f10ffcb1dc414cda9f1d198b47c414ce0de1360fb7443a3e317d90412a8cc415c68c9105d088254173a179d5198833843dc2297b0b6d82f6c18761edb0bed828ec3c760a7b0f7d87aec15f61ec7170c8ae05b9e20855049285d9d49c21e675198a5d443dda0c1731f098454143a0e16ee78e8cc581219cf18544b83c43ff2dfd164789e27c3f12082526a38382c1a160bb30639833ac3fd61e5b06f58266c65526032e478e8cc417ce1ed706eb8597c3ebed790f078e8cc55ee20d5505f387b5c1bae165f0fafaa2442d1daf71d198bedc504a21eb105d38275c196e08570bebb1dc61bc20ae36e887edc7bfa2fc7145b882e9c2cce0d2506f0b734316e3a3314138b0dc43d620937065b83494c61dc371a4e182b8c1a4a0b033b4f830042d12a33106f08381577a21fb1043885add0ae2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce9057485e9c1b2e17970f3b837dde76190398f588369dc911a0398466833342d9a1ef74fec82bdbbfb30895419467f66131a09cd57ecc7fd5f1b209c50f8abef64157e16bf6ff887b7c104a87d9eb1485e3bf7b38bd9054f85a7dbfe20c1f0412b58a4191d8bd98fcea8cc57bb208dd04f387b5c2ebe1f5f7418820942d1dbdd9faec82a5c2d2edff10ff382095ac520a66faece8cc50bb2acd90707af225942208250f5b617661446a331041282f143f8a0c4f04f7859bc1c0ad62929ca8d3ace5b275d305d08d0fc11c216e1364e85b6c13b60bdb0fed87b6c1bb617db041d85cec14f60d7b0f7d8201c160e1f470f1385a9c19760c7b068385d1c178e09a70f5d82bec194e0d47170c8c8454662082d5c2ca5aa4d75e3e292e236b36615c608256ff8b65a54662f2595614ae0c452f66511053699413f1b309690571a106410ea8119606c8795418aa2e196a0c82aec3db61e270536b0e6381b31f9d0449a8cc5a6b21f5d05118588c1a46d6290627af06410aa09250b12978ed18b2d4590b37827bc17420dcf0ff48c51c17961fb30525820e43cb208aee9acc7e754662ee59046e87b5c17de0a5f0fafba0c42d1e8d5956148215518b18d59d19882e8452f616db05ed830ec3db617db051d8789c15f61ec715c0a256414daa3311e8e6256610aa09250b12b5164135e0b6f0ba787fa4145e1f650f2c8ebac937e0838f72cc20043f3aa3314d2c823a419d20ae906cb879dc1bee0e0f5e44b28443d6e1fad7e086696780b2f2596b148323c2f1e9258f92cc293c16060de13e2a64967ac52fc19042a82494bc761f0f462c82e85a8b20b0f0fd69e6bc2e1d8c59d198af684175a8c90ea2ce8cc43dc2297b067085b6c3db61e3b375d6e16610ba0c9351988244c2ec608e3046987f7412ca084304aa878cc5d927b04e02cc5f655b321655042a82815ae329d99040082a25af3209b106d8a8803af330a6d43ccab0a4179ed589065761e6746620ba114bd85b6c18761edb051d8789c3d8e1fad7eccb0e64ca0a2b817308a7c638733085d25228324bfb33a3310fbe92fc4a2019d998544ad6641125ad9985448224cbc76e5995accc79b412da1e372d5f7966610ba0c93438cb5c65f8320b230b9187c8c11460cb75df8829b5c3321f7d121fa6b441625e199860082a242d121fad259998054be3e0c7304f98222c1b160d4b0b65878ac11560d5b604c82f3c2d720cb5664c9c054da5242453fe1a62642e821edb06f782d1c135a0aad0b7887fc4183a0bc904ce85f243dda429f05a49bbfcd3fdcc99d19882e843dc2297b067085b6c3db61e3b053d87bec100e61150b328a0fb31330c01380aa6b44da527fc3068987b6c2e8209950703830241589c099a085832bb0133c8812599878e595521638cf8cd7c7c18e6088b7b8c92ccc9895f71984a79cbec3c9dd719d19885a7d7bc2ac2905d6924530e3309250b12b746411ae169f1695825bc2d5ebde10b95822ac175a0bb30639a65a43fd6164b05d08caa4bb09dd19f68c832dd03d1ed19c0f4a8cc42eae0d570536a65a43dc2297b06709a11c2db60e0b04858342c3db60bb30fd9831cc3c760a7b0f7d8252c3cb61f4b045598454c0f60a56c08cc20041512a331054085a043fc20c110f2482524152e16976b148299da832f4192f1dbf0641b2a09250b12b286557c20bad4cb47286746621ee114bd833842db61edb0f1d829ec3df661155a0c7f0674662bc19d6148a5ec18760a3b0f638ae0546625fd4fa0cc281568338ac10f337506618aa176905b4ab0a43dc27ddac20cee7a418aa0a55170c82aec3d761edb0bed835ec3df60bdb0b63b0064152edff10ff3700663f3a08935198acfa4159adff1300285d7414461e230691822dc3efa73d31a1f94294cc326815065c827bc1b9e166f0457859643eca0a451c388ebab67d31edf05ef8307c11ee17d706cf85f7db062d82905d082cc58bd2a331644087eb496661e390b1c85fa59552589f0467717a63efa610105d6b73a373d39ce96ff887b7c3fce0c1f047b85f5d77e20acd06cf85f7db06217d97f74a07a7cb1279baff74f60a4174296e9364e87eb4be3e0c73044585bac1ab69ae9054465ba615120bad6e7497c7c18e6088b0b758356d35d3c8812599878e42c72c2e90f17b1aa41b66235305d9baaa4d57dc2e9854482d2413da4281355f773a66afe32a8ce74c2a243f3a0893519885d743eba0a230b118788c12460d230bc987e4c152e08b704ae8364c17be75d30566821b4e7a61f7d069283814a72a463905d08d0fc11c216e10b6d8276c17b61fdb0f6d8376c2fb6083b0f1d829ec1af61efb05838321c2f0e1e27068385d1c134e0afb06538351c64223aff3d2c820b4173a179d060e82bb572d217290f5490ae4a48a3e2905d9832c4ff3a2f870526827bcdc0e0ce30489906bc17ca16b2dcb4c94dc1511d9698befa00c332d3a3317750821557b41c9698600821741aaa0cd5056a85b541bce09d70bbb85fbc3cbe08df04b4a0ca5efa2b2c90fa682334199a0c5f0fcfb19a4104a86690f47719a7b4d2866986f082c0c1c0a5742ed34c7a3dcb120a6d0fd6b2204966660152f8f831cc11161e8b0f15822ac15360d5b743482aec2d761edb06ed82a1c2f0e0a47194badaa417420c1d0b1c878e4133acaa9057687d3c1aa20c8cf434c5a25c7528fa905e485ca43fa2713704f6825c4133a0c1d0f268311c3db61787064685c441aa26e230fa763ea746620951064685e1c3f0e08470f6d8376c14760cfb0b4385fec652e162f05d0b56243c721f4f0bf4828141aca263cf1d4c2a2411260aed04ce83075535217c905a4824743d520ca904298325410ca17a50fa782814d6520ba10b1c878e41112daa907058ca1d8d51a9a98b448324c193a0bc90fe887934188e1edb054385e1c3e8e3297040e82e842c6616390f1c82a3595520d510fa76daa61286164ceb54de6ec7a3996a98b8e87f4410124704e354c20043f3a095906ac9b27bb5531f9d46909727bd5530e0b06548222395531f9d060c829f419b9) (ReplayFast.packedGroup 5 0xbbf10fa682334199a0917050bb8be416ea177515c08331c158e16c70f6d8376c2fb6178705238329c191a0a8d0f26825342c660cb3046978be63f5a0a6d040082a2418fedce9053f97c7c3ffe0c730bff82bcc13e60d4b0f15822ac18d60bff06fa837fc10fe09ff0f7f85bfc15fe0cff047fa0264966616b90b1c878e43f7eb2a90fbf82efc2efe167f05bf835fc12fe1e7f0bdf822843da21e890f9485aa4155270d33ac571de6102e0acd04b4a71c376f39b7904b4aefc336f3a3310fa682334199a0acd048b8285c102e09694ebc8ae04198e1edb0f1d87cc414aa08b0cebcf35e42cce082560bc735e610baa33107028349411621e3b049d834ec4e021edb06ed85f6c188e0cc70fc385dec197291790fee82ad412fa094cc8bcc21742c6a16bd0546705e746621667653c8215418aa0d9504928589419621f670473878ec12760d3b0f6d8376c2fb60cc70b3d827ec3d0e51bb05b3910cc12cdca79d198829b5c461f279c93c82f5c12bec968c93cc7e74112688790bae87d7414461623049185e4c3f260a97045b82adc3d7e525f0418825a462d6173f4fec858fc199ae8796b148ca6c17bde879862782095bd420c4ec43ce01e43ff208956fecb7fc41a6e16bf43ec87b7b00f386390fa682334199a0acd0b66b1ee56f72963904b4a9ee36f730da7058b8385d5fb20c16d3dcc2b8df771c7b98bcb82fdd4071fbb9860085a2599721eb10fd8831c43d920ad706eb85adc3fae0c370b1ba0ee444dae528c1dcc315c104af1b905d08dcd41b66087305d9831cc2e96172b06a58356c14daa3314aa48215418aa09250b1282d5c3eae607b0b2bb29246191f1b9853687eb546624b3364408caa4be3e16390f1c831cc11161e2b04558356d95520cb56e5cbcae4168e17470f6d8376c3c4e0ac704539ca145702321105ab85c4da5520ce30fab7cae6135a16ad0671830743eae6abf2ec2827b43dda429f1675772e6124a162505abb4aa43eadccb9c49cb62e50972a4b957ec8597c137eb8b8d25cc7cfc10beb8b8c25cc78fc2f3eb8b9eb14aa2e3b173171f068fabf641c3da8b9d198b44e452f60ce10b6d8276c17b60c3b0f6d8376c2fb60a3b0bc38789c2e8e0ca70f638ae057a72d4191908a9ce4106e9fd9051b69ce7d6720d8f0412829b54662c8811954b5aa3d6739fd905c78209414dae58951989e6ed0f32279f7308828143f5e5a0706776f4e62d120c930bb687db411da0ced049b87e3c1a7e0c3f0412829b54662c8811954b4a243d9e0d51065a83234155a1f6329c7624e613be0adf57ec85b7ba273d629645487e3c1a7e0c3f0412829b5466295492dc283154124a7f49338f831bc2e5e44330f67658e62cda0d37049fabf64107d863984b4b7fc50872a239068b878dc1a6e0a5f0b5f87b7c5682d62906f5b68c42f1da2398544bf0e43c92c438fe1ce40e5d8721ed705f7aefc3d873c439046b85a7c183ed629064791c74104a0bb30b958b4ab88731fad4ef8610e610021f9d51988360411d2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xbdf9059282b9c19ae09770f8f87a7d77e1c285defc87b9c2dae0b77040f87d34119a0ccd058f8247da7f20a8f638282e8452f616db041287b6c3df61fad5efc82c9415ce0cd704bb87fbc3e3e1e9f72c485a241926bdf9059282a943d4a0ae7066b825dc3fde1f1f0f4fa026496660b4f0f1c828141aa217e905bc71c17cc0a1f7d0536a8cc57bf21ee70b6b82ddc103e099f15c08200cb70a0cc70b6387b6c2fb617870fa387aec2d120c93064eaf7e41b921ee70b6b82ddc103e099f0fa48794c103abe05052abc414169e0d511071a7a242fa20c4d34917c4177bf20b2505738335c12ee1fef0f8f87a7d27020c2edf02ef7e4164a0ae7066b825dc3fde1f1f0f4f99c7c185ed58905a7798177bf2b205050282d3c185ebdf9059282b9c19ae09770ff787c7c3d3ed588d902c20943f5aa3315efc82c9415ce1ee7066b85b5c12ee0b770ff78207c3e3e1e9f04cfb2204c02a75e5195497c7c18e6088b06a582cac11560d5b0536bb684b70a8f41054385a1c3db60ddb0b6d82aec198e09fb0b13a4a243caa1f137bfc82d3de792345f0f577dfe618021689042e8324d7bf20dc90f5287b9c2dae0b77040f8267c3ca679291071826f42fa242850b3174fe77bf21ee705bb8207c3d3e099f06f0a94a37bf3cdf90bfb8243dbfb209694454737e618021689793c85904128217e10708824441a220b1104e482e9c10ce16e705f385c5c3d2e09976fec8324d466208315dbc82e858ef20de10b33825a4104a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9695efc82c9412ee1fef0f8f87a7d7052f585069282a3beb0bbdf9049297d243d5e8a850fa682334199a16cd058f8247c3f5a0a6d5198af7e43dce16d704bb82ddc3fde081f0f4f8267ddd0a5b85338f82d3c88660c2ef742ef7e4164a0ae7066b825dc3fde1f1f0f4f82e85b9d2d2a8e342ef7e4164a09770ff787c7c3d3e09695c14b0a15150b) (ReplayFast.packedGroup 0 0x17bf2fbf163428271418aa))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 14 (by decide))⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 7 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scCapC 17 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124)) (b12 : f 12 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [25, 65, 85, 86, 97, 106, 111, 113, 128, 145, 152, 174, 193, 212, 215, 249] := by
    by_contra hno
    have : (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 25 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h25, h65, h85, h86, h97, h106, h111, h113, h128, h145, h152, h174, h193, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b12 b32 b42 b43 b48 b53 b55 b56 b64 b72 b76 b87 b96 b106 b107 b124
