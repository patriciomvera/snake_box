import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565)))))) (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 1171471) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 81604190059559036492267526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198828687))))) (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 97316510998665))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 30238650327047) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119309428007063)))) (.fork (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 12550627475))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 126945623549545180858433668))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005875298439) (leaf 127550160291364786691915910)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 1417261) (leaf 33538124898317)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 95119232770189) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585067)))) (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 131404458746027)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834789) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702591025301) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633258007)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 135802102669463)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 106115288719541) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 132990990575935767857922200)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125907571875973)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 98530627489893313900199942))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 118211393151111) (leaf 1646665)) (.fork (leaf 57730333745223) (.fork (leaf 57730333745221) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 119311039013061) (.fork (leaf 128107668906181) (leaf 128107668971721)))))) (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997)))) (.fork (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 121510062301381)) (.fork (leaf 130306155323589) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 61029271330891)) (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405666967751) (leaf 113813078204559)))))) (.fork (.fork (.fork (.fork (leaf 122609439694991) (leaf 131406606491791)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 64327403610181) (.fork (leaf 64327672045637) (leaf 51132995510293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 122610110881943) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 119311441666201) (leaf 142662397308512430324252824)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 53332690051105) (.fork (leaf 53332690018337) (leaf 53332555800657))))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681061)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (leaf 128108608430249)) (.fork (leaf 128108474212521) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616))))) (.fork (.fork (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129722695761) (.fork (leaf 62129722499121) (leaf 62129454063665)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 113039213249465437307715638) (leaf 140204310323383))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816699)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 141304224768237) (leaf 139105067245805)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4292895) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4260159) (leaf 4292927)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959)))))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4596271) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456839) (leaf 4505991)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4424089) (leaf 4456857)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423))) (.fork (leaf 4555191) (.fork (leaf 4473273) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4424145))) (.fork (leaf 4456913) (.fork (leaf 4489681) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4440531) (leaf 4522451)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4538839) (leaf 4424153)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4506087))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4588009)) (.fork (leaf 4440557) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 4424193) (leaf 4489729)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267)))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 1925155) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 94569274638376)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))))) (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 98967589650476) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206)))))) (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 113263388508236) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd9046f8307c79321ddb05ed85c2c11160b0b0f3582e042fe22fa0994cc239c3b7617fa9e4cc2ef43e26171305d182d8c2efa1f8304018339c3c8a17bb0fa349c661002095b05ad87d6c2e160a8b04c5856ac16361ddb048d87a2c2e260b8105b18f06415be0d4d05768237c10ea2f609e0cc2f8c127a1f2d055c823e418b216050fb785b44160a09ed0f228769c57d31dbb0ba34cfa6180230e90620878c418e20bb10f7685bb4172208df056f8fc4417b6088b0ed582ae469d222e984c38e90459d31dbb05034d3a611f20c590b028c9a43edd30e99fa087bb42dda08df056f8fc443bb6170b04b5896a246d30c0105de87d143ede29611934831042cf61e7b0b738a82413f21ef90b6c85ae410053269841482ae43c621ef905d88a82419a208e70573876ec10f617fb0f0382f24775309890fd44aea63ec6177c99d4c7d4411a21f6f046f87d14628125a98add859ec3b761e7b0bfd8261c2dce0bc9150485c246ac21ef89954c300415f61efb1040876ec10f615bb04738201c170e2a0905e485f243df215c10b508310266533a2116e0831027a530c9d12088de243e8a1ed50fb78bf2416da176d0fb68e74415be08df0baf82bec3df616d11040876ec10f60ad9047382e1c67c22a090f7c4bf262f3a2bc90baf49f262efa090304894af2610020c011e248f9242e160b0b0465825ac17020a41053a85a3418360a1b044582a2c1b160a4b0ed58296c3b7a1f5d046f835442da227d111a482bec3df61dbb043d856ec170e3971062048d2618020bb10f18831042b7616890edd8d58442930987047c4f92610360adb0eed85a3451a217b5063a8298c12253c4984008256c3eb6170b04c58206c3d1637f09024c76ec11ce2a0897c4c5cc415bd378984008922414820b81058587a2c2e16098b0625856ac10361ddb0fad8da242e2632711c084da262eda1f6d1ce8879442ebe2081062c82b642c0a1f6e9244c3004177a2871057d87bec3b76087b0add8239c170e0d2706208e8241ada0b6d0fb682b7c2ebe0c0d10408a824189a1ef905c1898262b7208029d04cf02470212a0985de82c8c1a4608029e04c20044fe22af10b898776c2fb6170b054582c2c143637f1904882e024fe3080104ad87d6c2e16098b0ad58206c15b61ddb0f4585a343e260b810560821d42cea1f410b028298a55e3080105de8c9c410360c1b050d85c2c11160a8b05858362c14961dab0bed82e0450221f13053a8a5c42efa1f83040187a0c72e30ab9047c4a5c6177a0c03058185e8c1746080306a88330c53c208f89938c20042d1a0a8d10388290c170216750bbe4a1c673a225b09838c2bb44d012071858587a2c2e16098b040d8776c3eb60a8d0b8987c4c14860d030bbe496c610023bd1055c85e742ebe38b1053a82e0416161e8b0b858262c10361ddb0fad8d2c651a217129258c776c2e2538b18400834342d1a081b060d8286c2e16088b054582c2c3c36095b06c5876ac2e3617db05c085c4c3e261e3105d8831c4172227d1047c82e1c10f617a7121882b7c1a9a26e09218c2f8c127a1f2d0fb1827b42efa16d10bd187dba4fa30c5914f04ef4618020c410add859ec3b761e7b04c385b9c5da139d186b682db42eda0adf13408237a5da3080117a882e0416161e8b0b858262c10361ddb0fad85c4c702228d18b4682a3418ea0a430bbe4bd4610020bbd11488fe4411f20c590f418200c3f060d230baf829d42d1a081b060d8286c2e16088b054582a6c12b60d8b0ed58366c2fb615ed0bbe8a7843e26090305a0878727f230bbd061c8330c10060c03059185d7c14ea168d040d8286c2e160a8b0465825ac12b617db0b4485df42e260c4304328ca461972169e9148c27e43df20c591b0882ec47622179d0baf8824614ea168c9f88c5c4c3e261f6305d185df276230bbd040d8286c2e160a8b04ad85f6c2e2617310b5c82b7c10061f63060185df26c230b910bce85d7c14ea168d060d8222c1b161dab14f0490462c4638118bce85d7a50230c01057d87bec3b76087b0add82e1c18822be1855c87be267c30c010b9882ae417620c41057d8e7863b7615ba94f0c5b042fe20c1f066c87dbc3e8a16049370c3004130e0b870edd821ec2b761efb0620824c418e20bb1057682e4411be2f618fae877326ec30bc3041185df276c308290fa885f041762080916b0c34c43f513561861c832e43b4a169e94b0c30041052098705c385e1c3b76087b053d856ec140e1efb06038e904179217c90620820243ea220618fd48fe8610320bb097d0c316419b227a18b128307a77431fc905998317414ba09bc9ed0c20043c22091118808231472420b8105858322c3d16170b05458262c11561ddb0be587d6c464227210fb68248c514317130f898bc8416060b789790c5df42c860d789390c7f24166609b30ad982aa246431fc90bdf85d7c1551352185de87a0c3fb139218400832d4156a1e5f061f8d0046c82170b040d4e886180220210be48201c180e087b053d87bec164e0a7104e08593240430c010f608770414e22cc10b264ef0610520a71063882b442c621fa896e0c300475820bc904038301c10f60a7b0f7d82c9c18e20aa105264eb06180208a10f5088b0618e20a4d1660c7bec6983087b06934930618020afb0bfd831c411420bc89fa0c56ec3f761dbb043d82bec2ff61e0711a0c2f242f9208290538831c42ed208190fd44c5062eda0c630f894f9063dda1f750b264d9063eda092306464e9061802082905c385e1c10f60a7b0f7d8301c179217c9045082624176217690fd44de06180215bb062385d1c18820bf90edc878c41489358185de85fec3ff61dbb0bdd8239c16f60803057a85f024d030c010414831c414e2093105988b20611a20ad11240c31043f521fbb1840c21ec3c0d208185de82bec3df61dbb043d8239c170e09f9047c8330c164608029a80c3004105216910f4882ec2620308010fe4876bc2f5e166f05c082aa419163201854585f2a44031fc90fb7857bc15513401840087f2416161dcb05c082cfc1551) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d7906824e0b611160d5a9416c3004177a0ab9065c831042d3e167b0f3d85b9c10060c03121a89d14648935cd862c8cde418c6369504458332c1ad60c1b04ed82f6c2c7639449566c8034599a16b9055c8bf52599b3d8d0b6887d4419a2274d057d876ec18022f4d8add82ae41881274d8600820a417c6093d0b4282ae42d720cb9062085a7c2b761fbb0edd821ec130e1da705f38781c13f217230fd48300c1a6224351922831c42e160d5b04f68776c1476088b0f9685c4c126609db062187b8a7b1b310d18c682ec42d7208450698893d2631b082905de85ccc15f616fb0f7d876ec2f76087b050387c1c11ce0d1705bd8251c170e09f906618200c2d060c830be082a14110a16c90404857543d2a1fa90539821147269290d86418200a621b0c0105de82f8c157216b90620856ec3b760afb04c38791c17ce0bb104fc85c8c108a0c830442480361802082905de82f8c3daa0ab90b5c832e42d3e2fd512da834c4108a24f50620856ec3f761dbb043d8261c3c8e0be70f03827e42e461fa906418334452c924f58fa88ded45aea09f904c38361c170e1dbb0bdd821ec140e0b7b0b8385e9c5fc92d7585de8c9d43b760d7b05838791c3b4e088517f28320c3c0e0803043d82b9a64eb082905de8281c11ce1fa9040185a542d0617051db08351c10f6177a9bdac20a415f616fb0edd85eec140e094716dac7ea42d2a170492dac300410520bbd0b998a4d418821f5105d882bec2df61efb0edd85eec10f60a070f838239c1a2e0b7b04a382e1c100609f90b418320c2f820a850b64820242baa1e950fd4829cc726b163d050c4a4d617c615bb0edd82bec130e0be705d8827e42e4616d106018237c486a170b101a490d612d6095b05d28c0d613a6177c901ac216c7fab1f5d0ede4bf5618020bbd056c85b6457ab0c41040188f562cf61e7b0b734b7562c4629d50fa28bc543edd29d59f7285c2c16161e1b044d8256c5e2a1f6f15ca823e4130e0b870edd821ec2b760a07062385d1c3df617a705fc8855417621e451dac82e4416c60ad10b898d55611be0bdb06318222c3b560d0490aac20041802082905f1824f42ba21e310b98834c418820adf0fd4829042ea20b810538857d413da1f4d18328253416c615ac95cac316466f217a3063185df411be1f831b4a8222c17b617130fb18be245529369584008292c3b562464954ac2ef416c61f63183282b7c3df20aed0f41831c410062095857d876ec11cd2f1593328dc561802082905f1824f411f2098706c382e1c3b7617bb043d856ec3ef60a070ba382dec2e0e1efb0bd38bf9418821e3105d8831c462ca0cd10b6887ea413da09890bd6856825fcb0c01041482f8c127a1f511db082ec414e21dc10b98834c413da1fa9061685a5415d13ee58600820a4189615ab0eed85c4c3e260b630ad18e9944cca08f904c38361c170e1dbb0bdd821ec2b760a070ba38251c3df631650f18834c418821fa919d48a5962d2a0a8498b2c20a417620d45066882d543f512665862c8f29274cb08010fb78c50411be3065047c8316448cb16051d92828043ca130658600820a42e66098706c3876ec2f7615bb05038311c2e8e0d170b8382fe42c8a1e4505aa857542eaa1e310fd4829cc18821751040488a9613ba0ae89e52c3364614a0c1e9a52c7d7414c524a58f2988292714b177d1452c5c2c12b530a584a9882961a661e251792c58ec11161e6a9392c7e0c2ef93b2584008f4a42c822325840082e0411c23525858585c2c17153925862c82b643ede21258b028781418c61e509b12cdb143b8617c3061185df412b6170b0625856ac2cd63825901287be4604b22e910c24809615723fc5840082ef4430a304504fc831642d7208030b6c827643ede0c1f0fa2858143c0a0c630b1282d043ca136c585de8cf646af21f6f0fa288214430a09f9047c8330c1872304504018300c133a32451ba2c256c4e8b0d5b0b858222c10361ddb051d8332c1ad609db1ca2c5c4c100216851ab0824cc18861ee30b44857d418420a8c9922cd6142efa096b0b858776c147638458b898a116188609329822c3004105208e7057385b9c3b76087b0f3d82bec2ff61e070b3d892126b0b0c030bbe832e42d3e09d305d2486161802082904c382e1c2f0e1dbb043d829ec2b760a070f7d8301c490b0c4105e485f243d8226789042c3004177a0c5919bc85e8c18c608df147c8afe4187216b904018576413b20c41060f856ec7e821dbb057685fec15be0bc90be485c2415e237f90bbe87d8c2e261ddb065c85c2c2d3e096b0ed24dfe612b6170b0b358589257f3080105de8abe410061f830bbe8256c2e160c4b0ad5858143ca20a010b2082a744fe13af984c387be255f30c0105de857643d060c410f7c856ec71f31dbb04c34a3e6180208e70b73876ec3cf617fb0b3d85f242b820c4099bcc78143e263d798ed58222c17b535798bfc8a58474f139798f898a5e612060d3298bcc25ac42f3170b051d4f9e63ea20bb10422822124cf3080910304e9e617c6253904fc823e42d720cb90b4f892e4179217c90b8482bc46ac2096b06b585c2c11160d2b0b35828ec1ab62eb90edd82f9c2e460c030bbe82a7413a60932975cc3004177a15bb04738310410060a4105048300c2eb227a0925cc3004177a17fb0ffd8201c3b7617bb043d856ec140e08e705bd87bec188208030b418ed824a730c0105de82b642db20cd906208307c2b76167b0edd879ec2ff616e70be48200c15e21f8317d0859ac3cd6170b04458256c2c76099d06998794c2ef933d9841482ef43f8222e91aac8b5643e8a1f6f055c878c411f21ef905d885b6419a20b051dac876ec2ff60bc904c487ea42c0e1e070bdd821ec3e8e0ae70f2289d662e8608029dacc20a4140e174711acc7ea416aa0a4496acc78c442b135598f7d821ec100e29598fc482f2262b3170b04b548566177a0c7105d882e444e320ab9047c87be418b21e8311cc87dbc2c0a1dab044582f6c3e26171318a085e8c11be177d057687d8c15bd2399840085b44160a) (ReplayFast.packedGroup 6 0xc01041482ef473a237131dc98f94c1af2167904a0831647e661f7d04e1886cc18e20a711ec1856ec3f761dbb043d8289c3c4e1e070626827043dea0ad116b0486ce10021eed0b768237c15be361306108d2cc3b4a0bb90b4f4b2ce2e161dda9a59c25ac1ad6170b04458776c1ab63f109f99c2004177a37530f7685bb411be0adf1b09820842c423dd30fb785e74608a08030600880cc18820cf5161985f2454670af11919c2824183e3c338b4e895b2586717fb0ffd876ec2f760a0705bd8ed82406715bb05dd876ec2f7617fb0f4387ee467a708490bce82f227ba7314115f1829643cb21ddb05ed87f6c2e16088b0b458226c1536095b0fa58366c13d6177d0ff8827543ec60bad0ad685cf4167a0ccd17a9c57b4143937538414831c414e23d8305c887eec10f61e07069887ea415a20cd1046f8854e57c61f6e9f29c22ac1556170b05458256c2fb617130f898fe4c2efa0ba30bd18237c3ede30538f768814e2da20a709fc9c7d8c15be37938b7689e4e2e620c709dc9c2ef419862c93154987a0c10052d9384008346413aa0aeb0f7585c2c15160b0b0555835e44d27086106b082e0255270bbd16498200c190630929649c5b9c608a1e7b0fc6859ec7b05309385de8200c2d060a8311f14dc4e18021fc10650831c43dda16ed046f82b7c6c261679045582aac2e160a8b04ad85f6c7e21361384008e04c7e22095b0fad85c2c131608ab0f4589f8a4827094105c04e04e10021ddb0bed85c2c15160b0b055589f8e1702094106bc4af8e18c6242d18a048f8e105227630add82eec3f761dbb0bdd821ec2ff616c70f438781c3f722f630fc6831c414e20d310fd485da415a20cd106748237c3ede0aa51bd14bd8e10920bc89bb1c29646149276386008f60c18821eed0fc68237c70c61dbb05038f98c3ede0c631d318cde27cc73b610bbd8f9e410f60d469d31ca8b414b20c1f050485f242f821ffb0bdd82dea70c717fb0f2385f247cf20a090fb78de8e183e0c63052c8cde257470bbd05f18200c3e462da38473876ec17cd25a3860082ef4610626230fbc8330c54122081047385b9c73a21dbb0f3d859ec6e461f450fb782ae418821f5105d8834c4108a2f9c9b91cf60c3dda1f8d046f8f88c17461f130fed85a2c13d60ab904ea8c1141a32098e9f11c2ae44306304504c74988e71062c229d11c5c2c10b52a238b8585a2c12b61fdb1f884b08e64860c5915a18263c458639d11ce18307c2d720ab917ea87dbc66f20c63046f87bb47b063f4112e1c3274614939c385de8336413b21f6f19bc8318c11be16b90f768200c47aa3d829161c3004177a0afb1954876ec193a15bb04738c294183e2f4384ec87b644e8708030adc8310256870d1905ce8275415d616eb0f7585c2c11160a8b0ed5878ec1a662643121a8ca424c8724a504818a80c183d32439040827e473a209870edd856ec7b061eed046f897f4131e0d1910c18275417462b8384f587c4c2d161fda9ec1c300418e20a7106508310453071f51151687dba43070d1905ce8275415d61eeb04f585c2c1516168b04ad878ec3fb624839c2285df271070c011b81820a261070c0104148770c780637038fa287dbc157216b917ea8820413f2098706c3876ec2f7615bb05038251c18821f5105d8834c4108a2db49501c781419b21f6e9101c7b6418813c03865c82ae42d3e37fd04c783464600709d505758fff62e16095b1bb04dff6104624350b858312c2b56166b0bce8ff125bfb0c410ba887ea24bfb179d18124e7f62ebe1f6d17d68263c1a320d9d191e8f3f24dfb170b1d7ec2bac13a92afd863082d84170122fd84aa87ea279fb373d0b118b87410021f6f1e3e823e418b233790bd18318c13aa0aeb0b7587bac13d6170b044582a2c2d16095b0525876ac14361fdb0bbe858142e260a430f28859043e82088c9e3ec300417c6093d04c382e1c3b76087b0add8311c2e8e1efb0bd382fe4697a1e310b988f2b418820a411516829c413da1f4d04ea82bac2dd6170b04458256c14961dab0bbe879442f460d049a5ec791416c638bd8b8987f6c13aa168b04f54fcf63f520d311dac4dcf610020c39065c85a7c13aa0aeb0f7585c2c15160b0b04b587b2c14361da5064482e0416c20ac906608588c2d19323d85de87d143ede1623170e830e4157216b9065c8bf542d3e299d052087d4461ba0afb0b7d87bec3b7617bb043d8239c16f6094705c38200c13f20c03064185a0c150a17c1064a82bc4486a0c1f0b85834ac2cd617590b124c37610520bbd05f1824f417620a710b98834c4108a2f9d0edd8281c3e4e08e70fd485d34100616950b828251c1a8e0b470bdd821ec3cf60d8705d385dec2d4e09f904f68320c2d0617c1047482cb25f3b082905de8261c3c8e09f9044285c1419061695040187ea4733b308105734a6761802082905de82f8c127a310d062085b4419a215bb0fdd859ec3b76087b0f3d82bec3b4e1e070b7387ea410060d310601831c4486a09ed0b8587cb410b60a3b0ade824cc13a6083d0bbe8e0b42f352e1d94f68e8744cca08f89d0ec300410520be3049e8261c170e1dbb043d856ec3ef60a070ba387bec2f4e0c410f1882ec418e231650b688334413da1fa90bd6829242b4129ed841482f8c127a0ad90fa8823e4130e0d8705c3876ec2f76087b050382dec128e1efb0bd382ec414e217310698827b43f5216950542828b42f820af10b048307c4adb095304928bc941a65316d8445858ea42db0bbd0401882544cd9366d8edd82bea4cdb082905de8200c5faa0ce70573878c42f76087b05d887d1c3c0e0cd1058288d625f5b0d491b12832745baa0c390b118ab343ede1f451ae685ae4505a2a2d12568dd14177a177d1e5682ec415f61dbb04738c91410053cad8ae885cc44e5a0ade9256c2ef4180608030473876ec130e0be71e16827e24e5b1f6304fa85c4c3bb60bdb0bed85c2c11160a8b0f0d8226c3b560a1b0ad687c34129a08cd066683412545b0b9104688d55467513c2d85f18300c2e45342d8eed87c4a485b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa915b3c27c4159133679ed3820a4127a1dbd04de832743bba38671d33876ec7ccf0b670aee8226411d217c89d33c30042b761fa70533831043bda1f890b0682c7270cf0c010bfd8301c3b760a7b0add85e1c164e0c410f7c82684149923a793938f69e10b60a5b0b2d85c2c1516168b04ad82cec3c761fdb1b53c2ccc2d3a37610f8985c4c454f0d330499879cc13e61db29253c20043d3a0ac90664857c43e120b809793c251c2f760d869393c30044df61dbd04de8793c193a1ddd0bee8931c19fe1e8d05368269c2b4e17bb043d82eec10ce1e670620877b43f120b1c9613c25bc6ab62427842d85c2c12b63f5b1dc34809e15161eca9fe3c216c2cb6170b0b458256c16761fdb1bb08af6a7b8f1dc51ddd829c419fe1efb1b9d85f7410f609bd05c38216c2cb6170b0b458256c16761fdb15ed8770c57c124c784de877742fba0cff0ffa829b4149a245b0f5349d1e127a0c9913dd85774140e1dbb05b34b51e170e1ef89aa3cb70472752547865382a9c3b7617bb050385bec4f761ec505384991e181217c89d23c33242bd215bc9923c23d43db216090be04b11e180209f90f7c87b643d720c409823c2aa42f220b809fc3c76846d0d2f8786008284417c20c409dc3c296c2cb60a8b0b4582aac3fb628a09ac3c2c0c2ef925878f4e8e61e19ba1dbc94c3c24f41a5a3c5b0aee4fa1e11ba2e878fee876ca6d0f0c010fe4824441a221de106088793c12de0c41068c856ec17761dbb0bdd8321c3c8e0ca70fa38cbec17de25fb137d876c413623aab0b748f01c7eb6095b05ad85c2c15160aeb0be582aa4162a09d506ca82512780f28070b85822ac1af20c390f224a01e10020b0b04ad82cec57b617db054582aac16f20d790b2c8796417020b390bbe497ee10b6165b0b8585a2c12b60b3b0fed8dbee7eb62bda937dc34b42eba2afb8f4e876f265f716d10ae282214190a0c95041c493ee1ada0b6d0bb687db419fe0d7f043f8a9ec3d8a3bba9dbdc2aa42de20ac899bdc3004140e16070f03876ec2f76087b06538269c3f76353b173dc31041262267b8606879b274f71edd0ed94a9ee18020d110ef08304418820bbb0bdd87a1c3e8e1ec50b9887914128a1e550fdc49eee7d7608289dddc20a46d7609310606879b43d4e09a70edd85eec15f6160713408faee3e320c990fd44daee180208291b9d89a043e320c991d5587ea4140e1e070edd821ec194e1fbb04968bcee11ea0c409b9dc300415f616fb0edd85eec2b760aa706208d4ee11ea08d104964e4ee18023f411d108310242770ad904fc4f8ee3b8a096e971dc23743ee5363b85998238c15c62a3b8bbe876cc16b63c3b854587cea58771fc90f0c824641551383b8ee585f2c1056170b05458262c6fb71ddb05ad822ec57b70b330f8985c4c2f4608631aedc5df42ec61db29cedc785414b209d5057587bac2e160a8b04ad82aac7eb61678996dc34cc45b73e5b0bed4f36e1a161f34966dca29415d534db8bee82aa249b7170b044587aac3b561df90b024fd6e3f8623f297adc222c2e35375b842d8316c2e16088b0f0d85c6c1a9a0bcc96adce88c12b5355b8b4e876f24ab7085b15118596a52b70a9505744c56e14b609331f2dc2a2c3c752e5b8fed8d96e2d16165a932dc78ec74b70a8b052d4a96e2bda0c1c992dc59e414420b789e2dc5a5419092c5b8ee2827e268b7164d122dc76ec3c4d385b8fe482ccc195215e50ef282f942fca0cd70b6b835dc2eee09cf0ee78797c12be15df05ef85f7c2c523df311658770c5f961daf04628aa6e6a560c0105de88c6c179217fb0ffd876ec2f7615bb047382dec1882080314c187a0c2d062a330be048c6e1802082905de85c244cd634eb0be482bc47d561dbb057d8791c64660c4105dd87eec2cf617bb043d879ec3e8e1e070b738200c18060c830f418bd8c2d3e1ec51fa087bb42dda08df056f8d2cc3b4a2f4b069c820642b6239730fd487dbc3ed20a849d75c2c2c3d16170b04c58776c3eb63f109a75c300410520bbd0bfd87fec100e1dbb0bdd821ec2b760a07047382dec3df60c4104018a60c3d0616830be08caac10121f6f0fd4857147f41266b8600820a4177a0d6d0bb68237c4b5617fb0ffd8bcac3b7617bb040c856ec140e08e705bd8eaac18821fa90401823d410121e830be0496ae2f923eab0edd82bec3d8a39d09f55c3004105215bb05038adca75570c011640820a265570c0105de856ec11ce0c410401833d4141215c1060f8e98c5be52f2b860085fec100e1dbb043d856ec3df60c4114c185ec26a571e310f62898ac1b1a1f891095c2f242b4217fb0edd87dea4c570c0105de8930418e21dbb0f7d8239c10f6080304038349c2d060bc90f50821325f970c0104148771465522a09047382b9c608a1dbb043d85e042ff624c10f0388da417921eed0f188262411be0bb11e6587ea2459734cb12a54f32e17220cd110a94d32e52b217fb0edd87dec3c621f890b06856825e970d390bbe8e5cc3d8a095b0fb785c2c62ca1ddb05b185c4a4a970c0105de87b14604a30450f7c8200c3b5e0c0304628a22c18820a411d10833d41ada1eed0b768237c15be1e231a598a62c2d3e33d30403821ec3df6398b0fb78318c66f20c591d314e62e2fb22c3294c5c200465161da5121a85c2c171608ab06bc8308419c1328b8400834e41272177d05c087d6c7117098b0f454a22e100208290add87eec7e821dbb043d835b43dda16ed0bfd8781c11be0adf05e485f242e120af119e985a7c3c4634b30ed2834e41272177d04ad87d6c1712170b04c587ea42cd61e8b060482e04183e09590b1249fce18123763060f4afce18120a09124048fce1446177c9ef9c30e46be52df38b4e8c2926be71ec512d1876bc118a1e231579487ce10520bc90be48362410121fa89d79c5fec17912af396c98263c5ce60afb0f7d876ec10f615bb05038201c2f3a0c01041482f242f9216a115b9c31041012237385c487ea27ae70d791209859e26ae70ba518bc824ca72e70c6318a08cde43bb61e591c524b9ce1002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d9e95dfc768c56be1f1291dfc357c2e7e093f1838858fa4b7f1e19048c834646802170b05c58206c11c2088c935fc2ccc3bb630bf0b8582b7416761db2965fcb0ec2b7934bf8f71876cc13b628bf844585cea617f1ddb0fed85c2c2d161dcb0b2d8b0ec3b792b3f8b6e890da667f0add0fd1876f45cb609129a9fc5cc4177d253f85ee8202c3c860bac989fc7b54587623df0b894b8fe1ada176d0fd8831c42da20cdf13dd488fe2e160aca9e1fc20043f920a91041b82e5c3eba0d1919af876f27fbf1fc905998579417ca17e50b148c20c4c4523df96598772a7bbf3a230ade4b77e2b7a1dbd0bee8f27a73bf0cd10fd44a77e3de60a7298efc300415f61efb0edd821ec2b760b871ecf4ab7e177a2fd50401827e459bf38f904734d37e10b61ddb04de832b4162530df859982c4c19c61f630ed98f27c2efa2b5f8b0187dca66bf085b062d85c2c1116095b0b8d85df417460bcc98afc300415f20ad90620856ec17761dbb0bdd82bec3e8e0bb1162fc2c141489345f84fc87be42d722fd4942fcdd8412b6170b042d8d56a5f3f0bcd17ad8316a4f3f0d11051f4ee7e6ec20b9d19cfc256c74461dbc9ecfc84ec18812d9f8620857641005259f8688827da733f27bb05d84a67e1a221e110fc74867e2dca1f650f474ba7e1666085b0b2d85c2c2d160b3b0fed898ba793f1fc9059982b742dba39369c4fc2aa42f960a8b05ad8dd827e3f1fc90b6e82b3415520be90f564ac7e2f860c230bbe8256c1ab60b5b0b858222c1516085b0eed8326c3e762a1f067185f8c7ddd2a1f859982c4c3f461db305ee826f4159a15bd058687ab2603f0c850aea825127fdf0d730ed94bfbe10fe1eed11a749fbe166609bd0bee832b4179a0b1b0f8d85c2c2d161dcb059d85aec4f9e1db29f77c2ccc1846177d04ad82d6c2e160a8b058d87cec3b660add0ede85c34137a0cad0ae6483be3f920b330ee582cec3b660add04de85f74195a0aa90ae6879a43e361f730b4585aea62df0cb90f2a87be4659e16449b37c20043f920bdd0ade826f4175a0b0d0b6e8210c15520a550ff485c8417e9206f8fd082e027f5f0b330fb18338c2fc6177d0ed98780c15ba17cc9ed7c200416660b8b04a582c6c2d6216e10b108f2bc137a0add0b66876cc135a173b04458326a795f1fc9059985f74195a0aa90be5820ac1516098b05ad822ec2efa1db30f0182b742b99232f8fe482ccc545e0bdd0bee82aa43b96082b0b858262c3bb608bb1317c2c4c3f461db29517c26f4139a16cd0589876b4471e1dda9217c2cec3e76170b05458252c191630570b584df3e2e2a1e0493e7c7f241552374f0f8a8973c3b793dcf866e82aa25b9f1da31ae7c354c3ee525cf8bf1830cc3ee529cf840087f243ba217d118234bb3e16660ce30b56876cc3dba09bc9967ce3e42e8d22cf859985c4c3e261f630671888da719f0829044c85da42f9120cf8fe4876f45e9f166905644dd3e3f920b330ee582cec74f60aa891a7cfe1c5c6e0b911dc7858d4749e1e4f068c85b4477760bef067f8ff1c6c1d3a4f8b72825bc3c46244f1c4b4f13e17c61e2705f38da5a489f2c3b0ee585f2c105616d10b8582a2c131637db05f74ee3e6a1e1e4f0bce8b63a471f170b044d4f63e46e60bc896c7c2a6411a20ad11347876ec2ff60bc91b4782e247555368f8f62893024d1f0c010414856ec140e0c410fd4858c413120bc90403821ec3df61ec506384fc3e14721da49787c2c2c19161e8b0b8582a2c13161ddb0f9d87d6c57b5350f868c8903c601e3fc710874c43e2e162c0e9087c9eec66f60cff1b07c7a74766d260f9ddd833fa741f094b05a585c2c2d16165b1607c7a744b0e200e9207cb5dc7aee3ff71807c5b4417dd200f90fb876f27fef1fc905688f1dc5dee096f12fd8fd6c4b0e095b05ad85c2c15160acb0be58929c155121f7846e8fbde486e15bc977bcebdc12de0ad11e3b4ebde166628070b85822ac15d61ddb05bc835e43e26171305818590c10c60c050bbe8275416b617f31a4b4cdde3c4e39e106204f5de3d3a2f9696bbc5b4415a20bef1e3b825bc7c6e0b0b064587a2c2e160a8b04c58776c3e761f5b1b7d4f1de3b8a3bbb1ddb833fa48ef0c010f138349c3b76087b0add8281c3df63bc106204eede18021fc9041487a74766e085b062d8596c2e16088b0b458772c12b60b3b051587f6c57b61dc3179b82aa42dd21fa91d558281c3b760afb04c3831c419421ef8979bc3374162a273784f882da2766f1fc905998961c3b7a15bd046e8d4de2fba0bdd1c9bc2aa43b66082b04c5822ea7c6f269304004b8de5c2e38171f4b87b14586d2a3785548c8de64020b5a911bc5df43b461db2961bcb35c77ae1e4e921bc7f2416661dcb059d880de5d0e0aa89febc20042f421e6105c049f5e77520c409debc300411620a99053885bec6e7617bb0fe085e04128e0aa70bb3834b4530e175d05f78df9c4bf60a5b0f7082a2c3f152cd7840087f24127a1e9d17cb8d15c10b6170b0ee58a95c14e216fb1b9d85eec3f820947055385d9c17020d2d14c3835842eba15dd05f7825bc10d23dc705544a95e4e8e27bb06968281c3b760ca69a2bc9bec652e385786538b3a44f75305784008598417420b8097cbc7f2416660b0b064585c2c1516085b0be587cec4b0e1dbd0ade8a65e7d0e0aa898cbc5c6411321fa89f4bc58d43c6a26969b4bc7c8c2c9926979c4b8793c7b4e3297937d82a9c2f7616fb05384d25e15161f3b0ed94e25e166616e50572825bc113e169d0f118254c1a660a3b0f1d85c2c15160b3b052d85f6c3b7a15bd0b898845e11ba3e1785f9876ca5c2f2c3b0ee585f2c1056170b05458262c3bb60a3b05ad822ec6d4d381792a3824b41a5a08f50bae88e9c57cd37e7937d876f453ce1e4e95f3c939c3c9e2de70b728b09a5bcf2ee71a738fb9c3b7a29e7864e88b9c3b762ae69f73c909c7c752ee78bc688b9c3b763da71573c26f43bba3a669173c20a4127a17fb1f334d39e66ce2c269273c7f244df61e9d042d8296c2e160a8b0ee587b2c76cf) (ReplayFast.packedGroup 6 0xae1056459e46102215e106205ee463de21624adc8c300418221de106205ce46fb221e5f059f9a044bdc17d918fe482ccca3220c5d0f2e834bc7742459192ad8316cf142088b0f0185c6c2b99519185999b2443f2e09cf0f3e9508410b60a5b2eb085c2c15161f330ee5825ac10761e3b2e0882e7418a67c918ae9878cab92316510be65b2463f920b332f88857943bca0cd72c485e24614361f0cac48c2754bfc209eb0b8585a2c12b61fdb1bb087c4abe2308010fe482cccdc224e612a108216c18b60a5b3c508956cbac2170b044582a2c3c061603051187ccc15ba0b0b0ee58292c2e361ecb33908ba7c155217cd0b8a9d5042ca2164112535b84610021fc90f8882a44a4225ee0a308c2ccc11360b3b0ed98338c17ba1daca908de284bac217bd056e8cd7ab82308010fe482664173209cf069782aa42f2a08890ed25a04618b65d61044582b742e365e20a008dd8847eb62b82aff0c2bac10b676211dd095082afc30b33064982a4c136615b30f9b8243cc5c173e186ce87d74bdc217b53ef0c316cc3c20c1cb6f0c3004177a16c504fc87be42d720ab916cf567863d3a09f112c38587418b661e184458366a83c33e3712535fb86140e1fa8af70c7d7455f56ee18bca93b86111217a4bb70c5eec14f615c705639ab82f5c308c704e39ab863f8a1664a570c30042c2217e1062058b863f920b9d0f19828ec3c76170b05458772c14b615bd0ede963862fba16dd0554523863eba5a60b870c5b941ade1e230f8988b6c2c655f618add87eec3b76087b0bfd8781c67a67b6198cb820a2b6c30b3304ad82d6c2e160a8b0eed87cecb2417d619cbf82ccabac3796105995b58611360b3b22e087ab2aac3165904ac822528ac31e1504ea5e58610b6165b0b8585a2c16761fdb2c9058586138e0d64a0b0c5b6410057e618f08835babcc309390b1c859529cc356613c5095082acc30c2312ad950828cc330253d30caf8468bd5a61840082ccc97420d810fcb826dc139e0d2f065782404a842085b062d8596c2e16088b0b4582a6c16761f4b06cd82aec3fb60b130671876cc18a6169d0fb987c541a2a1ff10af685872d74320ff06b252e86fb427120b9d0c5b943c4617aeb1d0c2e5c2dca1656bed0c2ccce3420c93054991682eb431dd90504972842f9145a19aad8296c15161e3b0b4e878cae343082320d09e2846ab541a18400832d413ae08f70f2f82cfcbc420b1b0b8d85c2c11160c5b05ed826f43b7a0b1305ee830ccf3015ca184038b0cc9943087b0f7d5d2862d6e0b110bdb592862e4e1e7b0fc35e28610b6165b0b8585a2c12b61fdb34905828616661ddb05ed85c2c11160b3b055d87dcc3b656721b990857342e36088b062d8ee848381732185998793469be61c10b858316c2cb60b3b044585a2c15761fdb0fb9964868b820b12b490c5df43ec60b12b890c7c4c3fb6168b0b2d8d56afc43090f13905788610020cb50b5a85732ec431fc90599857943bca09d4bd10c345c14e55a2185a98345412494a21840087f243e220a9105e650886177a08e704f38200c141a15c2ba10c2094194954218b4e9ef02c843782106c3510862d8a7ac0bc10c5eec3d8d582186ba82d64110548218ee595f04c041502198228a822c0430b330ee5820ac2e16098b0eed822eccb8157c18b8587e8c685947c186a985df2f78315bd05ee8b77ad7830b3321e0876cc7e2263c1965982cea87830b3304ad82d6c2e160a8b0eed87ceccb83171322e0c338c3b6579c1840082de42cf20a2138e0c5d84170151c19f1b82de2c3832b1f20e0d350419c60b331bb082d6c15161f3b0ed982b7450bd7ac1865c87be2b58308290b998285462de1e9ea960c3004177a0ab90b5c831041006175104738d9b4176164c18ae3835928983090b05395e3061a220c2eac60c76ec3f4e0a671b7f5c3063c620c40a860c7bec9802087b0b5c8b51abe8327bb066882ec29e830c010414833443f520a070b038781c3b7617bb043d8261c3e8e1fbb062082ae458be0af8a6a0d46046ec17541840087f2416660ce30fb185f8cf082085b062d8596c2e16088b0b4582c2c3b96162b04ad82cec2e360abb05a587f6c2efa1db31fd782b743f2229cf06288aefc170216b105548f2bc3eaa0c210ff45e10616664b810bbe8780c2c0679810b858252c16361ddb380082b742dba3c9f0ed985f441562242f0fc88f6ba9703095b06ad82d6c2e16088b0545878ac3fd60c9b0be587cece60233ff17ff5e60616660b3b1077876cc15ba27eea8c0c256c1ab60b5b0b858222c15161ddb0f1587fac193617cb0f9d82c4c10020b330fd1876cc17ba366f04de8fc7c10865500a640c7d4418817481b0808c14aa903085b3380876f289033d771f1b8909ab1030c0105de8f9042c9a0a4d0401823d43c1a0c40af80c76ec14cd6f018f3185b6413f22f270f8259c0616660adb0eed82c4c14065900a580c2834100573018fe485f445d9e0aa8a180c2ef410062adf2e008239a9a031dad0f56954061a420bf4b280c308c2f86177cbc80c5eec154d590186b98298ad2030bdd0ade876f42fba374eb080c7bec980231df043d856e45a8d4e0185de8281c3c0e307f0edd821ec130e0ae704fc87be42db22608b100c5b44733d420185038c1fcb8031dbb055c8ebe298030bbd057d87bec3b76087b047382e1c4dfe0802a400c5d5414e570019a6f82c4c2b9a1f630f0185df25fff0b3304de82b743b660ce31b374cffe12960b1b042d82ac418a2232f0fb185f8c795d31ff8ade82f742fba38fe977fc996c2b7936ff8ef682c724dff16d904fc4ebfe16661e1b044d82cec129a1db30671876b249ff297905314e3fe3bb630bf0b858dd3a41ff1dbb04e34fdfe3b9617cb041585c2c1516098b0eed82d6c1176376111674d5fe6ec20d3292bfc23743b79397f85ee876ca52ff0ae3062a85e1242ff08290b688334412fe0cdf0fd44e9fe11fe16df0b3f82efc78ff27bb18294b1fe3dda0a709a3fc76fc3f7e1f5f143fc9eec60e1307f86008281c3c0e1dbb043d8261c3f76)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16430bbe506a611561ddb2f54c35e42c861712a754cb0ec627e1dcb0b219f7228d5372890ed95eaa610021ddb0bed85c2c15160b0b0ee582aac143623213ce0835e41a860b392a948d90289530c5b27f88596ab153088b0b6d8298a91530ae73844821ec3c0e7b60a054c7f2416660d730bb987c4c3fb638ff0b45827ac2cb6788904ea5aca6bb121fc8a594c76cc17e616bca994c5cb4f20216faa194c30a4122a0bc530045b4a62d1a0a8d0f90954a615820b80b294de8241001452985818298af2531fc90599876cc486e0bf30ff9835a471794129859d9f8a63f920b330ede856f490521db322148dd3a8c530adb0eed828ec49fe1f12a514c2ccc2ebe2321189f8772c1056170b04c58776c147608bb115387c4a885317e904b994624d0533e5b0699520a616660bf30af985c4c45b60932bfe4c7f8417615fc985f18334c11461782bbe4c28ec1a6557c99e19829dacf933987055451f2615da16d1043856f263fc22fe4b5e4c206c1436170b05458dd3c14b61dbcbee4c5c2c11560d78b6e4c5c2c16163fd6bae4c2c0c3b460b79374485c2c115559c9840082ccc1ae66ec90f4c832bc16f21db33944822aadd930b333964835e4115616ab0b8585a2c1676093b3fc4876cae59308010fe482ccc2c86098531a482de411560cab0b858222c3b96172b0f558786c11361edb059d876ac2db61ee30ed987ef4d69227210bca85fa43bd208b90f9095122d6931fc90b6e825a4c5120a62b1a4c7f2416660b0338248324c15265a4930a48f73c10021dcb0be585c2c15160adb064591922c29308010bca822e42e561f2b0b858222c15b61f0b2324c2e042cb234a4ad24c20043f921f210490911242fd26ff10b858786c11361edb0f7195126135a0acd04a6511263f925e6104758222c17963dceb824ca8ec16655049854582d6ac0930cc92228856f2ff130c930549858cadf1317c905389de2699420806abc4c30047e820c71057d87bec3b76087b05038201cc7130bc910f99f6262f120c40aec4c5fa410796d8984008776c2fb6170b05458256c1556177d0f4c82de293130939054487e92a3130b330f7585f6c13aa0b730f895ba261666095b059d876ccec4240110f7582c0c15160aab05bc5ca262e160b3aa944c2444187d628985bc8581415561df9054587a142fb61712aa44c7f1412c96489852c878543c4978898bf4856f2b11361e10f0e5a226180a0a62a444c5e542f4970898600820a411ce0ae70b73876ec10f61e7b0bfd8781c2cf617c905e482e243f127d090fd45cc26730e2720a984c300457e60828a184c7dd410057d09840483102ba131dcb05e585c2c1116085b0bcd820f42b797909841482bec3df61dbb043d8281c100e26470fd45f8262fe20d24af04c58e417016e098f71827542c725ff0ab04c5c2c16156609858a827528c137de10ede5e82614c271c0ad04c2004158208d8a504c7894124a08c10bac58826105217c90bfd87fec3b7617bb050385c1c3f520cd105745e02610020d7904a0859e29013080105c08236487e1600985d285e9412721688aff8d558417016ff1851d858ca9fe3088b0b4585b6c3fb60a630f895efc6173a2eff0f195afc617f21644a5f8c2c84170173f1844585b2aa7e30a49062058fc62b420c40a1f8cc96c10017df1b928858643c320919068c82c6419aa16d53e7887c4c3bb6170b0ee5907c43e6e7e20a0f8c2004ede20a810b4082cdcc36176f1bd78826dc139e0d2f161d5ebc6100262f1047b8797c1a0208811a0058bc6d36215df30d85f3c63f920b330ee191dc4195209e505f285f9419ae16d706bb85ddc139e1dcf0f2f8257c3dbe15df05ef85f7c15661eb323688263a8ee3080105999e9c43d320d990fcb826dc1a5e0caf04808b0ec3b96082b0b858262c189615ab058d8216c3bb60cbb045d87814162616510671876cc793e1f7305e685f34195a0bed0b5e5e9c61002447104eb823dc167e16bf0680822046802170b058d8776cbc420b1306718f27a88e36871059b87cdcc361687185999a6c419260a930f49832dc121e0b0f0b5787f7c137e0bff04a789c84e1c21dcb05e585c2c11160a3b06b587b143c460d6f0f08996c4604a0c9d0f19596c63df24421061c966c6174a0a5eb4d8d86c42c1e1eff31a8546c62e161dcab0d8d3ac4116e0d0f0bef877fcc6a14eb1840087f24166650d106548279417ca17e5066b85b5c1aee17770ee78257c3dbe0ab30f598263c8da21f131a598ebac3bb60bdb0bed85c2c11160a8b04ad8292c3b561e6b0b8d8236c15560a1b0f1d964c42dca08e50572876bc2d3e0c1f3c189f4c6ea62095905bc879042c497531840082e045316093906ac859e2b26308013e18834341222179d3a188e16c5f961f830ed785df472e616530699858ccb04208bd05c085944c1a217cd051087c0c2cf17c318baf9e0c43b5e1e1128e85d0c6c3a27bd10baf9c744f06308013ce09bf4417020a610afa835e46c820b390fda85df2dfa308010bb0821d42e82168d045e85f32f7a3080106868e16ccba21f830ed785df472e61f5d0f3a85f342ca217410b2082de2cba31dc519548c09467d22c5b05208e492e3a31daf28e8c771473f961d18400876841222175f04ce82a342d1a15f5043a82e028da31dc3256885b943c461daea568cdd8412b6170b0625856ac2cd61ec522688343412461daf0f088e7f289a3175f04888788c3b5e179d1c125c3463b767ae0a868c5a748ea160d185bc835e41286177d0f2c87c0cb92177518fc483102aea3095b0b85832ea8ea349510fe482ccc18ba0a5d0f2e916442d7963518fe482aa43b9617cb0415920842e160a8b04c58776c19760b5b045d8c37a92a31f5d272887c4c4ab616bd05ee9af0418a660a0a728cdd8412b65b610b85832ecef217a5186cd85872b4a31fe104f08310294a317b5050e5c94610021fc9247095f84f0a21e7104b887d743d3a54518464991463b7a44519d2d87b2af0a31fc939c8828a42c521e290b6e9508418b65d61044587c5415767791862987dcaaf23) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x166cae82c5c2c1116086b0f3599f62aa0b08010f4e8337413e27e692a28828741a820c21057058416177a17fd0ffe85cdc3c1e5618a702c332c3d11760586a687732ac0b1fc90599948142b7a1dbd39b487fcc1ad23002a902c2ccc10b60a5b0b2d85c2c1516168b04ad878ec3fb637610499827cc2e2568058b769ec62900b1e270b93876ec3cf615bb047387e1cf3f16ff985708833a9ff3085b052d85c2c151608cb0fc587b2c3d120ae106645cfe693d21db2a9fcc216c2cb6170b0b4585fac3c36089b0fed97f6416260c6304a65e7e618020bbd0ee28b16ce3f31ef904dc87ae45b3d41f98f6282912fdf30b330ed982cec3e76170b05458776c16b63f5b20d487c4ceb927048b97cd12044b0d52f98b2487ea2c5f30829050387c1c14321fa8b67cc20a4140e09c70fd4825541ac944f9864985a4c92b158f984009ff642d321e9904cc8366417321db70ae7832bc155e1f01063e879f4a6f21f61053c82aac15160a5b12c354de6169e5b390f4e8e3fc166643b937dc8216c18b61e5b36ac85c2c1116098b0ed087dac15361edb059d8dd3c3b560abb0af5857b43b664a190f8a87d3c13aa09c5313c87c4c3ce659e0b13cc770c2fc61f73201c87e4c14a616e306678595419ca0cd90b52827e4130e0d870edd85eec118e1ec7041291262df731fc90ede856f48fb209691ba785cec2e16088b04a585e6c156216ad041e50ee63f92171305898770ca3721dbd04b4835a43dba16dd1ba795ea42e1615ab0b02546e61666085b062d8296c3cb66d590b858222c1516098b0ed0820ec16761dab0f3587b2c3c7615eb0ed9928643e2a1e730fa7827543c4a1e3304e28333c2ba609a5067283364192a16a50464827e415e2098706c3876ec2f7608c70f6382094e2d15b39859987ccc3d3a1fc905999c8e4fc721dbd0ade825a43fe60bf305ee8275415d609eb0b8585a2c2c960bab05a582e1414620ab0bf1cc316c2cb61e5b044585a2c13160a2b0ed585b6c3fb615eb250c9e0e2e4731fc90faa835a414d21dbd2a288216c2e1608cb04b587a243da60ba4bc1cc2ccc13aa17f305898298c18a216dd139b500e62d0a1ee2bfecdbf644b0d5fd9a68082002dfb3085b29ec85c2c16163056b3ecc5f14124947d98599876f42b7a1edd1f0b52f6616660bf3041e54f6610021fc9042d8296c2cb6170b054585a2c16161ecb05a587ac481b21791063482e043c421748b0ecd9d643f921dbd1067825a43d961eb105458352acdb31ef30ed951b663f920b3305648833c2cd20a6905b697162c5b30801066482b243c424168b66cc2ccc17ba16ad0ed982dcc162544d9a06c83324404e0d4ab46cc244491b3299f06475c366d7321e233bac5836619ba1ebca06cc23b42d617f5984f887a7415916f598fe487cf45e9d7759b8ac90162aeb30cb905cf59d6610b6165b0b8585a2c16160b4b29ac5cd661ae62436a9acc7f242d621eb12074825a4c8a16d598fe48296c2cb60a8b0b4587b2c16961eb1063482b2292b30cdd2cf05c566c2b21623063f58566fcb216230beb5f9669f3216230baf830fc2f7e1ef705ce8dd84f4b3095b05ad87d6c2e160a8b04c582b2c2f961e8b3f3457166f7321ebcb62cd940412b60b5b208c85c2c1516085b0be587cec3b7a70598fe482ccc4b0e2996a02cd7e642c46086eafccc588c533d6f998f088263a9f33162304175de66167e17bf1dd08b56cca017b9984ea87fcc10796b998f0c824641a326299274c97664fb337e6104a7576663f9279990ed7859bc2cae17b7151b9ca62f333499938cc878442d6d49998f0882e5ae333569905ad82a2c2f961e1104c78293c58754e9985a7878443e1d569984009ca64533e65010680822047b420b8eb94cc21bc2f5e6500b14cc288c3f860923063f85f5c105e1ef73fd455266cf220c00b24cc5cc48f914499864a833641149589986648833c2bd20aa8b84cc24ccde320cc8b04cc254c3be20d3305649bc661a76098b0ae55dc66b4a20c00ab8cc223c12220c2ea38cc33b4f6331ff5052656c662e621fb0b58cc2f242f920b890fc494c22c6330d170b8b87c5c3b76087b0f3d85fec3f760d07228cc300410520bc90be482824181227d6a88cca67c1222086ea08cc256c16b6170b05458216c2f962cbeab0cd56a41afd6619840087a641b32090110925a86610c61f72a50cc2c5410a21604a90cc20043f921e8104c0879c412e2177d0464888fc12b564198b038241c2f760a7b0fa38591cd7e17019862385d1cd7e160198bfd8301c3b760a7b0add85e1c588d77e984318df3aafd36be90638829c41a621e311d555afa615f61efb0edd821ec2b7608e705c39b782bbd34e013080937a64f762680baf4c256c16b6170b05458216ca90269e98f9d939a293d30b330f8985c4c1ae61da30f39876f42efa0a5b062182a2c91d166e98eed87f6c617e170b0b4585b74a4d172e9859987ccc3f4626bf0f895f3a61666095b059d939a457b61db3052d912a413e60a8b0481923a63c760a32b874c30742c3a0cc10bba503a610021fc90bc8831a417021e210fa455da63f920b3305f982fa410795b6986818240c18394b69859d9e4a2e6d341290b858776c14761f130b89834cc126609030621971a2cad31ecb3f34515a615961ecb2cb4c5c2cd2d30a8b052d8b03ae2d30cd90f92545a616661f332054505a616820b80bf34c7f24494e3b66b734c27c415514e698599876f4422e15bcb334c776c3fb630bf0b8585a2c11ba0cdd2934c596c7ded626984ec826e410057c6984b0881bab8d30b330bbe9c12412b60bf31eef591a6181a093111605e1a617461fa31aed5a1a616620c70a434c256c2e16094aa834c2aa42ee617e904ea5fea6187e2321191b85df29f531743066183512af530b330ed98298c1676170b056d5aea65e4a0b24a5d4c28f43f5173a98f9882862a7531e63040158ea615061f22a1d4c5ccc1a2e0a9722605b6a617a60d64a6d4c7fd4eb530ced0426556a6177a1733055185a8c3d4609a3047e82ecc5fdd51a98edd9e882c353) (ReplayFast.packedGroup 6 0x70250603829ec2f0e4420a31ac7b44648d7a3584c3876ec188e1747391ac2fe4148952359c7c9c062c46b1fc9053482252f86b0b3337ea87ccc93d240a9185f550d6166649e93e74876cc17461763284a520d610b6165b0b8585a2c3fb617133e7487c4adfab0b3339b48ff1c8c525205235451f56b1321fc8bdeac5eec3d8e0aa4b5eac5a74a0a94bd586b287924188153d58b0483102c7ab17fb0ffd876ec2f7608c70f639d082ebab0bbd0b9982e4cd3aa16febcead9264d0aa0944b4eac21243fea171d05338599c3b7617bb0bfd82eec5f0e6b18bb6ac3004f5aa0bbcb36ac79243b720d64bd6ac26d42b6a0aef0f1f9cb562b8a09113e2258b563f1215a0a16ac5d8c2da6080aae6ac338c2e256cd5860089204105174d586008281c3c0e1dbb043d82bec3f760c71386ac24c4188150d585ce85e5ac1ab1f8304015035615d20af306b157d561802093d0add87dec14ce1f67062087e243e3a15a10498878f2e6ab0c010add8299c18821f890b8e5755610127750b6aac31ccc2094d5585bc835e41ab2095919455155610520afb0b7d876ec2f760a0704a38a5943f5141558b98821c2fcab15c5066885c12dcab0bbd0fd38299c11ce1ded258085c72f4ab17bb0ae3569562f7664c0b52ac2ef42e6608e7068b8200c3ba60a72be2ac791c128e1dbb0bdd8281c2df65704b22ac254416d14455853185df4514a0adab42acafa415f548558f4e87c3ae0ab0c2921b254156100257950f4c82664139e0d2f0f3c9de56a92a7d94abcac2ccc972a7395055987accd3296b9584aa82862972b24271dd05ce56be2a5294a9cac200c2cc616f2a1cac7f541ac97d958599822ac1556170b05458296c2fb61dbd0ade9cd643e256995bb1082bac3dd609eb0b8582a2c2d16095b374482aac3fb65ea90bbe59a56152a0c99056882ba42e5a0af1394ac2ed43c3952959213876f42b7a0b3328b49fbe4f62a2436ba4ad1aa410b55495845582aac2e160a8b059d8296c2fb647d90b8954256b8d2177d0b898b2cc12b55f1585998909c3b7a15bd0f6e92da4fdf27b158b8582fcc49616b158599825f41afa0893064982a4c2d261e9304d9856cc196e090f058785abc3fbe09bf05ff87ffc14fa08b30b5997594f42a76150b1985a748dc976158fe4830a42d3a4be50b195e8563b42169d0fe49af9418527c152a729eb14129d7c158fe4858ccf58a0a3b0f1d8253c2e160a8b0585825ac14b665290ade831fc3bba17dd0af482a6415fe48890ffa8297c11ca084919e9963042ff56be5b17287f2297cb08010fe4828ec2c761e3b049d85c2c11160a8b0b4582c2c3db6176b0f758296c2fb616ab0ade85c4c16f20d790bf485f74dc116ee585558286cedcb0b7906bc9b4a4100146e58fe4828ec3c76170b05458772cceca0aa8b172c58cc14761e3b0b8582a2c3b960a5b33e45539614660a3b0b8582c2cca52179d063f5239610021ecb055582b2419920b7906bc8230497e14f658fe482b2c10b63a46b3b2c7f243dd60a5b0bed876f42e261f1306b49672413a94365ac7c9ae12facb1ddd050c575961ade5bc504a785b94fb32169d3cb251596e1122a08bcb2dda94d74a7265069a9ed84140e1e072700876ec10f617ef04c387eec15ce09f90f7c83164c4ca0c9f0f0a88292e4cb7c65051954996d7d23070b132c30045e860bbcbe32c7f2414761e3b049d85c2c1516168b05858772c2fd60a5b0bed8586c3b7a15bd0f8985d742b463dcf0b7485f74984a0aff0ee293894bd495ba58b768d51ad74b0a992a1285ba414660a3b0f1d824ec2e160a8b0b4585fac14b617db0b0d876f42b7a1f130bae85f742b460aff0ee290294bd4b0c7f0b7685e746a8d76a5aa1285ba4b64a0a99359285c2c2fd61dc50519878ec12760a8b0b458296c2fb6161b0ede856f43e26175d0bee8568c15fe40a5063f8a8242f3a7088a052c2a342d1a17f505da87b343f820b7f1d5591c9660e20aed299456c963b8a4b24b592c28ec14654b258519828ec3c76093b0b8582a2c2d160b0b0bf58296c2fb6161b0ede856f43e26175d0bee8568c15fe4c252712831fc5412179d245453896100250250f8682ed43d9a0d41054c82dfc464a0aed183887f042df63aab0bdd82a9c2e594c258400858842fe954258519828ec3c76170b05458772c14b67308b812d8e2418015025be3482002c04b0bbd25a293f1458b66fc5b13487be29f8b098705c3876ec10f60a070f7d8a1fab78b49593d625af163f9265c505548772c2f96170b05458252c15960c8b0f5898b6481b165c58fe4987142b7a60490b2d87ba42d160b4b206c587163f9215e905f491362bd8b085b052d85c2c15160b0b0ee5995a28d8b2afd04005eb1610021fc905ce858ccf7e20a3b0f1d834ec2e160a8b04c582c2c3b961eab05d587b6c3dd617db0ae589c842e261f130bf485f742bd20be90f7182754199208c90f2082e0414420d850402857e2968b08e7057394d163b76087b057d8781c50fd5d458f769d512da8b0c8305425351613e60932baa2c30043b8a0d1115048239c15ce16e70edd821ec3cf60afb0f03859ec4f766e4585388ef04f0897645857d8dcec3b761f270ba65e916180215c50538831c43ea21631062058916e60a0828a122c365413a97c458f76821343c4e0d270edd821ec140e1efb1e3f5e11611a20c40ac22d8a1410516845840087a64173209010f8082d3c19ca0ccf0f78824542c4a1e6b044585e2c2d960c5b37fc5ae16166644f936c25ce1618020bbd162d87be42db20ad913a15b616e10a4a8538c25d616d00a55858f1385c9c3b761e7b0add8239c3f0e6de0b8c2c961c7aee085b062d8296c2e16088b05458772c15360d9b0fc587b2c2bda5504b542c2344a7e14a858400824043e026484b142c789c1a4e1dbb043d8281c3df61fa913dd9a1a2c90b2587052d82a2c3f161ecb05709fd62e10b0801397c87a6413322587052d82a2c155677058f11859e2ae0b27bb23e459c1610520a070f5387ea4147a0b3104b65cc16140e1ea70fd482cc4147a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x489d856c96f22e13b1fc90b6e831a41799409d8b7482aa2fe3b1e072700821ec15ce2a08bb8ec5fb43e19571db2949cc72ce3b09870fdd82b9c54126de0b58ec2f143b494b1d8f6290552e63b1f6d298ec248cd7a9631d8eed85f6c3fb6170b054585a2c3b961ecb0b2d914768faa15bcbc8ed1b148fa9591daea283394923b1ef93132827e2a23b15bb29a287eea823b085b2f6285c2c16163e36a70ec349c99423070ab0ec776c2fb6170b054582c2c3b961ecb390ecf8dcfcd1521d86898776cd19a17dabe0ec3004bec243ed19e9530762c820b50ba0ec20043f9216810f88822442efa4869055852076167e3ba116ad85df2c03b17c506925007616661f330ff989bf4486d4fed844593812efdb0b330bbe8256c16b6170b05458216c3e761dbd0f6e958143b6543ed84248301c14f617870f7c827e43d7209b9373a83102f3db61d935e2567b62c460c3eb4f6c2d3c1a224f98b8f6c31fc1a220d6eb0f6c3674d8b141ed8600820a42e660be3049e984049a6a442113dd8261c1b0e0b870edd85eec10f615bb04638271cf5c20947041387a5c3f8a0a653e5a82ec411420d31062087ea415b21695054287cd4181608f3068553db694120800bbb6c7f2415ba16dd23b6dc124f6db1fdd055456db63f920b330654857943bca0be50bf28335c2dae0d7704e78797c17be1629059482acc3d660c1f38169b9b42c461e230baf876bc1a227e74b736dd0b4c45a08792a668263ca65a594d054c949b42ebe09113dd6549b6133a454d2fd6994a4ddca0a8b0bed85c4c80da170b04ad85df418860a43049982a341276168b0b0d501b61156081b3b7257eb616161e8b0b858262c3bb60a3b0fad8920af75b0d0d2ad69d6b4193a385b04248cf4c2fa617fb0edd8231c138e5488bad6d1534cb5955ad861c8abcacb5b1e553356856ec8d1a1dbb056982bec12660a3b0f1d85c2c1516095b0bed85df47f261712b356c20041802082928a6876ec140e08c704e39eb843f8a0ad30532824cc1b121789051d878ec12761fa9062085c2c1516168b0ba8829041616095b0bed85aac1702177d0f8985c4c87e215a305b18fe4c18b24555380c54cb618020b6d0bb687db415be08df0baf82444153239d12dd282bec2df61efb064e876ec2f76087b0add8281c16f608071e198c29415e20c59052c857243ede17893e5a8310411ea17c0b116c76bcfcea4c2d0fb6834442ebd4c2dbca69be62e85b08c50ed78795419727e750ed09be64173a77f4b816c2ef43b864acd32a6830e4198677cd04629ef32ef9b614d3ca68263cb79a7bcd865c876bab79b0c01041482ef417c6087915d187a0c2d060a99157985d7c1146099d05f385f9c3fce1dbb0bdd821ec2b760a0705bd85c1c3df617a70edc8310453067fc917f2834c42f821f6f13f987ea2959b176d0fb69a3d411be175f0ed782314a99a098f048898332a99b0d1905ce9d88415d61eeb3466c5c2c15160b0b2866cf8dc91c960cd860082a6473a20afb0b7d87bec3b7617bb043d856ec140e0b7b04039c094edea178d062c829643ede3c330b6882bc42f827d890ae4595363caa6c4ca2a6c35644949794d868c982d2b29b0b193b109af54db920aeaa8a6c5fec67a5614d8ed095934bbea1daf35ea834641222098eab26c5d7c133a640d04c79be64177a0be33b8c856ec3b760be7045187df419456c4d85de82f8c881a1daf046293e343b426bd5068c8263c122277193906856ec3efa1dbb05f38228a9f1b0bbd3d8683434db1a762135ea82bac2e160b0b1f1b8263c1532498d0bce87d0c55356d8d85de858641a320b1904c7926343e866c8d064e8e16a931b7ae10edd82bec2ff6468d2d468581c3c0e17bb043d8571c198e6ae0a346c2eecedc20c7aad46c3004e04a76f50fc68296418e20a710fb7878c499016c8d85de82b4c3e86093315d1828ec3c760c030b8582a2c12b617db0bbe85c4c16c63f930fb182bec15be1dbb0b9891c362e8e0d44bd86c300410520bbd05f185d7c133a640d04c79b0342c32720d0fbe87a0c2d0608a305f385f9c102e1dbb0bdd829ec2b760a0704638271c16f60c070fe28bd8c14ca0d890bc485b243f520c410ba885f02e41b0bbd05f18328c57460be70fa19c342d81b762135ea82bacac126528b206c34648169440d843c9003481ea537526fa85864f6c260b504c7500363b425df50baf82674df3277f5868c9526417760c7b0bdd829ec2b8e0ac70fe28599414ca0ad30b849c262bbeb2a0911ea92b829beb40f529ba91bd411f20c592b7a8a82411ce16e70edd879ec2ff6167b3b7a8263c1a320b9d379a5dbd64b867024ab7ac5d7c133a30a4a37ac2ef417c609870423876ec12f608c704e38239cf5c20c170fe28a8243e860a650b918300c4306084904c75a3d61ada176d0fb68237cea8a175ea07ac7d14198a1f6f0f2a832e4a6ea27bb1cfe91dd616462a0906918239c42da1dbb10a454dd6177a0be305038581c3c0e1dbb0bdd821ec130e0be70ae38331c15ce08f90fe28a8243d0616650fa185c8afceb4d35353a9e9d2dceb0c0105de857642b820803194c85722f4eb27bb04588e7f2d4eb6b3504c7834644f764b3522108261c1b0e0b870edd85eec10f615bb0ba38271c11ce0947050b87bec104e60b50fa287dbc3caa0cb93a408237c173a64b5064a833643e6a7eb5060197b843eba085b052d8596c773e170b054585a2c12b61e3b0fed85df412663f9305698244c1aca15a33e5a82a12fd6b0bbd0b9982f8c100662b5060082ef43ea20cd13e5a83104d9f21e3105618c592c56b0a8504798358af96b0c01041487d4419a20c41062487ea2c96b7ae10569942d412661e3b05458296cbdc150b58fae8ee7ac16b0b9d205adbcd4fe6b3761166d9d882de6b762110c187bac13d60a8b0b45878ec3fb63978b59aded84c2694b3585b685db411da0adf046f93f14ba6b51350f7c5b4d62f3a2960a69ac3004177a0a070f03876ec10f609870fdd82b9ce3f209f8a89ac30e47fbd6135b71a856ec3b76098722105b8d62f3a) (ReplayFast.packedGroup 6 0x1f333e1187d3cf3460cc506099dd0c2c460ae0bcd1c22c42c46082f057083444ee860ac92700984042fc627bb1829828bc15ba4aa30b71835346eb6709d0b2852a8ee4a21ee2b951c2ccc3b660b3304588588c105e0ae1277e8344413e617f3067182e94aefa1e2eb451c3154170948a3859985b14dc461db32b919ec8c3e9e1f4518a09d08c126557238fb2824cc3da616cebd91dd88c96455b238ba282b8c2e254b238599824cc3da60ad304f985b3cee8609130f2a832e43b4215a320f693804f4c20c95066c8261c150a1dbb0668856ecf96a6cf8b711c2ccc3e667222bb11c791c128e1dbb0bdd856ec11ce0d872a4c9ce12e447682306995488e3b8615ed24119708af8471f453bf45708e12660d3334119d08e16661f3304f985c4c12261f4505315a08edf860b32a411c7d74166608b127e19008e12660d3304f99bf0e18a61db2a7e1c2cccee861713199f82b8411aa1db3040587b4cfb8675c3261290f0e2f6a1f0cbee1c7f2418521e8904f895142eb871fc9055485ed4d0064a510f86822b416921fe8b8e1c7f2416660b0b0f858322c2e16088b05458206c10b60adb0eed87fac2f961f3b0ede856f412260d730ed987f7417ba0aa90b6e8298c2f7a0d03261287c32f1870801065a82ad43e1948c3856e8acfae1870bbb0fdd85eec10f61f4705239c8d2de8770550fe453d0e86ca0aa8bba1d8c74fbba6b3d2dde9cd0c187e082f2f1e9daf2e68775430b4c87f3cad7a457d042d85c2c12b67d7cbaa1c200481061dc30b898244c168a174504628331411aa578306c08315c3b6e15cf0be782cbc115e0aaf048087c043cfa77bd2ea2977d454120a2f047382b9c3f461dbb043d824cc15f61e0713dd8de4c3c5e457d309e8216ce67a1ed30b85981249ff217eb044d82fd4a6f95783b4c19ee0c8afa56bcbdc1c22d43bae0af706af85cfc197e1ebf0bd797514bbea2a090b1f8239c15ce7bc10edd821eceb7a093eb4c1c200410b60a5b0b8582a2c2c961e1b044d8256c3d761ecb0664989f4890608b5055a85ad43bae0af706af85cfc197e1ebf0bd7977d42b5a2a093ede824fac90727bb06385120e100256bd253e825342b5a1dad0b9085f74d37940838400822c4d7fa08b5065a82ad42d6a0b7d0eeb82bdc1abe173f065f87afc1a0208813c0185ebc1a226e031b078216c14b6170b05458592c11361ecb0f56856b4199217dd26ae93fe42e8a7c7cb701c24fcc0067603842d8316c14b6170b044582a2c1496171b0f6582b2419921df104f88587c680268030672822242c7e7b5d04cf5e00e118a1e230b895a00e3eba1dcd0ae68318c2ca160038fe482ccc3b7a15bd3afe82b24199247d50af4974242be6081d0f195aff610024efd0ade915f4ad7a099905cc87c04abfa0cc93afecc43c159555fd8fe4857a43f922587055482f2c9fda71fd859982f2cba12088b0af987fcc1ad60ba4a77ec200410b60a5b0b8582a2c3b96096b0bf58226c12b61ecb056483324fafa0c570edb8573c2f9e0b2f045782abc3e021e7d3bde821e43b8a0d1135be878bc9efa1f65342296df29efb09f12e0895df62d9e4d3513dd9edf6d7d23792adbed70442d9d6b7d8fe482fd4dcd2537d8fe4857a43dd20bacbebecdd84e47a09130699954f4120616d30bbe515f63b7a15bd0bee82f746e9e170b0565833248faa0bcb0fe5820ace07a088b0b458262c3c960c9b068d822ec84794a7d85d1984f44a7e177cb13ec20043c424d5cbe3ec216c14b61e5b0b8582a2c1316164b044d82cec3d9615eb0ad687ab4d9b20cc904ea82e549ab95fbd866e9bef613e20a1ca7dec2b2c419d77bd840087a6413320b4f0462829e2b77b08ab055585aac2e160a8b0b458772ce3397dbd847382b9c3b76087b3adec2bec3c0e65bd93dd8de4a8b7b511d27e2932f4b23969bd840087f2410b60a5b0b8582a2c16161dcb0f658edec170176bd841795af6166658bd042d85c2c12b60b3b1bb09c8f412260d330481879ccb97b177d365ec5b4c3b654cbd8b7392d143cf6167b2a4c512f6a47a6e3d208c562f63b7a15bd241e82cccee7a47d5056585c2c12b6374f0af99c8f2ee7b0b330be597424151615f305ad9c8f2d67b0a3b28d898672e67b0b33042d8296c2e160a8b059d878ec3b6615f30499554f61666085b052d85c2c15160b3b0f1d876cc3ce6357eb09ec2cccf7821fa33a4a578f6bd8a360eb71ec2314a47a242704ad82d6c2e160a8b056585f2c8fa94a3d86629e7b2e47b37610499548f6118a3f5b35ea508f610020b3305ee9ef043b66094d06b9856b416261e210ba2833143fa1483db46e87f22e07b080105998772c1796082b0b858222c13160acb042d87fac11760cc90ede85c8417ea1df5042182f747fde0912beeec2004a5ba1dcb05e585f2c2e16088b054582b2c1036085b0ff58322c15920cc932ae876f48dba6c590b4682a341982172105c051b7610021f010f3e8d83c2fea1fed044654b761002799d32ae955743e021e7d206e91374f1b954ddb9448216ac9bb08c5298e513768ad22b66bc6ec7f24155268dda7b2857a42e160cc934b487b2a81bb15bd30248216c2e16164b0bf58786c113616232dae5ed763b8a6024adaec5a34151a1713048985d14198a17f526ae876b4119a094ca6aec7f243dd21fd0aaaed6574ccb9655d8400832d4156a088cacaec2cccd8b2168d0b898244c3e8a0d032f62876f48faa1ecd06b9962a42d95665daf62856f28cbb0b3305469c97417e60aad26ce5c9762b7a6049042d8296c2e12170b0545825ac2fd60b3b0555825e4169e549905dd87eec2f76087b04438571c3c0e17170bfa820a4166617330671876cc2ce60a730baa9b6743f5208692e0885b3c3eca0cb936d45b6761a623934a6cec7b8c3db6170b05658216c8fa9799d850d8586c1516168b38cec296c1396451cb0cec78ec1a760a8b04c58296c2b96451cbb4ec77c41191569d86009afa49c027a6104c38361c170e1dbb0bdd821ec2b760b7b0b8385e9c913a0c410f1882ae417625f411b8a82c1476b1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa710f7d821ec100e17c905e487e24c2a5668b85688b1fa8d171dbb05135ea2e3e2617a30f8985c4c10c60ce30fb19c12285171ec51bc95f22e3fea6c0b04265b22e3cda168313ac5d22e1802620b20455922e2b8a30530b6885becf2021e2ca445cd9b43d4d708b8600991a466ee0a4ca045c31042b761dbb057d8de4a9e1733d3042485fecbe020b1ca385c30042b761ea7173d5ac2e3f8e16971e6d5cc2e10520afb0f7d876ec10f60a0704038f63a9a170c01041482ef4d8160bc90bfd876ec2b761f7b0503831043f52160d0b18821342b42168306618ae8aac1708d13b22829c28c171e270693876ec10f615bb050387becd1e5620b8f76823d411a25c0ba129829c2d81708290f1382c9c3b760a7b05038301c7b1d580b840082e046a4a0ce0b805c5a74c5a5500bba79921cac0170bbd0b9982f8c3e462ba305f38364c17261dbb39aa51fced9e60bbcbdf9d0fcc3b761f2705a6989142ea2080937c450fce18020afb0f13829c41382084cbaf9c3004177a15bb0f9387a9c3f4e0a67048b8e99c18820b4d0ef6830f43f120931133d85c742e861fd2b379c20843fd146f3860082ef47e820c410fc4824c44c560cc3109550bce2dca4564be79c7c9c169a6244b679c7a0c2d0617c0ba79c7684d7aa5118b279c7e24d0a544f3840485f22f1e709310bd8563ce3b8a7d92b479c20a414e27a451cef543ce3e2650d30b89503ce14e20c710ba89c352dee750c12d8c53dce16666353063e94dcc2cb644a90b4587ccc3fb645730f8954dce3b7a6669046e87c4c2e2657a9059987ccc17e644a90ade515ce166657a906b9879cc92e71dbd38b9da0a414b551738f1d834cac2e708010410830c2fce71fc90b7482d5415525a73066e8245417e20a41322a569ce180215bb0ba38310415720d44b139dde242b914273854c8d402f8e70801055887ac410420a30ba39d61cc100154738eed87f6c2e16168b2934561ce15624c1d0b58521ce3b426bd5246c541ce10021fc90f38825c41ae20b710b078343c2e020929043b92ecc2d6e0d193e6952ece8b660ae530e9829dc2daa0d153169918a4906a170b0ade82cec956545b3845882a642b8a09113a598776c17b61fdb0b858222c2d16164b0f0d82cec1b36165b295992acc11ba0c530b0e52ace166648290ed954ace2b7a16bd0b6a87d742bee094d0b68990cae9670b330f8985c4cbe66095b05ad85c2c1516085b2f1987cec3eba1fa3259457cce16667d330fd182dcc3b4615f72f1985df42da2170b0fb18592c3c360b3b06a6990cafa676933059d85cec2e16088b042d9bb4c2f361f5d1f889714ad2670b332869876cc2bee5e330bf98c564a4655e3385998266c3bb66ed30f89823743ce6161cbd19c338c2ec6177d2612831d43e195233859985c4c459e09f305fb85e9415da7ed2ba19c5c4c459e4bd8b219cf0cc14ee0c9520198237418a6161d0699980ce62da0d9aa019c2ccc3b661ef325e99dc642b761dbb0b4282bec3fa26499230882fda97a70c010b999ac64c63217fb0ffd8201c14e61dbb0bdd821ec12c615bb05038251c3df60a85310087764e18161d3857295f2283a746a9051d5fb4e3cee17312bc45bb4e13360adb0eed87c4ce5a60a62a369c316c906a088b046e8314cf4a172d384818340c3c3962d38fae93d4c3b797cd3846482b2c3d9615cb0b8582a2c1316095b059d85f6c1a7636a6a469d214c9ea65ee0a869de1a4166560d38b9982a143e6a096324005bd4e13ba0a72a7a9c2ccc10b6165b0b8585a2c12b60b3b0fed87c4cf0d21712a9a9c5a74c6a77d530fae9214afaa71dbd185f8216c3e2617130b858256c16765434bca9c20a415b216d90b7a82c24a2a708e90b965854e1802082905388fd0415f60c410edd82024fdc16653b5ea82a74ae3a0b0b06459c70c2e160a8b042d9a7a284a71efb1a6082132b8a74bd90b5e5b14e3fea4e1d04265d14e166646290f39834ca88a70b7927548d61ab0a750491fad5a14e17126cd4a429dbf54f86a516919cf5814e19160b5b33495fe4e16660a3b0b1d85c2c11160b3b055d876ccf7271715350c56e4e10b60c5b0b858222c3d561dab0efc9f08afb2716e53ac95764e1666546328b1876caeb270a992dd25564e16661e7304298aea4122559938f298c0d2d327171324c9c7f6c6cb631fea8c9c7f246ec20bc30411904642fba0bdd055487b74e09166939fad9724a8d27170904645ea4e173a376105e18208c2b7a0b5b382482a2c2f964962ae49cf8dcd7a96c9385de85ccc17fa6d54aa49c200c14e609e321d45e24e16661dcb041585c2c13161ddb045d99c4a81270b33042d8596c2e16168b059d87f6cce275b230ed951c4e3f920b330faa87854162a161f0554890dc2dd20bd10af485f743fba61c50b85824fc3b661da104a582b2c3bb60a3b0ffa85cec156208c9044582e44140a1ff9052882bc42f560b130b1f820741b0a0b630676878cc18720ad33209827643eea16f9325083132c827082905de908843b760b0714ad87ea42c0e1e070bdd821ec2bce0ae70ae18200aefc70c01059985ccc3b960bcb0be5820ac2e16088b05458262c15d61ddb051d87cac2f560d6b061d831ac117663630ed987bcc15c60c550af982f74ee860b1304ea878cc127e1da10ad18318c100a1e150fc987fd42c7e68a314bf82f1419da0c390f9c857442f4a170933b18313411ea4f630edd8225c2de60a73058b85c5c2f76087b047d87eecc7e14f638600856ec3ef663f0b3b1c5ccc3c4e09270edd85eec1a2e7363864b94d8e2de60a72b1b1c2ccc3e66171504b9827543c660b950ae95558e773e376104ad904642e160aeb2a315258e3f921fdd27a15458e3f92376105e18208cefda7b6d208c5398e3f920b33251e8c15c16160c8b0b8582a2c15d6085b0be587cec3b7a15bd2a31876cc3fba58f905545518e3f920b330f6e941a2f0c7080106c087a6413320d9905cc8315c155e09010f80831f43cfa522324519ee8c3b8a63a2bdd1c7d9419ca16cf066797044122a7b90b1d1c2ccce546) (ReplayFast.packedGroup 6 0x1ddb231485e6c2e267a8b25ec58eee14b6483505458314ca2e56dbb8fe48788c6ec2082305e18595c2cde17b704ad82d6c8232170b05458216c2f961dbd066e823748ed976bb961d878cccd7721790ee551aee2d3a3fd4bd5dc7d743b7a0c5b044587d2c2e360d9b0ee68287418a21ff0b65dc76f4eeda15bcba5dd22ec587554bb8fa2823143d5d44bb846e833743b660a550554522ee3b9617cb041585c2c1516098b0eed82d6c117666dabb9dc5e74d009573ba39d99cee3eba285ea39dc5db4e0157b3b85de8330c3e860d64a59dc3004105275451504859fc11ce0ae70b73876ec10f61e7b057d8781c2cf60c710538824c416622dfca89dca824f3f1613b85de8771441022a0937e25b8ee3f920b3305ca828e495b6483b0b8582c2c1756086b04b582ceca8b60bc5222d82aac15161eeb04ea82c542e2a0aa90ed987ba415c61f84a41dc22ac15d61ddb2d6d859e2807716950f2a87cd2bfb709e304015bf6e86120c4ca7edc2ef497b61679062c83564150a177d0f319835297b70bbd061c834e41a8a177d0af18300c10056ddb8f25878acc2e61fe8aaedc311c148e1dbb043d82bec3f765b9113405c76ec3b641f8a8eddc30cc3b709450af187ee2fdb7179522b057b6e2f2a08890ff453b6e19a237b5053855b6e15da2052b36dc5db4c336313ebd6dd0b6cef355adb84ea85c54acb54adb851c9a96ae5b71e9d2b0e9856ce9b542db84148791cf8aa1dbb05989fb82e9b7635b04009236c7c6e51c106bc85964bc1148db859982c2c19161e8b0b8582a2c13160aeb065d87cec3eb609d5062a876cc11ba0863068987dcc11c647c0b1adc2ccc2e2a565b0b3c947043c720c8b0f4582a2c13161f3b0fad876cc2efa0ae30bd194872c2b708ab0b5585c2c2d160b0b0ee58272ce439565b8f2c830146c760d12bd2dc20a4140e3f3cb52dc772c179617cb0b858222c151608ab06b58322c18d60bc5222d5516e10d6096b358e5116e10020d793c0487694ca520c212c055416e3eda66530fb68bc3cae395f9b8ed082444e63a0c2ebbcdc5b442e09579b8b98907e2cf37173120fc85d1c3b760afb39c5821c43b420b913ecd50e6e2de20aa8becdc29643c2a0b7904558936c1955559b841485b44c9320afb1bda876ec2d523b58b8cdc2e54147239dab0cdd434c3e25419b8fe482ccc2bca1de505f285f942c520b29055987acc73f95a9b9fad912f43eb6729b9c458f8daa537488b0f3658a6ee86615bca14dc31fc3eda6b14ae4dd882ce1156c9b8414831c415f61dbb050392ea4c5f1789b85de85ccc2ffa1ffd055185a8c3d4609a3059b85cdc3c1e08af0aef87bf449f66c92a38dc76ec8e197b1bb6b082ccab637502b068c9346c118a0cc506099dd0c15c20b8b2cb487e2a9a37621b2f0d8788c2f5e0ce50fb28587c133e1df104a9822243c3a08c939f88366abc371fc9280d8961c766e15bd055493facba12401d0f11878542f5e0ce50b0f5886e3c4666691d0785ebc96d6501b1d9b8b03c2b7a170b27f582e2c147663eb05709800aa037085b062d85c2c1116340106cd97ef29fd71fc905998ecdc581e1dbd2f708961c2e160aa9338082fccba1163eb8fe482cccfa96093f0ffa9ddac581e1dbd0ade97b844b0e170b0bae877742c7e0aa90565828ec17965d09044587fcc803a0bf30af98792c2f5616150f0a82c4c3c66161f050282014103a0ab13e39823242ba20b853bf185c243b8a0c390fea85cd43df2098706c3876ec2f7662f927b182dec8c69776b842d8316c2e16088b1a00828ac10a22f36a5b5c7f2416660c292635876f410b60c5b0f2d85c2c1116098b0b1587aac16761ebb0595876ac2ed60d9b0af583074143a0c5304198254cc45624370ed987d64cb8a0a5505a48275410161fe9311a85f8c15c60cb10efc8241298d70b330bae87d7411ba163f3115997148956085b062d8296c3cb6170b044582a2c131608cb0b1585cac10d6096b059d890dc1496176b0f65857ac3b660a5504ea936ac2d8a45aaa6d5c7f24e8e608950f749da728b5717f935a582f14995617393f5587954133e1ed327705faae3f925aab0558857443dd21da504cf9108419727a34ad55c32c4140a1fe905898222416c6099f2210832e4a4696cab8edd9c06299570bd1057182ac4140a0b12a255c7f2416663b371607856f42e161ddd0fee82fa42fd215e9062582b2c15d60a3b0ed982ac4e8e609d5046485cec11761e15050287fe4103a088b04c58587c16261e330bd58276c10560b63056987b8c1b0a47130ee2830e42e6a17d50f7c8261c1b0e1dbb0bdd90ea484421ee70fba827642cc61f530bc1588ae98562c0f0b8582e2c15c24f64a615c216c14b6170b05458226c16761f8b372582b84ec06093ea815c2e3ce7426fcb0f11877142f5d6fcba4e5858643c320919058c87b545876340105e585c2c11160c4b058d8326c2f3a5ba52d25824fc2c7e7df1063185f8c2ca21ead059e8773293971e230bd782a642f3a7c1d04cf9db2c3e8a466106775db2e9e96085b062d8796c2e16088b04c582cec3e960d9b0af59a32c19de774b050e8307415e21f9304a985f242c3e0c9531ea5a32e1666774b050e8307418a609530ed987fc43f2a6608a7a5c76f4ee971f5d2d25858face970d0d2cf651d2ebdc23b3711df56d2e19ba2436b5a5c78543be209d5046487e5414aa1e88bea5cecdc10b60c5b0b858222c11360b3b059582aecdc9608630b8a8237416261f730b7182d4c3eb25b92b725c2cccbac21db30bf182f743d59464b858c896faf497644b0fe45692e3dda3546b525c7f24166666690f8985c4cb71608630671876cc1676170b042d9912e3b7a15bd066e8d36ab097093306999212e2ca60c532e5e5412e3b7a15bd046e9f582ff17082905768c1c4e61616a905689062acf171dbd046e83374406d5b8b8f898218cc0414b8bb72283002e7170aed13c954e2e180208290b5482cc4147a62f9354285ec2eb170c01047385b9c3b761e7b0f13859ec5e76084cb8c5c5714d1e5518b8ae2833448317))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8b04ad878ec12660d3304a98594c183e177d066c8274c1286169f12d19f9d411f22cdf15045735e10026099060f8325419b265573f8e882044f763053046f91aec10b60a5b0b8582a2c16161ecb0f1d82b2419920933069982bc42be21709056987e4c17020aa5064482c842d8e169f12d1876ec3caa6160b2abc2f8c2ebe419b27c389eec11be0a07210085b443b7609870f2382f9c11f20a850b5c8798c2e454657849e87684a9320d11304c856ec17761fbb063d859ec2ebe0c1f0edd85eec10f60a7b0f3d83394192a0cd904c38791c3f8e0d670b338781c2e2e0c670b7387e744f761ded05de85ccc9f0e08df0b689834c150a09630f31829cc10060c0b050585ae41a3a08c3067c5165e1a924197294b87684a32e08c530cb5465ed7aa6197b7cc876ba832f16e50572823943b5e0c1f0b4f82314d7aa454d18529d88418f20aeb394bc5c2c48695297b84b8796c131615eb3b1082d143e8a08c5066287dbc3b5e0a9920cd9a25e2f3a42f323305c25e8d7608df3d8b82d143e8a08c5066287dbc3b5e0a9920cd91c5eba8a7480bd8bcebf42e16095b3b1087bac13d60a8b0b45878ec3fb60933069985c4c188658a6b28bc20043f9276e70b38879c412e20d7106cb856dc16ee0cf704078583c1a1e6a172bbd5585e2e660b1739b15185e85e62a091cce9ed82d42f0b450fa28231411aa0ad5043b85edc78660a7706728325419b245e70ede856f48d7608dd0afb85b44f7ce170b05659e19c11921ef714cf85adc41021eed054c829c2f7cf0b33059d9412c9cd21db305fb857cc2e627c55049982a143c7615a3054585f6c122545e785998216c14b6170b05458256c16761ebb0f1d834cc18a61653399e9511aedcf08010fe499a9c2e221f11044882a44132e0857056b8575c126e0b37045b8580416020d293ad3820dcbace577b27b38216c18b60a5b0b2d85c2c11160a8b0b458256cfd8d4f678599876f42b7a08dd05ee918443b66170b0f9d82b6c3bb60a3b054582d6cba4d5d67851b95dec16660b450fa282314198a09570b2b82bb48f4e78670b8585fac1736095b059d97e9c9cd21dbd0ade82374107a15f30499858ec3c76093b044582a2c2d1616db0bed8586c12260a632a33c5ef418ea17f50f865e19e1666081b042d828ec3b7a15bd0699824cc11ba51c6afd3c316c14b6165b044582a2c2d165ec6a3d3c5f5cba8a0d112ef498e8419ca0b5704a9982641a660ae1049d85a2c109575a7859987d748d76335f042d8316c14b6170b044582a2c12b60b3b0b8d878ec94420d33391e879ccd97966a785999e49cccd268a7239d91aec11aa085b052d9ccf42e160a8b208c82cec3d761e3b0ed9834cc85aa58a78b2985df2d14f6f27042d8316c14b6170b044582a2c12b66326b793c76f42b7a0cdd3493890dc3e76170b054582b6c14760b5b2e9398d4ac64f0b3b0b6d878ece98d5d278fa2834cce47a16530bbe8298c8a4f0c4304895e49e18a608dd24b95a49e16661db30af9824cce67a0a3b0ede85c2cb6956e27859982d143e8a08c5056a87d3c169e30a50499834cc2dca0a9906678314c19b21db31b8a87b4c197216ceaa13c2cec1176170b04c58216c10567a4aa413c23743b7a085b062d85c2c11160a9b04ad8366c157615ed0bbe96da46b9d7bc7a01185c4ab78f17ab0bcd8276caed253c786c287b8ac78f0b33399e876cc3b7a41290b9d85c2c1116081b051d87fac1a6617f53b8e5271e2f961f3b33c55471e2ca617ed0af99211afd8f0b3b2f63c5b6c3c761fdb3a635db1e958e0a730baa8778c1a8a5a730fbc8c632958f0c010f4a8258c150a0ad9066c9e54c18821f890ae45d31e1666723d06998314c2ca674230ed95a31e18020bbd045a826d42b6a1db50aeb833dc2f9e0abf0adf82bf42bfa65fb3b7d82d143e8a08c50f6a8235415de1faf0b7282a648b0e0c9d0bce828fcccd2162327c3878fc2da26647069f9926415da5f7b0b7d82d8c2f76091305538568c1259664785999b01c1a66093306298594c888e17ed0ede8216ce67a170b208c82cec3d7654478bbe90b543b654447a82382f742fba6bc92423dc1243c861f0ca823c56f482320a5b0bbe82a2c3c867890a7c3c20043eba17b50ede8216c18b60a5b0b858222c15160b0b054d8366c143615ed050e87c342d1a1e410b1082e028b0f5687041182f0c6ec216230b4e8256c16b60a3f0b8582a2cedaa085b0be59b2eaad0f55070f1f93c1c1a7e173134439cc2c1762379305c89721c147d7c87b5d4834cab90f46bb0fae85ed410b60c5b0b858222c3c36171b3b025a21e105216a9066882ec4f2121e1f0b4e91aec12a67172a783c5a7416667bc124c98216c14b6170b05458256c16761ebb0f1d8d5fcab261db3399e8338c85aa27c8aa83dcb542da20a3f04ce9afec1a7e4993041482f8cd80e0d3304a98787c19b20c9531039cc2c17620d310fd48281c3b76098705f385c8c58b56207841485aa4f00e0c0931045b01e14761e3b0b8582a2c3b960a5b3d255e01e166617330bae827743b7a22e7042d8296c3b76170b05458345c12b60b3b0f1d829cc6afe5593336c5afee2e66738b057697dec15f616fb39858778c3b7617bb068b82a9c81f565fb86b682db42eda1f6d069f878fc147e179d054c9b3ec109a16352c2282b44b81576fb970b94d4c6ec2095b05ad85c2c15160aeb042d85f2c3e76169d3e7dd0464bb261dbcb67dc20a4eb520ced049382c9cd81617bb053d82a9c180e17c91c67823a43c5940fb8539827743c595f7b8b9882bb4a53656dabbbdc365ca6a5577b8599925ec3b7a15bd2414955ec2e161ddb051d87c4c2e2609330699879cc18860903284a555ee1666095b059d876cc12e632db24f4525ee1666085b0b2d948142e16168b04ad82cec3fb673f8bb3ddb6ecd8f63ba1052d8596c1516168b0f1d87f6c12660d330b898310c2ca6481cb63dc20043f920b333169921ec3ce20b71049491b4cff75487b8fe482ccca6a60d2931dd9feee3b7a15bd046e920a43b660b3b0b9d85c2c1116) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x529f8599876f42b7a0973264f5727e19b21625053b5327e2be61db2ba4fc2f14123e0ce5066c823e418720cb905d282e7ae13f0a5b0bed876f42b7a6901258f57c7e16660a530f29972f2ee3f09333a0f834cace3f080106448332414421da4b58fc30e44b454b1f8599857cc3b660d73229382ccc3e660d730f718244aea3f08010fe4879c412e208c90b5b5647e11f2691f84c38361c3b7617bb3d2d8251c2d2a7e54af0fc2bec2df61efb0edd85eec10f608c70f6382e1c114a08f9065c82092a43f167b38c55887e6f266be9104082c8c1a461f7910b65d07e183e59930b4f5907e40920afaa20fc3004105216910f48826442e6e0d57068882ec415f616fb0edd85eec2e8e08e704a38a824a1821dd5041a829142ef21704a9f7dfc744f7563ef85038781c3b76087b338e5b7be3f920b332ab78217418ba0a5d0b2e879743c6e0d370ffb8303c2e5e09df0f9f87bfc3bfe1e290b94832cc2d7a085b062d8296c2cb6170b044582a2c2d161dcb044d8256c1b3616db050d878ec3fb65d6f05a287d14118a5d271100859bc12660d3304a98594c2e3e177d066c8339418861e430f5687dfc2e6243c30bdf83444fe3a20810b769920abadf1f130b8996da4508a177caab7c20043f9246370b0c8786412320d19058c833542daa1ed532079933c1a1a45af0b88822a4132e0857056b8575c126e0b37045b8580416020b97238782444ee5e0ce138379c83c3c76093b054585a2c2fb616ab14505c1be2cae63a10ee292ebc12660d3304a98594c16ae177d0bce8274cd63242f3300c87d5a975f0a3b0f1d85c2c15160b3b0bed87c4c2e262bdb28698255c8e2e0836a2d7c20043f92532f346c9753c8e1e2e170b38879c41ae20d970adb82ddc19ee080f0b078343c2f6e16b730e98f0cc3b8a0a772457828ec3c76170b054582cec2fb61f130b898af6ca1a60877238b857da915f093306998594c2efa179d04e99ac6485e660190f3b5dcbe17161f8b042585c2c1516168b059d85f6c127636a6a997c7f241666087938e7988bc13ca0be50bf285b5c1aee17770ee78257c3dbe15df0bef82acc3d66098f0f62900bc122253f7057282394183e169f04a98c2948a9a0d33063c9ca5c1475622f970b9c83c2ce20d970adb82ddc19ee080f0b5b828ec3c76170b054582cec2fb6179d15ed941ca805f1fc905998279417ca17e50b6b835dc2eee1dcf04af87b7c2bbe17df055987acc131e1ec5048894fdc15ca08e5060f85a7c614a454d04ac935546516729704555c73e3f920b3304ad91c3c2e1609e505f285f942dae0d770bbb8773c12be1edf0aef85f7c15661eb304c7828ec12220d3304a98307c15ca1ec529fb5933e9f1e7f4f04ad91c3c2e160cd706bb82e2cba9e4b4f34075fd3e10025e4f049d9c03c2d16084b25a785804160208e1043c9de3a969f08013d879753c5c2e1e010b8082382ba9f1fc905998279417ca17e50b6b835dc2eee1dcf04af87b7c2bbe17df055987accdf1e098eaf27c7f241666093306998314c2ca6177d062185b4c3c8617130eed85f6c2e160a8b059d8286c3b660a8d04f282f942fca0cd70b6b835dc2eee1dcf04af87b7c2bbe17df04c79ec3cdf1f41370ed753e3e2fae550ebbc7c20043f921da13d8785c4411520997042b82b5c2bae0937059b822dc2c020b010beb91c3ce41e0a3b0b1d878ec1276170b044582a2c2d1617eb059d82cac2db617db0b558586c459e1f130b898af6c146e15a328698255c106e0ac52b6d92d142df61efb0bdd821ec3dce1e170ff39519c177a177d053187e0c148616430b398200c3e1a770505da8316411b20c252fe451c3ec61e0b32bd87c7f241666550f32949943c3e52630f84ad82d6c2e160a8b0eed828ec3e767bc6aa87c7bdc9451650f8fe482cccca521f2922f39c83c14761e3b049d85c2c1516168b0bf582e6c167617db0b0d85c4cf4661db33a19823742d79720f8599824cc1a660c530b2985df42da60c430ed998f04f005640f858597eb4f01f170b0b299df22d01f7bf737fb9c03e3c76093b054585a2c2fb6161b1a585bfde12660d330b2985df418867aa93c015efde12b61f5b0b858262c3d16406ca9fbc3434ab5a65770fb794bdcddee095b06ad85c2c111608ab0eed828ec83520d6b061d82de43e260933058185964daed6ef7a45b878ec12760a8b0b4585f6c2d561f130b89835e42f4661a8a97bd3ddc916e0a3b0b1d878ec2e16088b0545825ac3b5617db26bb87c4c2e2617a305b185df453163f930b4f82bec3caa6caaa7bbc256c1ab6170b0445856ac3bb60a3b06b5830ec3e261713049985e8c18864d7736bbca62c2ba54d778400825042c821604b2bbc20042ff261b73e3b8256c2eb61f5b0b8585a2c13160d2b04558266c3bb60a3b231487a6c3d161f13069987d74174609532404825d43c822f52be3bd22dc1476163b0f1d824ec2e16088b054585a2c1616096b059585b6c2fb616ab0f8985c4c976e0ba30bbe8310c2c860ba53c0485a7c90120c252db652ede18020bbd046f8298c60a60c03058182bec87e21dbb2c05856ec3ef608e705208200c18821e310f0698b52c36f78b7046f8c14c15f61efb0edd821ec2b760a0704039d2dc2c761e3b049d8222c1516168b0b6d85f6c2d561f13229482de2e96f0d330bce8254c8a320c1ebc5bc7d74b66e40b7245bc34cc2f3a165313928e16a816f1e3b049d82a2c2d1617db0b5587c4c2e260d7905d1986a2b66f080104ad85d6c3eb6170b0b458262c1a5608ab04cd8776c14761e9b0f4582de43e260d3305818254c90125a0904608bd4a826f087937cc85b943b8a39fd0bce8bf2c604a5d34a31bc7f241666651704f2857943bca0be50bf28335c2dae0d770bbb8773c12be1edf0aef85f7c2c520b29055987acc8b2e098f205a82d143e8a08c5066287dbc3b5e465731eb92f5c19ca0c1f35ebc77c478654bd7ae6b9e75c8d8a175eb1ebc2c2c3d16170b04c58216c15b61ddb051d87d6c8d765d26bcebdfc744f7651d7235d91c5c11bd51d7842d8296c2e16) (ReplayFast.packedGroup 6 0x80b04ea87f74122a2320f220c34bc167ee5810bdf6110612be43defc20c20043d029780ec20c20041502b780f420fc105108266e90b89621078f020b32f820c7f24166678932049876f42b7a16dd2414951cc15521db30b8982154517e5bc6e7c0c7cb49326ab810b896de062d02e5810beb65e061002098153c0f96043dedc781edc082fcc13e6315b0ade76e06697e0b32cdc0c7e543da63572d5c0c78bc19c6613d39287ce0610520bbd046185d0d0702a38185de8330d2b018381860c825b3fb030cc3047c6f60617161f8b042585c2c1516168b04ad82cec2fb6d581849dbda032b0308c30ad0796063eda4aded2c0c2d54e751c5818686972fc1ada0b6d0bb6823b4b57e8a81161d82af5e3031dcb0be5820ac2e160a8b04c58776c14760b5b045dbda03bd034b3b347f67a0610020ae314bf9a28c12420830fb40c2ccce47a37610699b6a043b6616d304f985df412060d12ed40c2ccc10a61e730bbe8310c1a258a81e2408a824bbea0ae7043d8781dc901a2818fe4af20410aafc81b5949abfb790309d5040282e133903715f04998275414760b150b8587aec486e080aca40c218cf37de4818ee289eec9675c481a57f877141a22169d3dbfa82033103179d06277a206130e0b870edd821ec2b760a070f7d978fb21030c013cbf82ef34103167f738085e7c900a0c0105de87fd586020c4d0f7c827e413720bc105c19d2fc1005e701dd80bd404109e87018ef8ab0056a01bb01868f909fc18021ff50626b0c043df209f904ec87b643dea0a270edd8bd3386030c0104c382e1c3b76087b0add8281cf9e61efb13dd903cbea03179d3ec96d40610021fc904a99d7fc3c66647f046482b242c760a8b061082224111617cb31ff82aa43cd60941048a82c93c2030bbd040683034100641ff1a2d8239bbc03086b04b582f142f49ae018fe4824cce47a082304098256c1ab60b5b382485c2c11160a8b0575826ec2f9609d5040582c54f6d98a018400828ec2c76170b044582c2c1536095b06cd82e042bda177d0af88594c3c39ac01859987b4c13a61db3382487cec2ca6e4018545991fb480388010b85828ece47a0d5b0bad8222c2d160d6b0535ac0031003086b04b5ac006178a0ba4e800c30f411399001860085f4c1aca15c70ee382f1c2f760a7b0f3d82eec10ce0cfb0ef38259c18821ded0ad08570c18da089cb1ffc200417020b0b0b8582e2c15965790baffc2b2c2b96170b04c58256c16760d3b1bb0834ccbe3e0932b0ffc7fd4189941ff86009dbfc17795eff851d974142c754effbd2a8339aedff08f50fba8af52cdff409d0fd451bfe2e167aff851d824cab5ff1df105645abfe7b9e1ebca57fc2ccc3e665f7f043187714d1fd7cff8699991fc14760d3b054585c2c131617cb05858572cfcd168ff860082ef41a227f7f2ddf9e5fc3ddd7f7faebf827babeff63bf05ce834449afe1dc52ebf9e6fc13dd7b7fabf489eec140e1e070edd821ec130e1fbb05739b782baff610127008e9fa9aff0c0105de87714b77e417f3cbfd32f4a23a4fc53f3f87be411ea1f7513a1505fef37e1eeebf3fc3004177a4cbd288e93f1413f26a7f062682034181a2d9eb53fc349cb08a087b064c87beccd15427f8f1385c9c3b761e7b0add8239c3f0e491cb23fc2d6c3c76357ebc3fdfe4ca37e7b92b43fc77149bd1487f86008261c3f0e1dbb0f3d856ec2e4e0c41060683132ef7f08010fe482c2c3b96439b05c056efec2024e01171f94fbcfd7d53bf8bca82aa2c77f0d113edf50efe3e061774bedfdbafc193a41bf0bce8313c3b8a5de905479e6fe2e2a0c53046e9eafcff2651bf865d8fff41a6541bf8bce8213afd7f0a710598885fadd7f56bf0b3f963cc109d56bfb29f8313c3b8a62bebd5fc314c5c755abf8afb82fdcba8a1dc5068898afea23a4fc5265e9b782b97f4bdf331f95ceca17d74bf847391a2c3de964bf8ede8fff410b578bf9bb08208c17860b5b19009b2eaa17f08010fe49d4fc3ce209710afb98cfcd67e48df0b4e994fc2d6e5b3f841192cfad67f0c9d399f52cfe17865218b99fdf34c2f3a16b6b19fc7684e9427d3f85ce82b24aef63ffd05655d4fef27e553f8b4e9db9aca7f1dc5229fc2a64b495793f8fe482ccc6ec2169d389fc2d6cebd2411905458ff1c938d5e3f93dd92e2adc7f7a9305ce9558aec7f1fc91a9b82ccacc7f1fc90b0c8786412320d19058c833542daa0d113def9b0fc713d5c3f8ba982c92d87f08010fe4879c41ae216b70ee2920fc2bee179d2d25520fe6ec2095b0b85859ac2f3a7d93181282fdcc5e209f9063183164b93e0876bdefc5a74aadd5bdf842791c5c151d4bdf8ee19237ae7bf0cd929efc32e411f163dfb35d8b0ea87bf1fc90599827942bca1de505f285f942dae09cf0ee78797c2bbe0bdf0bef858a4e1be695f2d6f8770c8dbe5df53ca68263c2f3a4616a36fc5d7c153a6deead6fdcb7c2ebe4adf84ce9657ae5bf1dc53ca68263c1622179d226f827542c320b1918129ac7c3df144df857585c2c12b63761246fc5a74dbdd70df85b685db43eda68f5056f8237c2ebe0d110ee292d149f8a511d2c8e8307ceabe4b3504fc87be42c320a99062c830e4131e7f3515a15d57e2dca098f068c9fcd4d7ad795f8af882b82b2bf162336f75a57e2dca495fbca68263ae2bf0aeb0f7585c2c1516095b0f1d9c8f2dcbf16f73b2f5397e1532619ebb2fd1e7c2f1d565f860082ef42f321f99042c8295c176e1f2f046787844b23d425f8b8582e6af8bf0c0105de85e643f3208590f978233c2c5e092f0b989566ad0bf1733045f82afc2b7e1e3f069f9367ce7161de328d482beaef3f0add0fd18be7c3b79479f85eb822fc8d3e1faeb5cfdc67c16654b9f8eed9b67cccd1539f846e8b73ac73f0c012b6d91c9417824554b6cfd46c458754d9f860082ef42b6a1db50f1f82bbc1a7e0ac52fbd5267e3d8a7f8ab8cfc27cc18867048b0cfc771410f26f990b728e7f2dd3f170b04c582b2c10b6082b228e51a7e3c2268c6bd4fc2ef417c6430104018b68c2e45))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec91857587bad612209eac648c3004177a09b50eda878fc15de16d132458e15c3c59f891cb30acd8571c2a3117188aa2474e22ff10e448c216c14b6165b5848c5c2c1516168b04ad82cec3c761fdb7b407fc461666ef116df0877cc8dfdef118fe482ccc3b66173b045d8222c1316179b0415bf2034e231fc90599829542fd209e90ed982cec3e76170b054582b2c10b6647f0464a4c46103a1ebcf188d179d4a21a31184008254cebfe1df1304c834cc11920a3b0b1d830842e16088b0570821ac3cd60941300e6944618021fc905de82ccd16c2efe10ed9a47041676173b0f9d822ec2f7a170b044582a2c13160acb061582bac3bd6099b0eed828ec2f56179b064585a6c105609d504999f9a42bda0ad304a18310d76c20d130ad1abf04140aa281179b87714155288110eee834f4143a15f1057087f05482215b50eda834fc2e62166d0f538269c3b7617bb057d8581ccb79a4118600a2a042efe16ff054f8597dd102511d065c8880c11f18811840083004177a17330f5e9b76c2eba17090610a338415c28a810520acb83dfc31fc90599a5785b7c2170b051d834cc126616530af985b4c3d7a177d066e8a8dbb7c31fc9059982c2c3b960a9b0554833743d7a15f305f9824cc2c761e3b069d8222c1516098b05f58366c2fb615cb6bb08344cfcd20d035db06578610021fdd0f5e85d757dc2170b0b158256c3d7642d50bbe8594c1a667cff069da6d84131615cb04648308415c20d4145006fb8610020c0105de82ccc2e660acb0eed828ec1a660933040e82b4c13e608c905648344c2e120c210ad182b8414821dc54670a2a0565c317930bbf85bfc2cbe1e550b9887fd4a23a0cb90f3283105d9c31dc70ad0b338614f60cfac670c3004177a09b50eda878fc1b3e162d0f2a832e4d7420ca6dc70c7f2410260bc304118dd84e092095b06ad82d6c2eb67a590b858222c1516168b0ef58266c3c5609bb0be587a6d76c2d761055482955cec1d761866e827c45ea5e7618fee8202d36c208330af68787376c3080106a085dd336c308010af882d24cde60ae0c5b0c33943eca081ed9b0c2ccc3e6608dd06299e1fcc8fe0a8b04d587eac3dd61f9b052d8576c2fb615f90f5eb65841786376104ad8356c2e16088b051d830ecf921d961840087f2416660d333e7f828ec2c76170b044582a6c17d60d9b0af6820f4d6520c1d05f4827541a820b730bba82b841a2617bd051094f1b2cc308010599b5e8568c21f33046e8314cc8fe0d333e7f82a2c1476163b0fcd8296c2e16088b0f5e82a6c1b3615ed041e9aca4183a161d0444835043be2545b051082b8368c308010fe482ccd580287010499828ec2c760d3b0b858222c13160b0b0ee5821ac12d60a9b059d8366c2b960bc50ed99f9a537021f950af6828849dc20ae13bdf82aa41a820cdd050e75e8616660a1305e18dd8412b60d5b05ad85d6cf4b2170b044582a2c2d160acb0b358266c14760cbb0f2587cac2f560d6b04d587cec14d61e9b44d082f15f3421db3560087e5548024ee1570099c7c2e7215f94f407e68611ba0c533d5f87d542bda671f3caf85873134309530ef8878cc11921ea52d10ab0034343425f359470687b282d8417c20b91050882169d51508770cb3da162305e18208c105e087f053f828fd2982177d04ad8356c16b6170b044582a2c15d6085b065d826ec2f961f3b63209f3eb4543c8c10417821fc14fe0a3f061fa53048e761dbf36f7835b416da08ed05df877149f8a4cbd288e82ccde1421ddb0bed85c2c1516095b059d878ecb095f0a18599b74843e6608dd0629834cc1476163b0f1d9fe4c2e16088b054585bbc10d6096b05cd8256c15761eeb052d87af56642177d75908344c16e66b2904ea7ac863fc60c433d5f87d541a2a749ed990c2ef41806539f040183454123e0ce5248e83365fb01dd21da9085b9419ca1f650fc78247d0e020b9eda90c2004177a0b33681085fe5b84291c14310828ec2c761e3b0b858222c15161eab04ad8292c3b5608db0f7585df4dbc20c030bd18594c10060d13066182b8c2fe608f90efc8275418b20b1504828220c3e821e50c310c2ef41a66093304a987b4c123e0b9f1623832e43caa08f904ec87b64100637810ba1876ecc8320afb343f77086177a1f830401a90841a66093304a98274c123e0b9f04ec94f7b48430bbd0599828ec2e160b3b0ed99b7842ec616d30f41a720411f21f952bac74086166616ef0b68977a52f8217bd57e08344c1886176320e9824cb5f830a632bd485b6c2da6088b0b1d824cb2f830801060082ef52382c5c1051d858ec3c76170b044582a2c16161dcb04358256c3d761e6b0f7585df41806165304018330c2e8608f940e08316419b20ad9048f8310598821fc10be29f8241701c5c18599834cc1266165304f9911541a25e9c1859d87cec2e160a8b051d82d6da38358a706996470616661db338249e03c167581c1841482ccc2e661ef304f985fcc17e6353f38af824cc13aa45e70fd8828ec2c7616150f5e82bec2df6170b044585d743b7617bb0ee5821ac12d60a4b05158281c1a2e1dfb0b838589c154e749f3f3989eec14e60c250fd48258c15d2795322aa6530658761dcb0be5820ac2e160a8b04c58776c14760b5b045dbd903918308010fb6b0d041b021e9904cc8366412021f010f3e92e7c3e26171375a0824641a320b190b6a8b0ec3b96170b05c58312c2b56081b051d82384cc32168d0bda9d14bd6830b3345a082dcd2c818b41eb2093dccd49688412d919024cc78e15bce1a0c20041666e581065a82ad41a0208813c619192c10360a1b0b8582a2c16760a5b0bed876f42b7a1f1306b99a49bb2830b3304be835f411260c93054985a4c3d2609b30ad987cdc121e09bf0fff829f42d660c7f0fb68588c133a5d6531ef828cbec83082f061fbda03ac83cf81742065906e5d24f7304318cde38c830b6d0bb68284c10260bbf0edf87714997a4fc5288e9b7843f920b33067287d94123e0b9f6620876cc14a60d150fb9827543dba53bee620c7b4c3f2a) (ReplayFast.packedGroup 6 0x16d50ee29b7bc3b86aff17a80828db5fe3179d1812914fcf4c2083724a88318c12ade7f18ee2a9fc6dbde1dc31bb08256c16b6170b05458216c3e76f5012825828dbe7e30b97068c82e74aef6c8915ec082f0c104637613a0e82d6c15c20a8b0ee29f4fc3e76504b0ef88f0fc146e45bd05ab697c70882fcf12e5fbe7c62dca0ce50b5b829dc1a320b9d3aff9d47b13e30b370b07bf3c363e31fc905998317414ba0d2f059f87cfc3dfe1dff5778a7bc63cfe176d67786bbc7cde2cef18b4ea3bc62d7af6f1842d85c2c12b6376136f779bc61ada0b6d0fbf87714ea8a4cbd288e916f4d4fe90812c4085c7c2dca0c9d0527834643d7a0a5b05458254cc8fdfcf18400a110594e21619048c83464163216d5161d8772c179617cb041585c2c11160a8b04c58312c2e9615ab058d8266c10b61ddb0ff58326c16b608bb5bb885db4157a0cbd47b8832d43d6a0d01060e8287412a61ff0c7b8de26d72e2f180dbb8ec5c59ae2c7713c4dae5c47efdc7718400822d4196a0ab50b5a87ad416fa0cbf0f5f834041102087d0b3e82e3c2c7e16e50ee287bb4ea8a47172d25833bc193a5b1b2dc5735c78ae208b5065f87afc127e0b8f0b1f85bb5e321c571bc4dae5c42d3af180dcb8c5f3c155e1f0f330c87d3c145e16e50ee291c5b62e3169d6b38b39c554e217cf045782abc3e1e66190f1787d3c2dca1dc5310f739c610020cb50b5a83404d005d67184009f7c490421fa30bf182f0cec7e16bd056697f64156a1eacd538cdd84a1e5ca718400b5345fb62dbb106c087a6413320d9905cc85f3c115e0aaf048087c043cfabbb17a3885bb43c5df47185999f7c4a8420c630fd18216c18b60a5b0b2d87d3c2e16088b054585a2c138a1dcb04b58786c3db60b3b0525876ac3cd6171b0fc587b2c15561e3b0fed876cc19c617130ee1a9ec43e1e0b9d3dd198e8b4f6316e53f8e9e984f6c26d34ddd8c7bb4145ddbb1f9d8b2ec42d3ab5314b6872ec62dda093ec5d8ec4c48d75f3b1c1d887bb42c7e169d71d8d264daa625cd55f9860ec62d3af9b0fed8f04c5336208010b4e9264df3620cb50f5a821f42cfa85310b898338c166654274ce8876cbf3633f7f31a99464cc97d99b18400836043d320d990be7822bc155e0901063e879f5f1621f0f0b7285a75f962fab13ef88318d9f021f4f0ee182714fe3a61013db09e984130e1dbb0add9c62bf563eab10ede856f419ba763ef558c2ccc10b60c5b2eb085c2c11160b3b0b6d876cc14c60ce305ee94fe3f9630b330f99afcc4145eccb10ee1bf4c39963257f062d8222c3b567c230fa782714fe3a61013db08c14bf1630b3305ce9264dbe621f335f988d83c11ba0c53042d8316c2e16088b054d82fac1b361775152d6fcc6c27a7df0ef98dbd0c6c1e085b062d8296c2e16088b05458232c3b96162b04b585fac3c360a9b0f6d82cec3d7624370525876ac3cd6171b06cd85b6c3f161ecb05558286c3c767862fe98c2ccca2d21dbd185f8296c3e260a8b0f39945cbea6368c70bc76d4c6e016d53185e18208d0a62a5319bb08b56cf17d85318400822d4196a0ab50b5a87ad4197e1ebf068082205b3a1b1318b2d9024c2d1688410fed85c4b826308010b4e999a553a246bb0fae8216c18b60a5b0b858222c151608cb0ee5858ac12d617eb0f0d82a6c12b61edb059d87aec14961dab0f3585c6c1b3616db055d87e2c3d960aab050d878ed6fa298316448822d4196a0ab50b5a87ad4197e1ebf06808220410fa167d6ce8a67442e2640934420660c610020d810f4c82e642f9e08af05579ee8cf0c60d4d47e89cba418a67b933bcf8770c3e9e0b9104e294fbdbba18fd185999258c3b65b7d18400bb7441a9a9dd104cc836642f9e08af0557879f43c5e1f0f0b7287714153293d16b208770cf6f993d1b9748314cf726779f0ee187d3c1722ddd1b080829c33ba3376138057b74610021fc9065a85ad43d6a0d012f1083074143a1dcd06318254c18d27abb0b28767463b865b1acce8c237418a64608d4e8c20050da2789b4b6887a64173217cf0557828bc3c5e99910ee2916f4199e09530ef8834959da3166b0f3585c2c11160c5b160765b463f920b3333539c4fc6ec186d18400822d4196a0ab50b5a87ad416fa0cbf0f5f834041102087d0b3e858fc127e75450ee296c6c8b7a90810b0f85b9412a60d3305c7858ec3be25888ea68c200418020bbd06b682db42eda08ed45a8822d4196a1eb5065f87afc2c7e093f3aa287714d4fe45bd265e944752102161f2c40878d42dca0c9d183882e3c15f61dbb0fbd87fd4189a08f50fba8254c3be20c41040187874126215b90ad0a0a441b358b51bc4da46453322169d6448bb245e3020b337c2887ccd4aa2376104ad85c2c1476bc510b7283394433e168f0f698254c3c65a5518599ad1441476163b0f1d85c2c11160a8b054d8256c3d760d9b0b6d85f6d5ca20cdd0f5e87fcc2be60bf30af68344d39025b6905316b9463f920bbd0554890dc14aa42d50bbe8300df8a21ed3040582d8c3b8a6e5f5e28878d43baa16e506278213c1a9e173139c5932f410060afb0b5c91c6bf8a3219f5e28db97d15020d4f0bbf85bfc3b8a8c51854c85e74ff15b4518699824cc12a60ad30f698867cdcbedf90fc28c2ccdef221db3059d87cec2e160a8b051d82d6ce47a37610569834cd23826e5f04a98274c433edf91c5408353c153e165f054c85e74eba9f791846e8314c3d7aeb910f8a8275577220d3350d0828eb77230a131bb095d44f57deb91840087f24155217e904ea834559b22170b0ef58266c14760d3304118dd842eb6168b0f4d857b4e1d1cd91840082a6c12b615ed1bb0834cc2c76088b0fa58366c183a161d066087fc3332317cf055787c3c145e1e2f78c8dd5142dca1dc548406464610020c0105de82e75b9221e9905cc85f3c155e0a2f0f179d5143b8a9081353f916f4997a511d0f1a8333c60e20afb0edd87fd4189a08f50fba8254c3be20c41040183494126215b90f3593d8d0523088b0b8485b2c1191dc91dec0b2245f121)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dfb0b1382a9c3c2e080713dd85a755ad21f8f0b7295a742e6676c73fc56b5a6177a17337cb4ad1a4123e0cd9064a9787c150a0cf304c18234bf2d30ce50fb28247d57520b9ef4b4f85a5a2d2177f0b7fa45a42dca8c50e8b4f6aa522d3169d6f34785a6177a1733055185a8c3d46260f06bf779a7b4d2084f06278353c2da26a7f7440932f4a23a17310ffaa5aa4b7be75450fd887755c0d1da6985de85ccd50d2089304c985e4c116e0d0f055785f7c3d7e1dff0bbf85bfc2da217310fd885bec2f761ec75c3491264153eb4698ef88254cebfe3c33069982324bdfe1ea55a806e1a619ca1f65054faaea42cbda869cb549182dbd024b3b0eea833943eca8068f034c2bec189a1dbb69d4601a77f52173173d46fea618e20afb0f7d876ec10f615bb047382e1dcf521ff569d483133cf530aff0fcf82c7c146e0bf70fbf824fc15be1e2f55d4dd7fc3be2b5011e1987a941191d3a98600af6a42f0208f5067a8c57ca5827cf2ded4c3004177a0c412d3982ae42bc64161057c7d6a618020bbd0b99826d43b6a0aef069f878fc147e17310b68a32443f620afb0b7d876ec2f760a07055389eec125a0af3342f706a7c312f6a9045a8575c19ee17cf04af87cfdea620b9d7e647daa735920d0d0b4ebc2a32d531e3529f779aa610021fc906108208411921fe9373476aa62dca0a997d1498fbd85522a0923ba87e342dce1f790f3d88204a43dc2a9b5f49e984130e0d870edd85eec2b761f7b0ba382decd1e60b8d04c6a92a415b23b60d254c300418820ab90f188568462ca0bb12fa08ed6413120c4527a07c2a61002c329065a82ad42d6a1eb505be8275c11ee1e5f059f832fc3d7e0d010440821f42cfa0cef6ce8a67458c520b8f7e24834cc3f2609530b0f8339419b20c9529f79787cc43e474b049f8216ce67a170b3d8d70ca77a520d2f7b788ee837a5308014a94bb8a43d02160f0687821dc8c6e5b3f631485adb2a5308010fe482a043e2208a9059b822dc2c020b0153f8918dc172e1dc305e18dd84787e095b0f7685c2cf6fe0b8b05658339415c25aff05ab7b8a74852f629055785f7dd451f629f614a58a4115eea28cb14fa8a43e9e1f0f6314c5b9415326896fd14cc09465527a61193494083d4531fc9231b82f0c1046376104ad82d6c8232170b05459209c10b617cb3824876f43fba3dcef614c273c2bbe1f6f04c785b9415324717046f99cecaadda4298fe482ccddf920be504e78577c2fbe46370ee18208c6ec23b9f04ad87d742e1608df0695859ac3dda7b7f06728307c12a64f6cf7e4c20043f92f1c97e64822bc155e09010f8087d3ca7de47170517aa624c43e1e2f3de09264c10b60c5b052d85c2c11160a8b04658772c2c56096b0bf58786c15361edb059d87aec14961dab0f3585c6c1b3616db0fc587b2c15560a1b3c3182b8417ba17dd3ba182b24c27a0aa906569c273e3930ce50fb2bf32410021e9904cc82e6412021f01066785b3cd08abac90b8582e2c1596166b042d82b843c4a15bd27b28294c8faa763f38fe6eb263b96096b2e0866b27b082f8417220b3d242dca0ce50fb2bbd25e692df494a6487e3c105efcc9b6f78dd84773e095b05ad904642e160a8b042d85f2c3e767058ca64c20041666e5810b1187a6413320b990f878333c2d9e20a50529a6e043b660b3b0b9d822ec2e16088b04c5859ac1ad6082b3dd177d26133a0b9d0fc77bd26187e099d4da473d262d3a9b4973a48577c2fbee84945a479d27f692db490557b960414fdfb498457b960410fddb49ffc4a2d2336931e5f061f967b51f1278c2c5a4f4d25e69309cf72c085d7ba693a3490f87b96043f1da3498400b71243d320b99041787d3c2c4666691852b3b44199e0cd9064abf1241a661f9306299787d2c9246bb042d8316c14b6733d0b858222c151608cb0ee5858ac12d617eb0f0d82a6c3db60b3b0f5d8292c3b56171b06cd85b6c3f161ecb05558286cf0c59649851785b45e49227bb05038781c3b76087b04c385b1c198e449939ef82093e493738b05d8878bc2ba23b37042d9ccf42e163afefe24c28ecb2d21e3aee24f96042dde6def0ee18dd84773e4e0130808256c16b6170b05458216c2f9678bf28c98d1fcfefd9849b0f69b7bbd0930d497fc487f2416660be50bf28273c3cbe1629059482acc3d664e5effc4c200577120cb5055a830fcb3da1f0d47c4c206c1436161b0b8582a2c2d161edb059d824ece13e0932ddc4c2a65ab12f389041785bbccd4e1dc32b4e7ce261002e5810b1187a6417320a2f0fa78c2942da20ccf066c8dc542d72310d3d4f8c37415ea318d3ad075627531285890ee18588cad3a16eec2c4c2004cd4e46bb0f4c82e64a9ba6e26d4c4c28ec3c76170b05458296c3b7a48c30ade786261666097d06be8224c19260a930f49826cc2b661f370487826fc3ffe1fbd0bf785a743c660a3b0b1d878ec1a76170b044582a2c13160b0b0ee5825ac16561e6b052d8572c9eda1dbd0ade8327c19ca0cd96a44831fcf23a094f054c8dc5418720cb92cd8752263f9253ef238b882046f260b7f2c7082bfb71130b3360d083435ac12097d06be8224c19260a930b4987a4c136615b30f9b8243c137e1fff053e85acdb212cb090b7285a74ed766b150ee1877141532ab09057f9499416fe46bb052d82a2c3c761e32d584db01c3c65cb0984a783464173a5bc50f198770c14761e3b359e85c2c15160b0b0ee5825ac14b630570ee2a9424f49646bb057f82dfc2dda9080d284c7f243eca0a5f35c29bb841551d90986b682db42eda0aff05bf9d5143b8a9081288e9a9fc968a45bd0b7296204193e094f064e878cc2c76088b06cd87fd4189a1df1394a7582610021fc958f8a27c5f012c4097a0485a04115208b70b0082c05b0120d6d05b685db411da0a37041b9d5143b8a908122de98e8416ae0d1905ce9d7fd7b020ae12d7f7d026100284417e78826041a1ef9f162c0710263f2e09b77e787e0262bae0cf77e787602610021fc952f887c44115208b70b0082c05e7e216e50b4eb9fc42c32) (ReplayFast.packedGroup 6 0x1dc1057a82f0515720b89042482e7d713209d50b0a87b1414e24b45057d85bec10061dbb0bdd87e0c140e0d170b83ba7043f520ae9638c8277453bd8ab98b99857242ff61ffb04038d6043b7617bb043d87e0c140e0d170b8387bedd382347f638c82f54186a1ef3625c9bd4c15d1a4b98f62ba2e389730829050387c1c3f520a3d059882863d1731fc90414829c415f616fb0f7d876ec2f76087b050382dec2e0e0807599c82e24109216c90fd482e7c2f8208695c4c83164155209d50b0a82ba42eba1ebd0feeb1c65ef2291c1059d834e42e1608ab3b826cce6105215c90404828243f52091f0b7482cc446426c9b048a90913da73c1d904006b4e7ea72cd39bb3da34e615aaea28fa9cc35b416da1f6d0476be8e43f5e096f05b787edc10de0c8f0637829bc1532b139047a87fd53ab1b139f44ca04e542720b455d6c684e7d922f1817f1c604e62c6abad8ff1cc3004eea21fc90add944743b7615c50bfd87abcc9e633d3358c821a42b5e09af3f6d82aa3f47308c50f11b2245d922f1813c4db8c65ea620c010b9982f8dcfb2167f0edf85dfc109e0a99701c87fd43d8a7bf321f9820d411ca0ae50edd85e7c1a3e7cf32145ae2642ea208090b7d91584b81617bb0f77833d41782170704a38285c81aa0a84f01cc7fd43d8a74d5384591bcc11ca0ae50bcf9d7cc1a3eb8990edd9158415f61eef3f5f831c3cfb30bbd54ec834d415320c990f8c89eec3f1e0d4f062796114140e160725a2944743b7617bb2c4082bec194e09a74aec9d6a43eea08f504019b3542e8609310f36820b43f6195d9860082ef4101a0c0d15d18310475560c831a9d87eb43f61a9d9c66c829fc3f1e0bbf0400beb6414821ec53fc5b076611ca0ae505cf8247d7132095304ea834cc1476093b0b8585a2c1616096b0b5582e04ea620a2521f87eb663d8abad9860082ef42e662681288e9fe2c15f60c410472876ec121a09310fc487e9c14ce091727b1877b4e6aa0b1d0f618782c3fa58cd9dbccb19642dfefb590fba823d43d8a24776c6c85834141a41feec6cc7f24177a0a4d15d18330c3e861f8374e0b1c643de69759047282b943f3e0b1f0fca827548ac2091504f782aa460a616e9057d876ecbea9975986008fd0418821f89708c89303f6b30c016aac85e04177a9d590506a4d642c9a2ba3064187b14ac1593598f138349c3b76087b0add8281c3df61ec525c567566109a620b0593858d414f66c0b0603913cbaab30c0164ac821343c4e0b27123b876ec14f616350add8301ceea20bc8e4acc3004177a0a0d0b06831042b761fbb0edd821ec2bf617fb0f138329c789e08a71f2085d341906092d0568993cc9a161dc9057282c238cb30bbd0b9987fd524b20d9305c9833f413faa79939aa9802c3b761e273b9d6496618021fc9482c823d5d13217090fc482e24c9e60c4120ff8eaac10d215bb0fc182aa43b76e9c1057db1c642f621fdd052a857443fd2162b0f1585c2c11161ddb051d8356ded0190598600936a4d8a61e270593858d43b760a7b38449f22c2b760c07578c975542f91b79986a78313c3feac79953ccc7b14c415c7998414b06654332093170cc876ec2b761f7b050387a9c11ce0d1776cc936a4d8a60d2705ea821ec3df617b129c582b443f51ed99841482ef42e661f75040187e0dd382c7190f79829cda33217b10b7d87bec2f76087b0b838349c149af3810fd4826544549d1998568820b4c489e199857d90a2b4333fe990600706661802de997f4cc31043d8a511cef4cc2ef412629c990426829342d062ba30fc18330c2e86e9c1638cb6a643b760afb0afdad263b5334f63238585c243c92082d0f4785ec571321ed30b7d824cc2f760a3b0efd85c2c1a120c256f0067266124e0d270bdd821ec3bf61efb5a4cc782415a217b0ca4cc5c2c1116095b059d82f6c2c76f680dc4cc7e542f2af79177887a26618020bbd438c83104181a09316b8c876ec3ef608e7578c858d4b9366a7f51c0821342d060802d78cc2f24180e0a7b0593a6c641499d719857d85fec4d02163505e471c6750320b32c38cc56eca23a1dbb0b1a8ebcb36330c0105de821342d0608f504018310419860931109578c6618020829042085dc43ee20cf10b8787adc13ee1df70bfb82a643b9217fb0603876ec14f60a670593be4630a3315c52b6d7e466177a1ff526d485c748e3216830fa18ae8b1233176d04628788ce015d1198f698202b22334fa905de784663b766e54d08cdc66cdc75c1198b4ebdfa302330c010414821e575d208410b3885dc43ee208f104cb876dc2eee0af706078783c161e170f6d0cb960413edda198686abfa418ee1f450b4ebdfa57b02b3e9640c87add683282190bb6a94c304331df74b6882db42fee1dc5054c85724100e087b0f7d9ce2b6833556f05b685fdc153215c90bfd8301c3b760a7b047382c9c5412773ad40cfde443b65c819e7f4bf32416da966104bb879541972ffe9053293bfc5411ffe98f2a9108419720987107f829935fd309c56bf473fa6198a08ed27317dfa63daaf181161d75fa62d3ab3e979f4877dc2eda6def1bb08256c16b6170b05458216c2f962c3b3c5f7cfa63e9ad5e8d9f4c5b9419ca1f650f5b859dc12ee0d197e649d7fc3be208ed0464ad40558021ea5068aaee447865d5e9c774a7ba42ceea9e90f6a82b55d45216d10f7682db4dee617f6d4f4ef605e3022c3b4b6882db411da17f77f7487adc153262732b6d7fba72cc2a3116f74ecd8571c19ee9866c832543e4a642104fc63ba63b862a092ab78239c1ada0b6d0edd85fdc15f616d12d8c6eba771120b450ba287d14198a1ed5046a82b5583520d6d05b685db43eda1e137ad4b33a3f9d30bbd056c8274415f20a850b5c94ea399d3c0e90fb785bbc12ae1f4f0bf782fbc3fde15ef043b833bc3dde09ef3aa2a42048b7a6a7f265e94474b10216e50bb78327568d20a8ee074fa5a4105e17bf0beb85d7c10fe0a7f0f7b830fc3b7e0bbf1a9f831fc2da2511d3e2a87ec415f616fb0f7d876ec2f76087b050385d1c1a2e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd33049985c0c12866d88f112db7bc786661d306b682db42eda0a7705fb857dcd6321ff50bfda41643b7608f568ccb36e3c84b767b06b682db42eda0bf70afb82a642f3a1ff5482c823d5d1328139327982e24a3160ad1043bb36e53b726b19053b6ff161a3208c8efe2f0465c08a0b9d67f4adf15d78a97c50fdb6df17cb02086f4be2c788c118aa7c5f2a2bc605168afbc5854585f6db78b1f3b56a29c873d78b08010fe4834350a8a767b6448bb2457b02f18106b682db42eda789b45a2a9515238a0c2974e2a598413e20ac90464830843d1208cb066585c2c11161ddb051d8356c2e76f680f4e2f951415161f9b0bed87ced3a8aad451f1b647163f920aa90b74bbb15ca8a0a8b0bed87ced5a8a41e0f762c2ef43f5e0b6f0537831bc3fea96617f74856bd66c209af0bb2aa24413aa16154c6282cec3e76e9c10b8582a2c3f060c8b323f9f9a43f261ec5353f92d142e6208030fba831343d0684c5057087f043e123aab046487ec415e27bd50b7d6131610020a410f2091a4d1e8998c5840082ccdfa8a1db33f3487f743d7adb4505c0829043c820d41046485c251e8a170b04ad87aec85aa8a0168e063d1618020a3b049982b4c3d8a511d0b988795418821db9767099b53b68b1f097354823241256081d720062d1615961ecb0ae585c2c1516098b04ad82cec2fb69544fea2c2c2c2e161ddb56a2675163f920c29236c6b51616161e8b0b858262c14761f5b7b40655161a76f680f2a2c322ca199a5458f11b1517af42dee8c2a2c2d14118a08d5056a952ec3f5e096f05b7ac5143c26fcc8d8a2c20043f9246375a34835b416da176d0b09826bc14de0c6f064a85cc4d4fe4b45288e85b44f8aa1fb1057d876ec2e8e09c75222856bd17f20a3b0b1d824ec1a76170b044585a2c13160b0b0ee5821ac12d60a9b06cd82aec109615cb05e29eafcfcd2671f560082b841a82d761277082aa3488b0c0105de879542ecaf04530ff823d43eea0c41040185f4ccda9f04585dea446410060bd936a2781162d3aff850bb6a94c4dbddff85d69c822c56f0a1fb70f5b823143c46505b0bce827db6f0b96790686b5615f30a95853b3db2245d922f181069a82a643e3227bb06b682db4191e178f06278213c140e16070edd85eec15f608fb740287fd43d1e17310fd88eaac3c921db90ad0756163c468984cac2fe614ecf60d6d05b6ae6153101f9858462a2613730b767b3c4db2245d922f18178c2a26162f3a0c8ef8c2e4fe42f3a178f06a7a0614109da1858ad5a52643b558185fa42aba15d00a1e8f0f24859247555ae858b9885ec415f616fb0f7d876ec2f76087b0add8281c3d4e08e705bd82a9c1a4e1fe74642820a4a5f20c01041482ef417c61ff5048e8792412da0c41047a987fdd9f21743047491fcc3e458c85f40287a3be90b1fc90414afc142da208d1056882a3d110a0d9505ea82754e9aa0b15337f6a216166209311d556221789721dbb70cc6c216177a0be31a90b0214c7520aa4e042deced4702cce10ee36fc163feae8050f47a3c157a0a1ec525a263c1618021e2704938349cd4fe1dbb0bdd821ec17aa0c350ae2856ec3f4e0a67068bb12e42e0e1efb0547877b5780a0ae90bd882bc412629db941026f41618020bbd0b99b1015ac0a15d505ea87f541aaa511d134082bec2df609fb0edd85eec14f61f7b0fd38299c1a2e1707064b8309c3bdabc05053982ba480760af10547a76e42d1e16090620bb9e412620d330ad087e4c2f725394eb02c2ef5740a178d047a87dd410060bb948006e816177a0c4d7c02876ec138e1fa705338345cf6761ded04018320d780a1ec5239260816188216090b476f0162e66175d04ee87af414e61ddd05e982273e80b082905de87a0c19060a8328a982a93880bb8050eddbe01615f64b1cdc02c20a4140e22fd625c7a0163f920b335c4c8275517f20a3b0b1d85c2c11160b0b0465821ac12d6095b059d87aec2ed608db638c87ccc3da64329040087f241552243724c48202c85aa0b810ff185df4aac2165305ba8220b17f30d3304998594c18a6a6f8c9fcc30042c6a09350eea820d42f3a178f06a78213cd4fe55db25a2944744d020afb0b7d87bec3b7617bb043d82fec140e16870ba38231c138e1ea70fd38299c1a2e0b7b0efd85c1c128e0aa70be3a53e4188209310606a1be5dcf20d3304998254c2ca60c530b4785d943d1ea6f98f698274ce09186f9860085a85d5f216d105fc907e3d5f3082905de824743c920a4904b6859b43dca1fa97a7c82ba42e4aecf90fe687dd4bfb65616f67cc2ef4189a172d0ba18a433e9f3173304ee8778c14e594f98600820a4177a17810468823d57af2c7790bb2831942d1eff7930ff85924123a47f30fd48200c15d2174304ee90ea3fef30af1041482ef42e6661ff0484a76e42c92091d047482a3cc73e096306419524b8ef31fc905de87a3c1292fe790ffa824742dd20b3130ff825b41552b8990ba18275410060b15064182a14151dbd79e4bc82bc59af21ee50b04b12e39af308290b9985d942d1e1ded0484a76e43fea16a9047482a3cc73e09630f31829ccd4aad000e4bcc5f05fcf217650fe2987fc177a47f315d18330c3e860b64ff3cc7b943bb20bf90b989c76bdcf30c01062087f0412620c0d71dc830e49ec596798600bed25cb021f8f0edf821bc147e0a7f054c823143c46767b6448bb245e3020d6d05b682efd8b72c0790b1a87754106a09c90f64944744d020c41057d85bec12621dbb0bdd87a9c3f4e0a67068b85c1cd9361733056882ba42eba09dd0f5e877b414e61ddd0486822742c16096ce03cc30043d8a511d13409d35418820afb0f7d87f0412621dbb043d87e9c14ce08070414877b43f12090d27b1857241872e3b90699824cc12a60ad3048f8227418124ba8f1dcc20041476093b0b8585a2c161616ab1eb9676e63c2a0a5904a99f21b9b730c010bfd8201c3b76087b0add87becf1e60c40e2dcc290411a2ed3944dc6e6e6115616ab0b8585a2c12b60b3b6ac0626e61802082905de85ccd4972) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b056d8776c14761e4b0f15835ac2f360c3b0635820ac12660d330fc98254c2c3e0bc55daa835b416da08ed049f87f242ba616a567aab6e0418620d130f628298c2ff2acd50f5e83374155217950ff4827542b4a0c053b826b3563f926b29069e820f413aa0a1d0af48585415e21da5061ca835415f616fb0edd85eec188e1747046387b1c17f208252bcd877541949a0d59340937a43c6a0a070f03876ec10f616c706639d0839eab1fc905ca828e413aa770506bc8769411b20ce1058a822241551bb558fe49e92c2b7a17130ae9820f4d65215e91f87a2103a6ab1ef342aa824fc19da1ff50458ae554133e1ed30499828ec3c76170b054582cec14b67e2970aa82e3c1532179d68926155616da0ce334c96e5563e5a1ff544aa82e3d82aae1552414625561532179d0424a416411eae898f0aac3525e9cac1558fe482ccc3feaf85505b1827cc2fe60ae30499828ec2c761e3b049d87b142e62170b044582a2c2d164b45288e9a9fc2c96162b0b95ab3942ed60d9b0f7585aac186216e9061482754bdb61fe904cf822e43caa0d7905a48787412a608950bfcb22549bd21fb1320c876e47555f855f98a85c2c2c561eab05d587aed59cace15467285ba414aa1df90afc8267c101617f90569a9a541a6a0bd5061a858d58f2a0afb0f7d876ec10f615bb04738349d9129c7958600820a42e66f69552ca857441262a8850fc2830e41aca09c70ae382f1c3b7617bb0f3d8329c17761607043382c5c12ce0c410fd4877b414e608f504ee8227410da1e2cd2cac20a4177a17b1046882b4475561fa95c028581c3c0e1dbb0bdd821ec2bf60c870b638789c17ce08fb0ae38331c15ce1e090ad0879942f72a8950fe27da562e121e490ff48eaac2ba217b0d34ad2d14a23a6a7f644a89a049bd217d5051a878d419320a070b038781c3b7617bb043d857ec190e16c705f38571c198eb4950b84879243fd23aab0ae887ec3692b0bbd408a8799418721fc50fc2857443f6208d11d55878242f72a895d8429bf6b912b0c01041482ef42e660afb0b7d876ec2f761f7b05038345c2e0e1ec7055389eec3f520a7305688265413ba0ae90578a76e42c3e17650b048310412621e490ad085ee410061f757a0283133e62b0b330565822ac15d6085b056d8776c14761ebd0689824cc1a66175d040e8568c14c60ad30ef987b4c3f2609535fe282754133e161f0b8485854180a17650b3c830e53c2a8115057d85bec3b7617bb04e390e54ac2d81159340937a42faa5a550b0367856166a0bd52d2a9585b9c2b164b0b9582eac3d768ce504cfab3942dd20a55040582b4c3d8a08290b9994475702a175d0f5e8316c14b6165b0f2d8222c1516168b04c585b6c15561fdb0af58344c13aa0a630602859e41172297f75f282bec3b760a07068b9bd4c3f51b815860087f241052d1e514bf82e142ba21ee9061cbaf9415f616fb04fdbcf943b7617bb053d857543baa17d50fea8281c2e0e0c270fd482b4480760ae9067782bc53b72161f0b04831043c924f62f5f2d37a531ca16070bdd823ebe7cb0c01041485ccc15f616fb0edd85eec140e09c7068b85c1c4f761fa9053982b44132a0ae90578aff142d961ecb044582a2c1b3617db0f0e8344c3f2609530ad19585c2c3e09350b0492f53a3cb0c010414822e42e621e557972834cc12a6161f0bb2b6b9415f616fb0edd85eec140e09c70b8389eec3f5266d5056882a54a7aa0ae8ed72d37a43f6216071d5585eec2b8e66d4f972c58ec3c76093b044582a2c2d1616db0f7585f6c2d5609d506899a224ee09ace5a80d9836468018ce58fcab4463e9cb0b33069e87f742be60933051d858ec2e16088b1a008366cdf7998e58ae8830c410621fb1042a82e1475560c390f2485683c1cb08010fe482ccc2e66d2650f4c826641b320b990fcb826dc3b6e17cf045782abc3e020c7d05a7823143c4677050455832ac155616ab0b858222c1516168b0b258772c2c560bab059d85b6c3dd60a5b0bed824ec5876169d0499834cca53e1f9306b682db42eda1f6d0476878bc145e082f0629876cc3de69b8104f9877cc2be616cf068982e1413aa1ebd0ad18298c186216150bae833742ff21ec50b988795415521fe90b84a69942e6a27bb05038341c3b761e7b044b87c5ca6c59a65b64d89a0415a20afb2392876ec11ea3780e932c20043f92e125064087c44192209970aeb82cdc116e0b0106948595db08208c50f118343491be0d6d05b685db4146e08375432858641a32f12505cb6a1962d3ac89150c2a2d141666c92557d28776c2fb6170b05458256c16761e3b323f9212c1265afa5859987fd5674a095b06ad82d6c2e16088b0545828ec19961f3b0499834cd17f20c530f44876cd7f8a15f349886ce961666bca504ab85b442b8a4b4564d2b1695eb4a1db32bd482cec1a26170b35cf9ebfbeb4b08dd062987af4c8fe083d054587e6b8b4b17bd0b29a4704c8fe08dd054587af43f36083ce4d2c20a4177a0b330b9987bcc3e66c2a50bde8300c2ca6c5c10401828ec2c76170b044582a6c1b3615ed0b988578c3f620afb0b7d876ec2f760a07068b99c142e0e0a87055389eec14e616a904b1827748aaa639f334a820e3854b177d57e085d8c1a25bca585deba4942efa1f83559282bc43be20b574b9285d8c2da60933051d85c2c119617eb066d877d416860d390f6287d5c3d124b45353f85d9419920803063c87dd42c0a0c4d0b0a82a0c3d060aa50b6387b1c3b7617bb050385bec9bd197258599a52043b66173b0f9d8222c1516179b323f820f52621ab2585998232415929db95292bda041476163b0b858222c1196086b054d82fac1b361e8905e2857b576c20d394dc087874143a09730ed9694961676173b0b858222c14760ccb45fc87a23d24b1e590bd182413924b0b97054cbc4962f3a1ff56892e416411eafad8f092c20043f92dfc50b38879c412e20d71067b8583c1a1e17b74bc0823143c46169d45a2aff142d6ee4250b0c85b542f3ae224ed12c5f6c15160aab0f1d82de41af2) (ReplayFast.packedGroup 6 0x984d7e64af633309bfcc90bcb7a13618020bbd0bcc87e6414ae0bb705e787cbd971a767b72c0830bc3b8afcc9044785b94153208f904c382e1c2f0e1dbb043d829ec140e1efb0603aee342f3a2340ddc6c7bb42dda162f0497be034acbdcb8d8ed0a4e342e9efd35398e95c63271be5813c6078e3613ee838cd1c6f34e5bb1abd8cc1c6c21fc14feed8cdec6c593dbd19dd8dbba18304cdbdded8d8fdfb36335b1b092336f7736361002de8d669c832d43d6a0d010440821f42cfa17af0462afa34187e1e23641abf4c43b42b18d048882e3b631b0b333ba19acf4126609f30ed982cecdd3e08badf46e5a341665de8d843caca356ceaf68d6746db7bd4a6296d0fb46f5a34ce96c340eb46c3444187d968db3a59e30c10360a1b0b8582a2c16760a5b0bed856f43b7a1f130b8982fcc7fddb28d8ba282b556ceaea290688bbd23851b080106c085a643d32099906cc8315c136e1db70ae785f3c165e08af055787c043cfae88d046282d3da11ad80d0ed0adc33d11bc08d684682d3db01a1da10f119af53a11bd80d242a82c44133a082ee046e5434169ed80d0ed093a641a2269ed3ba1820bcc63afd3145a06dc3616661745274c9acf41a22549934f6824cc1a667743041787eec13e6087b0f0389eedba1a15bd0ede94a7c12e60b3b6dc085c2c9f7a763eee86c216c14b6170b05458772c1436465cfa86c7db4105ed50d8688b60332a1b1fc9043c82315341a0d6d05b685db43eda1e2f0517820bdb01a1da1048887784b7221f0f0add87eec3b76087b3bde82bec3c0e08ab055585aac4f76170b054585a2c3b960b9b0f758296c13969d450554ae8362dd23aab258e668363c46ca0cf506c7a74823a5ee0e506dde542cf18a0d8be59614c7075b20d8b26829343eeae100f106c7a74823ae545054585f2c19d61f9b0f9db0cd5a81ab80d613a630363d3af40d8fad9ca6cf4b1d40d8fe482ccd866a1ebd0ff985fa42ca9f80d86319f7c3701b1f95359476036105217335b3a8217412ba0d5d05ae824dc101e0a0f059787b7c2e7e08bf04ff82ffc2ffeb9f50686bcfd43cdecbf50b4ebdfa5c7ea16e56cfa82d143e8a0ad50ef782a646552305304bf85db5d451cbf5864ebdfa5a7e9f3f584628788d72e9d3f5843c85e75c7eb164f67f4b67d4168a1f45056a877bdf9920d6d05b685db43c2608ff04bfad1a42e6216d10f8f87ec419ca0cd910406e7d7cb021fbeecfaf6bd43b861e231bb082f0c104616230f378256c16b61fbf0b8582a2c1716085b0be58b0ed9dea0c9d0bcea9bd39deb169d537a85b952dea6cbb4b6865bd616da7585047f69bd62c9ecfe9371f82db42edac544ed7aee5d43cdec8f50b4ebdfa48e76bd812bbd825fc1ada0b6d0fb6823b411fe1fbf0ee2a13d5fdd2966145b08317c3fea758515048339ceb1617bb0f248599c163984f58b2785b94153232a90638824c43fea748ae47ac3275efd2473b6448af605168aec912bbd835b416da1f6d0476823fc3f7e1dc57f3aaf5d410021fc90599bfba52cc28b61062facd8551221ff504eab15d42faa9d75311a822541592bfc50614b28d41842a5250f44876cc119615f3237f6f5d616d694990bb5675d62ff21731065c859b4e1861ea704d3876ec2f7609870673944eb8aeb17311bc99222c2cd9b975843c85a75efd2473b6448bc605168aec91282d9d9ec3f7e0b6d047faf9d5bceafe758bce8593b7ceb9e756f3afef15ca899e758b2782a65d00a1ff5062f823949e15b6758fe482ccd0232dbb5062e829742cba1e370ffb8303c1a5e0b3f0f9f857fc2cdee44104628788c1a1a169d5e3ab09d61a32e5451d2d87af378eb0a4f06a4822c41532afb5047282b9410be171f0b4eb11d43cfe176d4778711d63e9a09530699828ec2c76093b0b858222c2d16095b0f3582fac1b36084b0b55a5ed42c3a0c1d26aa85b542fe243bf659a859e35f6b179d4f7885a74dbde0b6d24cf87dfb2f6b1ebd052d82a2c3c76093306998274cb14ddbb58fe482ccd7a6a15e50ef282f942fca0cd706bb85ddc139e1e5f04af8577c17be17df0b14876bde69208c50f1183434a99a098f5cdab16d411be176d246f716d7d66a1eed6cda82b7b736b08ed2ca6766d61532fcb50b1a87754106a08e5057292d144d02169f060f82bec2df61dbb0bdd85d1c128eaab57d5a828ec2c76093b0b858222c2d160b0b04b5876ac2d56bab526aa7ead62d3a771edd5add4c49aee1f6f0b68aacd3556b080104ad8356c3eb6170b04458262c1156166b06b587a2cfa61fcb58b4e9b7bd516a095b06ad87d6c2e16088b04c5822ac14760d6b0f45834cc2ca6a3350b4f9116c65160a410bcebeb63516b48b7051d858ec3c76093b0b858222c1516168b0585825ac3cd61eeb0b559d884197a873506128f0cc12a664890bf887dbcea6215c52db685a7b0e6b179d1c2d87e0c2efa165366c87acd616da48ded59ac5cc49fb5cb358400831e414420d39067085df43c825c3ed19ac7fd512a9c3358fe4912ec1665fd35ad4d9234b7a6b0b33451a825f41afa0893064982a4c3d261f37048782c3c137e1fff0b59835bc118a1e230b19828ec3c760d3b0b8582a2c13160b0b0ee5825ac17360a5b0ae58b0ec85366b1506b682db42eda0aff05bfba8d42d3a721d04a782a642f3a1ff544aaa416414be08f5244485c25d131ea359390820f5946b169d306c628d61002e0e5045a832d43d6a0b7d04eb823dc15ee0cbf0f5f834041102087d0b3e85ebc118a1e23641a830fc3eda099d3c618206c1436170b05458772c16760a5b161d9f8a3906b0d0d0b4eb5f542c7e176d3974bdf5517620b330f0c824645876313f1a009e24c2e16db81051d93513efabe3b130108b0ebafab0b330fa6a37543c320919068c8b0ec68020b8f041585c2c3dda098b0eed828ec117609330699af754127e0b6d3010879cc3e25bdd585998314c3b661ed30ffaa2554133d8dd5f2ea8314c11ba0d33301983073cbab0b3369aa876cc1676173b0f9d822ec2e16088b05458262c17160d2b045582bac1336))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72db0f2cb88342efa09d50b21830141a25de1d840082e75ca8a8b456d12ae6e415160ac90664835e416f21f3b046082c855a8a0b80dd0ec3004177a16990bcc87e6410b20857052b856dc176e1dcf0fe787cbc2dfa1dfd4ef685d3d003aceed06868788dc03a83ed044782a642f3a891929a982db4125e169d78c0b2245d9220be3740287b3c67a60c07053d82c9c102e1f233402780763b425f9b43f68223b003b16350f1a87754106aaeed0476835b416da176d0497858bd57da1da12fcd8223c3c4687ed85ceb6895e3028b4572a282a2db789abedfef68233c3c4683ed04478239415ca1ecf0567a8464cf3583ed85cea9f13fbdb08293d6d85aa49db59ded843cb3bb41a1ab9ed0b7283395979a088f0567ba1359fd2bd8105b685db5fdd1b9ed84149e3043b8a08f904c382e1c3b76087b050387bec4f76aeed06b682db42eda0c710497858bc1662668b0fd46bbb62d3ae84ce776f9604185d8eed860082ef4168a17450fa282315a9da16990bcc87e6410b20857052b856dc176e1dcf0fe787cbc2e9e08cf348faf3b4185e1f6d72d685b94acbdbced86868344411f21e350b72b2f35e8da0b6d0bb69f17ba9db84ed0b6b8797c3b5ed50d79a4613b731da0c5705a7bd435a8d998edf8768275c3bae17af6ee6a71b3e1db0c010414a10b5d6da1f810b8885a443d220d97055b8795c1aaebb6d43b69107c1a220a99286aa34e41ada1fb1057d88124a181876d8feb87db5b8d9bb6d8f1a9107d36dbe5810feb7adb7b01aab6d8ed0bb2b396db0a3f0fb6b2533e6dbe5810faf6cdb63d3af40d1fad64db618020a99199468db63f2e09cf614660db6105208794eb6876a5b0199d6d841485ccd085ad80d0bd4827943fca0815060a8285415ae0b770ae78357c13be09a90bd987ecdf8da0b6d0bb687db411da16df066f87d7c3b8aae6d0fa2823bcc7de173159e69907c5c7dae6dc216bd9b4ab0a8c4cfb36c2f8c127a842d05918a82411ce1dbb0afd85b1c3f8e16170b4b8342c3e6a0a9906c782e757b0208d37f74b89b6143e08a5065287b643c11fc6d8b4eaf1b71a72ce8cee36c2a751a719c6d845a8775c3f9e0d5f76e6bdeb3e8db946d469cba133a8db1f976146651b61002a86d0b4085c442faed86d0462a61b3b0dbe86d4c36f54342cade86d843c9d9eb50db1fc963d6821e4118ac94d7bd6b34e41252751f056587b2c2e160a8b05cd8256c16760a5b0bed8fd6cc535f7adc2168775c11ee0af70b9f87afd9b19c7adcdd68775c11ee173f6f4685ebb375bf3ad469c8365c2f6ed50d0f7b7ceb7a75a0d97674674eb610021fc96ed6b91343ce209710b5ba2d157f89ddad8bdbb34e33b5b0d0d72d67b6b61a321ed505cb85e3c3e1e098f05278223d6b99e5adc35682a75635a89ad4d568323c2f5e0b4f0bdb8595c3b5e9848c4d6c5a643f9ee580d8d6c23157d5a1699042b856dc3b9e1fcf7e9a8223b7d5b9ead0f2fafa333d5b080156c687a6413320d990fcb8315c136e1db704e785f3d8d5b0b2f51e661ab61a5e0b3f3bccaaf34149d9aad854eb2ab43cbef348e556c2005a55a0a810b40b9603a55b842d6146b9604116a1dd7047b82bdc2e7e1ebf5946a0f33d95b852d068687db5d15a80ad0b4c8215c2b6e1dcf0fe785cbc2d5e174f469c878441b3a088ef456c279415ae0b770ae78357c13be1fdf05d7a34e43c220d9d06c7602b71a5a1e117396bbcb417fecb2cf796f2cb410ba0937040782cbc3dbe173f55968593bce5b171106cb8315c2dae1dd7069b832dc2f2e0d9d469c6acb61b3aa38ce596c2ccdbe92cd2d5e968324c152615b30f9b8243c129e6b3d0f196f4b7b082f8414da4bcd25851ade8ce696c57fdc8818d2d8bd782d3c2f6e16570b37835bc3b5e0a9d669c614b6e3da862d0fd785ebc169e174f05d785edc2cae166f043787abc3cae1fb70f37876bcd1b209112dc8856ec3f761dbb043d82bec3c0e27bb0f4ea8e3416da176d05379926418dd862d8600834444f3e299f0af0820444b3e78c10beb85efc3ebe1fd70baf87efc3dee16ef0417831042b761fbb0edd821ec15f61e0713ddb50b43d3ae38cea16c2db42eda353f05df91f243b7d842d85de85ccc2ffa1ffd055185a8c3d4609a30439831cc166e17370b078783c115e15df065f87bfc3ffe1efd127db1f34118a1ed5469c825bdb01a1e1106888793c1b3a087ee3e6ed735cb02087f6c06b3a34173a09110f276af361b3a6deee5e6c5b94173a088ef9e6c2a2cc0a5b3cdbd309bc04130ef44d218068f363e021e7d744660f37db9addcd5ae6b3633bb9b1f6d6a86830fbdb9bcdcd0f4e82e3b9b9bd80d04ce82c44187db5cd8400858643c320919068ca27343bae08f706af8340411020b8f6c06876847b4189cd841485ccd019a9acd040a8285416ee2c3b0ee585f2c10568a0d0b8582a2c131608ef0eed82d6c117615c51fad88b3ce976313f0b6f8337c16c617313cea66b361802082948668b0ec3b9617cb0415a28342e160a8b04c5822ac3bb60c8b05ad822ec7eb622cf189f87c4c16c615a3222987684ca52d80d0b4887a4413221fd70b1b8355c158a3793057d85bec3b7617bb0ba38251c603d90cd86cb85addb01a09114bc060337ae9a167106cb82ddc101e160f068785edc2d6e16e562c0a9e03ae9b2c3b0ee585f2c1056170b05458262c3bb60b5b045db55343dae1f770eef820fc175e0d8f0b72877143c22f7e91fbf8dd8554e20c9d04ce85b7c70760cdf0faf823bc65528518eaa6f9605d29a51196c0682adc3fae1e571bb0877147076441ef4a6c5e5c91b2d80ce4a6c22d417ae0cf70b7b82d7c117eea4d0b0c8346458761dcb0be5820ac2e160a8b04c5822ac3bb60b5b045d9b97d141a3f5b3a5d85c4c3e2622cf05b19114c3b424d9ef526f3a35f89ae24d06ce993742f1e1da1346364937049a178ef126c7a742f1e0a3f4126c2445ea61fc4d8fd7b31341a920a9d051f82c45ea61cc4d8f4e85e3b189b0ced59067d1362bc616b90edd85d1c2c89e44dec06be13413ee0a3f41c67e1361622) (ReplayFast.packedGroup 6 0xb770fbb8573c179e0d5f05af8277c3fbe083f7648b2245e302e8050ffa87a7c67a608490bfd876ec2b7608e7578c70df63d8ae97d7ebec7a753d7a09e5056b82ddc2b9e0d5f04ef87f7d181a3f5b4f5e8279415ae0b770ae78357c13be1fdf492eb1cf3d2fb9ebd0f6b87ddc179e0b5f06c782a65f37a1dbb0add85e7526d9817dc216a7af43dae1f7705e782d7c3fbe083f043c877141a22836d064eb49f43b86ba7d06c782a64f6f9ba7dcf5e8279415ae0b770ae78357c13be1fdf5ec0b1513a4fb842d4f5e827942b9e0bcf06af82d7c13be1fdf041fb16f41a92fbbd150482c8c11ce1dbb5ec0857ec2d8e1617041485ccd3d7a09e50ff28305415ae0b770fbb8573c1abe09df0fef820fc135217b34b30a8c4411a6e26cefdec3004105217334f5e82054142a1ed70fbb82f3c16be15bb0ba383104157241f8fddec20a42e66842d4f5e82794182a0ad70f6b82ddc3eee15cf05e78357c16be09df0fef820fd7b026be90b9887ec411a296610f4f96b048842ffe90af1921fc3c9241fee2dee7af42f3a0d8efcdec20a42e660be3049ea7af43fca08150bd987eccd615b1bdcf5e8279415ae0b770ae782f3c1abe0b5f04ef87f7d71799ebdd35e85a6410ae15b70ee787f3c2e5e16af6f2eb04657439a6bd8600820a5147a1f810b8885a443d220d9105d48365c18ae16d70eeb834dc196e0ab70f54b79741162c4bd0ed0bd2f412220d110bcb8795c1a32a51cfa5ec7f5c3edab5cd398eb96b43c221e56e25eee2f536da0d0d745e6e2f62c320d196b8ea2733d17b873d06a482e7528dabd81492e835b416da176d405e8788d8e7980bd8f2b877143f620afb0f7d876ec10f608e705c3a10b5fdd296610bab8235d16c2613ae39ecf8ddbc39873d8b99824f42f2e0a994a9e8770ceef60d6d05b685db42f621637061b82bec2df61dbb0bdd87a9c11ce0aa70bb3bd4f43c5a092d057985773ea7b0bbd421687a34d915953dc216ab8f43cae1dc50b72909cc15f616fb0f7d882043b7617bb043d87a9c11ce0aa705c387be5f2ba0bbd4216835b416da176d0b1bbe8f4186dae3d8f11a18f43dda17b10f7d821ec1a4e777b05b69dcec2c6d863da39d830dbf47bea3d0401820342d861e6cf51ec2ef43eea0d830496628f7a47a16f7045fb4c73a47b0b3355ee825f41afa0c930b49826cc2b661f37048782c3c17fefbdd781e834645876094f0ee585f2c2e160a8b0645b60343b42ffdd3ecc8244418fe1f6d054e901b3e07befdd057fa797416fe176d358ab60359fbaffdd84a79f66412220923063f7bf7616dad7dd358a73f776fba087939f09c7b36fbbea0d06b775f778fba0c7f6a868788c1addc7dd86868248db281fbdd85a285d143e8a08c50f6abadb357bba8dd71ee823143daade5d7f4eb39742f7de3ddc56e835b416da176d0fb6adb75f3ba9add7aeead774101ee5dd0b277d7762eee96dcdaeee97742ce21eb772eec3465d3b9a5dde36eba7741a32fadcfceec265c126e0a37572e820dbd3bbd80d0ed0b8774141e173f0b27abb754a3a1e6ef0eeffb7415ee163f472e824fbfdbb9edd528e87addf5b99edde76e8967d5dbb0d116d6e73b7614de0c6f0fdbab9736dbb1db70597a0d732dbb1edf056fab97411bdc6dd8afba797417edfadd8627ab974109ddadd8fdfa057335bb085d060787dfd5cba1e7ec56efb6b5fd3a94dd766e878dc3fee0b3f0bdf8ee84149ed50d052dbcf342cddecdd8fe482ccda9ba15e50ef28797c92bdd4dd8b4ea51b329bb080106c087a6413320d990fcb826dc3b6e09cf0697b1ab351bb0d4967ae859c4132e1db70bbb82bdc181ede5d5fae87db5193a09f6dfaeed735b01abc6d04888267413edcf5dec06876858eba0b450ba287d14118a1ed5765671d7610029d5d06c087a6413320d990fcb826dc139e0d2f059787c043cfa835d7446878641232a89cc1aec2db42eda1e2f4f2e828bb3abbb95d04eb8797c167e173f52ae82db42eda093f4f2e858fb4abbb5cd7bd682674a511f95d8b4eb3a3372bbbc9d048887845e692d8417c20b960573ea086f0f11af9741ada0b6d0bb6a0576177e8e5d0edf6f9776b9a500aef2ec7b551dd99e5d8f9682bb55cbb1f4d472e73977aa1a166ec72ef8a75b01a1da15e2e83444b7221de10add82eec3f761dbb0bdd821ec15f608870f4387d1c3c0e0a4713dda897324bb0c8b1e1dbf51344bb825d0ae29926304bb842d05fcb647378bbcd2d7a2e8797c2d7e0c3f0fb6826757d19f45d8fe4820a5573a08792a4c87845b28215bb05dd87eedbe92f8416c20b4a75e692fe9d6f46876ec2f76087b78c0a2d159122ec9114cf82bec110e1e070564833244f76170943ce87ea410d20aa9386c9f3fc2bd29310c3cec7f242dd20b310554afa74deb2c69cd5cef4e743e6e0c7f06b78248c8535d39dfc20b6105a53af3497eceb960410ddfd9d8f119cc74d7aade1d0fc782a6413c27719474eaea742b760bbb0fdd876ec2f76087b057d8221c3c0e169d78c0820a5d00a0b9f428e87ea410d2ba0d754e78677181a615b05bca44741af1fe9d8fb6a76b37d3b0829043482c543f5216ef0598b14731d3b0aeb0f7585c2c1516095b05558fd6d2e39c69d84ea87af41b2a7d64dd4ec296c15160aab4b8e7aa763f920aa9314c8772c2e1608ab4b8e74a76105e1f6d51b678a763c320919068cb7274149ebc9dc64eb34b3b93bf49d0f2f82f7c131ef349464ec2445b019f49dd44e82ccc19260a930f9b8243c4e421dcb0b85828edb01a16330f119f663513b1fc96c06876855e3a09110f08b6105f0820aa90ee585c2c115677bd5ae687db4157a94c0d78efb6b43e1e0b970b5b82e3dae3b0abd7bf465c77085a1da104f09dc641af215bb061c876ec6a7e0afb0f6299264e1864b1d05aa8eaaba63b08b50aeb833dc2f9e095f0f9f826fd9a3a0d190f6a85e3d049acb6ce68ee3bb596da924d6c06876841a221faf528ec788dbc39c51d8ae291f230a3b0a3d059885924d729d91dc21692c743d8a17311d55828f416aaa5810b249476b223b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x83f6e0182d142e8a1f45046287b5411de0baf55b6835b416da176d0fb685b7c19be1f5f0b9885b443f620afb0b7d87bec3b7617bb043d8239dbf7a094705c38a825f9d1f1038414a10b53d7a09e5056b87b5c16ee1f770ae782f3c1abe0b5f04ef87f7c107e15a96e0182d142e8a1f45046287b5411de0baf55b68363de6da16e5054c9fc7506daf9bd064e876ed1a7208e706b682db42eda2a090b6f885fcdee5dc03cf5e8279415ae0b770ae782f3c1abe0b5f04ef87f7d07fab8bd4f5e8279415ae0b770ae78357c13be1fdf79b6834353ffa0baf0b7287d941b1e1e9f05ceaf60578dacfe905b6a59833ffb1e237ebea7af41b1e08e50f4fa7af413ca0ad705bb8573c1abe09df0fefa2465e7fa0b6d0b4ebb2459122f18174027cff73d7a09e505bb8573c1abe09df0fef954fb07fb9ebd0ae78357c3fbeb1bd79b68343411629ebd04f282b5c3dae0b770ae782f3c1abe0b5f04ef87f7c107edefd58fe82ebc1a22836d064eaf1b363fb9ebd04f282b5c16ee15cf06af8277c3fbe1e2329a977bf73d7a1ed70fbb82f3c16be0d6d05b685db42dbe0cdf40be82ebdc1fa1da1048896e441b1e15bb0edd8791c3d3a9ebd04f282b5c16ee15cf06af8277c3fbeb36d4f5e82b5c16ee15cf06afb951415161eeb0bed820a42e669ebd04f287f94142a0ad705bb8573c1abe09df0fefb8674c2b608ef05bc857142da20c590b82783f786fa1dc37ebea7af41b1e0a990b4e85e75085a9ebd04f282b5c3dae) (ReplayFast.packedGroup 1 0x4f5e8279415ae0b770ae78357c13be1fdf6e0187b5415aaf1036d8182e75d451db03841485ccd085a9ebd0ff282f3c16be))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 11 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 5 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124)) (b28 : f 28 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b49 : f 49 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [56, 65, 85, 86, 97, 99, 106, 113, 121, 128, 145, 175, 193, 212, 215, 248] := by
    by_contra hno
    have : (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 56 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 175 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h56, h65, h85, h86, h97, h99, h106, h113, h121, h128, h145, h175, h193, h212, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b28 b32 b42 b43 b48 b49 b53 b56 b60 b64 b72 b87 b96 b106 b107 b124
