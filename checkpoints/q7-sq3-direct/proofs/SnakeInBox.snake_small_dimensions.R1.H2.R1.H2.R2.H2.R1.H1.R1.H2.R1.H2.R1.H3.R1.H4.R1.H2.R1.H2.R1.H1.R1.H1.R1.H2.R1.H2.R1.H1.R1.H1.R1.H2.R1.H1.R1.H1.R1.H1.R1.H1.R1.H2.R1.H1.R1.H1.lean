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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565)))))) (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 1171471) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 81604190059559036492267526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198828687))))) (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 97316510998665))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 30238650327047) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119309428007063)))) (.fork (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 12550627475))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 126945623549545180858433668))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005875298439) (leaf 127550160291364786691915910)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 1417261) (leaf 33538124898317)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 95119232770189) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585067)))) (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 131404458746027)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834789) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702591025301) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633258007)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 135802102669463)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 106115288719541) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 132990990575935767857922200)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125907571875973)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 98530627489893313900199942))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 118211393151111) (leaf 1646665)) (.fork (leaf 57730333745223) (.fork (leaf 57730333745221) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 119311039013061) (.fork (leaf 128107668906181) (leaf 128107668971721)))))) (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997)))) (.fork (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 121510062301381)) (.fork (leaf 130306155323589) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 61029271330891)) (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405666967751) (leaf 113813078204559)))))) (.fork (.fork (.fork (.fork (leaf 122609439694991) (leaf 131406606491791)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 64327403610181) (.fork (leaf 64327672045637) (leaf 51132995510293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 122610110881943) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 119311441666201) (leaf 142662397308512430324252824)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 53332690051105) (.fork (leaf 53332690018337) (leaf 53332555800657))))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681061)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (leaf 128108608430249)) (.fork (leaf 128108474212521) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616))))) (.fork (.fork (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129722695761) (.fork (leaf 62129722499121) (leaf 62129454063665)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 113039213249465437307715638) (leaf 140204310323383))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816699)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 141304224768237) (leaf 139105067245805)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4292895) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4260159) (leaf 4292927)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959)))))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4596271) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456839) (leaf 4505991)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4424089) (leaf 4456857)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423))) (.fork (leaf 4555191) (.fork (leaf 4473273) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4424145))) (.fork (leaf 4456913) (.fork (leaf 4489681) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4440531) (leaf 4522451)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4538839) (leaf 4424153)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4506087))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4588009)) (.fork (leaf 4440557) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 4424193) (leaf 4489729)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267)))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 1925155) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 94569274638376)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))))) (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 98967589650476) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206)))))) (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 113263388508236) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2f5e214f00eb40776079d01f540fb80fbf300ea2adc0ab4604770368173a515c1281199cda102f5e229fc0f3c07d603f0180750a2c0a2e051781460156e07b843d736da80b6a05b605b702dbc1f6c87d947d7a2338116c08df437d237d91bee8ddb06ef01bc00e705efd438a01c3824152e7e0940da102f5e214f00eb40eb703bb03bbc1e74079e03ea81f580fb80fbf03f002568c03a85160517028bc0a300ab703dc21eb9b6d4078d6db3a29d809942e3f2db037b3d0b920ddb272c21ce00b6a05b605b7048281f6c9fd0677b5ebc429e01d680eec0f3a03cf01f540fac07dc07df97f81bd1c5ebc429e01d680eec0f3a03ea81f701f7e5b6742c297ff00f5c8a76053781e351f2e85ce206f16c7997f205b686690c472faf97af10f1a853807cbb7af10a78075a03bb03ce80faa07dc07df93120bfce85b605cb1126c891240c7a0175ebc429e01dd81e7407d503ee03efdf9557af11e7407d507df97b18b6ce8585023417af10a78075a075b81dd81e74079e03ea81f580fb80fbf03f017ef4bf8c07ae422296d810b936c7abd78853c03ad01dd81e7407d503ee03efc188ecacabd788eb7077781e780fac05b502db02db81f6c87d96fa001eb9bf06885b0222089d90f1a8dda46ed8389c172e5ebc429e01d680eec0f3a03ea81f701f7e5b662f5e21d680eec0f3a03ea9454d0d140d7706df01281199cdebc429e029fc0a84075a03bb03ce80faa07dc07df9730c6d4207b8427b228e8116c04d1141d5f61461d97d7cbd78878d426502e58173c5a102f5e214f00eb40eb703bb03bbc1e74079e03ea81f580fb80fbf03f01126c891240c7280582bfc1f2e99794248037f91bb60dda039c4c7a851b97d2d172e5ebc429e01d680eec0f3a03ea81f701f7e58180daf97af10a78075a03bb03ce80faa07dc07df97492f38d7af11d6e0eef03cf01f580f1a84ca2f67a376c1bb40b9eb6c95a102f5e23adc1dde079e03eb03efc0fc004f0051d81114b6c085c92f92a30ecbe5c078d42652fb7af5e214f00eb40776079d01f540fb80fbf206f5151ad0817af10a780f3a03cf01f540fac07dc07df81f80bda284952f77a48290c4c073846ed903781bf40e36074301281199cdebc429e029fc0a82075a03bb03bbc1e7407d503ee03efc0fc004ac066f10cd088c40658b6470401425023339bd78854002a103adc1dde079e03eb037681c5c0411427527e0825023339b4205ebc429e015040eb40eb703bb03bbc1e74079e03ea81f580fb80fbf03f0103784bea08ce046fa116086680f97506b2842197fe8c7a1fc22249dff057af1173c1e3609408cce431f01790bd788a7f02a00337819bed0d6bd78853c03ad01dd81e74079e03ea81f580fb80fbfbd1d5eb244cb01d401db40f3b079f83d381eac5d3d2620dc2e8200a1281bc50881f044702258112e044d025701d340ea20eb6075d81d940ed2076a04ab974f408d05e91442d97a5d08880445074f23a9d098b714a1d7e8b6f2ceb0b8ccb5a688871d4f5e8e2db621616f45c2618098a5c75b3915e70424a81738b628c0de2e92016d40b6c0b6e2f402311ef38c3a9d147608df437d237dd1bb606f0039c01c38b4204bbf219a03ab90eb0c3686e431d8fb87b0cce42f203a7909945e54461d8deed0b6a05b605b7023791d8c8761437d237d91bb60dde072b81ce00e540e6e2f2b82d1d0b48867a177505ee6d0802c5da26d6840bc740ea7451d829d8672086fa46fb237dd20408ddb06ef01bc01cae0738039501c3813eedd4f42f7368400b6a05b605b703b19bc5e1d86188e5e3045bb823791bee86f003928deed0b6c373b1d8d37380ec35e2b030021600186c2d9e0bdc8aef030685a4af12a3bd80fd171960cccddea42fa017d40c920c960336033681d9e078403c301ff8bbde5e07426286e190f288d3b469f234380d1406892c06a216cbbfe266f422201fc516de05ca5b015dfb03fd374f00fec8b6e151ab6035bbf207945337a11100c481fc60b6c5df5546b5df64278087cd6f1d60ac3dad77c40fe2d855062387b582c2818920a6c1458145c0a2f028c02adedb5d7628bbc68518055b974f5b97e5d391fbd5da842da816d816dc0b6f2edb1773cbb585dd72eeb21e00bba63c9a1ddd76d2bba488e6076ba1316ee5d76c4bb9684c5bb5f074c03b201d89ba741d82b01a885b2ee1a1e081f9c0f266edd171487b3d76fd0ef40fc66e9c07e4aede371481daf76bebb729f340222ddad83d921ec51dbf74ea1db607a6bac10fb703ed374e83ec43be9ba781dfa0f22dd3a0f210fdfba8105d003c083fbdba743f9eb5b65cbf2eca1766d1d8e0eff03f303f79217687926c2a81b49b3ce3d9a127e86666ecaa29e814f60fa77d490b96b629040042068265c099804cd074f81db01db6079c03d2dab1824a975e511cc074c076d83bb80ef407812e9e975f916de5c980ef959d62c06b6c79088805cc0ef9580d442d975c50a2c0a2e051781460156f6a6e0800dd5c42068265c099804cd074f81db00f3807a503d30203c17ce5d602c45a261c0989722a0b6c0b6e07a3b74f03d1575390eb80fa703f303f38baa485b605b701f91ba783f1ab3ac5af742e6245285cb58b9ae4f01110110e496720869043c81a657ce03d82311cba7c85b502db02db80fdcdd381fb759d668050ab7b7710b4f02dd02cbee9c561547b35728cb01a885b2e8f2111444ec887b06ed21bb91bbe8ddb06ef01bc00df40708070b838bc1c0e07120dde5d228344a6e1e8afd748114749926b42004feb89b5a592e8ba3e9c1fac07e145b781732c5f424fd0940dcea427809929110e414d06ed21bb91bbec97d208790434b94a49672e5f962f51bb60dde03781031ca2d04489224d87cc90df4070807038126909329bbc0487173c012be84b0025529b0c7f9e897a88c9093f44bb011980954dcbe135edcb1ae72a3b3c0fe287b543123650a08790434b94a49672e6f9034c3d84311c5c662af56e1e83c7d0994043c131db72e0b95c0dda43772377d1bb60dde037801be80e100e0705cb1031c0940d00b03e73714012be84b02c175cabac0c0da8409ecdc4409eb0b6fb5b904a042580151812be8f7642335c51835d235dd1a1c068a036a01aa836bf71d20ab88bd742a6a9af836921a280d5571d2127e84aa5328834ed1a1c06a8b8e907a045b7db6284c381310098a5c9d43c937262d2cd725d1f4e07de03c63259d08896036b91486664324819281d9e0784084e234ed1a1c06e22c06a3319188e99be127ed80d442d971e90888088720869043c09548d3b468701aa05ef659d645b7817aa0ca56b6d1e1e074e076b01e380bd52fdeb420085b021e098ed09ea8dda42708376c3f2a06fa051b899246186ae3442ab1aab82b403ae80ef20f3e03ea03f3c0fd85c59426282adc1e3cd920b6d35bb82db4b6491b01a885b022283d7d188f70f6147493e20bc4046604932a75ad080b8d1146e08ce0d55a17880aac40d2449336e29b698269cb0460bee42ae230980a021916080085ce28a9b45a0a45a4ece034501269093284f5427b2373c0830042628ad040e8200a17b9132c099e04cf813400ea00752076d01db81e760f3f07a782fd817f65bdc079737000b772858506239700cb7c00788426502e78989032b242db01e91172c40c722449126c0c7c500b079ba65e50e0286f2039301d00189ea01610b6367e2df80788856302b1c157605602ddd216e00b6a05b605b701e911e8cdbea442d8d9f80f108c4702e7148b4818e516828a9a1a2a8f6d6f7c0f308c472df001e210a70053a079ba1e699884d9e60b9d47ca0940b6d744ab36dc827816ee50b0a5bce453b014e4b3d2078843cd3642d97f240de02db02dba5dfc1281418e0a3b027c21c310e1c8ddb037801c081bee1bbc2ddd216d40b6c0b6e0238a1e911e8c84661a2c895f85cb590ba06987a18200a17b90a2c0a2e051781460b72a899604cf0267c09a0075003a903b680edc0f3b079f83d3c1e5c87985f1296e780f428b6f2d69a29d9f4d41614088a04f84563829d8b3d25b1742db02db9f47d6e411d6c0fa707adb61564b3d6e310ea207966c2bdb15adc3a1d701d760f5e6ceedb1c8200a1281b4205b6b440f82238112c089703a681da81d4e87556db716dc17c10844502650ab089cb085b5046fa1be92480830a1d7e8b6fb63b0ac71f041034c75fd603510b76a6e0fc48b6fb29340d31f5f0b972c0b9b5f8200a132894cc3a7c0f396286094084f02dae2256ec06c1281199cda102c06a25780a780a7f02a0015040a84075a03bb03ce80faa07dc02560337819be5b1f42db02db816de05b807db21f651f5e8a3b2d9d228bc0f70bdf10467167997c127e3ab4205b3714355918831f01790b4200626090521ce11bb60dfa071b038fc1d0c0e96034282b3d0994078d42e7103780cb04bbf03e1214a10a5289b7120f0b96272c58b982e54e5882b403aec1e7e07d52ceddaf7ad8a33962c85c3a7ec50c1001b6148816044703af9b61a8518b6195b0b2c2a8ea68278379b849fb6bc509e005182ca496bdc9cb284a41f15a1a691a6e8d0e034501b380da806e60369036f836bed946b4200ebb03bc01de81f9c0fd7b1b35aec475d81de01f9c58bd1ebd5ae7672c21d341dbcd8551def5ae543a6d8b98200224fdb5bad9134473811d01dacd168a3fd0ede9cb30585b5a704c5055b81d381e3c0f0f03c601e480f11675ab56005ca2d6316b20b558078947af01e581dbc0ea607adc90c84cb03cfe069c1460b57c899603a803b681e760f3f2b2f8788ad5e23e9ec5f41001b1b489970266013341d3e075103b603b6c0f380f3e03d359e283d281f984cf659ea0f2505ca2d54a3e9e4b3c1001b54a840a040b40d3ad081628481a68568075d81de00ef40fce07eb9629acf0569410b0a0b6f2d4596a01132c0750076d03cec1e7e0f4e07ab03cb99cb0888702e68788829e01d680eec0f3a03ea81f701f7e07ae672c2221c0b9a1e36b4b088872d39969ed0ffd69a6b4d285d003b201e000f4c0fb707e7169a8793422380e9a0751075b03aec0eca0769074f2173672c41736c714199992fa5a592d2f219240c940cda076781e100f28af35198f410d2087925b092ce58a1b17b0ffa82270f5e03cb03b781d4c0f6603da83d6c0b9539665bc65a3007af83d780f2c0f2e03d703b781d4c0f6603d823d5d1d4e0edf07b383d6c4d8a8444113b237691bbe8ddb037801be81c0e1bbc05cb963890b6c0b6e03d9299243d8c1005088a1f3c0f99221e808801f34106383af81fbc0faf075f83eb81fbe0ef707bb21e8008228dda46efa376c0de006fa070386ef0b42a0b97b1c705b605b707e540fdca4f81fb705ee466722ff817fe062a062b0315c0c580670033881d981d9c0f06078381ea01f7407e907fb83ffc17ee1be42cf8a1460156e4e5843da36035110e04450793a17343f85675881a607f06c06b62e50b9c04441e4f05cd7bdb0a7602e707888345328190cba80f40e18d9174061080f05f3d88baced96774b3ad636616de58550fc359d905cb878eac06a1730088c1f860800898604c381310098a59c8475d81de00faa0405020401e39b01a885b216f04a0466736601b358854002a101dd8370c8d3b469f21a81b0500d0e034501a300f708dbb036b01ba014741b5f0f340dd2c3f228fb643eca18d8119cab9e080284a06cc206e191a768d3e4350360a01a1c068a034601aa01b760689036b01ba036be1e680fc8a323d0c6c0c5a19442216c4a52580d444b0225c08980ebf476321d550a34193d437d237d91bb60dde071701c50f80c1d341dacd80d422240f4acbaa23980e9a077603c003c180f0a0ede476b229d881a303ca370c8d3b469f21a811a1c068a0346036ec0dac06e82caaa3adc1dde0fbb03f001eb90f1a8a76051d8221c97ee9fdf086e91ca80b9205cc07db26e0c0fb28faf43dc24aa66285034cb296a6222c06a1da81d7e8ea7486e828ec3706f8221d3c26c4b01b056803af01de41dec07d603f4164ad130c04c50dc3234ed1a7c86a0468701a280d1806a806dd81b580dd03e9d6c1406d7c6e960c8e4647a79a00c6c3288442dbe6cac5cb647db24685cd1764a3c7910b6e316b2403c7a172e0f1e43f12111232bc3d7db232849502e501f89088d195e172e3c7a0b73609a18f409d606ed838b851356035b21e077c03f158e0822316430933f637a933e3a7a080285ee44cf0267c0ea4076e03cf03d3cb1d2379b606981e851476499f03c4229d8099404f8438621c391c3c8ddb037801bc80e040df70380963b8173c416216ee0b7607a321e91b01efa6a10b658e407973597c5c6698ea81a6831e0ef963829cb2d8ddb1bd07f003f958db879358bd985da1905ef6c3f7ec6cc1891ef6c1001b17a4e5942b482b5c080a040802f802f981ebc85182c5f01f85188e5609632f8216cb18c04440f1d0666585dabcd40cc8867c066da1b997cba1ba2b168199a09e058a62b9b362dc7bdac6528b6958b55a5cc161822287e19a5c8c31d0d8086c2468701a280dcc06d206df02f6917b68c8f4647219f8f7fc28b80ab457366515a11164bdc1001081a099604cb81330099a075103b603b6c1e740f3e03d301ea00f54080f05f39622d0a3007966c429603510b761dab102d88503cb3603510b60c4755eb580d5542211180b981e82b0a807966c06a216c4cb8844516f28c2ed0f40ae31232fc1688333228b84cb8af350222899295bca06644332ac2ed0f408ddf433e01bc01c0e1bbc2c2e82f6917b6be52433a01b9981da8d0e17be3f1b836821b491a1c068a069d81b0974c42dbc0f408445b01b093f427801460b05885b502db02db816de0f4743d121e81b01a885b0222021ec44ec8f0f46ed2377d1bb606f017bda1be81c0e06a843552355937780d0e0345034581a7606ce06bb81b480d38515c0255225d83556b8d2188f60a6172e2e2043bd2a7b13cd0d3e59431b8385932164915df010e172e2e2028a9a1a281a7c06b906cf8373cacc258156c07572185cb836bd6ca69a5e127e86666b3082f5d19fe097e154d063147df0a9f4a6b04a0466735cd90ba005d402ea817580ec8078003c101e981f6e0fce03f401ff00ffc0ffe2be721614afce0f676bf482e5897ee57e3453b15f350a2c0a2f02ad03ded099412a90ca081fd116dd28ae0b924bf7afcb05180623d74e827802e781e4ccbf92be6a1458145e055a07bdb267d0b6a05b605b70321c0ff087f4658b02338116c0f8f446fa14e409b2408281a63f7eaf5a8c3b0623843750c3c0620062303d9d0da886d647efa34380d14068e0368034f8370c57b942e482e7abd942e58af648a762bda0dd362da416d850d61fe21e4ccbf91f8ea16d816dd4546ae9c0f676bc482e5897ee3738206f0dee90fe885b502db02dbc0b7007f847efa28ecaf20cbbf219a10da00fa28aff1435a48290e72b46b46ef0249c1ccc171a1e4c8a76026504aa408e28464057fb44b82e492fdc6e704489206f145a0893637ba42da816d816de05b803fc23f7d1476573f6baf01001127e866665df90cd086d007d161b31122815fe055c6ba8a2af8aeb82b1102a421269a3fc84a12b14a1084a4a40917466da1a6119f4ff620d6ccc941add09fe0467013a416ccb0c3072ba1cb11bb60dde038601ce5b9142338327ab44416cd04f005cb12fdc6e7044892063945a0893636821bcda3f7d0b6c07f86b9f35cf4173c3c9aae78d1efa2a70f2642651402c15fe07d1429c343c849fa1999988056ed42e881748174c0ec7077f81e040f4a07e607e783fe81eccc113428c0311c0b0a0b962b8f21314a2a69b4b17af0792424a811a0099456fa429c014e80fa08f8e45cb15c441fce8b6e8f710b2f032a019950dc48dc64372234380d100d16036a0359c0d7c06cd034803558ade88b8642e0aaab1156c08fe1fb8159a44f342e788f788b961ef6a16d87cc83fbe17ae86d243450371c0cc88665432e3946849fa1999acbc8a7a053d814f814fc075903ba83bb80f380fa703ea03ee80fbc0fbe04a303d6d92ce85180623816145994078c6b6715b440fb08b6e7d89566b05bb95b343ed416e165341328ad3e8ac6055d815800a70053a145a040b11f2c87c1437d237d91bb60dde071701c50ad5456af4371237190dc88d0e0344034580d0c06b406ad83558ad5caab2172cf8ee4656bbac07b7a22dab35410010da886d546d7a34380d10068c0354035980d6a0d17465f0b961ef6b5a290da886d546d7a34380d10068c035401b880d6a0d170332a3298acc40f965b44268a508240b9e9b5f3b444371237191b8e86e4468701a200d140d16034301ad01ace0d7706ab0846d0bd2567042908661d0ca82449047f03dbd46560a3a16db0f9685cf06d0d183e0bee465344d982db3ec4846736fc8200213c4084404e5021ca2fb9104efc3a15ff5522127eb7480ccd3656658906666b14217d00bea0648032481928192e0ecf03c201e180fd80fff066b01ed50a300c47066321b891b8e86e5468701a280d180686069d81ad00d9c06d2069d06e186ca0aa3542da816d816dc07fa43fb358ad172c2e1303ca21328173c0aff2aa4134110fa4857812222243a645c42710bc00b964d83040069c1a15a00ad20ad702fb01d700ef0077a03f483f5c080a040802f802f981ebc85180623958240fc28b6f02e60c31d0d8086c2468701a281a7606e6036906e1928fc1614172c55f507e322db84ba655f7237421999130e04c40dc327e45200ab2470687103b50dc4a2b28dc6a101370d0666459795761130e04c4026286e19200a878e43502343816ee068c06dd81b880dd006644332b57780fc885b61080a339c647c19990ca20cdb465b82bfcaa901f32aba6865102ec01995660217060cccd565066da1b991b9c8dcf4374234380d10068a034601a380d4a06a8035d01b300da006da06dd81b881a4e0d47035a836780dc206b10350019910cca8c9f032a03e190a3c556e42da816d80b7007e4449fa32e914ac55792076811840c8a8a370319227f8ab340bd742ec812a9153c097f42ae229680a02a0ee127ea53502f2817810ab885c244bd02a1808f40a5b4270956090df48df646ed837780e220e2e038c038dc09fc05201b3d22aec294c40b14bd88ac703812381d1bb606f0071b01c65085c24fd0a9c04e202ae2a0ed09ea8a5b426c210e50a8c04880955093f5a4b82f69191c8cba42f0294d412f41e1f82110cf72aa801f910b720aff0234155380f988cb7033221b891b8e8d0e034501b980da4251f6aa181e3909940b9ea48b05b6031cb26585a782bfcaa90078e6aa0b550d28241328173c04902682215e2645c1254a72e093f433322bfcaa1e8636033e033f80c7406644371237191b8e86e4451b823381a1c068803450345851682e221fca834981a8c0d4e29cd235b80d9a0d7706ab0118412ec04a102ae2db7812fe87cc427402a9c09ea849605c3a19500a9089fe2a44897b111bea60944ed9aabaa33a34381a8c0d5703570375ca734d43969cc025d80aa409fb44fd21f310d0089fe032d152c90aca055e02b082b18a9e286fa46fba376c0de00dda039c01c96a44c100509408cce6a5b953491174046428450287d09c20535438e238e90e3c8ddb06ef0379c0e5206ee070301cc00e8c07340208a257d16f6067242bc017700b9085b0168f04a042f72237908b0045a0d55a257da01c8e064703a376c1bbc06f006fd01c241c6c0e47039f01be01c740719039d0241c10b48a6744ef1522851fc2438124e097f4d55822e846f4a2d05c443f952a44840b14bd88abe02b102b1c0992070247032381d1bb60dde0378037e80e120e36039f038e80e32549644870249c12fe9aab045d08df82f73510114ce84e1051fa287d117408df422c06aad120e09de284336fd8200a12810bdc8cce437d237d91bb60dde06f781c080e8a0e0e071b81ca83778095f4339211680a9805dc025d211e89db80f864537024180822846404938216913bc060045779405c2c8c19990d3406a8035d01b400db40dbb037102f5d0c8a86644332a2eb80b800c5a03192196819f60cb7064f81950a3fc855c43e623e19121c0a860280829b813cc84e12a1e151010df48df646ed837780e382a707435102c52f622af8552c381a0acc055e154b3a1a8693035380d5c0dd729cc01f31a734897602a901a010cb40a370250233395c44540e45d702f5d0da286d246d32369d0d10068a068b01a301b6c06aa06df835e80c8a855c43192140413cc84e84fe934fad0df48ddb038101d14657a257e0802893f425034f153fa4850e445d025dc09c253eb437d237d90df8d3e746ed837780de40aba055d82af8157e0702070701c8412be845a1b80012e90f72847a276e03e19120c04114493b1bc92f634e311c0c8dde0df104014250233390df48df646ed837780e04071c03a2838383778095f4339211680a9804ba423d147f91a6c8d37434401a280d9a0dbe05c3a1915193e0654062d0e8691f0c856404832af48200a128109d008ce055394e9c0cca865407c3229b8a75a86fa46fb2376c1bbc0702038e038383778095f556c811680a942af2097525ec446fa381935568dde071d2ad986e32371d0dc886880345034581b6c0d7706df035580ab886455222a83b9b0109b04802c2a7e622c19990bca0bbf067d019910dc48dc6468701a20200a86cd5efb08ba0230a118111be8550028726aad09c2092710b50400449fa1999199cd32544cb81330099a04ce074f81db01db60f3e03d401ea8101e05f103cb21460188e283b435421aa50d548d56468701a200d140d160693034ec1a8c06ae0373036d81aee06d206df01b90370c0b960332219957ca48c9f02da816d816dc0b6f02dc03d1d0f4487a043288336d19ee40ec033e033ec19f40f364322a14380ab88bd7462d018c908c20a8605d70176413fc0a37046702a9c0954897f448714cb1159c1bbc438121c151bb60de703a403a3d8d94d9352058845a037d2a4e11bb60578207b0400449fb490d0812088f022481d301d74076603b401018094a0ea66086a1460188e05851f62216d40b6c0b6e03b121d81a614898602629491c3a742e58891250c228b401999a492d2fa46dda36f91a1c068a036a01b981b8e3f895a420664833322bfca5cc86d4436aa1b591a1c0688034501b880d320dcf0332219959fd00651048b8336da3fc8cfa88c90666694f01d51116c0a3a145a14b24a5a252d7066da95e80dcc864546870f9d5febc17600ca20bd75fc4a17810d14367e17bc0ca620e22fe250bb0068a05eba367c2f0412810bdc86664667233dc199e52a145ef01804194c41d1430021b891b8c8d0e034401b280d9a0b7a0467031e811be86fa46fb2376c1bbc070203a28a0e51c1c070a039506ef00ce48956031a017705550be71152c84e085f7307e818dc19160bdcd24b05f72307ca4d4847a047d81d59a4e88c6e065b019910dc48d0e034c035f80db20afb030b21394146e0eaf448b8a2d07f2a0a6e024ca180109e20aef050321645150c060a060b814a91c6c8e3746ed837780e040df64bd90666604a0336d1b9c8dcf434401a281b3c3f8942f044648333212610934cedc2929102dd0dc48dc6468701a200d3006b0036501af80d9a0917428f02de886dc04e5207602e1d0b84867419b706e646e7234380d1006e2034c93fa048bc269c18bc14120e9c84ca05cf02bfc9a0885789b5f0400449fb47f511cc08e7023a011d40ef20f0603c283b7981e88518062382e58a2d051fe076b3484d130c0ab605cf522386df21a280d540dc7027b213d50cca8664460701851236cf7b5330e32e102da816d816dc077243bf23be94c6a8aff06ff334111bb605782662ced99bcda16d40b6c0b6e03bf23be909940b9e057f934110af04c8b67200cf25091c3462022d01dc19db24edc131a877282628498a6209440d0b9c4bf928fb347ada3e83b7e81a607b0462381460a2a6c0c728b401a281b7c0dcf28ad2e138200224fd0b0a51501bcdb1224893640de2063816d40b6c0b6e1b23945a0a2a451c442509472c8668047c024d2126108420917434c21a651a1c068806dd81b880daa0dce816f515343450367c1b7c0dcf28ae34568ec7c24fd0954897628ddb454d0d140dbe06e7945690f0417b91ebe07b603d921ec515fe433425df83d6986cc07ac4537112280ab88a8628c621b991b9ec1cb468701a28183e06891fc4a967d193e0a371fca8a2d0119c0600457781645182e5190021d220fc121e1aab024c2237d08f42af71bed040042090209c64b145e20800866668af8336d4b3e8bbf05ebb45b4081c84120413810540930890e28bc234380da80dd71568100a20e2c10050dc40664432d028dc5c4408ce05538104513b6439b55b3090f2559a12610d4885c08027069a469ba34e91a1c068a034601b500dcc0dbea2a906864687036ee8ad424fd09429b620d0c8d17468701a300dc40daf816f06e5816f068959850c47217acbbd828b014600ab0055a1ba523d7c0f6807b628a32321e4cfc1001127ebb18658b016d40b6c0b6e064301eb10f6487b142a4823387f2a28b41711022d8551e08df437d2376c1c5c071c288903d699fd086e246e321b910dca8d0e0344034580d180686069d81ac00d6806ca036681ba80d200d3a028f0fd5c4b3ebe39200d010e9082a437510ee04aa8200a17b9154e0a6e28838ff850af00aef0208a1801197cab660bdccc44030021379456c2e58a1fe8b6e23293deda72d211a0a1ec8edf476ba1460188e368205cf077ca79a21614a1aa50cf286a2de6d8912449b2063815940994098f0dde216d40b6c0789478f01e450f20870247032376c1bbc06fa037c1402c15fe0f1744670237d3556892704ed885a8623d0c8a8678de6d0b6a05b62867408c828c50c89bcdad91c8912449b20639431c173c1e269fc80b9e078f01e54a1801e421ab4cc941ab75097685d3402c1e2e892704931aab8467023790df48df646fba376c1bbc06f006ed01c081cae0738037b01ca80e4a0e7f284c212814fa484014250217b90c7c0aff02e20249c0b68841142bc0ff859f368c2e025c0cfe0627d402c78bc24fd0940d07e445b0116008b4078a6844215340abc055c556581519fecc119808c86aae9d228ddb998705ee431f04254a10225710a553737607130e6471dc2bfca0160f17683c14179146ea2d208028e47439221c957f2a8ddb06ef01bc00abc0561051d037681cbe073203a293a451c1c0df703c522deca03c04ba446f211e808c84edca041040142f723339a022d035455d01578157e05551711040b10df48df6437e2376c1bbc06f206f78397c0e640745070701d240e420b7b280f019c90974b700023d01e299db80f164483010459e7604640332a2169193e09de54e505ee681722c780af00aef0300213ba002417b90b22d00f46ed81c701cbe073203a28dcdc16f60600430494078146ea4e2082289061e2d0cce45d70177017ae867245dd819782e4412810bdc8c17030481828654414aaa01c8ddb037d2e34825021c082fd13a46127e86666647015719fd086e246e3234380d100686034c01ac00d6806d403730375c1adc06d82638a333c196e25300200224fd09549d84123201a0155a0040e463f82fb943540ca602bb06088332a1991194c06519f6504014563015901576056005cf03c780f2a07905fca8dba851682e22081621be91bec8df746ed837780de006fe0381038581c5c0718038e0395c1cbe073203a281bd81bf60e0e038a01ca81c7c4f940208a11900b024fb0279d819950cc886540653019441e2c8a6e078ba32dc0cb8920e0802885627d5a22d809fc9f82094085ee42e20249c092405b445b3229dd12becf97025d229389f368b3f05778dbf9d0d417b90b228b4e4617161286672177018f619ca080284a042f72207808b0057827af33dc514dc0531078b33dfc7fc2892602e20cfe012be8600425d230b80bb895c208f404a042f7233397fc28484676e024980b8804b803c52f9c50c6806096495093f42f723c5d0928cf3f057f8171012ec04661ff0a16d10954cc8e0617015710c0085460304814283c553d2508f44f59053ba241a748c1281199c8a6e078b22dec0908cedc057f825580970078a5f38a18d018ce0672554ac005841f33cfd14dc0a3f1ff0a17b967f018ba430c830bc29b429dd137604fe046736e38200a1045107e046402c093b8d09c2c6f20802c96f206983c7d1fb687b043f101fc80994051806238de6d8912449b2063816d40b6c07ee676893c05158c0abb02b001270126e2e220816210450df48df642320376c1bbc0e57072f81cc80e8a0e0e1b26a333908b404ba45d70177017ae8b7b033922eec0b0805c8468305b48200a28dc5c44102c5565810450df48df7441f811901bb606f0072f81cc80e0004a045bd8247c0b0831bc449d213849dc606654332219500cb407c442e4212052ba410010dc486e44687034580d0c0d5633af0a87026901951c27c10051bfc870046ed81bc01bb40df719e384118209011609cb73b220d508d564687034580da806e681ab04014250217b9199cce92441d815e8083c4ea84247012400f9ccc8e02ae22a18146e0472545a01be91bec860046ed83778183e070203a2838388396095f425d331c50bb87dca199c893a46ff237fd0e00903546ed837780de00c1f038101d141c1c0df720e587f1598e2855e02b0833dc9d22b2bd09750a379d1704a043810383c12be85e2023304c2849fa128108e486fa46fb237dd1bb60dde037801c080dec0e0e038013999091c0490049b0257d0f9c883e42581323809a204aa42ae22a1809748bae05eba2efc98e2c4f720e221b9909ca0d0e0354283b8250224e90900048204afa1f1112ec0466084c2d9350a88a2429b8210029cae379b42ad4a2b82da816d816de05b8271783d7c0f6807b6076f81ec10f1287b143d9213289c8c8578057fcd5ca645b39009c8485169b5d449b2063ce3f85634dae8200a8aed127e8dda57112376c14740dfe07abacf2532f22635025803d690f58b6df09550518062391224893640c71b239318c8cae04014667218f89be60fe647eda3fb80f2084ca2701a2bfc146e33f759f8215800a70053a06ed83e790f8ab3cf5a2833238115c048006fb286a0681c8dde07bba15e4083c0e0e038a01d085580142a15fe0a3715658d10d67b08538029d03e7967d687c566470376c435006fa07bbafd7c238c17b99b948565026501324131e1bbc478fa1e540f22a88603812381951682e2206ed83778408c86fa039481cb09ba8256b4577815e00c00aacd46170119016ce85a011bf040142f7216000b0218ba4208a6aac0c121b9545af88dfa6cc01fc81e3e87ee4200336bd08240a371a3fa14e00a7407ce43e2332380ca8055c4332a1b890dc88d0e068b01a180d680d56020728cad0a448fc2146e040142f7233392058ae221a3fa1be90822853806ed8161008c8091f072f81cc80e8831bc45bd8aacd0b8c8c3706838cbfa67b334c41fec4d6f4577815e0146e1dc426c6a2c180b04ff82127e85ee42c9262e90c320c2f060f9072c98e28cf726ba214e00a740f9f43e322a7c0ab8a1a802a201ef10954994144bb01be91bb6aafa0802905f0208a247c988641920802cd55440f017b99ab8858226b202c9931748609051bb41a8723a1c951bb606f006ed01c081bee0a3768e905905a08a1c99158c06f21a06a1c059e4410059a9205904723a1c993b888ddb037902b181bb40701115d849e8200a17b90b040b060208a37691bbe8ddb0378037e81bfc0e4703948791d0e50104f4597018240b48845a19e48d0b11276853a090d05ee466722bfc9a48864d0327017e40bf84cf21559ad0041bb60e476e770401449fb34110af04c8b44870247c091c33c94208aff81355604b006ed2307c09548ddb20e581be898e288de45df815481174097f46a32351d1a1c068806dd81b880dab02de0802a56c5946a391d0e4c8ac606ed81bc84886344f46ed01c0498f4aaae127d079503c8a2bfc99e28a37682304a066609330908c84cc346ed837681bde0702072b81ce00e8a4cdb12b62ca350e4a855e0378037dc11bcb472022d095f8250217b9199c8aef03002307c83964c71467b819c9998a08de46fb237dd1bbc06f0070701c940b24c0e704afa1530a54411680b40a2460df4d142997e10060802ccbd0208a28dd711417b908c84c9c02c821649182c18ba460f81864185c41cb2638b32b51bb606fa06fd4c9698de2d0e1121c092702d003c5d11bccc8e065b837d90cc88dde0371237ec1a1c04854290c03d839221c951bbc06f006fd837dc120e845a11bd0d0e034401b500dcc06de06e340b7854f82a7889ef11ee080285ee6638010450b020464263aa376c1bde0738263d22b186c9cbf95207101641182c1802093c8701437901c9898d8164a0df40dfe081622b1824f53028333437695c448ddb056319eb8200a17b90b208c1602bc018010822861902321a908200a1281082008ee0477811e41e1c0ed743be23bed1dfc84ca049da37f90e028ddb037901cc80e4d313e1474db6a0bdc8aff12b622e394c708c16061798ba85b701460188ed00e196e1a024af817ba1bb6aa766cc6dc76172d2fde080284a0427812eb9082008e60477023bc08f0074c076d83bb80ef40781078381e181e1c4c2d2069877c82c292fe80ee28a2f05cb12fdc81bc4be6260483b5d982ccc2045b74652877db16d10b6c0efe451d81328127487004378037dda39cf6a90b6c0efe4265024e91bfc870146ed81bc80e7007260905373ba27b8cdba5fc9267d0b6c433403ba22a9c09d24bff42992ff7090542a9c421084e9038627f80299414725fac14640b70c672156e40c7370d0b9625f312f9c1df68b6e1ef6a43750da886d6468701a280da00d3e0dc33f478597cbd5853b014e414de0ed7477321dd1098a499f5ff5823ec0b700498602b3006914ae054522771987a5dc12ef01dcccbca455b81568945688b605bb816d8677a3bfa81bc40c70dc3116d10b6c05b8077f32efc1dae84ca19c8b6daa19a1118986cd0e3a09b205490527a842427e430ec2414bdaa439c216d40b6c0ddb077f21be8116c98da911c85160517028bc0a320ab702ac01568958285b502db02db816de0c87256bcb9982f72136808b804fa4285227592b952e041ede0f7643aa03cbc1efc07be07bf83de80ee007b907bba1ef15156408457b40fe545e982e221023229d81edc85c9258b078aa5a581e801fbc0ebe07d701fc00fe40ef703f083f6d0fdc9f9503f8822d85c442a8f046fa1be91bec8df746ed837780de00702071701d141bf60e46039503a1c0e001bbc05cb12d681e3e8a76172d2333971b6d1fe0bdc8cce65a792c580f8884d902a48f8790a14867903060658829c829bc0f88caea0f9d4b4325a2a3fb91feccb44453b4518a55682e5a59ec17b9199c862a062b0315c3c181fd6965a079043c8a1e54116c3f9520458bd305c4408ce057f92ad07deca8ab046fa2aee581c17b9199ccb0a432401930193c076803c281ea81f7c0fd707fd83fb91fec88b604670237d1bec8dde071b92c384c9007ca447d819507fd619874332a12617fbc8a5780ad0539053781f2995d43e9a95683418205eadcd0157605390537cb00837d216451bb72b9695fc88ce95e70471437d237dd1bb606f006ed01ce00e1c4af3457f92b942c8c1fe81f3e87c643b101df81fde07e403ed03d1c7fd608fb202b2661d14ae12620802cade440f015e00af21f51506933cf8200a17b90822b3964275031e8434013ea080285ee4667215b015b607ba43f2a3f1d0fc488ce045b1126111be86fa46fb2376c1bbc0702039506ef00b48867a7d0b48c3255ba15a01d740779079f01f501f9e465742e7499fa4d621614172d2a1e158ef7ca0800893f4210810800930897f4b3b0a760265128bd7be24aa149052aee1163e0e7644f78379c2040f84a4bea2197438621c351bb60dde06ed037bc1c5c06f619e2a16380b184a92426d10db8200a104509d408c7042d2534508dca0be09ada12300a2282f20800ca6142b4815a815ac0ad702fb01d700ef00fa703f301fa41fae04050204017c017cc07b962e6917309462078e648f81995193e065407c3214e409b205491ef90f8787c2234b843f221b415e660d0e6c6f4a5e43d291edc85dc100194a84a3b440b83c180f0a07705d8c2fcd894623b5a0800893f42050223c0950076603b402018080c47f21d8c21d391876061e086ea7e1d0da88b7706870fedd0d1c069a029c810e87fac1d5a94244a3743d503efa515d286c946887a894574a2b4797a3c3d14ec04ca748b148109548865d2592840a127ebb18430f0188021ba86d4436b298811a1c068a1c8201b401a7c248345eda2efcf3bc1e701f740f6f43c6229d809943a3803ec2dce5ed5424fd0cccc9fb429f01e701f740fbe1d8c230ec0c4010dd4f9da1b51175e0d0e03ec21a941acc0b771fdba14e40f8286545b790400449fb271c933e87a803d501010101e0f2f5ef90e8e00f44c8ca1f0883d1d41eeb264036821b450da48d0e034401a280d300d3b06a301ad01afc0d870365036dc0dcc0dd703490356c1ace0d8e0366836d81a3e0d37035501b08630e843a02ef02ef86176849a5790812a90b52b90e0a720a6f24cfa1001132e04cc026701010101e0799479b2a214935c8d0e034701a681acc06d0021d0291d17b4a9bc03290abe17e36bf8e1a7606b4441d410d20879044c92f28a76029c829bc92f6496724be926501e3e87a01ef6a43753e7686d4436b298811a1c068a0368034f81b9e9a0e080086666069a3118132e04cc026703c3d0f328f364a502194881d80cdb4373237390dd08d0e034401a301acc06b50350317782e60173878fc1f850b9925b2172c496c24b9a3ee81f7c490b92d1496f24b6a1ea881a61fca0f5040d30fe148ff92d10fa703f0ab79891f0c31e92ca879c20698faea4b103c3c81a63c7e0800c91d44cb813380f408f2f462309664294245b903cca13640a92491f0332a327c0ca23e1e249a2dd610da086d143692bccc1a1c0688034501a601a760d46035a035f81b0e06ca06db81b981bae069206ad836380d9a0db6068f834dc0d5406c2630f07a2445b1249d377887024703a376c0de0070c071b01c644c90bef30a413473023723d1d11741d9b43682bccc1a1c7fae0dc4a5a61b8f40d307bb2f7b5187610dd4f9da8070404206d4436b234380d1406d0069f0fd1c64c41fc57f7f2de17bdb0495247fa24fd0ccc853e053f01e701f4e09460253019a819aefa720800c8ee42b4815a80fc2ade60587a1b010d848d86468701a281a2c0db7037301b907c861992099448d5247381e801eecb959461dae5a82003034d188c0997026701e891e5e94a1045b01e6509b2151d44eb058457cae976142bd058c50b5d232891a08c3b06230b9687bb4100172b2b75844cb813385d94e4760dc48dc7468701a280da40bdb58620bda8333217d00bea0648032481928192e066c066d03b3c0f0807ec07ff82f7c1efc8b960663a1b891b8c8dc74372a34380d10068a034601a181a7606b403530359c0da40d3a16de02f6d17b487c9429c81364912a07f1571381e510994151d4270813a51b3424fd7be43a380810064f40feca1c60ff506666160a1614906a85f402fa819200c92064a064b0325c0cd80cda076781e100fd80fff02f903358909a4869453b02e586eb62a35461d828ec0994486a03fd2a6480fecb758436921a281b8e331e701a331e0f2884c502e70a3d9198e8c3b03712371d5e6a8d0e034501a181a7606b4036907504147648521a4b8dd600ff487f645bb4084849fa29bc0fa4a87510ee84aa82da816d816dc07fa43fb2a2ac1476408457110fe5451682f68053b081190f92879442e48331d1b8c8688036682bfc0b2288fb54a70400449fb1f188f90480f24089205d102c04a803b402018080c480d42da816d816dc05b803b121d8151560a3b20422bda042e287564262817387fd640de021d3fd68200304408f3e840c03c291f3e068c3a7c0ed91e7e1d7407798f3f0400449fb1f49111e04a803b402018080c47e7453b02e588fe68986055b028ec7bda8c3b23fd1015c3b142e7829023f2810cb81d81454886310ea90a3b1ef6a30ec21ba86d4436b234380d1406d006e79015c69041d8a0e9c84c502e70dee9891240de030f0188021baae0b036b210e80d140a3b1f97a373c690408fb0fc3a1d895ed01d5a8220479f5fa7229d80a720ed643b9213140b9c3feb7c5707660783479f849fa19990ba205d203d281f981f9e0ff707fd91ee81fce8b6e8f7347b305cb02f590da08d0e036a04375ef6c16d40b6c0fef451d8a2ac5e982e2217b40fe548108a04647c7229d80b920792426282f5d0da4868a032a3f898200304408e528986026201314098c0ab60dc3234ed0d3c8d3e4350234380d10068a034601a441a5c0d5a036301b300da00dbb06bf81b240dac06e823bb22db80bd405e923bc215a415ae040502e0a17090ca823fe6c8e474e818f474623acb1dc46c8e474e3fbf040042b4015a40ad40ad6056b817d80fd20fd70202810200be00be603c723f1914ec0a3b05bb8a2ac7470349643dca17246c6cd1da8ea2856803f483f5c0fc8878e47e322dda263cd91c8e9c0b96818f0f3e03d503c3d4c320f2f43d1229d81476e8e2172c4735239c91ca91e7c07a803d503c3d4c320f474797a29d81476f84608008569056b01015802c100147dea104462f831f80c3c3f1b05eb216684dfc856a16af10dd6785040062ca91b7d8dda840d04cb81330099a04ce079f01ea00f540404040782f9c8ddcc71705bb0f47833328fbd42148631062f81b410da286d246d323cbd1a1c06880345034580a380d3b035a0361c1b6e06e603490356c1ace0d8e068f834dc0d540dc706df8336d0c720c8e461d91bc81e1e85ce18bbb171853b0b8fc432ea1b7565b0b770f4546e7237482e588cad16d216ec1f928c8cdd628dc08b7707e322e5864c846551567467e85cb46cfa320b1b3008008b96193211b3d0ad20ad702f802f988ca00c8e431c81999721445cc19b71fdf1958ac989fa4c1001081a0997026683cf80f5007aa0202017c417ce468f0787a29d8172c469f2357a8fbd0c6240f94797a30ec0a382e3f1010886dc432e870c46ed83769a31d1aac17b68bda42ecbf1b833321b410da2a1ae468701a200dcc0db6066da18c90c7205de4fe506664667919f80f44c699461dc65f8fea21b450d100d5b188783cbd0a382e3f1010886dcca0c19990b9c3264233ea333c8cfc1e0d42ec019440da086d1468701a200d9406be036682bb8da54bc851f7cc2f43c1a86d04368a1b491a1c0688034501a601a760d46035a035f81b0e06ca06db81b981bae1d8403490356c1ace0d8e0366836d81a3e0d37035501b081b8ec61e0ccca5a205eda7e840da48c8f43450339d9d14e31478f4d00d0c3c062023280437536acfd1e0800856802b4815a815ac0ad703f483f5c080a04088b9b0da659200345882100dbf191d040045cb096648b94b75845d781b410da286d2468701a200d140698069d835180d680d7e06c381b280da80db703730375c0d240d5b06b3836380d9a0db603750347c1a6e06aa03610371c8becc60c2244a15a00ad2056a056b02b5c0fd20fd70202810200be00be622e691730191cb2408211040042068265c099c0f3e03d401ea862ee318742ca917e14ba68651193b8f9ed18760f2f4227014707be517760cccb1a419b7040062ed816548bb884cc026683cf80f5007aa05f383d1d1e1e8a76051d813288bc84135461dafb792e9a194464ee3e7b461d83cbd089c202108e510dd68070400449fa15a415ac0ad70202884790b8285c2459da18c40ca804b11bab88a6861db63682ec0194520c410018b60364722da2265c099c0f3e03d501e891e8ec4cc451d8bda00f328654047d814951acc8d67468701a200da2781a127e86665cacafc8c86ec10010ad0056902b502b5815ae05f603f483f5c080a040802f802f981f8c87e45455828ec6c6c2f68204223e1914ec06540332a1e391b8c88fb488d04004200a17b90b6a05b605b7016e08ad0856802b482b5c0fd20fd707e321f9151560a3b1fca8bda05e982e22204223e19408c8ac7053b017242382878e437d2376c1bde0aff02c8a15e015de0654047d810450c008b8742320276810b4c4a00d9b3647226211330172c4489224d9031c0cccc50f46679154921ba86d4468701b888a3c8a76029c87cc11e2c8cb7032a0cc78333314590dc48dc646e3a34380d10068a036501b501bae06cd06db036f88a7485d905eba33fc19f4067e05bd01915813825b60c65093f42f7212a93b080552156802fb90c02451f465b81a010c6c0a3b1f4e91479158e0abb053b01e450f20879504670d1cd5e980600437d22759b1c47cc07d3a40a843caa3fb91fec8a3b026502e79a3fc19950cc88654032d032dc3e603e9d89fb0666627b8336d0dcc8dcf468701a280dc406d61789a43740cb4066560e22fa740ca8065c0f98102a10f2a87ca47d321328173cabae0bb0065105ebb13ad151e055c62770199585841b8a0c8410dd515d3f578200224fd0954897e02ae2151489b28d0e06bd81b300dc406654310043751b5c8d1606cb82de92e1c10010d9406d405bd043740cca8dc64344034bc0d9a05c145c32106447fc3cf80f540f0f43d123d1d51560a76051dc0848200210050bdc85ce224ea265c099c0f3e03d501e891e8ea8ab051d902117f2a2f6817a60b888158e079948e0a1be91bb60aff02c8a15e015de0654047d810450c0085254232027681aceb1bc4344024381a6c126281bc4489891f06ba46bbb121835e410050bdc856c056d83f1d0f7488b61a24a750c5a3d0cd086cc438e22311118d88e511fe0da086d246d3234380d140d16036a01b981b8e0dbf816f0666623db0fb519f6ff62127e8666466da37390dd086880346036780d41027e127e866642a9025f809780cdb43732373d1a1c068a034d01b407f12849842e00bd79cf444528200219507fd608fb1320a1995093086e246e3210841a1c0688021d21ac01ace04145c030401449fa17b90cccc36821fd8336d838886e646e72373d0dd08bde068701a200d14068c034d01a840d740d7b0366036ec0dc40d5e06cf01a241b2c06a002ae219914b3e8b7a032d018500c22436e0322a316883f48502205107678147604aa620422eec0bca05c2447d010e9107e4412456d02b6c0fca88ce05b32395d0e588ddb06ef01be81c0cbda60802c0a847f723fd90f948fa660458b88809d2180809f104004200a17b9199c8bd75b76a2eb8121c042121cc010e981508412874d093f433330f5087da8d0e0371019950cc88ca6067d032d817ae8bee42ec9d8a849fa19990d0c0d3b0365012a90bb20bd7467d019f80cc88dc646e3a1b950d10068a034601af80d9a0dbe069d10dd50c8aa59f4302c36e820022efc17ae8bae21df234381a8c06d406eb8ab4017dc8ca60332aff3d0dcac36c0346034e809308421021d2105601441001080285ee4333233390d340dbb0371019950cc885c0032d019f00930849a4322a243808420c5a021d21048147643982054232781fdc8ff647d322a9c119c0aff1711013a414ce8411471da21690de41be6080285ee42b602b6c1f8e87cd45a322a9c09d221750e53093f4320018780c4010dd5241a1b510daa86d646d729a5d1a1c06880345034581af606cc06a381bb01a7c0d9721b710dd40954855286e705d9023e195e85df81a0186d8066005bd0b878200210545774100111f4049619ec843a829c829bc3e041999199e05d803288fe1c7f12868a03560357c1aee0d9f0369036e81b7c09fa05ebb0d350c3c10dd436a21b551a1c0688037101b85127c1001127e86664332aff3d0dc48dc6468701a200d9406be036682de80bc0a53502e0a12f80ab88415033b02bb90874864545ef01089c79410010cccc2f5218b2333c0bb006511fc4a19957f9e868a0371237191b3e06d2068701a2017ae86ca036682de80bc0a53502e0a2e1909100415047d8da29084410ea0800893f43333006880e006644371237190dca8d0e034401a300d0c0d3b035801ad00d9406e60366834e80a3c0cdb52cfb03b1153e0b7a0211087700874bf7b0255210540bb2170a0ccc8642030f043750da886d5436b236b94d2e8d0e034401a281a2c069a06b301b300dc406e906938353c1abc06b503560373c0d640d97216401478859e0cdb600d02a7c8024a1dc201d0f8e4139c89fa817905d803288fd5d155e0b7a1f1c8fa9c5c34195011f60cc7424c2295c422d006a7d2094d6829a410d20879044c82200b962151230ec5bcc0c46030f018800f4007f003f901f8883280bee436a21b550dac8d0e034401a280d7406d0037481bb01a7c0dcf2098b7cfa0c481e800fe007f203f101f848328373807edaf7b50b6a05b602dc01fb9147628fc17a60b8880cccc28746dda36f91a1c068a036a01b981b8ed21a0cccc25d4667817600ca206654371237191b8eb27f068701a200d140f76435801ad00d9c06d40375035dc0da40bd7613302fb984d60645433b094d42ae431fc0c223f57455781515f25c17b90c023e724300215140f88853917122136606fd095914ec0539053783c7d0f88c0700f9d040042f721999840a89fe210e90711846086e246e32371d1a1c068803450355c0da8069206ad81b601aee0bee50f6a180418bc0ca60300219150c32063a067f013e113f6055c4268815180a088608441788a782f7219950cc88654065b81f110f9c9c46427482a9c09f084dc04db81801207a8c2e06ed898240df4fe160bdc8c1f0300308480cca8664432a019700f8887ce426e3ef282f7219990dc48d0e03730336d43da8c6e065b0305c813884f8454fa6ba833323dd9116c25ee60fa22f7883f406454308831b865c019920c64a57a46db232d80d100dc60cc904004200a17b98388c1d14371237191b8e8d0e034401a280d0c0d3b035801b501bae0d6706bb82fb90c020ca6030021864185c04f860e00134409b204da03e2210458232083f051f0907c207419990cca86644653019f0551019160dcc8dcf468701a280dc406d61ca3066583332336d4906bc070dcd04a043332333919ee067c067f019f83f2a3ea303322157173d008df437123719150c0bd7437d237d91a1c068805d70376c1bbc0d3b035801ad00d2406a2038101d141bf60e0e072301ca87c96b39f0dde019c90a42095f431a012e9654eaaa2370c8d3b469f21a811a1c068a0346036ec0dc406d603744137820022dbc82c2840d04cb81330099a0404040782f9c7ce80c8f4647305ad098804c5026302ad8370c8d3b468701a380d220d5a036001b8808702619058b22b79945c199982d086768269413519de2d2548210b13619200e3c45ed410010cccc0d342b4815a8080a04081863ad2600d8086c2468701a280dcc06d206df02f6d17b48c8f433ab9258333217d00bea0648032481928192c0c970336033681d9e078403f603ffc0be40cd603f8a2dbc188c05cc14d72fbc433141e800fc302de81f3042e4ba633bc431813d982db02db80c84064003f723f6d14762f4c147e0b88843da893f4333214e414de07c443e73046419b6865202a2833bd0ab88bb77ee50cb7054f81a010ab88bbf02a2109883d281f9881a63f7a0fa8fbc20800881781e90400420540f6a083904204bb2323a81e2199a127e866659238c90017b68bda45db09410671404aa466da32390aa01fa271ed0b4f1932103a86474205881a63afa0800840c20698ef7a076a19f80cf81b5117b51fa50ccd0a9f065b99d587a3a18e45e428a4e094085ee430c030b881c005ee430cc0d4826085b4830c84f883472347d0d208d0e0345034580da806e606df01b9205bc186042d42dbdf6a415592b9c16147e9c85b502db02db80b703f56205426e190bd40d3b469f21a811a1c068a0346036ec0dc406d6037440b79b9a3fc58200218e83fa4b1454212046083332bc4d21ba066560568336d196c067c05f721810322c19990ca00ce705f721844322d02452414abee039d21bc01c0f024e127ec09e42a8094d5feac15710a00143a7d46066442ae21b890a8c0d0e06eb87610340418c1fb3c28ec3778dcd27fa80a3b022282e587f6f020a173c1e460e18870e46ed81bc01bb4070206fbbf1e8200afe9c2f743f9980e60f9e5402010050bdc8aff20308164513ee84fc4276010780c1c3f4b0c01406e602b81e4111f6401a80ad07c55fc80100515fe05916030827dd09f884dc04db82bdd0e448ddb2cbd0401438621c391bb606f006ed01c08679e8df70dde33c085cf326f8200224fd0ca83feb0663afe250930849a46e321a28084204880344034f87fe284aa46b3810500a88149a0bdc858002c0818017fc01b450e7106b0035a0147852f424fd0cc8af134310019000da886d5436b2920d1a1c0688034501ae80dd80d3e02ae21a010a8cb6de080086e246e3234380d100686036501b500d9a040e45bd02fb911f40ca6170f0666465b8197019b6a48346e7a32980d14fe2680108d0e03710bc4d0daa8dae4344034580d6a06b2800d06b0035a01478297417842e441005197c0535471d238ed0e3c8dde03790379c0ddc0730037c839ec0e68041145bd82169187485b10b910400420721a191a1c068e034d227a834d234e91a1c068c036a01b980dca10dd0332af8f833242bfc2c8c10057fb617ba0dc4a82e1b8d2a970e7305780577957a9720095f868701b88332423ec24d479dc5ebc1999199e3fbe4318028edfe2c19957f1286e24372a1a281a1c068c069f01a181a74967e080285ee42228fefd7eec3fa71eef3fae0f793f7142e7011147f580a3b1fd70fd9c3de497e9377887024703a376c0de0070c06ef81ce90f6c808440387f2e080285ee451d8fdd87f40af4c17110a3f07f3e89f742bc02bbcc2e4fd9c7bbc10050bdcaf4c17110a3f009f8bf9502c8a16000b027cda0e4aa8864378013241beed1661c8e8e4e46ed8379c1bb40738070fae24836b0371cfeacc9fc7ec4c9de147697b20802870c470fa376c1bce0dda0727010450b0216460800893f4343034ec6ce0103a4042201c0fc72f7c9fafc2a7825541115fb7c303c5774fd750b923f6045cf01e45147625ee03c522a380ca205d81fabac9fc0dd297ff0ccb0b9e0f21047242331fd09fad03f99678c1e427e520791451dbf5183289b8e877d21df9515c0a3b02228b88851f82f4c43db3ef41f8c8dce9fa141ce168b02bde17b697ff0da110dd4310018780dac90096e9b0400449fafcad11ce0474077d2fcc47e6a3ec445cb0fca41dac86207e6905c97e67061e4c2532cf05cf0ed6842d8852d0b9c049a5bdd25ffc34d4fc9c172ce76e147604ca692d093f433324375172c06d652f5a98810d141c7f71c91bbc68e9325742e731aa849fa7654333424fd130c0987026201314098c0559055b011147deebf0d3e470cae0a4d0400449fa239c08ea0ed6451d8fc101df48b9e692d10dd436a234381acc0b9e1937852040efca3d1427e218c409a23e4e0ee10b967b5507905d1c078a861dbec4826c813a427c4dd64dc3424fd0ccc853c053d029ec0a7c0a7e075b01e701e760fa707dd01f781f7c09461f618fa947dac8c3b1f6c2afb8594e078c45cf3a1887d721729ef6cfb4c1f5c85cc7d4d0a3b165381e31088c0b9e1f6401571130c04c60a408f8d44fbc1ae91a1c06d4086e82e59ef6c16d816dc0b6f15e281f690fb08fae4222828ec516828fc17110b8980f82beab159a213f113ee898602650134409c2078c559f985a853b01e31098a2b3f75eb08fa08750c467bdb0a761653878c835d235dd1a1c068a036a0371d789c3bd9f4dc1329f30cf9e078f410050bdc899e04cf813400ea4076e07a781e61110ef89a1a1c1b3a080285ee44cf0267c09a00f4f03cc23d190f4888ce6cd50cce43f401fa81fb40fc743f2af9b168e68c7b12b106fa82ed0317c3e7c2f6e0ebc07e81f2c0f5f9f31866686ddaf9b52ccc1760f3b410056db4a938420f2aa891b11b868200a17b915b40adb07e3a1ee90fca851a6f7d0a3768ff067c0308a483851d813c04cfa0a762fe70d0e034601a680da006a05c510887718b05ee431f080c10c0098b6189d066645eda2f690ce8f93209b20a460ee50cfa19b7051e03e2214e409b204f84270813a40a5c1f3a0da40dbe05eda2f69404af8d20ccc86520653af4e83322f82c332c10010912049942110a5b827098b48333233e819b686751c9401999199e0675063b86448200224fd11ce0474024c0ed6827c21c310e1a8ddb06ef0da5d0e280a96553f06fa46fb237dd1bb60dde037801c601c6e070e0294213e109d214821bccd18e327aa5f54810218980c4a09ef2da107c159330f96892006fa8200a1281112c0897022603b380eaa8445023721be91bec8ddb06ef038b80e700714090508309157605600289227b85074b8fcdde41c091c0e8ddb03782e39849fa19997b5485d002e881748174c0ba7076381d941dfe078107a701f701f9e0ff707fd8251c129c066905eb21b410da286d246d3234380d10068a068b034ec0d9006d40366836d80d840dc706df8f6b90a2c0a2f028c0e4b920108f664332219950ca80ca607c722fb909b2053903088309c16ae0fef44670c3c01fbc8445171f8408016ecc126191e8c8e52db051085f741001127ebb1844c30261c098804c5026301564156c0ab71e048f3250b0a3d684447012a00e98075003ad03ae80ec8076603b402018080c074e5e1c011107a7604391ec1af04d1b8e86e44345034581b7c0d5621450ea650b8828ec7ae806644332a1950194c075645f722e780cb8263559e809804757c1b891b8e8d0e034501b981b7c0c8f464726de8658407545d1c07608200224fd7a6426c51e570f0e03a1c88e60473811d40e9a0eda03bb01de40f000f0603c283b791dacb2e10cc3828ec0ee4bd4443712371d1a1c068a0373036f8191e8c8e4dbd0cb080ee0ba381df506644332a329817dc8b9e032e098d567a026011dcf068e468fa1a411a1c068a068b01b981b7c06e4395b093f4333213c079c63d11429e014f814fc0eb603ba83bb81e7607d407db83ee81f7c066a066b81e31146e3d0042220efc90a74053803e0a3e590ca814a156540199509e23a530dc51d0e5e09a23980e9a0eda03bb01de40f000ed643712371d1a1c068a0373036f8173c1b7a6705093f4333214f00a7c0a7e075b01dd41ddc0f3b03ea03edc1f740fbe03350335c0f188a3702220efc90a74053803e0a3e592942aca8026a0aab134523a530d51093f433321b5178708d0e029e014f814fc0eb603ba83bb81e7607d407db83ee81f7c066a066b81e310dc404440332a19500f82853a051bbbf29e3e2f2fd0da8bc38468701d640eea068e1e572f2d1e02c1001793c86e45e01a34580d203cb4440301018087084f078f704005e1b8f2b83a1c880704070438849fa19990a78053e053f03ad80eea0eee079d81f501f6e0fba07df019a819ae3c7d0f19093f4333219910cca8651065302fb90c220cb60613832391b768dbe468701a280dcc06c2066da16290a78053e053f01d641d6c0775077703cec0fa80fb707dd03ef80f18bc371d900f5b875f3c2a8200224fd10b63c374447012a00e98075003ad03ae80ec8076603b402018080c0ebe5e1c0f04d0dc48dc646e3a1b911a1c06880345034581afc06e60353036d81b7c0d5606c3079a0191e8c8e4dbd01d8918b432c203aa21d810a3436da545a037d91bee8dde0378039dc1d0e0e7f1cc5017b917dc8632460f81848184c0ce6030022c3d5076856e0268813610a4293fa7862199a127e86665e15294a57852894f036a21b591a1c068a06dd81b881b9ee3de1dee9452127e86665294a253c73d03c1343712371d0dc88d0e0345034581afc06ce0373036f81b0c0c8e598b8336d661605d817ad06664332219950ca20ca605f7232d80c220cdb5078b00783432b5f91a1c0ca649f73bf71dfea371d0dc8868a068b036f81b0c46960cc88665465302fb90c222557600f06d446d7a34380d180d175b01058516b50eea41edebbd21deea1b510daa8d0e034401aa01b7606e212b001ad40dc204f64647a19910c0c09a6775b3b4446e3a1b910d140d1606df03558191e8c8e427aa31792b0ceef0768886e246e32371d1a1c0688034501ad01ab60dbe1dd60323d191c8c5e031b02fb93464193f47cb21be9154ed5360da886d5468701a201ab40dbb037101ad40dc20c8f46472199118bc06111dd6068c865d4100108280826140d040044ff0ed85771e86d446d7236bd1a1c0d16034601a940d5006cc06dd81b884a308d97068b8323d0cca8baf031701950480885740413995e9da221b891b8c8dc74372234380d10068a068b01a180d6806a606db036f81aac0c8f46472edd10c5c0bee4308830980a5c240707cb290110a42b6da080285ee43ec218c932828601030301be947e00ddb1a03237681bde0738020901801082288c70583aad19da381f61328286fa46fba376c0de00dda038101c0076968dc646e3a1b910d10068a068b036d81b7c0d560647a94a027b41995173c0654131407c185d78ecd87680066545cf0329829386d0e1b8e86e44345034581b7c0d560647a323909ea862e4ac30400436a236b91b5e8d0e068b01a300d4a06a80366036ec0dc40d97068b813d9191e86654303019504808a416020c195e8278099f414ec0a3b0bf9a2e7834fc1481565d093f43332e8a50a780a7a053d814f814fc0759075b01dd41ddc0f3b03ea03edc1f740fbe04a3012980cd40cd71d3401e31568085160517814600a320f6f47adaea6075e23af4429c81f0511f6661e759cbae7146c0fae83432345d1a1c068c036801b681b7606e206d78dd61c974b8fc37783ae21bac0e8e03ec41b410da48d0e034501b501b8e06644332a1950194c07c145f7213640cb8061407cb262d0573e84f84fb3120a8200299040f828549026c8eaa55c7e10200dde065040fb0b758436821b491a1c068a0343034dc1b8e049a424ca19910cca847a047d024380cb40c9f0207214a909120426071b23e5931680ddb0553a1a1831f03eb96cc0b87c0dde21f610e04a010445b0376c0e180e27039f013e10a1489d606338c4e82f20216c4c9484451320837690ddc8ddf4378a37991f5c87c146ed837780de006f206f3814e40a9204d903860389c1c7e073507330381c1d1c0731073b02e7c37780b7b02f72333970f807d8445b0cb050a1486340633819c90c0086810341027580b8a861809f304951d300e94910b63a62428c3a61957a899f47adc29d80a74053807ada1f051f2c8518157aab2a02942a11b427881ae91a1c561274868da74346035e8423685160517814600a320f6f47ada13286cc08b9e19e821989bac01f61746e85160517814600a320f6f47ada13286cc0a8ae409717eb468701b5042368d77435e21a281a2c0dc706df819910cca8c8e4308b9468200224fd73b688e60473811d008ea074d076d01dd80ef20780078301e14742adeea199c8746636733d0490525ccd0dbc1458145e051802ac015680ee08ede4cc381dc90a720549026c8e7a017b68bda5bac017601df488b61cfba34380d343987024c03bdd3e640ed6481002ddc099411ca0ccc86e61a410967019b6877e467d02338551e066442852371d18b4068a06df0644833321b410da48d0e034501b500dcc0dd706e3819950ca20ca61799b88a8200224fd72b2888e0447811200894074c03a801d681d74076403b301da0100c040602528e5ac0ec0b9ae5bdd2e6f10da086d14369236991a1c06880345034580da8e37e0ccc8bdb45ed217600bbc2218466da34381b9e86da06dd81b880d1406d6725d07625bdd219990a2c0a2f028c014640ea88ea642dd0e5e1730e8d0e06bf01b380da806e61cbf0967017b68bda42ec0178119f4066446e32371d0dc886880345034581b6c0dbe06c3019110c648bde02b882bf8587c19990d8006d0037102f6d17b48665433221761c7141b450da48da6434401a281a2ce37a1d7ca8ae0222897b942e2853903ab219504c828665421d21b911a2c1a420ccc8baf1bac27d650da086d14369234380d10068a036a01b981b1c0dc7108a219955e268ce75e9b06665c9389664728ab7385bac215600da086d25799834380d14262003730375c1b8e0cdb4332aab40194c2fba727a86d04368a1b491a1c0688034501b51c98c2f6d17b485d91c92a76111b9e8d0e034501b680dc406d61c9732b18373036d81b8ee32e145e06655789a329817dc8632030886448328817619d24199919b68cfa03322bccc0dc48bdb468734b6833321458145e051802ad03cbd0f2c94a103322199514ec04ca03cca194409b20cdb4a8ea32dc09d23cda0dcc86e8468701a300da006a0692f05d805eda1b410da28d0e034401b280da806cd037502de817dca5b63ceb3100191d0d5e06cf01b704b74050d18ef066657998336d17b6a52046e7234380d1006c00371035fc0cca8afe5c770d3e06e7b479865302df819f4e2120dcc0db606e3836fdc65ce3500ce48aae063d81455672c89ef2c630401454b818d00a1484da026c8ca9c0822891f127506665789a19950ca20ca618858cdb8200a17b90ad0056c056d02b6c1d740779079f01fa81fb405fa05fd0dfa46fb68516051781460156e055803dd23d7d14ec04ca1c3421724173c07e252cc8311870f80fc7445b0e2640fcaa64942dd0def91bec863606ef019110e540c5a0b4906665c06819950cc8865106530e22116fc0bdb43682bccc1a1c262003730375c17dcaad019b7388242ef02ef849ea248346138b0f85ed298800da48bee43450309d123c1001175e0ade05eda1b410da286d2468701a200d140686036501b340d840b7a02e122c3d162c88270423040e9c2d218800c3c10dd462302e580da886d643f1234380d142adb4368034f9ba6ce0a81f8eb83c03f2a2338708a34330237264f4089c384e0fc525750ccb375845d782b780da086d1468701a201b0e0d8e503704a044ab0116408dca42707c3a2e586eb0865467470b960333283dd64c806d04369234380d1406d403730375c1b8e1fd559350336d5e6606391568127c9569822d80fc485cc1bfa81f9564c804a0431f0e0340cca865407c3a13640a9238111a19811b908ca095f43812376c0e18073e06271b46825022558700e0481482306e246e3a34380d140d3b03693497833323339175c05dc05eda73a10da086d246ed834380d140745036a01b981b8e06724feaac9a936cc333968e685ba1bdf21be91becb433463d8376c1bbc0745039537c082da816d816dc0b6f03f2a3f1d0fc48b9e02650df350b208ac6144321169a0747438656490dd436a21b591a1c068a035d01b401a7c0dcf05cb0988164dc2f6e0940a56b42dc81c910e4cb40d46ef01bc80e540701049f2798c09702d1e0ce485dc168f08ce02dd0d949b6d41d35959419996f480bdb45ed294106f548d0e06dd81b88191e8c8e43322199519ce061103022a42833321b500dcc0cdb433a06da52f2419990da08da65409034381a2c06d40373036fd3f9cddb46f1a90bb4369236990d140d1606e3836fc0cc88665464721844194cb8120800893f43332cb446f0888e7023b0129065b0ddfe127e86665959212946ee20bdb45ed217604a080cdb4373237391a1c068806dd894611b3c0c8e5a2ba6f483692ac110d1406516745093f4623843750c40061e075303d981dbc06d4436b298811a1c068a0368034f817b685d902ec2db88dc32331d27a034ee172c55fe175e0bdb4368a1a201a5e0d8e036682ced0b84845111ff0bdb56dd8bda9ba21b868517814607abc17600bb20cdb42a904aa869da34f90d408d0e034501a301b7606d6037436d985cf28059b9c22ebcfa142db9a01c17b90c320c2f0a6b040142502a2ac24148fe6439c21ce91cec8ddb03780379c0df40e0706f3011c508e48464023317f6890527e782f7228ec2040920a51fb093f43332153809c436d41b82234380d0c06ae035801ad00dcc368a428f0da210d54868a06bb815710a8c0a8e02552336d12ee063a143f06a8035d036ec6dac279a152c0aa7159f063c0c0124300b2305ee5b7a0279909a204d5028522fb918ceab060bdc84e102728145517dc8c7a0300860086938351c674225fe0e22871246ed81bc00df40ddf113b102c9b70a7e09861a145118f4277e153c86a2153c048812ff04590ade847282dd194085b70d984fc8cdb41b3dc1571151cda6a09c4da56172e2e1a1b50b6cb82502389d551e8ddb023321df9b58810016d881d8f1071213d5134c907a0ccc86864344a345d1a1c068a034601ae80dd20dcf06d7815710aa20cdb42ec018c00c8a8cef431c20f8833322a386d3409e650712271c0d128d17434501a301b9e0daf066da2fb90c740c5e5c2506a846ab234381a2c0686069d81a71709c269c0a021b8d0c8b04a04381179f869da1a791a7c8d0e034401a280d5006b5034481ac40a3cda220d6006b45c6b0400427aa901c14b6a5290210b40685b78ca6516de1e1e5c75085b02220b8cc3d0c22d8507423393f0423384fc08e2e46ed81be868e68470442d81139b37c23d825541348150e04f6435426d90354c1281116c2649437d256f51bb6095626b7054e02711b7399610c8f849fa199914f40a7b029f029f8128c04a603350335cbf9c6d7d5e908daf4d119d8f9a220b6799858bda83f8a2dbd51acd045a21c128108e286fa46ed81c084ae89f460bdc8cce45ff02ffc0c540c56062b818b00ecc0ece078381ea01f740bf70df2324d86edac3890d686669a81213146c588518028c819046176843a43472969868fcd8456c3c8c4707af214e414de0f8643e6223ec0ca8048805c3a126147e61b36127eb6020e1a0766c17b484aa5afe290b95c008c47054383d790a723e1a188e25990f0583d796b6836020ecd8781917b48d0e1afe21a380dc435f1021d3001836821b451a1c06880802a1b357bf424fd0ccc9d9b0f0322f6d43bc1c340687012a94072867e485d093f43332d2bc0fc88aff1add8781917b68bda50ef070d01a1c0bae05dd83f190954869a037101a79485c8688067f8b8010cfc0cfa069383578150c0a8703232331d1f0c850202800170008d4b38f424c222e80a1cb1fb4487028ec09c20abf0567027dd0e18870d46ed837784fa2b1bc437b2b18836821b451a1c06880802a1a8808a0767a127e866642508d63017b686d04368a369d1a1c06880346035181aae06e606eb81a981ab60d6e0366835e80b8285c24328819800ca835114ec20336d135e28e942a9012580ab8868044bfaac4518fc063a0234827ec28241999175c0baf02ec03f196a22a8e95aa421b410da286d246d3a34380d10068a034601a601a8c0d4e035801ad00dcc1d840349035b81a6e0d7a066da15480ab8b56c451b3568849face2d0a9089775cb709fe1a5a814786a9809ce1aafa2a9c0f988cb743b9093f5aab011a911740977052d81f31421084e9562f04690281025fd0c8c8488031b01f31421084e956250ddb4c07045e031d011a90a04191a127e86664ecd8781917b48d0e05dd82efc097c097e04bd01a440d3406ba03710336d08d4b38b42ae212611b9c86e845438140813fe05c0034401a301f0c86464663a35780db806a0031b0196818ee850d591c228ec09c20ace055f027dd0e18870d46ed837784ae0a110473b82bbc09b80c6606578c1e9a86078191a1c068e021d29bc836821b491a1c068a036401b981a3e349d021d0c06c3f241e3942e634fd4623828ec7af4d391130c0987026201318156e1b864802a1a791a1c0688034881b180d920b9e14bb0d2580fc88fc651f7a18c418fc08a605aba179859dc311c1ebc84ca05cf0b83c0f98b4db4517886603dccd2f10da086d146d3a34380d10068c0373034bc0d9a0d7a1a6281ee5697605c242e0a11e8193e0654049f23e190a92abc60cccb4bb02e1217050ca20654066da23fd153e906617b68baf1a4b0fc682c2ade690ef0766cfdc41764ec242a1c11f6055c424c22a7c0aa4245e3b3686d04368a34380d1006c8037301a980dd4349d431802a380bb006464677a31d80cac09af64ed066650d72336d18fc05de16af04c63f693489127f0b7738ab093f433329664191e8c8e5a3b018c00c720cdb4373234380da00bdb45ed21764db2c19910cca8ca60328af4e85eda2f690bb086be094085ba08e0ad0cd12ac045a68c10bdb42ec01764ec04323d0c608406513a10060b7464f2080284a044ab011980bc427d1542a88de8200a1ce11cec8ddb06f38391c1bcc1b9e0b210a3a678b0a3a022c811c91bee86f00380024f9093c891f6543045a3f8d0ddb0e450c8f462f0323d191c8630031c831bd241c28dcc9ec2bfc681a164216ce8c1626b904015a08b440851d06505116c0df650138b478b668e578200a96243bb2164a08228dda46ed81be8c9ec65e509200dfe501f05c68200a37681cae6f3a1c7e0e9636cf04a0437d237dd1bb606f0038101c00f1bc1005094085ee5a06812791bfc8ddb06ed037bc0e04041144afa2c18118c0590442d230580c3262ea08b0289b08e50e474392a376c0de00dda0381037dd9e2c2ddc0af004581948047282502391d0e4c8ddb037901c080e0278de0800840e4a4a843985cb32d199e5b38482f7233390c7c0c4f4c5d21cf90c9a064e06edaab399e685ee99f82376c1c9e05961448a22b8090091f6080286fa0723811c908381642080285ee46ed0393c1cae0e5f039901d103996841142cb02dec0bc2091f023206f31171c8c2e197f042012ff040142f72417c0822891f023206a310c326a4214eca6a21c9e059651230c17060b083e842d8abd53114247d942c120049f4119046f428ed937c128108e4a8973ee70c8f59610c8e8239211c5115cab0e418498da0cccb2b142f88cec91b4ca548468b0333c1b7e33a8191f0bdb52cc81760191e8c8e52bd21999199e067e12a40bda8333295e90cea0ce705eda94143694371c332c100108401186127e897602ab012a9672c85d902a2011f80824aa2608028dda07170104509d4145648f624ea099440560800846a446ba10802314ce18200436ed1b7e8d0e068b259282352b83046b4216c55ea9b120800893f4473811d008ea0476078301e14101c04a403b82cdd01dac84c5659f3368429d0cb850ee48ab602a28cb444a30ab04068702f690dcccd5208d004ca051d0111066968dbb436f236fd1a1c0688068b034981b0e06e603668369866a4b35442ec019445c3419994a08336e17b48bd6455b02ebc1df48594045b330983332323d191cb33e436a21b591a1c068a03680cc791b9e0baf062fa53483332ccbd18be0676062d83be9663c8bee445b0343818de0d2606c381b980b2acc26664a86e646e7234380d1006d0196ea3678175e111f651d066659610336d1df4b31e467f04d45989419990d980dbb196ea323d0bb00ce7170d0639063702fb952180571161f06664647279a00cf8077e452f016e996fc32393cd09bd2330e077242a48cc010bb0065105c3219952da21b360ccc8cdb467b8cbd14c768dda46ed828580df408bf1324888603bf41005199ca6355318837f91bfe870043392376c1bbc06f0031a037680e04071406fb81429402289bb4187053a49f525580dc50ee74467247a836601b681b760c8f596986328368aac110d1005d80328a2978302018145c3c2ebc65782f6e0930869a469ba34e91a1c068a034601b500dcc0dbe03729cad99422caf10ef4961c333433390a148acf431a200482ee0672833321b411b4c8d0e068b01b500dcc0dbf0647a961c64742e58655e8baf65090bdb4fd081b41191e8c8e468701b500dccac2a094084da04db02bd8090c84b8169d04014250211c920be06fa4208a376c0900877e55ea85ca171d21a190d12b0e3468701a280da097961bee90650b2126f417ad0aff170e059083332946119ce199609eca55c386b248236bf048e559b2afd5587a9688f9cc1a240dacc9660ccc86e246e3234380d1006e603750336d151c98560da086d1468701a201aae0d5b04fdb10f853b326b83332c6286344336e0994a5da0ccc8ce7032804ae83224329cac0c32391b7e9b4d3fe3093f486ea18780c40262045df0177809548bb749071b5f649d090e093105ce086ea18780c400bda436b2920d0d140d3e63491d8f55eb05ee4667217f9556c18010ce4863c4ae10666469da1a811a1c068c06dd81ba191cc19990da08da64687034580dcc0dbf189b0cdb849fa1999155e0a8702a303e1909549d8444bb0117812f40bbe05df8a3851a1c07e4466da216c0d28069a06dd81b8815fe0dce4235212610d10044e0281027fc08a4047a06af019191f8c85c00286a18d80b720cc7427081968641284dc0577827d942921646094085ee50882376c0e0c1b5204afa38191c0e8dde0378039e80e740c3a0c0104014333233391a76869e469f21a811a1c0688034501a300d740dbb03710353c1abc06b5037081ac40dd031b1066da33dc0c740551067d017786176864642ae2331d0fc8885b062d018c40a000a87064f82bfc1f8cb1454fe9214780b7204e104e7a22e814bc890e18dc816450af031bc46ed81d2019ec067243a323a391bbc06f0037c0377d1f8c10051bb40def47e30cce4723a1c911bb60dde03a281d2419ec19ca0ccc8ccf0547019d00ab88cc742a70cba8f9da43750da8a620468701ae98c5424fd177ec2f2127e90dd430f018805bf62db74c41093f43332bc513a8286864344a34380d1406ba0368034f81b9e0bdb45ed2c62819b68bbf13e304aa849fa1999176e960a0800840d04cb81330099a04ce03a881ea80808080f02f882f9c6224314458bb828ed8b8c29bc0a720f3643cca88390a8889de0cccb15346678c43c1e5eb167428c8190461768c4608750468062301e8108740445185da126940382021063f06ef0328207a242ed0c55118ec05950daeab90c45348a4c63bc199919b686664234031180f40843a17ee211140cf80cfe031c814b85f743d1e0aa2143a0ccc8a36188e8336d627431370797a28bc20a2310b0cc90a6f0332232dc79b4c46d89a428b80c74323a0ccc8664465b819680cf80f36585da1911154e04e9042d831685bc0a01c10cba152409b2070c42852376c08b20dda15a7a7cd83332333d889c389d0e288ddb06ef037680e70070d1325287398828665861d82de86208c43a145e97ee0cc886655882a1999199e067c064721911145e18ca61fa199a175e066642340c3f10cc88665433e0194466dc199961768c8e4fcc810e90ab00cdb4340232dc61de30eb148602b78587c24fd09420917023e228a849fa12a915bc3005514a22c3d0b50049612ff093f433321a191a1e8689468701a200d1406c0036801b681b760d7f069f0373c17b68bda4322219d419b68bbf02ef012a9176c063245ef0181452182c3e0800856902b50b0f82ed1f9a83772377d1bbc06f0071781c49589caa0c49fca6c02554b8c45dde2f3517bb0c2cc0fc207a0178f2f5b9855a26581e7e2f5a57d421b411a1c06d45f5f04005820230ec191c8644428b028b80a30051902ac0c1e9081a0751076d83ce81e7c07a603d401ea80808080f05f38bded515c2bee090521e890e70873a462f8376c0de00664437d0381c3778193d07a3abea15e4286d05799832dc1a1c248153fe235f80d90057e5f653065183b8bea17ad415a01d76077a03ea83f380fd20fd707af2a2b857dc120a47e321ce10e74a0f706ed81bc05ed61f92080086d04369234380d140d2606c381b200da80dd7069b812655f22304842b4015a815ac0ebb03bd01f541f9c07e907eb83d7957dc0b5a09052bdbc3f246ef0238c10015eb4af9402ca02d6916b6884e05df2f658200211a05fea856802b4815a815ac05f6075d81de80faa0fce03f483f5c080a0408180383d79088a301d4f06a1b410da48d0e0345034980d900d3705aba2d6909328bbe175629ff1145cbe3e0fc8b001436821b450da48d0e034401a280d240d8e069b81269093288fb023e03e19200ab005029c812201f8caeb70f99051806238c8e85d782ced16748631114d093f433322f6d17b4afeb024d2126555f0897a1217233e80b80331e0800afdc05ed2bea05eb484cc02670203c5fd404994f08869a849fa25e8127e9c34025521a795bf88666434f290b90d100cfa067f81ad4297410010da086d2468701a281a7606b406bf01b200da80d37024d212655f5e8751076d83ce81e7c07a603d401ea8101e0be717bda13c01476044517da83d1d5f788a6f1442afb6823e088381e6cab2c0dde097d4c9ec883879b424fd0afc259d449fa25e812ee16ba21ba2f134322219955e548604065b0bee85eda2f69177c05de0f2ea34380d340499557c21a791a7e86a0578181a201a2c068c069381b240d8a06e85e21062e1790a7e505f741001108ebab20da086d246d3a34380d14068c069301b200dcc0d3706bd02d6916aea6cd024ca15710a9cbab20bb2047c0b85069a3cc1040044cb813300f2c851809e506a84355235591a1c068a068b034ed731c1ce10e748ddb037801be81c0e1bbc327b2e22147e0bd3171341001127e86d04369234380d140686069d834dc37b6103a0f40066657a321b411a1c06d40373043745e2686444332a181019ce0bee465b0cdb873b2a2d11bce0de64c952f12578ea62085eda2f695e080666579d8abe10d348d0e036a0797519f4bc4e0ccc8d3e521721a2819f406d65e2706e251b12e61833321b410da48d0e034501b981b8e0cdb467d0664833321b410da48d0e034501b981b8e0cdb46739fd58333283dd18bea92e51bc78360a302f124e4201b510dac8d0e034501a681a7cabe20a32b79e21ba19920a301b5f55eb040043332177841ee0cdb42ca019d416b486464423828b80a3222fe5d8a24fe08008666469da1a790d408d0e034401a300d3406d006bf81ba009328bdb4427015f915f6861002ef07bfc322410015da48d3b434f234f91a1c0688034501a680d8006d006bf81a2409348499575482f6d5db0268d058b216290832084e081d0400440782f9c3c1a0afe05bf858882002b99c5d522eaa440782f9c5d80aec85d8f24530da105185c6525a839b5093f42552a6f112f40d0e024ca969469bc2f69490286d04687034981afc0d8703640311975b428ed480c2c590b148c8e4322228b80a320afe575602d6d0b301652127e8977117f2ea65d33040042b4815a82c4419994d1a0b16464721911145e0605146f02f6d55f08b37033a8951869b4a3785ed419990b14ae93433f016a973642f69490286d04369224381a1c068a035a035f80dcc06aa027a01e594c9486ee46efa37780de00708071d0381c1d1c0afe425021999199c8639066da33980ce48aae17368257d0960220e079b229bc09d295b608ca564e18ee8db7468701a680da0abe20d848d864345034580da4069c5c510dc74372a1a280d1806d2069d2e28847d84988200a97d440382197438621c350e1c8ddb06ef01bc01bb406f60707039785c8804114463813a808dca0be0a8ea14189adc136927b424fd176c04b10b3d097609550e07500e21bc00e74482a16fc2c3e4a52b8ce0e180ddf039d048290f6c147852dc28dd55042dbc0c48abd61b768dbe46dfa34380d140d16069d834dc1b4c2af817b528d855f128ae029c827dd532213f21bb4a8b21bbf06d0546f234380d0c763e0e4aa14c23830dbb46df234380d140686069d834dc3b1e967e0c8a8dbb56628dbe8200a86f85be065e6104c115a0800893f440b0223c08900bee52c2046a83f3042ed36ac2fba147c14960ccc8ccf067f85fb0ec241a2140e4199917dc86d4436b234380d1406d006e782f6d176e281a19b704900380a1bc81c3c09f7427e2275c09d82b9d082326e151eb0c460fc307964222a67c83f8a11143dac1735346c100509408cce431f0179040422b2c108426ef00e18870d43872376c1bbc06f006ed01c600e3821d7438a01c801d2e0a3f02992ad3c08dc842802328104512be84da054b01429159e8681033c0685920a0400849fa1768176c248345df84aa849fa199909520a7a053d814f814fc0759075b01dd40f380fa703ef02518094c066a066b81f055a062d9d46230311c1f5c8f5b4222ab9f96858b44509e02cca03c62b4c8594c04ca16c903eb90888b5de0b982ca816bf094a453ba868a06df032395b008d0e036a02fb90c2206120332216290dc88d161b0d06a8036029db83432345d1a1c068c06dd81b881b5e60920b0a2d6a16b5a1724368684900cbca32f81bfc8ddb038c01c712254b2a16b4c1384cf542a9c5ab28dda562c2376c0cb406fa033221b891b8e8d0e034501b501b7c0bee4c9f8c8e8200210050940aca246ed81c080e30071c10eba28fc0cb40532433221234123c06e246e3a1b9112be8411468701a281a2c08ae020901a180da80dbe06ab0103917dc8c8f464728fc118b406360c9fa13445550980e080285b605b702dbc0fb487d847d7211100994117354bb21be91bec8df742e48376c1bbc06f006ed01c080dec07000cc3a528508f404d10269024e91ede891e15a7810450af020fa1eb6ab9f568622dbc088a3eba594e99f60a300f5b4553813a4573e885b133ea17395fdc17b918762cd41654a13840c322cfb428c2cf796508b29c0f18acf602748f5b8200a12810bdc863e0278062e9182e0c160265067a81f5c862842e601cf91cfc8e7f46ed837780de00dda038101bd81c1c0df7072f0276c08229832127fa53f808ca083e47b7a67f04afc2db816de2bc503ec23eb91eb68518166501e310888b306098a05ce108da1ae91aee8d0e034501a183b1ea712080284ca08b9a1be91bec8df746ed837780de00dda038101bd80e00290355eda2c7809a204d207b7a661d116c047a041f091bc49d42a9d646c1354a52413155a0c13184236aaf5527686ba86ff1979842d8b26957dc0f5b557aa131408881e321f5c85cc160481e314cfa05ee431f098ed1bb48ddb039f018a117de18a60bdc863e160403d6d0a302c7c442d8abd5098a078c4222098ed58268dda45f78376c0e7c18a20bdcac3742c28b1b44236aaf5435d234380d0c1d8f03c62132858c88b9e06179b2a82f722618098a04c603c62b191185e2c4d42e49b4390eba376c0df40dfe162c0b1591c0c8e0746ef01bc01c74071943ab06ee50ed86f18200aa40d57b68b1f0269011c508e48f6f4463a04c82f721968185e06644c5d21b891b8e8601068701a280da80dbe05f7232390c6c193f463781be90fb48ddb0467038b828ac1005094085ee431f03eb90b982c0903c62b035130c2c1345f78305c182c0628439f239f90e808ddb06ef01bc81bb40702038c01c700dec0701051f863790a64848d048f024d812be84114457083e82f7218f80c5298ba439f230bd161c846d55ea86ba520d25298262ab4082780b00057802bb215f622618436e2b410f19085b15f703eb90b98267d4262899290ddc86f146ef01bc81c74071a051f829990a64865a048726438905255e10ea4af0057642bd8027c2134457b4920a439c239d91bb60de706ff0379857b6078c42628173959ec61d1481c3eb90b9852860bdc863e038621c411bb606f4038c01c700e7021d743a0828fc24140c2f0299231390c0218300248078c82da82db816de07d854558fae8517814641ede8aa702748aec8377817f34313048290c4a07384b680376c928417b90c7c070247032381d1bb60dde037801c300e7c0e3a038c81ce809f08a3f09050305c14cc8c2f189d2b2c15caab978200a17b91374083a030024ca449d46ef008d05fce566a078c426286ef056682108438621c350e1c8ddb06ef01bc01bb40e2e038e01ce00e28074206fb81c8056828a2f07b7a2a9c09d2204b03ec2173856928549026c82b3d56be860110ef22ebc0da086d246d327cec1a1c068a068b01b501b8e0dbf05f721991327e065a0322214d518b42b4f0a1505ee4667218f80c00ab514200a17b9115e045915a7810454f9a88c7030d14d18285219e031ac1005094088af022c810450922257e43ae865a15a1019911b8e868a036921de85d79f3b82e70acf521ba9b664237211b4c18235dd0d78868a068b0371c1b7e4f4e436eac860b6c0b6e02dc01f690fb0a8fc159109f785cf10d28200a17b90e048e0746ed81bc00e180ddf039d09f8c27e41384fbfcac751bb48ddb0386210885cf0a40d0e0286f2070f2108845b9c4983862376c0e220e2e027f051289f1a603849fa12c82a44199955fa8ccf12f229500fd0c19994bc825cf466da18b818dca90a0da08da64687034581b7e0c8e52e78c8f8333296cd38fe2518540925589323093f86ef038dc29542e59541414d5124e1046120c10461bfc8dff46ed837780e300e37421705ee46672193855ca3fda4c92aa850a290490057f82e390e648e6646ed837781bfc06ee0e1f26358200aab5c2f74249c13b614d60ad80ada03dd23f1d14740444511f091f10b50c6e065b0680831c8c8e8200a4090250410050e048e0746ed81bc00df40ddf0238a1190208c173874f4307c300412e90cf418d6080285e406ed037bc0e640e6f0208a247c171e885a42320bc78200a37680e640411448f8b8e824022bb8338a821827b213d509aa04d4345304a0437d237d91bb60dde038101c5029a4257e119c11c214740459141d05ee472f81cc80e700b7b101a0b8e86ef0e3a86ef20c982f7233390e7007450300232ec3394389d0e288ddb06ef01c081beca0ea08a812da0c648bee4a5106da897d06fa85cb8f0f8250a9b082002a9e9132e04cc03ce01e9413ceaa4a54df0666553a0a9cd0cd40cd754cb055409851c8421772a3e54a5060046330cf6855f8535833321aa10d548d0e034501b481b7c0bdb45ed29acc647c846d0d748d77435e234380d140d16036a091740d540dbf12af0bee82a50132408b404ba45a7211e80adc2e1e39080bdb45ed219994b4427df551b9d8492ac06d0835421aa91a1c068a037301b481b7c26f8191d258e05f723239334c1b520ccc9c8405eda2f69176e25b453efa34380cfc46920ccc85f402fa819200c92064a064b0325c0cd80cda03b481e100f0c0f5607df81fb00ffc0fff02f9019a019ac29ae550b8a86c198c8b9653b1093f425082e5853e8331a10b60b96049faa7d509422a0f54e50a35c3ca424fd198ca8d703712371d0f288d0e034501a180d6806d2129482f690fe28bbb05df025e8099407fa522202bfc0fa485380248065e5418c37fa53a224fe0800893f4371237191b8e86e4468701a200d140d160343036dc1adc0d770369036f81aac0bda4647213d909ea897e05df241d835501b0809ec84f552968400849fa1b891b8e8d0e0345034ec537212aa198c86e246e3a34380d140d3b036924f9833121b891a1c0686129482e783f8c10011a6e06aa024d2126509ec84f5420c23f4849fa1a680da0712e127e8d770369036f817b68c8e4647a12d449cc15724f8ca1d61776130a0f6aa8f603ca229d84cde0b96534f24432415295b14baaa64d0aca21b743812381d40380ddb037803df90e180ddf039d013f113ee84d114c881f25150e5282531e198a4bea47060802985e0bdd093f43712371d0dc88d0e0345034580d0c0d3b06bf01b481b7c0d8605eda2f69191e8bae062d079dd12ec0bbe148601fe91476291c52bd0b7638ab04ca1485225d80cc486e246e3a1b911a1c068a068b035f80da40dbe06c302f6d17b48c8f45d702ef818b407fa451d8a5000fe28b7605cf1c559485225d8526c04ca149aa34381afc0a3b03312371d0dc8868a068b01b481b7c0d8605eda2f69191e8bae05df031680ff4a94003f8a4829173c910e0b148b16457f215b8166e083f03fb26aac238285ba4a650a3b526906e20cc5066243712371d0dc88d0e0345034580d0c0d7e0369036f81b0c0bdb45ed2323d175c0bbe062d01fe95218291c03f8a4829173c95120800a9020587a15b8166e0415026501fd9293085ba08e0a20fc1bec9aab06ef01ca85a741001108c2bfa0cc486e246e3a34380d140d3b036924339238840192c7840082f72a2d051f81b4652c889f7838621c391bb606f00381037dcfe149a9146bc24fd51d204aa469da34f91a1c068a034a01a680d1208d75368a6c0849faa38417b4a48146d3225dc1a2c06964d81093f44bd012f936441b410da48d0e034501a181a7696a62fd410020800893f42e70331947ee86e246e3a1b951a1c068a034601a181a760d570357036dc1aee0dbe069d04271191c8c8f44bf02ef812f404be063ba1571093284984413810390844050d428009fa839c21ce91bb606f0037d0381cfe142ddd455c1824285419f03324100514760445090521ce10e748e7646ed81bc01bce06fa07038379837780472483da887837d26e751bb60e4f165d0401451d011c908e288af04630411941984a082a6855c85bb816411c8e872546ed81bc00e040df73f8f0458082328510941040044cb813380808080f03cb214e40f3288f702a2029191ace8688068f034d80da29ff60ccca7c850db040142f726d1913ee89b6026d185c94218a151431ca0151c8e8e4e46ed8379c1bb40738070fa1ed8e1a2775c0da086d14369234380d10068a069d81b280d9a0d1f069b82de9415411611f9410010808080f50930e474392a376c0de0070206fb8257d37789616386886d243450347c1a6e043a4d7f040053e9a265c09981c34436921a280d540c4713cd1bbc49f104a043810395c12be85e2023305b483810395c12be846602f10b66868701a200d600d674df3040045cb8176408f8259f514521709082a0421087505ee45ff02ffc1d9c0f074c350699122f05951677093f43332a04817b48bdb52d9a33fc096a60060ccc86d04369236991a1c068a068b01b501b8e0dbf086e819910cf8323a16ec98de1c8e8e4e46ed8379c1bb40738070fa7e7821d1e60836821b491a1c068a034c0347c1a6e0917021d049992f20cdb8368236991a1c0d1606bf0361c0d900dbf137f219190c621652080285ee451d86d1913ee84ec04eb9f36851b851283332336d0dcc8dcf468701a281b7606d60daf89580191ea4eb490720483869092612bf04a043810383c0984257e09408702038e0257d0aa814d60c920c964d490400537fa2658132e04cc0266813381db60f3a03d481ea8101e05f105f389ec910de04f2435521a280da470d20f2ca73605cb87f8c0ccca77053bea1b410da28da75356a34380d10068c042d835bc0d940db70373079741ab606ea06bd02de819b6a614054783cbd0ab8851c13c88323d19ce879a18760c7e0677a9c01193e0652063b01e65154c8539026c8295809f8870c4386a376c1bbc0718071b81481324424fd17b68bda537c212d03cba8dce468701a200d280d9e023522d582f0424fd191c8646461d89d8817b684b4025a82edc176c1e5d52bd234381ab4281a0ccc86d04368a1b491b4ea6ad468701a200d14068c042d81b800dcc0d5b06b3834dc1b8e0d7a066da9850151e0ce70797a1571148e0cc7428e01e651974852c029c813640a920a56024c213f108f4070c4386a376c1bbc0718071b814812d1c1999199e0b97049fa19994e26271f05eda2f6909680cff033f017780ab886ba435e234381a2c0d26035701a580a1c046208d506d146d32369d0d100d16034601a881ab60db606df835e84c289c1e127e8aaf025a812c817b6a28a4368234380d3006b4048ba32dc297419990ab88cfe0323218c908a20bb63b390a1618ef26fd3869202c080106d05379234380d0c7506147c14920ccc8bdb45ed22edce87c19990cfc17820800893f436821b491b4c8d0e0345034580d0c0d37034b0235d4d80889e025881039108e24ba4d72093f45eda798109680d37446ba1a2834ac33dc66dc24fd0ccc849a4f3022598096405b64d1d0400424ca1269108e96820ccc85de05ab0336d0cec191a4d8084994e400695822207cc83c4c99d4188e9aee0bb22f5e0b70235a08f80b970935093f45e79e5e9351a680827487ce8368236991a1c0d16034301a59359419d4ec2424fd11ac88d752e0212d1144c24fd0da48da64345034581a6e0696046ba12c424d417650f349a85188c1fc64d3e8c461d7d267c062303eb80fc20fde077b8173821ba86d4436b236bd1a1c068a034601a681a7c0d174b3f267717af2029436a21b594c408d0e034501b401a7c0dcf05eda24fd0ccc9c343a65267e062307b086231f328443878c862307a083f303f7921769b564053055c467f85e084c381310098a2651132e099b9433e1e52127ea66707ad83d981d4c0ede0ec5265393320998d110e3b5a110e1d3a4cb486d64345034f8110e078c03c91b8683cb2221c787c10014ca69f325014a1014081010b70f1d07b047af20298311030fc0c4807f1075f01e801dee95fe44f21006119c93e20a9204d90a5104994f30025e8255419914c7a12660ca808fb0332a12690dca868c1a75229608030788422207a182dc82bfc2c94233846fc1279127c848e048fa43283a2a3a391d1e8ddb03780379c1bfc0ddf0382810050940849e449f21208090275f23e6404440f6106d4436b234380d1406d0069f1fa692b507f582002265c099a04042921063019df054602280a068200224fd102e040c0473811d017dc84984fc406d4870321c111bbc06f20717838991fac1c441c5c8fd61bfc870146ed81bc81bb40e1e388d06303cfb25f50238a11c908ca08c7355706fa46fba376c0de00dda039c01c390f6c807040421bbc205906d4436b234380d1406d010252373d2ce41999191e8c8e433a8316c19ce0bdb45f721b490c22068a4b890dbb46dfa7e851a1c0d1605db259283332333c18be1fac191f0666436a01b984b389b7a066da1b494a90867c0345018101b8e198a0b828b86420c8aee8200224fd113c04b102072211c497c24fd0ccc867e025f05e08302818102e0c1b99293c94811a1c0dbb03710323d191c86654332218100c22963a1a6e967e0d348d37468701a280da4781a09b2293e0ccc8ccf4a810416081d093f4e521cdb823e04aa833322f6d3a202f6a1b768dbf4fd0a34381a2c05d802ec83698ef7c137009d8180208687b020ccc8bee5241a1b510cfc7dde0b02046420d1062e062f9b7582330471836a2343834a412a919dc097e0ab907e1084c276245f7430b80c3214560ccc8cdb431921b991a1c1b6a293c149a0bc4257e119e130a18ce18020c14313e199c874503a520c8832f0535857f816e42c8417b9199c862a062b0315c0c5805f803371efe86eda11786130bee8354036ec09ea8c26191d1b864fc8a34ed184c93be48a6336e08008dbb46df234380d140686069d81aa80d8410985073a13d50c2a04e61295104d8368a8ff06d341a201b6c18ca0e74a44343780381d0dbc24fd0ccc867506770323d1b7e9fe3468b01af01b4c24470ab9246e127f0cdb433f0bd685a72809c6fb412840a88051e48030b1642c52213c0834103a482e10020c0c18ca127e8666466da76110cfc0cff025a97a38373024fd0ccc8bdb45ed2941019b6a5083cbb06da06dd81b883fc8323e0ccc8fae084c27e451a7686a0468701a301b7606e20374072a0647c25f80ce824624da786658333219f819f40c8e4db40664843f846e831f019640c50307a0dc41996330e1dca386612aa0b7408b608e1087f29fd06c04361234380d141e5d03690bdb868701aa027ac34380d0c75fe0c0c0c5b027b291751a1c1aa208008666433a89375132e07a9027b2336d48a61aa20ccca4d3027aa1aa11aac8d0e068b01b980dc8247f19b70400449fa1999184c050c1258813d90d5086a9468701a201a760d4e06ab8361c0d900db703730356c1b6c0c77466da2f7c496a109c454f025f812f604e84427a48a849fa2ed8096824510c65093f4333218184906864903250925849421e774200234ed1a7c8d0e034501b680d12926208008a9e0274235391a9e8d0e034401b681a1e040e44d314a58200224fd109e04241244225f847fa8d0e06c381b201b6e0c7742d6216682ca424fd433c86b8434401a78f3bc6e2833341a2836b4126545102f6a0c92064a198d093e4239285303804100520be0471437d237dd1bb606f0038101c00093c99f0048f041184bf05e08200236ed1b7c8d0e034501b500d540bee44cb84f682720122852fc19991aee0dbe02ae219d8647c19990da806e6066da846d44008d77430301a280d5413da1a1c1b9a08881f8609ec8a064355227ed0d140a1706df0c8e851f8534826902a1c523c25f85ed487845c3c140431942a7852f4100509408738439d239d91bb606f006f3837f81c0e0de6049f21279091c091f1217895f8e19909c8200a67e825042bbc30041200208c34ed0d3c8d0e034401b401b3c05e017b504a0437d237dd1bb606f0038101c003898257e11fc1496138c103a18ee855c44e323fe8687068682a3055c90f78bdb821920e382002106826c4291d0a488418135d04a0449f237f91bfe8ddb06ef01c081c1c095f422c84ba8200213d50828279a0800840e426c23f082972297909c8245a4354103a0dc4331a0d100d1606db036fc0c64323e0b9c1fee198f04fe144d0426081d06881a6d04920823085a08231b490801229344c30261c098804c5026301564156c23cf0647a36ed1a1c0d3b11f023b3d08fc100147b6840a040b01d991b0c8f5d0ed8079c03d29b86820028f450ef00fa7020281020802c8d951f748d86127e8666461d88ee10952053c029f029f80eb20eb603ba83bb80f380f3b07d381f501f6e0fba03ef03ef80cd40cd7116c078c820021999472e8997026683a7c0ed807a503d481010370c8d3b4350234380d18069106ad01b180da00dbb037481ba0140e06464453018e419b69f270677a1679167c85a902df0bd6820028e210eb8077803f303f58080a04080802a34380d8c0dbb108f219190c727c9e470a87660767a361833328d950c92064a064b81da40f08078607ab03efc0fd807fe03ca2427143860d3b434f234380d1006e2035a828dc188e07b5444388da5290285c9198f09f75084013840a5c1f4a46c28f0607fba2b186870d3b91ae21da00f0a0fbe07fda2b18200224fd0ccca2c24254814f00a7c0a7e03ac83ad80eea0eee079d81f501f6e066a066b81e3145b00c8f4cd286bac1b7686de46df234380d10068a036a01a481ab60d6706c701b600d5406c206e388c9914ec0538029d03d6d1f2c87c1518388cad09a804f644138a46820021039346484e4026a89e6820028c3d0b0a044405cf08c2d36869a7e060f83d6d17dc99d3065301995198ca10602f401039114c22c1459f21088181e279a1f5ca30707ada221d17148b8445ee0fae5171a100141cea2fd0207210c815f404f54826a139815be2fba0800886e02b8020b8162c85e8167d040042c286d0d45d20c1f07ada2fb933a60baf057382cf9114c882e041304f6851d84aa4290212f94da321048a49c3d6d14765fce0800885b022203eb90b98058a458b22be80ae0103a187622d4453b0311c7adc43750da88d0e0348835681acc0a371164216140c480f5b444397f387d721110188e0f5b45cf148386eda1d785cb22b8827b213d50c280bee44d38303d1274247c208c1b511a1c1ba64548893f4333217440ba40ba711340bd6849fa12a91a768d3e4350284111a1c068a0346036ec0dd206d603741f6185d788a70191e9b5405eb2177841ea8651428310dd436a286d91a1c06e944f706cd170d087f021e0411856f05c28200224fd4388a1fa1143a239c08e80baf05cb8126117b69b4b1a6f093f5139a1288128c094705db084290da2a1ae434402a3c0dd4065119df043a09350440043d0411847b8a468200a110410f6104644de8fa703f3088150ef424fd0ccca26242e882e9c0f4a10bb4daa21b45428e868806038363859d41999449a8e9f03ce02f9c421486d04369286b91a1c068a0667834ec0d6806e006e3888380b9c0651065d0cc784530b3e849fa1999447c8a7a053d81d6512341b08587c157143fc86bc4687034580da80dbf086e8c8f8200224fd0ccca21d10ce084290da086d143692851d36a8a1ae468701a200d140c07060301888199e05da0343034ec0d240d8e069b884e53e5c84aa459f22a38415608a644131ca48200224fd111e044a110921de833321b200dcc0cdb431c817785adc851d435c8bde02ed1f598200224fd099804ce03ce01e9409548a9e02440a5b8368a86b90d1005da06c7211e908da6d7cc1d41ae80da0211b085da10a8333219240c94066c066d03b3c0f0887460b9a0baf10ef22b780da2a1e10b83040142f7228d809f889f744eb013a8f9b42e5c08f81c3445c321b450d101b363b1e72920e04257e175e6faa153c048814bd0dde0379038e80e3487560e30071c051f8a668200a221810fc1046127e85ce0663a1b891b8e8d0e0345034ec0da40bda45eda2ef8176c12aa175e865a14ec07b546238323d36d0331a1bb48ddf46ed81bc01bfc0e070cbca74c4250419990da886d6468701a281b760dcf424d1fd30ccd21a70ccd06c80373083a05abc269809a81522150e15720da08da64687034580dcc0dbf424d071c0a6b09b60c0108870f6b04e404e30aa690cd0851d0854188436a8842a290210fa3e8b04004333285d1081a0e9f03b601e700f4a07a90202084290da086d146d3234380d100d16036501b981a5e06cd0375036fc0c8c8639066da1944172c0cef45478151411fe0b7a170d1fe00a6b216f42470a7606238f5e83a7229d87534199942c686490325216884dd81208429c24fa36aa86d243450371c172c331e0c40216010a39b558200215a40eb8077807d381f98423c86c646c7234380d1006d1036f017b117b6864642ef01985033c1c01330c86f01bef0ed642230ede87272379c70fc1b411b4c8d0e068b01b501b7e84960ccc8dbb436f234380d1006e60375033bc66dc84cc16748d8e434401b44217683820ccc8b270fb2a83851a1c06d146d321b980d100d160375036fc19de20e80c8d0bee463786468647a36fd1a2c0da636ab07842139040042b482b5859d424fd0ccc8a7a053d855c83a28672832b0151429241001127e888f0225059e82f721ce00e78060042c10c3a8290052985cb20f79083870d851b20d786ef0e3782ba81358304434ed41f484062882482a0ccc8d3b4350234380d180dbb037420e986870317cb42c19545f742f690bbc7dda0ccca0f0066da447d334c1b9a0ccc86d4436b234380d140dbb06e7832390c72336e080084f644f32108810dc103a3b1e13da3e3420ac431c8199921ba86d643450373c19b685da3e8504e913ef04a04667215083da23e5e080285ee42750275808228600445701ce12d9a11ba1c7414d60d0819ca088a1e861bb60e5f03991fed8463841186fba80310de009d638ad1bbc022c846e8200a128108b2095f4381238191c0e8ddb06ef01bc00e180e2f06ef8104509d41f4609f5206221bb0400449fa19990c720c6f063f0821d0da086d146d3234380d100d160343034ec1a8c06d40373036380dd4069606df82fb919b69ebf42ed0227c3ce404510fdd2103911ac84aa4f5382abc084225fe0ccca07405f72301c180c2067468701a500d8c0dbb1001a1768176c1f27466da22f808d49e84044f9eb7836a21b550dac8d0e034401a281a8e0d7f0364834f81b9e20330ffc9ffe833321b983dc00cdb42ed1efc836a21b550dac8d0e034401a281b760d4706bf81b241a7c0dcf0323210010ccc8c5f066da17783d9a85ec4f8fa1841015422bc208c8084ca0c1b4040722f6e3bae1d8f3909040142f72413c164c85924300215e0160e10461bb61cca18ce09b6027e27278507c19990db40dbb03232180901341608300424fd117c1e6e095505ee430027da9401c1ce216b68b574212857e8310830f85f743778395419d43194177817b48bdb45df1e5d86fba80313ee286f004ed1c5682f721c091c0e9fc146ed81bc00e18073a027e227dd136c4832116c7cce0e049fc146ed813a89f5c17b90df48df746ed81bc00e70070e0ff60600855706728fb28191916748c6f06038bee8333217b10bb40cdb431c9ecd834a01b180da0046a422887a6118de0c7e3d4f0bda42ef02ef8ff1c6d305ed42dec2e3426d827e419991b0e06c803730165019b6863916b713d20c650dbb4fd0a3438f2ec376c38e434ed1a7c86a0468701a280d180dbb036b01ba021ba79a221ba19960bb02f6e0bbc336e0c740551143d04a0445b011640fe807d912bf07f807db03f990fdc9bbc32830b7708e50fdb47ef83ebc37784706080287024703a376c0de0070c06ef9f37862d87d68647c1f541f9c07e448e08fc684c381310098a1005468701a380d8004380b11066646dda7e851a1c05da03730cdb8dc30bda863ba336d0db886881b9d0dbb46dfa34381a2c0d3b06d306e185edc2ed8ec24176818be0bdb4da70644846707ee82ef01a01184e16ba156e1b864fbc0c8e82da82db811be8471445b01f64dde4343834d41001127e844a03b021d39175e04c50fac8bdb849fa199914f4053e053f0251830426232334c34ee31162f6a17b48bdb45df1f27822c895f867b86728200a1be91bee8ddb0378037680e1c7cde0bdc957e0300213f127c61ce20da00dbb02f6216a4323419990c8c863906378336d3e4e0bee46030cef836821b451a1c0688036a0363817dc862e0b3d0401427d2136808228dda43772376c1bbc06fa0717811b90a0c144a09f889f744eb157e886ea1b511a1c06d036ab059e4daf06d1822287e2886ea17380da8988b17b71b900823041144dd06008222877c8dde046e82228221c78fc29d814de3c5e0ccc86d046d3234381a2c06e606df9e8c849fa19990bb40bb63b2704aa469f21a280dac4376127e8bb602cd012a9097c2d5e187c062105f721b510daa86d6468701a200d1406d006dd81b241b9e1f0a431c831f8f77c19990c8c8c5f066da17780bd8859a05ed216185abc1425157414520cea336e0fe08b773cb1066642f622ef80b52059e43632363d1a1c0d16069d81b981bac1e7c19b70666431082fb90da886d6468701a280d8c0dcf066da176817b68b0e02f6216a459d424fd0ccc8d3b03730336d0bb405ec45df016a409548b3a44b38363d19de8d161bad04e90553827dd3cd2289a0800893f42ef02f690bd885ae42c302ed80c2004aa42a9025fd109c15fa10be103a0ccc8c6f031c831f817dc8cdb46038176859f410010ccc868e034a01b1811ac8876442307a9c0bd885da059b0336d0b588dce434406c9849fa1999177c05a90255234f90d40868a034601b580dd00bee466da301c0bb42cea127e86664f4521778177c04aa469da1a811a1c068c06dd81ba00c8c8c5f19b705ec42ce02cd80c8c8b5b4f1c0dbb83732373d1a1c068a034a01a243a82235a151c281e127e84aa4f2e82a3c3ce82f6e0bb212aa18b6065519df0c7e03308cef8200224fd117608be38830666431c82d5819b68bb70bd913e31c5d066646472323d18de06393b1104a04264025b849f424fd17b689660935093f4333234ec0dcc1bcb09551c3f0ec7211383c768ac60f2583c9d098a08b60ddd81ef90ff29c7f3c1b0a7603da2311c3c88748e0c7c0e47039f1d2d8dc3234ed1a7c86a0445b034380d14068c0dbe87be8f0a83c9d173c78da1a1c1b2233b0127a09940458022d078b11bb60dfe024f278b4091c6aae146e4192080284a046ed01c080822895f446301230093c87004378037dc146e11c609c4296e0d0c8689468ba34380d14068c06dd8373c1b5e6dea098a1e044f00a71fcf0843438f0346ef137b207f945cb9d9b8ddd87f9834a21a591a1c0d1606d302e5c386878023bac1dd70eff822d83df477c05edc24fd08b41dc70ef721ed137e81b5f4e1a01b510dac8d0e034501a681a7c1ca4095505d80ec20bda8ef581ed108b4771e0ccc9c02468701aa00d740dbb027b213d5191e8c8e4303030980c60050105f7215710dac8cfe3a4b0e474879841185cb9d3e845b011680f7c9dc703da2763d0d0c8689468ba34380d14068c06dd8373c1b5e6fb614761bbb0edd87f98200a391d0e4a8ddb0378037680e040df7083d84118200a24fd09408b970ecda1b410da28da6468701a201a2c0d3b036a01b980d440dbf0dbd230ec3b3c04aa44bb0257d3556870246ed81be80e180471421489f782ec8151808f812da127e86664e1a02f6d17b485d805df0177809548cdb435021a30374464b0200474383a069d2f051b9d8682552402436b42fb918b6336e3acc1d7b1e4f093f4333234ec0dcc1c2e09550400442f0219c20744aec208c100508d004ca0239237d9373a8dde041f820780e28072a07370169538640bae03df273f537e806d2443ba1a2868fc1001127e85e405cb874f83a8a86d04687034ec3a94047246fb26e751bbc083f038a01ca81cdc040e42d2a70c8086a0bae05dd21ef90f6884b00e3b84aa8e2e06ef10b4a870246ed87298df6274a50e5292e6377904004433010b8207424fd0ccc86864344a34380d1406d0069f0373c38680bdb45ed270bc255426380990257e158c0ac73a590c4f164d1d230793a72dc37d8872a46ef037d823941a281b9e336e0ccc8a76029d01ed10f908b960623819500cca86e246e3a34380d1406e60369036f817b68bda4647217600cfc336e370c8d3b469f21a811a1c068a0346036ec0dc406d603741cad8e2a016910b4a857805d7072e0e7d46fb017b69cf21e4f1ce40793a73d914ec721a39dc1ce54e7782f6d0b921ce846ed9cea8e421b8f858f073a11bb61cb702f622eece65c12810bc80dfe399f1cd9390d093f4df622e5c0da086d2468701a281a760d370255211f024d472dc094085e405eda17b10b920bbb0e618732d1bb6073605dd21320097024fa08028dda072f81cc808228b7b048f82c182e3410051bfc870146ed81bc81bb40e1e03930104513ee842c0b251c9c436821b491b4c8d0e0345034580da806e606e3836fc0ccc8b96086e8323d191c866543322339c0cf8336e08008b97024d2126511f4090f081d071446ef070d8200a6fb017b685ec4793a172417760bbe0e3221fe5162e05b24396239691bbc06f0037701cc01cce041145bd8247c2e341ed136aa86d0468701b5036be70ee0d1434de0da08da64687034580da806e606df84374dbd428ec3776047243fca37dd373a8bbe0378017b10e1c06d046d3234381a2c06d40373036fc36f48c3b21f505ec45dd82ef80ff28aff02d9216493688395e0bc804c90dde22ee90e048ddb0e6d070e13ef10763727072943952376c1bbc070206fb06ef0146e11ca090224fa0932897a17b5057804db8241841f4100509f889f744db8275c208c12a9113c103a10b670b608028442021f04118369236990d140d160355036fc851418185f742e5c0bb22f6e0bc805a54da38bba82ec02efc66dc1005127e84440222821ec08820f2743da21045098a0dda43772376c1bbc0709071381ca41c5e1be903df26fd037d888db023606aad12ec1c074dafa1b510dac8d0e034501ae81a7c04aa42a3015710a9a145238048d0e0354013d509c2289e08008686036a01b9836f48dbe434501aa809ec84f544d30269c081c84e617dd06d046d3234381a2c06d40373036fc36be6dea0b4a8bae05cb8bdb845b028e80a10850942a484e082da816d816dc0b6f03fca1fd50fe09bca051b9bbb8255223d824d410050e048e064703a376c1bbc06f0039481cb01bbe1b950208a11900b022d9e176e336e08028445043d81104082286ee46ef0385c1c5e0a3704670289d0a288aa713bf1baf094104a04dd6a11900b020b67472ba1cb11bb60dde037d038182058898f0264895f8200a1281373a102c44c7813243556095f43812381d1bb606f003948377c0b48857808230401437d237d91bb60dde06ed01ca808228578022c05a48200a417c2116104609b413f214761ed20bb033be0ccc8638031d02fb919b686d643450dcf849fa261c098812aa1a768d3e4350234380d14068c06dd81b580dd006664647a323918bc063005f7231b866dc2a1c09a4055c435d235dd1a1c068a036a01aa836be279a0cca9b4f1b7d0685159f14a20d750bbe09550d0e03440355c1ab609fb140d0c3f33f106881b1d06d04368a34380d100d8706c7016542cf4622c36a42e585edc1b413114369a0a9412ea0da4866443450dc786dfa34586d34371d0d141b4a16f4170613cc842209ed0a960a130a3b09f90b2646ed8e47849fa199909520a7a053d814f814fc0759075b01dd41ddc079c079d83e9c0fa80fba03ef03ef8128c19f70d34230ec34fc0f5b428c06a54080285ee4d8c012791bfc8dff46ed837781bb40738037b010450c009832060b83058331420fa080284a042f72243835981ae5049f211e8355e8ddb037d0389c3312041143772377d1bcc8dde03780379c1c5e0e07073b018010c020609060b863781f2c8a37082fa2ddc16ec07d843ed2669414b69a5e42728130011b419d304afa3dbd12de142a0d0c8d17468701a301b760daf223f04014250217b91bfc8dff43802376c1bbc06f006ed01c080e7006f606fb810450c009832060b83058107c9aa9024003dbd12be8a3a217f04014250217b90b6a0b6e03ec26ad11bfc8dff4d4f2376c1bbc04c006ed01c080e7006f60d558104512be860042bc01200182e20fa127c9aaf46ed81be8146e45ce080284a046ed01c08ced41005204c1282080285ee46ed01ce00822860042bc81208107407c14c6599f68200a37f90e008ddb0378037681bee04114c1908de8463828dc3518858d048f8127910b48dfe46ed8def8200a17b920c8847146ed837dd0e7006f0030021c000e4a0c16024f2215c2c84100509408a3b0954848290e70873a4a20a376c0de0081e06ff041911c0e12d8024f22ddc118e048c03ec211b934ce257e34ca6952089c045932a1135246ff2376c1bde08c7048f82c1842d4139417dc99d3051b81b511ede8d0e0a68a36ec0c6c323a080285ee451b85204288209f7030023d6d0c0205180d11010450824108b42bc816d416ee0b7603ec21f69188e19a50d1903e5932f287004378037dc34660f6f431884f6509a2632e137c661a08009a29052da56111a1c068e0354013d5084210e6080084e5027202fb9081c8daf43460d178200212811bb48ddf482fa376c0de005b505bb82dd81bfc0e0703ec21f69093c893e4487011e832f20f9646238669414b684e5027202fb90da88daf4247034380d18095f46b30345c0902040e43e0a13505234120431ba1f06090204822049062217dd04e133eb0b9629430a370c5a03d6d0a300c4733d504a0424f224f9091a048012bf0dfe093d193603c6267390df48df746ed81bc01bb40702038002e78080284a0424f224f910ac04114240012384afc13d53208279a0a5c93d10cc906310828a4f651b7689a7294704004200a12810bdc91730c8e864ec329e04f544f32105009a2199f45f781870336004714239260dd1bb48ddf46ed81bc00e440e4707038164508380af7422d10d6820022ddc16ec07d843ed26435084219a5052d813b87cb434386ddc1ad10d6a8d0e0344036ec0daa447e080085ee4caea2ddc16ec07d843ed26435084008460cbb83dbd173c14410300210053300041142bc86618127c847a024101f05172c5b521bfc8dff46ed837780e0406f621b70dda43772376c1bbc0dfe070b8277d09200b9e093d10514c7d21348134e0dbb436f236fd1a1c0688068b01b200d9406d4069781b340d780bee447f8157118de05ae45ad22f380bcc059905bd05c28250211c508e4983742270377d0de00e0702328257d08b4045903ec263e87b7c1aa10d548d0e034501b501b7c0c8e4647a64fc17dc862e062f01f611ede8b77045b0472863781f6916ec08ce08e305ee430c8649832548c170c0104004262815710d748d77468701a280d0c06aa027aa10c0086a103a0bdc9926030021824c90c39d928828de7058f83798c1bc17b90c008c16030518f88200a20fc0852047145bb82dd80fb087da4c86827990d5086aa468701a280da80dbe223f04004c818447d0da88daf468701a300d500d1731f90414081d040046dda36f91a1c068a034301aa8081c841409eb06310b4210518250263711bb486ee46efa376c1bbc06f006ff038d81c2e0e0704efa6379163e047142392119412be896e022d01164097207d847b7a14a8c5ec124024f41348a50c1005306e841145bb82c7c0fb098c346ed81c08319e0f6f43188632c9ecc436d1bdc93cf437807158b45013480f828482049f220f91bfe8dde0ded0dfe0713824f9279e048207b7a1f050c6204d227b305ee431f01801189e873846ed873e8200a17b93042188c44f78186424149020039c239d922e60ddb06f383798313a8a2f07b7a13a8082288af0237211940a205cfa306e8b77058f81f61311e862e0647a36fd1a2c06bc027501571288204c50f1904ea0c18051043c64608cc4343438368434381a2c06d406df911f8c24a134430b4078c4c34045cc30e607c144eb013a82afc0f6f49eca18c40fb08b770c1ba417d0b9252860bdc84d9026e03dbd27b2863103ec2275816ee06004abc18378200a17b90df492a946ed817241bb407380a5081f0509b809b7030022768208c13140b9c055c435d235d91aee8d0e034401a281ab60dc70332a61302b0844a6294806040c0507c18810013f122e6070c46ed83768306e8b7703ec25fd00f1884c50c18215710c5c06bc4647a34586dfc100508e28472421481045115e168a1edf04c502e7015710d748d77435e234380d140d16036a0371c1b7e144317dd04014c0e84a08200a128118761807451783dbd09d409d60abf0408009f8870c4386a376c1bbc0dda038101c50082288af0237211940a2056da140e04d91edf09b7082304e9027503e592ffa078c4262815710d748d0e036a10dd8310056111a1c069106ad03598173c51fe082288ae12bf0b9e29030fae45b785af80f1884c502e685e24bf3c34380d74157208620436081d055412bf179d062305c3808008f6f4be3813e109a213d9462f018c40ab886ba46bb235dd0d788d0e034401a281a2c06d403490356c0d840dbf05f722819191c86120453a2098105e16220802863e02f201c310e1c8ddb0378037680e220e2e06fb8397809fc17a54463823382d4e0411420905a2808e485bc4597815710d748d76468701a200da8069206ad82fb9114e0c5e0a0b0a27431b032391b7e855c468b06bc84afa11949adc100109c204e907cb215710d748d77468701a280d0c06b4069b81b0814b684890207210d80934841906230b1682f7228bc1ede8c460b872138409d409d60274855f81f2c97324209022bc2ec286fa46fb237dd1bb60dde037801ce00dec071403870180109f886010304830580a14883e42a4811e82b0887c1468701a941acc09ae148d04a042f7218f80bc8046e42392233808ca05100b9f2376c0e040e4f039c0257d165c0600454b028390e288715438b237780de00de7038681cb81bdc0e56027e216f10c120c16041f212e02d3412810bdc870c0713813f10a108a0e430482a580c00895f4810873a8200a12810bdc863e02f205845082288b6022c837691bbe8de646ed81bc01bce06fa072d8381c1cec095f4300211940c0204714ac2216f11a1c0b4f036801b8817b48664432e0178117dc96831b3d16f20b858533027c410050940863e02f201c310e1c8ddb0378037681bde07020717037dc1cbc04114463811b908e294d1445b011640b78895f45af0124842d412810c7c05e4026d022bc09f0870c4386a1c391bb60dde037801c080dec071406fb8397808dc84724467011940b78895f454b014290b44083e423d024180f828654029225278332c1a206e3417b90c0095202d990ddb0df504a042f7218012afc8739439d2231c1bbc06f00237238bc1c0e045902831358824a852350b9215764270831182cd40f6f4517859d413ac16824b4505a9028ba05ee45f725a9c08dc86fa46ed81ce028921802117408ce0b4e07da82f7218040c00873846ed81c300e7c168709f90c6f02be032391b7686de46df234380d10068a06c381b201ab606c205ad22c3d0b28859802cc85058227011602aaa4ae60c7c0601189d0dbb191f13d70a0b06880dab040142f7213a809d2041147cb237991bce0e760300218042b08945c289304d109eca18c42a5a8688034c81ad40d8206dc036f03718a29c58002ccc89d60275157e8b1ba22d8115e04590b2e21be91bb6040146ed013a8208c10050940863e02f20285809d409d60274810451f2c8dda46efa376c0de0070c072d81cf81c0e04fc46272257d0c0204650ac22512508e28d0e036aa16f11b7606e2034402d3c191c8664436e0184463bc58452c62046e44eb0144008ca5792094085ee466721be91bec8df746ed837780de00702070781ce00e8a06f6038a01c3809f886190300230580c12083e428521421126c0480055d02a5c12be867242881593830486008200a17b90c7c04ea04eb010451bb48ddb037d01c301c4e073e0237213f1189c8510030485088200a12810bdc863e055b813a813ac04e907cb255f82b68846502880579008228dda46efa376c0de0070c071381cf81c0e04fc46272257d0c12045929a508af0ade8575809f8870c4386a1c391bb60dde037801c080dec0e0e072f14fe82f7257251bb606f503830389c1cb605084a7f218241c0e86004378073a8250217b90e04073804afa1801152c0c1605072436d0e2a86f01bdd04a0437d237d91bb60dde038101c5012be8a96141d04014250217b9199c95920208a22bc08dc86fa46fb237dd1bb60dde037801c081c1e073803a281bd80e28070e0300213f1182c0609041f21429126c0480055d02a5c12be867245e304c2831f037691bb606fa038601cf808dc84fc4627222d80c0207d84ac223438ac041ad00da8052e432e0bee836802ebc5edc10050bdc84da04db010450c008de646f38e768623055c9145e151e1edf14ef468701a181b0e06c8036a054781ede953a027c21c310e1c8ddb0378037680e0407110717037dc1cbc04fe0aa8011b9144e935b4227018d808b40c8e43ec21b790c62068806ad85058200210050940863e02f2022e8118e08ce0232810450fb4895f4209022b8081c8472457d016f1165e14c142ca018d85ad4134427b28c5e031882fb90fb08c1f0a96a1a200dbc0c8e4637848f8a95410010d240d5b298905ee431b031bc298207da44fba16e8182e0471430021be91bb61ce2299804014250218f80bc804f8438621c350e1c8ddb06ef01bc01bb40def0381038b80dec0e0e06fb8397829fc04114463811b908e294d1422c822d812be85bc424602d7842d410050940863e02f2022bc21b6846e4239220ec119c046502de2257d0b420a9609750401425021a441ab40dbb06472323d0c6c0c5a0a65a533009f0870c4386a1c391bb60dde0378037680e040e2e038a037dc29a288c702328104512be92b9054b050a8250211b90a2a845902ab095f826894a7820023dbd20a207d84a60813e109a20a064a4da1008453c100509408cce438621c351bb60dde06ed01c080e220e2e03a28383809fc0a264513a155815740aae04638257d0ce484114457012000bb812ea09b214a10f830baf0c650ca729410bee468706d4832a01995148e8dc643440d67860f8bee820024a5d104c04004207210e10d0c8d0e0d1d04d1026d03dbd140c8a07431888a78a36a30ec187c062105f721b511a1c069106ad03598290009f7497414308275010010bdc94300a20813f109a209d60300226d809b80f6f43e0a28bc140c8a07431882919082c229e0bdc937909ea83dbd145e14200a18013f109f086190270851040c00860102e6051250da886d5468701a200d800dbb037101a640d6a06dc064721001142c10d543322184418ee8916457d010842c5450d517dc86b44687036ec0dc40c8e430886648200a12810e70873a473b2376c0de00de7037d037f81c0e0de62849060105f7213a41f2c865c0a5d0401425021c310e1c8e1e46ed81bc00de40dda0381037dc0e020411424f224f9106e4f32080285ee426884f6518bc063103ec24f8827f484e104eb01801137404dc0208a1f051bb4905f46ed816e81bfc07da424f224f9121c047a09fe82fb918de0c8e46dda13a41a1c0f96435a0a5b836a234381acc291a080085ee49f501801183e0bee436a234380d220d5a05032229d0804082602e511fc838609f78200a17b913740c170208a27dd1bb48ddb0e190401439c239d91bb60de706ff03798127c883a08230a074647a356d0d101b7a13fc10d227970c8f43020665835a23438371422bc08dc85100a1104802181063e09ca013f109f089d6027483e592748049e449f2243808f410d5435a21ad51a1c06880352835980dc406d509d72376c0e7c0c4e430082fb90b94065c0cc9040142f7237680e7004114300210480904060104d710bc8200a17b91bfc8dff43802376c1bbc06f006ed01c080e7006f606fb810450c008c1621b7040142f721368136c04d90208a1f051bb48de646ed8379c1bfc0e76049f2180108f40c1f085f235991ace8d0e034401b501b8c05cc0332a329c5f7412810bdc883f097404d5426ac8a2f07b7a13a8118e04f844fba11b9136c0459028304d6d1bb60dfe024f2123012be8e064703a37780de00e2f039d0289d185c18020940870207170257d0aac144a118e4d421bee86f003800247c24f4343835a417b908e2846e422704c7009d404f844fba1344182e133807b7a28191ab68688036f0323d191c9051062f01f6117dc85ba063787da8200222d80a0c04d903ec21f05264e8dbb436f234380d10068606b38103911fc42fa0e708ddb1bfd05ee4647a32390c5c063605f72307c0c0087394513a3778717c10010da886d646d7a34380d14068c06ad01b181b7606c4068b83239081c8636098381f690b2a05ba03ec215c086f418f80bc80b4f0275013e109a20a0607b7a22d80a0c05bc4513a396d1bb638ba080292e10208a231c08e2846e45bb82dd8089c07d843ed2447d0dbc868806ad813a825ca870c4825a376c381413e109a20a0609648f6f882fa2ddc16ec07d843ed2447d1b768d0e035a12b48200a17b9145e0f6f486904b2408228de646f3839d8241404fc44fba26d813ac1802094084ea0463827dd08dc920a422c81ce10e748ddb0378037f81c0e049e4246095f86378bee8457811601ede87d84517905186ed237991bb60de706ff01c301cec049e49050243821aa27de080286fa46fba40811bb606f006ed01ce00e00070e090501279127c89f7441d02158208c422c20ec10460b921104091ea28bc156e0f6f493f216d816dc0b6f08b9a1f690fb08fae437d237dd116c102046ed81bc009b407380387043e4241427de173c127a1f5d0bee43020644820021005248e124f468701a180d3006b40207210480ae40b164360a1b090d10068a034681a481ab606d205eda2ebc0fb08455045b045f024b086fa46fba376c0de00dda03870474c208c100508dc88c70208a3769122c0ddb086a81c3027c41b000db40dbb058b2458815bc057103190644820021b511b5e8d0e034601b001a2e47f61bb60738241508ce0fb50400491221048081c8686468ba34380d18069106ad01b001b760daf0916832392392440e16dc0b6f08b9a229c1f5c9020426881368140c3dbe080285ee48e121be91bee8ddb0378037680e70070e039281045241685b502db02dbc0fb48fae42c0840812414059144fba183813b41802240e440e0bdc8626031286008200247f023d40c8e46dda36f91a1c068a034301b082240103a080086d446d7a34380d180d5a036001b681b760d17058b2323d081c841a02b802b98105e0a060c65040042f7247250d8086c14361234380d10068a034301a340d240d5b06df0103922048c8f42b90474817dc8c1f03002305c09d413e20bdc86010303031780c5c0600422a8186421e413e208008b1642c5247000c24040e45730bee88b991b482dd102c83432345d1a1c068c0360036ec1b5e058a46472323d0c24060517dd040048bda13a8173c0fae48d1a15c8081c8686468ba34380d1806c006dd836bc22c4323a1b76323a08008585058b21b010d8286c2468701a200d14068606c381b500d1a0d5b06c7036f8081c8c8e4647a231c08dc84714227045f009f0870e437803978230807da42ca90ec831f01790169e0c6f02de22fb9116c0c5e1edf04d121e504014208a37691bcc8ddb06f381c301cec45ba0b6a05b605b701f6920581f620800915e020721a191a2e8d0e034601b001b760daf06472440d162c858a42b8818485f7410010bdc9128489f813e109a20c1703002307c0c4a0fae42b902c590d8086c14361234380d10068a036501b500d1a0d5b0366836f816f40bee48792323d0c080416170f05ee4270818640c008601031303eb90ae40b16436021b091a1c068a034c01ad00da80dbe048b02fb9191c86110298013a47cb413f113ee84d10886811b922360b9e07d7215c858b43239191e8c6f03170bee82f721b010d848d0e034501b501b7c0c8e4467027580fb486004637818045f741138173c0fae42b902c590d82868803468356c87943118173c3eba080286fa46fba376c0de00dda03870104509d427de080288ce0275011b9082286fa46ed8dda841b223f80f8284d907b7a28bc503410050e18870e46ed81bc01bb40df70208a119008e2846e42dd011380fb08baf1677061e03100bee8250222bc107c846e4240011944afc138409d20a5b1f2d0401425021c310e1c8e1e46ed81bc00de40dda0381037dc0e02104b024f224f90822848004578257d098011ba09a204d9052307c1849fa19990ba205d20bd90400444381110202285180849810390d0c8689468ba34380d14068c0354036ec1a7c0daf084c2427016de062406472323d213c860609ed0bee461304f5849fa19990cd80cda0955093f47ef03eb8255417b9182e26fe0800856902b503e9c0fc290054826a3438360410052100093e438021c050de006f206fb81c9808e4841c164d0401441b820ec08e49066164d04a04239211c508b408c612bf04014835812790e008701437801bc81bee07260238a10a82c941005085008570238a16491bee86f00e4b0401437d037f808e28428093d0dda46efa376c0de006fa06ff0381c093c893e4250211c908e2896e0260095f85b7018c4647c2ddc15de2c9a16de06240b130401425021c391c3c86f00379037dc0e02049e449f210a00918046e44b7095f8200a37680e220e2e0208a13f813b608c70a2505ee46ff237fd1bb60dde039c01bd80c00857a107d04014250211c508e4846402330116008b4041144afa377d0de0381e0bdc86fa46fba376c0de007380387013f109f08619031306008200a1281112c089708dd0400449fa3d6c1ebc0f660207212a90d12868a1a7d093f47b783de825541001127e8686069d810390fcc12aa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20604 24699 == pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20604 24699 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b28 b32 b42 b43 b48 b49 b53 b56 b60 b64 b72 b87 b96 b106 b107 b124
