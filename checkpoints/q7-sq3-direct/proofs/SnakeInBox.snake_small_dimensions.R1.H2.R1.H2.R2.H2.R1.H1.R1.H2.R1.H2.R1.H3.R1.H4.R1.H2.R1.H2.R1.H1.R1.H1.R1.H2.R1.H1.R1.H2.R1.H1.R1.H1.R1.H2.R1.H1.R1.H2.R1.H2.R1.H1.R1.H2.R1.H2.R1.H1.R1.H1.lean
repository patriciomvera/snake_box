import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 4496384003)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25840603750407) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48929945346057)))) (.fork (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987))) (.fork (leaf 3959644171) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 14698143899) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576177102004386))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))) (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95119232770189) (leaf 103915460059277)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131403384938639)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 33538661720085)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135801968418983) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 17248559293)) (.fork (leaf 17248559289) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 118211393151111)) (.fork (leaf 127008023044231) (.fork (leaf 1646665) (leaf 57729259970569)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 128107132035271)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 1679437) (leaf 59929625469003)) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 131405666967695)) (.fork (leaf 113813078204559) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366)) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177)))))) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)) (.fork (leaf 1744981) (.fork (leaf 64327672078421) (leaf 51133264076821)))) (.fork (.fork (leaf 64327403610181) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 134704470319301) (.fork (leaf 134704470319253) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 135804116164807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201)))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690018385) (.fork (leaf 53332555800609) (leaf 53332287299617)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 68727329300565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 135805189939383)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554745))))) (.fork (.fork (.fork (leaf 141303956300009) (leaf 136905775456441)) (.fork (leaf 141303956283625) (.fork (leaf 136904835801273) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))))) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816731)) (.fork (leaf 17114816699) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4325721) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597)))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4505989) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4505991)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4522453) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4522455))))) (.fork (.fork (.fork (leaf 4538839) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 1597451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 942091) (leaf 1138803))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 942099))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 112160387203096) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 10201489432) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))))) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 942115) (.fork (leaf 1335411) (leaf 94569274638376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284)))))) (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 112161863598126) (leaf 14698266670)) (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 12080537652) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 942139) (.fork (leaf 1532019) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 13691150412) (leaf 942171)))) (.fork (.fork (leaf 1794163) (leaf 37716295688)) (.fork (leaf 37984780302) (.fork (leaf 38119047188) (leaf 38656098346))))) (.fork (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39730249820)))) (.fork (.fork (leaf 39864483934) (.fork (leaf 39998783592) (leaf 40401535092))) (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5128809) (leaf 42149421623)) (.fork (leaf 5210739) (.fork (leaf 42954826297) (leaf 5292669)))) (.fork (.fork (leaf 5325441) (leaf 5374599)) (.fork (leaf 5407371) (.fork (leaf 5456529) (leaf 5489301))))) (.fork (.fork (.fork (leaf 45505274433) (leaf 5571231)) (.fork (leaf 5636775) (.fork (leaf 5653161) (leaf 5702213)))) (.fork (.fork (leaf 5718705) (.fork (leaf 47116083781) (leaf 47518786119))) (.fork (leaf 5800635) (.fork (leaf 47921488455) (leaf 5882565)))))) (.fork (.fork (.fork (.fork (leaf 48324190793) (leaf 5931723)) (.fork (leaf 48995361355) (.fork (leaf 49129595467) (leaf 5939787)))) (.fork (.fork (leaf 6062811) (leaf 6079197)) (.fork (leaf 6144741) (.fork (leaf 6161127) (leaf 6226671))))) (.fork (.fork (.fork (leaf 51277341265) (leaf 6308601)) (.fork (leaf 51814277715) (.fork (leaf 6341373) (leaf 52485448277)))) (.fork (.fork (leaf 6406917) (.fork (leaf 6349397) (leaf 6488847))) (.fork (leaf 6570777) (.fork (leaf 54633194075) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x5606d1fa2a181d76077603cb03cbc0f8a07c907cb16b690a280515028b015a0b5da848a2d4314f150b940b96ad43092e42b021981b47e8a8e02a483af81dde0f2f03e316b690a280515028b01ec91eae8f474787a15029dbc1581b47edab8453396b4d12fe05421e1f5a3f6d68015047a3d68fd0a840a7f14d223c3d0f70da9045ab02d5c1f1e8b9e2d1fa3af81dde0796079781f140f8c0f9619c49253027960f5763ed07b2ad3981178125cda3f425482a181d760ebe03bb03bbc0f2c0f2f03e281f180f920f962d4316a881e8ed73d42e30194aa46d68fdb5200f0f45d3968fd150c0ebb075f01dd81dde0796079781f140f8c07c907cb117b90c310cf6b47e8a86075d81dd80f2c07c503e483e5886088c3bae4f5a3f45ab02d5c1f1eda7e6d1fa3cbc0f8d5e4ab47e8ebe077783cbc0f8c15c542e88ce240e5286f006efd77182b0368fd150c0ebb075f01dd81dde0796079781f180f920f96025f025fc09800ac702b302b3c2ab8d60f4787a1a591a5c8d2f45ab02d5c19f4067e067f83e3d174e0d46035401b780d100d5706d78ce3467120f5749e581ec9b48c0f474312227385ef368fd1d76079603e283e582a41618e0802856045efb681d082c04c1026281318131c098f075301d501dac076c079701e641e740f3b079f010440bf40bf72c36160c512fe155c43c121a591a5e8699467d033fc0d0406de06d78375c0a845a1245ab02f5c9c84223329f101e392a4125e6b416078e6d0721862d06455607d8d337244670c6e2a404fc2259f0fb1a668c1005125cd9a24413821f80884088604438111009500e9f075381d780ec0076507678207cb0d806522cf69583cae4e075145d382d7caf26118a0ac08b5605ab83b19b35c075144bf9678520de8e764378037e846341581b3ba0756429cd9c785efa1504118c8dfa46fda1bf9203086f003790379c0e620e76072f8389813dcd9ca02fe216140c2816a217be857e06070b4683ab33c8115ac056c053f829ec118e8eb643ae237e91bf686fe437801bc81bce0e1f071b039d81c3c0e2f072b1393c9600075963ed0eaf85efa2e9c08c48dfa437f2d0110de00de702c2839d81cac44890bf9599f477b03e7ec31566411d9c078003ea1665c0ac0d25c44bfd86682b0214500a2a051603db21ec199ba1ea20ac0d8bd2cc521458b0d8877eb0d305606c8622d5816ae05ac02d6965d0b2f0590f2cbfb65f078bc1581b2f6876944bfd97582b0365d512ff64ae1d3c07642c33876283295972876b81e72c4dc1005125cd9364233011a408d408d704a703bb80ef4076943be35f880ac0876e429c9653d2c34867c467f233e819fe06a8035c835380dd40b9e2bcf229fc14f60ee643ba32c441dbed793279f0b9e057d81610b28642b51a3ca3b7d14fe0a7b2c9d23b99b0d01dd220de8e76473ba1bc00de40e660737016f9195c171214fe0a7b0773361383ba564c4b264d86743e7592f87cbd92f83e41619c7c7564b11df659281e2f592a2c33878aac943387877bc15819cf8591847a7a1f490a720b9e2bcf2ce2414fe29a649e5925300f7887b563ed0f5fa9c8b58b90b8c0a67056b015b014fe0a7b2906d18f82ea01df8b0ce1f46ac740b162c6781178b1fc8ec7077d01df80f9a10ab478b339f01b4ed62f1e9d0400424b363ad0812087f0220812781d3c076403a8359a59cf805c605cb01d55ac5c8a7f03ad3490e91e41948b18458e643bc03e1ec61c1581b1b887750787339f01e8cbd8c429c833e80d726172acd285c62c6aa3bec70340ef767f14b93ab9383c5caa8ed62e673e0299e93c4100117bc8816026102618130e04c403a901da81dae0795079bd631ab938788823303a781ddc077e2b9387698200a24b9091458994234811a8129c0e9e076b83bb80efc586c2c5022d5816ae077c42a102e9c09228e064382a1c190de006f4037b039d81d1e0e5707474502ab07819480a840ba72b9ed84f85ab961a83cd419480a840560422f158b90ba80764077d81e700f9007ce2c360efad09dc586e45ab02d5c0fa48ba719c484f2c80e2d84f43daa2b1c159e155c434b234bd0d308cfa067f81a001a8c06a806af833f80d5c0daf06a7854809cfc492463a3560f05d3d84f82b0215a2bfbc2d7ac33d39f07a754854a9041745afd41e310ca40542ac5d4f239cd9040142b022f7d15be0ae6057383afc0ef2079803e203e780fa0585444bfcc9aabfb9548d16ac0b57270f07cc82a1579e8200215819498336e46a32351d0d4886a5467d019f819fe0680033e01a980d6406e80354835d80d284b11255cb3be808fc05694246a237c146c081744dd85298200a2f7d098204c50263026381d4c0754076b01db01e5c0799079d817e8b016078e6c0a01948931286182c0ca2d5c1e6c85d16df954096b93817180f048b5f8d530a672c07150250a84078245cb56e585ab02d5c9c3c3cda0a82092e427a21c451c4c86f006f3838380dfc57fb45ab02d5c08c88f36445d114e825542d7c0ca4572729f107828200a158117be8514028a81458158c0565056715fa1098a04c604c701d500ed94f2e0802892e6bf021054094a076e42a082e7ab9ed5f710ebc07c4273e0f46abeb23a9c0f30079c03c6b4a76b3541005a74657ce475f81d900eaa8758666e8eae832915f110a8205422b97a1db41e7e87a52b5422d5e09ac100517bed79f457302b9c0ef20f9f03d2a1eb50c4853c403e622d5ca7b0d72702e301e25989c98774394a395d0e58d537437801bd00dec0d5f474781c140e8c0714067d04774092889ee4359130e432f55556b17424b9162c576c2bb795db516ac0b572bc8a25380ef8d7929e41058468094e3e20df092e4330347d9175c0baf02ec8333c0fa4b3890200aeea1187e06220837a39d91cee8e7b437801bc80dec0e5e039901bd4aee888a70228939d5105c8590893508c642d1222de6db4100540bea9160ba8077e9d89576aaed1077a03e751f683a901e569c4c24b9aebe846604a703a781ddc57270c10260eaba8c24b90ac0d1f643b203bec0f90094707a7b5c9c0a2c0f17422f113f10c315caa125c8bdf433021198129c0e9e076b83bb80efc57270c10238190e0c86f0037b039d81d1e0e8e083788a69714c24b909dc57304233012981d3c0ed7077701df80ca457312b93d72d85abd6738312567e82a081508783424b9129c56300edd0b5f084b0161225f412590ac0848a2b54213b80a2c05392b72a3af81dde0f2f03e281f18a932c67f1f0a2f6318608952042e30172019fe0cfa030c030d818740dae436ca34380d120d2f069d835380d540d6e06bb0361c1b1c0d9e06d3836fc0dd40dde034681a481a8c38b9033f01a08127e86a1037281a042c34045e2b5d8f9011f1e85b019c495ba4279e3d5ea0d64f2843148f66027cc1259162c56af2855af8517b18c3044a90217180b900cff067d018600db28d2f06bb0361c1b1c0da7037501a340d2438b90341024fd0d02161a022f15aecad808f3b079b2dbf114fe0a7b07932f8743ca424b90cc0be7b45d701d99dd4412590ac0c5fa02b4af4cc17b485e404b789429091a854c26ac0474856f81d800ef4079903e71591d0b8d58a2162c56a1456f81d800ef4079903e2d644ab43959c90b8c569403c701d580edc0f4f03d28dd310c304b6f259ec30482a095a451e770b5e0802892e431215a2d082a094e4e2b3beb1b8c939f177d759be1d7c0eef079781f181e8e85410312159c10b8c040142c202d7c4c7ab404039621bd80e280465625f210804f7d06b0497559a5a7b15026a7b1526608028bdf457302b9c0c48a4e20ea54e26acc2887e074f03afc0ec85662273e07558277539a824b21581ac8684ee028b15510ac8e564c449b81da10a724c9943492349d19f40cff06cf81b581b4e0dbf0a902bb2a855819480ea20769078bd39183b001de80f9d4e729cf81e92a7b055442b1f21d590a8353a6a74a854103120efad4a8c158112fe056803a801e240f020f0e078b01e0ab07c1e72b164fb2cc10433fdf0a42c58578547da100e080e05f3017d69b9d463114fe0a7b03dca3df970340f9767f10158135c2561c454b561082b0232fdac2286de4370233e80d0006e806bb83339155e15a620b24b6f0f59040042b022f79097c097e04bf813000acc0acf2ae7a15c00ae2057203b001de00ef407c503e701010101e05f203c425571200a8d2f467d033fc0d0a068d06af81b000d8a06de037101ab80ca405422af414cb03d2413b8abbc518c47cbb4e280b189055482c82f589cdc2cea0ca4054228c634e280b188c7642e302e3811ce4b98272ea1ee50c5204c903204d11849721981aad684ee2ad915659151e054903bb055710d2c8d2f434cb3f0819f40cff034103d5d0dbc0daf06eb85480967c16f35f6303e3d18bc07b2445db4ed849721981175c05d9077d855710d2c8d2f434cb3f0819f40cff034103d7d0dbc0daf06eb85480967c0c765f6301f490c4a07b545af0229c168e9e22460704014497355c42ab886964697a1a659f840cfa067f81a080dbc0daf06eb85480967c16f3463b2fb1818bc06252aba21108110c088703aca3abd27968dfa46fda1bc00de40e360717967fa653955200ba2fc7a08cc0e9f03b4219480a840b16a3195565423303a7c0eec0efb15e1076d8aae355611d7c0eef07a3a3c3d0a80555c430c548ea59f055601f1ec0601eaf555443b303bf89cf83d3e162c55474200a24b90ca4054229d095380aa90cb3e430c1347e8fb42e79f4b41d440ed22bc21e0d040142b022f7d15be0ae6057381d840ef20ef603e303e7caa46897f99db223a03121313945928729472ba1cb10de006f4037b03a3c0e0a0746038a04774092a8cbe44f7a11b018f69036a9e285c62a7b213b8aa3855182a8d87cc82e54c9a82d813269aa2815820ac0d4f805af93269091443045f0a214e47b1886180a90230e871720cff067d016491b5c86d95459234bc1aec0692033f01a0814fe0a7b2678235980d0207ba47bfa58691b9418788528d83aa9e8848a99db0789618221861babc1948a9be84ee2a7610c12676c18609cf88f9f6f7f040144972209c0884088602540abc00b9846814ae90ba799d954b5430c152d9a1561520461b030e80dac8daf512aa33e819fe0bc7035401ae40da40d2f06a701ba80bdc8b9e25a001768a98c3d5da9770401449721581082a094e03b4ac3090a84224f6671a29ba588c100517bed4b745734caf9dd4539c858b54b2858b10c10a95c075603d281db81e9f4e46125caf7a69c99529d0944075145d3c538aa5223bd8a93a1e26125cd49f425081da5174f144ea93a0f179627092e45d394e65128f14a6125c84a9075f03bbc0f8c09462a4683d1da1560f0f45d3c49985d3c33d827701504162c06242a272122886088b9e2a2f83e3d092c8560465fa98f10e52872c668c81bc00dec07b246ef839d80e284da103dc298ec529607be47aba15588bf68a96035ca1af119f406821c5c81a580daa093f45eda17b90bc8161142ed019b9ec4d3524867c87294396334640de006f603d92377c1cec0714022f0a52c9b340f5742f722ee9e4ac3c3d174e543e02c211814a81a4c4e45efa160015fe05fc4587032780b2ad4304378542c85efb1814a8428580057f817f1161c0c9e2a1821bc0a85833c95ed6a16e91c5438181d0e049545bb8cbb8200a2f7d1bbe0e760417217f1090a04e6064f0ebb10b4a614e8c0a541a262721cb17b4a06f6038a09ee8200a2f7d161e0b0e02fe2269c0c8c082e621d8377d092886f002e095de83962f6940dec071409ed040145efa1314098c075403b603cbc1e7653e069f830c110c3004f54388a389d0de006f4074781d180a8211dd05cf05f3d197ca8780cc1078242a0013d10e228e264713a1bc01bce06f4070701bf80e0a0b5f05cf9060831202e9e18d41e39a15607824329015089312861805d3a8b38200a158117be8514028a81458a78a84c50263026380ea8076c079783cec0f22878e478fb324c0a8213d26f854f0a0b602a52164f092e433034e88a7588a8e02a483bbc1e8e8f5743d921504080286240bc6ae7bc312288b60388a1bc01bbe082e426811fea9d2a15040c484e7c476fa1dc52f8a4f2e0edc0f4fa7370827264607568234811a80edc8ba71f658491a73e02c580ca54e465ef4d39305cf1347880e8859896c5514c0b2f4117a8fb2299c15ac056c053f8150814f74a0a0c3118ee0800856045ef22058098204c204c30261c09880ea703b503b5c0f2c079803ce0201c101c0be602fa94dcd0a2c4e7c0f1b533242e3139f00f1a8560432914d5c0f0285c802e5014e4a204d1f6430c029fc14f638b903c923c9d9c768cfa06a30357c0dc43801424601479309819020914054228bea12590ac08cbf45c7018789730079245370277d1a8c8d474352233e80cfc0cff034b01ba00d1c06b00367037181b4e0dbf063b218e9a66a892f054b8be541474866c9cb90496449fa239d7e554a600f1a8541299594c980f0285d09bb70560428a014540f20ccd21e3d0560422f14c7d14de053603c933398793d4b3c0b9a18d2298094c606cca530e0f2506181e4b338e4197e8bdb42f7219d43c664cea66f3cdea82b02f4484e2818da0cbc03c791e4e997e271da1e4119f40556035cc5fb824b21581197e892f04ab14bb40f24846e054b814711abe86b0467d019f80d740da602b4a2f6d0bdc8cee2ce5092e5b32a323c3152cba0073b21cf11cf498a843780379c0de80cf702a901bf01bf40e3e039301c200e3c0ade42552146409780a4751810119108c288f705af04549054883dc9a1a52a8430c14ae90da48da646d3a33e80cfc0cff0687835580d640d86037401a180d5206c603423ab682b0259312b50193f067d01e690d0a06a8087122d789b8a35fc159f0d7a46bfc0f1e43c922a59121432fd5ee4063a463b34a789c3a20ac45eda19d49c0737aa9bde32fe16ac0b5703cd2ad240a8336fa0ac084ee028b14a4516ac0b5720e5079a82b034a100f02d2884533814d414dc0f2765960792a85c230ec0a84061ea3ed0560429cd0ba82b0349d81e2c0f064c4783c380ed0078803a80145808bc50b99613049642b0232fda4d2526142ea817581d8e0efa03e683e9c1e9c85169d3d0560475d01dd41f0e07ca07a3214589e5c61720ac0d256476701ea10a2c0b9e292c942e56dfc2d5816ae35fa1f4d0400424b21581a4768409043f811040eaa875a428b02e78a48e8b5605ab8d7e83b15490c1d5cb38d291f876282b022a5809924fdc13f5523d430c4651a6f492dbc75741581a4688514028b01e81173c0b5f6693045e0200348690814076d43b9332651dce8b9e0349234991a4e8cfa033f033fc0d4c06d6037401aa41aec4b110a9003b79671a0ef745abcb76a90c01e928fe5482ca1568b9ea41b06d646d7a33e819fe06a8035c835380dd52c4695ee86187c4f07b945cf148089c0805b202b022d7c700ecb6fa3ff0b5605ab8d7e87cbc1eb1152c04c9a08d05d128fc93f8a120c2d5c7c4ebe7c0f4d4ec428c601e900f1a075503b683d180f500b9e02b0347a912ff464e0ac0d18f28c921450967a87a059c681005125c866068dda41bd1cec8e77439e239ed0de006f206f381bd81bf4070a039301c340e100749037a84774a38a082e445b05f0009548abb048702b796c4a6932125c866042280118508b81e42025523359154c047a3f97040145efa65e08d024d071b069468908180b0f045b0a4e108c28aff0229017f140f45181427402aec121c4e4d5d76216e80de00e876229040145efa20b90b00045002ca21185161c045c02fe346056874847a0378037ba1add3fe878353fe81e0ccfe286090b5605ab8d7e83d3415810a2c517d47671461116ac0b5720e50fa685cf146009fc4b6fe8c8024ba0ac0897f27fd078c82b033d74a1e0511b28b4a25fca2eacffb1e1d05d128b933fe83a8545c168801e22a2d8d1570aae2f99259f4fc797d2cd15f1dbd0400424b34504a29451564205024ec1dbc8b9e28af0ce3477bc1660a29a4b7625cab12740ed0843c37874ffa0ed1515468a90eaea8a8a1eb1173d2dbe9ee0d0ab6182217180c309c569cc4ce6b2a410eba03ba83e1c30b886b9467d0f6301e1c8b9f68810560429c814d414dc4f6927ba13db4a26e8f0e68840f6fa895a186020de8e76439e239ed0de00de7037b038180e1006f59ecd511c022f13a101e0e8b9e25a9a30d81874152059c681b591b5e878a467d033fe6294171a1a2410010ac08bde440b01308130c04c403a901da80f2a0807040702f98a1f25107429c829b80f02879245d3cfd2a86ca1228a204861802e8c344824b2d6c113bed0b84246035191a8e86a442e450c982b0225fc09800acf0aae21a5919f40d0606a3184782002158117bc89f7285ba205809840986026201d480ed4079505f31436912fc04c002b3055710d2c8cfa034281aa1121543609ff61e06092c85604245014e4173c50bb21a2218606b6089df685c212301a8c8d474352233e80cfc0cff20b881a580dd006b00367037181b4e0dbf049fa31d95f9418ea0b9050b8430c380897b909df82b033e009ffc848a04bf942b11d74077507c3861712a50f632173d42aa8d110c120800d0a5420513f24a0c53f5e08008496684d2102410fe0440022093d540eb0c3445bd5106f824b21581a0cc158527e113f707b18be146182233e819fe06182344230d818741520434281a340d240d46035a81ae40d9a06de0344834ec1a9c06ea06ef017201b5c86d95c5c819f80d04093f435081b940d024fe10b0d141ac0ad2c5fa02ac0f90109f33ca20ac0854e11c0874550bc82f6a17bc85f2282701ee58688906f473b239e90de006f40387038f81d0e071e06478c451080298a84328015480a320a464523a108884c41581152c04c927f110d1120de85b2281b01581197ebc96680aa1b490da886d5467d01a000d0406e8037001af018ec85694314b5c482b03407519f40696035301ab40dd0501e46df236fd0dc0867e067f81a000d5206b006e301a901aee04f242b4a12302a9e8629477110599d8b0d4606af81b780dc404f2463b212300c5331660ac08cbf57b90f2590bdc8bdb44efa833072468675067d033390d5006b9036681b781bac8569463b21a000a1020d006a79521a7e013fe50f108ba70f1a463da7e113f249fb84ff243b4288e09fa53f5e9fd20b9e27f6a1d419fa41d6a2ab84fe20b2e93f619afc1581152c04c927f005570173c4fda430c43448b0615a382002125910fe044113f506a867e386a98b2e8cadd2c19347a0800849642b02233808d12e6a45b6aebf0837a39d90e7886f006f3838180e108a261abe86b0467d019f80dac06e806df157e8697af98caac41001092c8560465fa2a1c0a8a0546075d01dd41f0e049a078722e9c9f2884c0175e853c91ede8c16026493e852a4086d6467d01a140d500d5f04fda27e98c14862a22ff0bde66f5845391f1c8c4f02d81129017de8495436b211b019f40d5f8c15185c435ca1ae91aee8cfa033f01a000dac06a90370054806ea0cc77031d241649cda0f8e48f6a16c067124f360ac08acf029c814d414dc4f6927b693dd09ee08f7b47873031c7b7c88e40ea08eb75764075aa589a1860173d0d120ed087724773a88e176441e210f72c0c71efd4f5827b012c4d0f1087b945d3ce5483b421dc94471395216ac0b5702d693cbd83961d8a44720750672a075a82b0232fd9e9286d646d7236bd19f4067e067f81aa01aae06ea9cf10560465fa54809e74856102ac93cf10c520c4f0667274550dd293089cb109fe48a64efb85ef3394817dece56435421aa519f4067e037401ae81b7d3c1a9e3d3c920d728d76467d033fc0dac15209ca70629111da27f9099411360ba339da0c6009ba25a6850c82e89341cae2c186020de8e76473ba1cf11cf686f003790379c0dec0dfa03a701c200e9206f508ee93c31567c1e6a9d624ec527842acf87c753c01567c3bde0ac08bde465fa15a59ca4054e96474efe159f078a82b0225fc0a733be2965618e20ac08aae957342d62779a17180b9005848cc54e53467f834bc1aec0da706df81ba89dd42b3e0f5d4ed26767a1581923a4ee302b4a155676dc12590ac08cbf42a701534199c893f42f2466e824b21581197e855802ac824fd199c85de27274b1aa768118243e053b388c13060a092c8560465fb24748cf6855602a7015342c1b193a567c3e5e092c8560465fa17540bac0ec7077d03cdc0f9a0fa707a7214589d52906f473b21bc00e524eb0078b22e9cd424158112fe4eab1ec624d50855c2d5c9b8e1f460ac0ce8d274422d5816ae07d1674d83c5912fe4e9e42e34e76a739217b12a28548208028ba727303397d671244a425a6222980e528494423a811890de0042d313d0560429c829b81e2cb5c61eef05606741a25fc1e2c8ba78c7b10ab4369233e87b184b121e2d0560454b48888277015040c483beb9a3f172223040ccea683bdad85efa18d889dc17f20ac0897f2729a54242f645c10200416b5aecd2cc45f7c1b591b5e86d9467d033fc0d04068a069781a04fc84d6bd8528583288920595482bcdbc8fc487ac865fa33390cec06753daf063004dd0a1684cb0313c27f429f9144c33f9aed426e80c601505963f08bb946d0bc70bd90bdf4274010c91bec8df746f381bd00e380e6f0513a309c2e241581159e056826fc955c873b21bc00e53371e0d2c06b2334306d246d32369d0da886d5467d019f819fe068003410343c0d2c0d560359036181b7406e4037401a180d5206b0036301b700d080d2706e701b82702d1a566e3c1b491b4c8da7436aa33e80cfc0cff03410343c0d2c0d560359036181b7406e4037401a180d5206b0036301b700d080d2706e701af1d66c186231fc1ba10dd28cfa033f01b481aae06d005eda789c98e8142a0d2c8d2f434ca33e819fe0682036f01b981b5e0dd79bb10cde10fb137a10c52453a0c54453a2e1032fe9bb8158283383c7a0ac08cbf43188ebd0199c85ee45eda1ba52d0e867e02ac4c74854b13bc8d42062a42d5b185a17bc8cbf5bac243200caccdcd06672192419cc0bef4300063885ef232fd0c7c066c05f7a183831c42bec0b987b9a0e228e2643780379c1bbe0e0e037f46098200b36c85efc2f7d0b0a058602fe336d82a0639da08028bdf457f015f88cb4acf86bf82bc626d5a27b915fc057e25f1040145efaacf86bf82bc604f7b1a54164e858502c316938394a1cb10de006f606ef839d80e28d7fa08008496465fa1b491b4c8da7436a3046419f4067e067f81a000cf80d0f034b01a700d4006b206c301b580dd00ddb034301a380d8c0dda069381b809ada081766aa83339759e3dbb0200212590ac0893f42ad023ec12ec84260457073fd14de86f20800849645ef232fd9ab00cce5d678e2e4127ecd1205f7a2fec17fc0639431882cb885680b3b5b08820dc784e1242177406280597185782b022f791774062811e382fbd17fc05fe0b89a2cf9969c0a9e089920a905db064fd0da48da6608c833e80cfc069606c30363c0dac06e806ed81a180d8c06ca06ed134d108e005792bb7049645ef232fd9a500cce5d678e2e4127ecd1205f7a2fec17fd314e0ac08bde431408f1c17deccb045ff02a780a9c667e173d3422125ccb53627e2128012ad16f20e52872c437801bd81bbe0e76038a197ea687056082b0228f97ee428fe0ab489220d7286bc467d01a080daa59326c1b34020e528e57437801bd01d1e074608eec66f8200a2f7d8c5c1978267ca27b90b00de9e08028bdf6317065e013de89ee549c22c3808625a4e092c8ebf03bc893f877b4ce483ab302303a8c32fd177c8cce4d7106cd8647817365d0532d83c4c1005125c88d703b4a17405e1e1dd20a83334a08028bdf426281318131c075403b603cec1e3ecc940f2319fe9999040145efa1314098c098e996908bb04972d7a46bd4046142552114015764cbf4388a88810de00634814904014c48a62a50c400c46073dae6b90dec09c6455d076107cfcc6f879d83c7d1e6ccc9b0f230bb7445f040145efa2b9c0ae8057503b083e7c98a01e260ac0897f0aae21da51a5e869942a1033fc0d040daf06eb8d3ae04fc22ee359531bc3c4c1001092c88ce0467824783b4413d10e228712437801bc891808e2f055332228200a24b908840886044383abd0eb2846146fd237ed0de006f2071b039d81c5e10fb0be2a2b580ad8051044f30502820021068083027ea1aae06d006dd8872c0a1218ca0802856045efa2b7c15cc0ae702ba015d41d7e077903cc131410a280515028b03d9d0f5a87a542a00173898b04454989d0640147f08ee024aa1c111bce06fe6bd50b2e0b3906d20697cb4082a101742626c18902ca4198198768b5605ab81f31164cc52b4394a1ca9114c06f0037901cd81d1e0e5f25d5833590bc4168a986c8618527108fa0324026d8296530100f98cc244aae25bcd0d2c8d2f434ca556018bc0cfa067f81a080f5a86de06d78375c981231da982a066065db238391c1e8709437801bc80dec0e66073701d2897560cd64322476c836921b512ba20cfa034001eb50dac06e80370031d90c748c5e1a7583d9d11760b5e2341494c82cc0fb14967c0560465fa1981976c8e0e4707a1c250de006f2037b038181ccc0739073701d28092884955a82823e808f208ee07bfa1ee90a684bc225ec219c8155e0cd64322016f10bb40bda433a818e90dbc86e0467d01a002c228d7733b7056045ef232fd199c9ab8037421ba519f4067e036f035980da00c76431d2313817de8c1f0307014b13c4e0aae0b438bda82b0232fd0bd00661066b818a01774054c05e3031d930d48c7b0b79066065d0a38191c0e86f0037901cd81d1e0e6725d4833590bcc064d0b85092e4322016f10bb405e105ed212a9178f119a214e24ba0ca027144c54a62a11cec8cf762110772454b460a823c8323c33c4d4469726848a96c74b536182211981d3e0ed603bb01de41df64b7743150100516be43444837a39d91cf686f0037b037e80e5206f502c202c990aec058021b8220b9088b0cd696de3b7a0d248d27467d033fc0dac06e806dfc28b85af90d1120de8e76439e239ed0de00de7037b037e80e1006f585ad4b5602d9024b996b28466076b01dd80ef20efb02a1449da29c22518128f14c2125c8e9f0251453883a881da00ed2078203c4c5ee9ef70560a2f004f18200a12552ca08e064382a2bf80de006f406ef8395c105c85860b2b05ee5af10bdba59d155c82b0214540a2c3cfe0d2c8d2f434ca33e819fe0682036f036bc1baf24fa132c0c4f04efa18e10a0c27ee174c678a17bc863002840283817de899604fda4f904efc333917de86310627863882b0235180d7206de249509df83302335c0c520cd6431c2193818bc19ea173d1796174ed1020ac08cbf426491f688bf684f905578e73066742b580ad80a7f053d8150895ee0789257d9072c3c54100517be850442812315e4c8c2d5c95f005d18bad45f36c1d430445ab02d5c950ccaf007bf92bb43e052ba40f740f766544827d909f4cabe46074a4c256f013e90e2a86f006fd12b7c204813cb24d907ae89e5c9bd8200a2f7d13ee4ab9425a92b0115cc0574020902fd80f9888a70232a24b90cc08dfa46fda1bc00de40e0e038a83a3c1cbe04aa44fb21689117605e20eefa18d066b52aec08ca8dfa4378039da2f245c7d08a0cf82092c8560449fa11b8152e4aa5254aa265c0998147d0278a4f251a8c8d474557833e80cfc16720343034d9884c1581197e961a421d019f119fc8cfa067f81a140d3406b90375011380960856942ef460b82b0213c91a8e86a44352a19f819fe06800358035d80d28240f0a3907154378037e881252820946689f705efb29f994c207ba253d8f7685efa3dfc0f8088a7249e324680a0886250607024b917beaa2319f20acf86714c94c4255241bc0bf885c606fd222e80b0a35ef437802c9d18bc0731059f85a88200a2f7d54464a59457302b9c164c8cb6164f092e59f2012a9096a08ba2522011911bf486f006ef8387c1cec0b9e942906964697a33e819fe0d46067f060852c34cdb6092c856044db919ed152e054c049fa83c91a5e8cfa067f8351819fc161a09e3051045132319c2764100517beca0d6515a2b9815ce2a2305cf0b26a51302e78941cc9f11afd07aea51001eb954462b3e1afe02e799c1415810a9a467b05cf0a88c942e86f006fd040920c14377c1c3e0e7619ff2ce080b0a058603da213b247c4d7e87bb43dfc0f80aa23159f041bcae2c24b90940095602e6926e8931c49ff07bf8d7e83e05275808ca8dfa437f21bc01bce0ddf073b0395893e4c9f103d68ce083d741eea4ebc10010ac08a96026491f6893c2498c635c235191a8ec9c9467d019f81a1e068608c504588b0d210e80cf88cfe467d033fc0d0a06a806a701134a90cce087bb41005114c089f03d723dd90f9847da03da222ec2796b40546fd21618b18c12591a8c86a5467d01a000d2c069c034a024fd9328847e02f5091f83d6a1ee98fb43d9e934e49b1229d011910f5c87c047bb222ec8fb41ed217be8dfb437f21bc81bce0e1e072b026bd0c4406090b2d04520200a2f7d08ca8dfa46fda1bf90de006f206f3839d81c3c0e2f072b05419181c04d9440f0211cf93c1581155c047e12ed04d942fe2211dafdc11482348119609e284f24264b31a8200a2f7d082c04c5026302638131e0ed6079701e641e740f3e0208817e817ee0b9e24500158192ce8a67029c829b80a6a0782479321e51914248ad245621bc01c0c0e87024a28ab6494424b908bc492303c1215089296495842500255892720f1f62de22d5c1e6cb6168a75495163f6114e116be0b5715118827879b43c7d88ba494c079b22d5d95cc2d789e7455710d2c8d2f434ca33e819fe0682036f036bc1bae493b078fadc1516ae46892de7491a8f9510591b7e0f36833021148922a8aa6056b814091c5c8e2f437801bc81d1e0744065f219790cf05d420ad2854e9187092e4330319f4120c66ae136f22fa0ac0897f218222d5c1e6cc9116df905c81afb9232a47cc24b91c5cb10c4378022e8ca142a9864448e2e4e348e2f849722b580ad80a7f053d83c990f28c6c1078fa229c0a048e2e4717a1c69621886f0037901bd811740e0e06fd81ca80e603365095548dc91ef37a991810400647885868304284f142651a1e82b022f79197e867c467f21a0519f40cff034101ae40dd806ea036c815a50ab20cce45db818a40c7086704318186182b022f79197e854e24618277d304289ba067f21a0519fe0682037501b64199c8bef43188313daf7c35190d4a8cfa0340019f00d2c06946be10996027e0559431c424b91c1c477e0d2c8d2e4697a33e80cfc0cff06a30359819fc06ae05170100109e299e60294a7870109d11320ad522a2125c8e0e0391114b4255424b90ab831664255219141c1ca0a1148d047687bd05b202b02117890ec897f02b302b3c2ab88782434b234bd0d308542067d033fc0d000d4603540357c19fc06ae06a7921f190e0840042648277d337e04f2440ba10640830460a44fd228bd136e13e61e3eb2b945ab83cd915f6058454a9056063e981e090a84486e453703c99191f20a60ac08bde642283c7d65728b5605ab83cd9279ec7d94453837e92348854a02b501540154c06f0045d03c993fea072223590281d8a5a0791431281e510aac09b702b4a1ae51aee9531467d01a00099806d6037002fbd0c6018e213ee47ec241f83cd916ae45398a7105b02413215a890608c8f032211fa88e668dfb437f21bc81bce07240382056f82aa4158190520f266410b1af90aac35010f290479024aa62042925201d0aaa482107932323e3f7410010ac08cbf426482a580ad286b9435d235d919f4067e067f819f00d5206b006e301a9009e499bf040ba106408300a3f44ffa19b0189e19029008471923fc8794832d02b790e4c8e4f439421bc01bce06f4070701c101bfc41828fdc0f2663ed01e458fe634f58e670658056f21c990de00e368ecb0a46423c988282d605975b07424b9191e0cae079331f680f2885304391239190de006f207030383c09288495448310a4a3558560878facae5114e0b560281315b0ffac158109144304429c82d5816ae0f36457d91b6a3e4c229c28151c541e3ec7644378038381c6c0722039281d081d1e11dd23b591e080f28c7b3056f31b041c9c8f2643790323c1c7e291a0ac0866042aa91e9c8f168c8f032203c9919ac8a9602af119ec3c8c15810cc08678066b22efc0b084790445d8451d0a2488a6062f0c9411bf686f2071f8397c8e6405a442b4a18941aee92f40c71092e431b02afd0c6a04a0518334f5065d21d110e8a86f206f3838fc1c9e47328e87092e42b0219818e32855c055d012a919ac85e003220194069ea0cba43a221d1569fc06f206f383c991c7e0e4f054b474385df85bc82a5015a88eca0791633d919903ca422ec288419811bf40e3e072381c981cbc0740074391cc88e86856d02b511d280f28c67b236081e451e4c88bb02882323c0aa40e37465d21bc80e905f828e8e08c7445d472e84530627d191e06440aa9056053eb83c9909924733633d81e518e30855502b4a1ae51aec8cfa067f819f00d4860868c0c1e460ac0854a054b09f5c793424b90c6c06502390119918e328e4642b681bc819748e0f0322012a90c5d1c6a0c6c0ad7065d219100c5c316642f005a48b97c664856f25cbc0cb014c2125c8660445391bed0de00dfa07170231d64a00502445d01e450a94056a055382a988cf604aa43ca2383d0e1286f2037b039180e94148d0a610701070701c880e6c0e8f08ee824b90b0846e94250022e833021147188601e510f22850242a5467b8497212a9154c05024717a1c650de406f4072701d3015bcc29c42f3019341574ca4215ac056c053f829ec0cb20f2643ca216108d820f1f4453814091c5c8719588621bc00de808ba038081cd81d1e074c024490a710bcc17160ac08a96233d81e4511760510471b21bc01bf5181a0ac084c9054b013c91a8c95251a8f092e445388c0d1bf491a44378012808a3c1558136e54d60ac085420c4703c998634078e428b0548114dc06d646d7a33e819fe06a8035c81b781a9c4692079b282791cac8de7037f466382b0216603f940f1f431502a580c7298854aae85699f668c7682b0254810a723783436ca51d8b0d512fc2d4437e9231919e20b58087a6d730cf60327065e82b0226dc0aac4f2617be8dfa437f237fd0de00de7037b03a3c0e8a68b28c7c32fa092c85606329a15640ab0093f4697ab04119fe0cfe2c3506500a61453a54473404232f8f7b5f3dc100520de8e76473da1bc00dec0729037a82c9915f60580076333d9a322ad776327421f81d4c0ebf8689464b06cf0369db0041581197e8d7606d3815a519be17b20ac08cbf435c81b340da48cf2335212aa0b990d120c88f76e17bea2a50cc1061e03d2215048c5a463423148f4483d6415810a28051507b321eb1312285cd31b5056044bf81e21174c7d460ac085cd0b568636832f0197e07b328ba40f72a7141bb083df91f2e85560315117ed75fe86ba45dd17038200aaff07d748495424a23839090a06f0041721c44084427be155e333a09921472561c10060c52054e13fd0b5e27950401473b239ed0de006f6070301bd4092a8494423c19b88c6e0560824b21581197e84ba02ad02f691774333a19fc86815024033fc0d050a36125c8b1622f411795128e45291e2f092e44a3114a4787d115a2f142d7c20dee01e8bbe381a0f153b79080105981f6282d7c8ad6c5d922e48f07824b316d9125f0d6a14ce0a7b02a0829fc0f0c8f0643c2ad6c18b860f075f8f2ce3416be380742c2018888826b40402280465a1cc90d3d0f1489b702d80ce24446e1e122ba2165d212f915a80a8405b28b6b455e0ac1457342cc018a820b286de46df233e80cfc0d86036302cb88b2888ee024aa38190e08870543780379c0de80ddf039681cc41cec06fe072b91608872e90fb2128a158114dc0535636143974477012551c0c8e07438221c150de006f206f381bd01bbe0e7606f781bf81cae4582087dc57e8200a2f7d15cc0ae7663742514200210056b60b611040bb10cd084a04c804172227ca86d15b40f9808ee024aa2d7c87810f1e114c08ee37f705988a61040145efa1314098c098e04c7817e80a84056062a0b155c1e6c862a082ca2ed87daa86de46df311945ed416c0114c455003c72119509e897e10dfd092e42b02119537f68dfa46ff26958096406f0037a03c991d1e0728054b029b8bdfc23b8092a870446f381bf88a720f3642d834ff82cc43e6a294a1d500ed80f2f079d914bc1e6c85b22216443482d802bee2964241852fc15080b084454164d040144973144d104e044204430111016be046246fd21bf90de00de70398839d81cac263d45efa1610164c85a8430291488200a24b989f884150234811a8094c094e0249238190e0a86f0037a039d81cae2cdb21e6c34385efab63c23ba0595482b87d3432f424b90cc0c49945d702ebc0bb005d907cf8333c0cd244d403e9216c00a8513aa1cec86f0072f01d01eccc2f7d0c6c0afb2025a11e089b044dc437801ca41cbc074002cb216850c0818ba08028ddf039b0579c41744f3d114e0dfb4bc105a28200a2d7c895e8a6702a0029f814f40f4f43de21f096b60c39907afa161088f644be625d820b9116e0b4f423224728398c100540be16320b2b0bdf431b0377d0de286f00379037e80e640e8609e582d390c2418d60802c4a54837ab63d1cec8e7b423c01bc00dec106c455d432608030e064382a1bc00de80ddf073b0395d9c14ce313bb8be993ea308b7169f447943e30150816be448b024a238190e0a86f0037a0377c1cec0e570837b811824281612244441bc82bc1005890086f006ef820b908f005800ef984958200a1ca4877805954a7a882e82280160222ac1005125c8bdf622b22b9815ce057505af82c990e528e5643780379c1c1c0736037f011910954897a04838b86867d019f82c228d860363037680a9c0b2e3071092e46fd21bf90de00de7070701c10b35c1612226cfa60232c24b90e528e57437801bd01c1c07052cd7054268e70400440ba461443dc24b90e528e56472ba59a10de00de7037a0594c1c1c06fe0382811892b9212aa08028e064382a1bc00de80ddf072b977482cc4397820021b791b7e8cfa067f819f00d48804e08028bdf61fe81e240ed2078205af8161088348605059321ca51cacaa2343780379c1bbe06fe663f441342c002c991cacaa2346f38227c8c4c100517beb3e0220521bc01bbe072d0398839da1d4424b91bf40729023221195164c88ba0222815d80954c3704229018a8783c100517bec3dd21e6a1314098c098e04c781db00bf40b5f02c210f98874886f0070301c440a840495423c83c9987be04f40f1d08ee21ef03c9987be078e42a0040c024ad0e15ad8429f99064100517be8ae60573815d01dec0b5f059321ca51cae86f0037a0a9590e0a08ee02a104958200a24b9876e8469023505400249410051c0c870443780379c1bbe06fe67b30b5f02c2016000a8477d208028dfa03948119508422c9a87440b5f02c20150808028bdf4d4626a103be88e06457f81bc01bbe072d0398820b9165e08b708a4157b839682cbd52b50e7816be058402c02a33844f90e690de40e7720df0dfb2deb434f426f4352a1980100517bec3784262826380ea8076c0797817e80f04878e5ad830e141e4c8a7e023c8b05024ac10010ac08a6e21bcac6a82cba062a0264866fc102e8836020c4370901b0f1f8200a24b986e28442044302d7c6c2c118a867b0db618ec9fcf4b5d86dea1b581e261854100517bec34321a222b9815ce057502ca22d7c0e5486f20733824b92110aa23425895108228343b824b2556020b2862a049fa1b7917760897559731aa0264866fe1a6cc6a80992277e08008560482ca18a809920a960a39a36f90830543e7b6410060802892e4234811a85828124a16bef6b61dde07c60787a2d7c7b5a872943780377e19a422dc2314100540be082e42a110968200a13b886468ebe077783cbc0f8c0f0f42a002d7c40be10960b193dad8200a2f7d862084c503aa01db00f04854005af827bd0e228e264713a1bc01bce06f4070701bf80e0a41820802892e61842221816be361608c9040143b4bdb282a08dd5c6f3aac143041048a2120a17180b940b9602e410abd09dc3beb2169a16607d8a42f5479781891ea8415810cc08541210d10b5d1dde07c6033501890704887294396298ec0de006f603df2377c0e5a0e76038a0a52c165e197e07abaa4b10f648bc702ab02f691774f2620c48a2ce125c8465556516eba15f815040c4837191bab903b11dde42be5121a1ca50e5886f0037b0377c1cec07140cbf01ec92ad8990977a106247bb50ebe077783cbc0f8c0f8f47aba15040c483cfe460d0584855d0cbf4b088333919cc0c5f3035428885133479545ba15b815ac056c0394a1ca91cae86f0037901bd01cec0e8f03a683a580e8c429c42f342998330233590c88c5d217be864d033d232dd18cc5d360cf88cfe4340a33e819fe0682036f01ba80db20c765f66863aa0b8c27582b02f6310a723e145e53233e819fe0681435c81b480dbc0d2f036881ba80d040c76431d21b647d9a7b1e092c856047a383d3c0eac07a503b701e3884849558049fa12d484ba28b34533829fc14f607a143d122a58155c0569435ca573c6bbc24b920de8e76439e239ed0de00de7037b037e80e1006f5212204aa8200a2cb816be05840593215d815f6058003d3220b90c5408b71aff9fcf8200a2d7d98fcf279ba6432fd5ee442145f628fb5443ec05ee45eda2eec178e3f39063b218e920b20c4e033a817342aca0cce4b43a1ba9096a0cff067f10878794c410b03ab01e940edc078e03d023cfd77d60b5f685104ee1df5908648430aaf06e332af17a8b3caa02a08f5011e5ea2ce839295d102f722f6d0bb4165d20e79074083b084ee20f6018907aba3beb2101a3cbc0f8d07ae08028bdf60fb107ad15cc0ae703e622d78164e8e565511a379c114c462608028bdf4262813181e6c84f545af01c510dec072c2b8d41ad125d3beb15e1215040c483be142b021ca50e58a63b037801bd80f7c8ddf073b01c500a6c197e10660f2543d950630833a0f4703d323d3c0eac076e03c741cb8b02a09d95cf08c105cd6c12081fb05b01f3e3807a0e09070883180756079fa1db80f1d062a09dd06ee08028bdf4573015d00f98c19e0f5b41b90757c1aa8200a2f7d835e84c5026303cd90c480541027b2a944713424b9834884a604a70abc607643d7c1eae0edf03d723c7c5692de4608028bdf60ce22b980ae807cc4453c08ea0c607a58200a24b983148442044303a9c1d8cc18d60c9106303ab416c0118c86fe46f383958ae3502943a8cf2992c61050a17bcc0e02075904590be041115f69816ca0c0c4f2c3da504d082f08f8f4453905ec82843d1e0a8206240bb016f5849721981828684ee20b6a2eb84818eea2092c892f04ab0ace1c5cd05ac82c018ea0dbc86e04b80a33e80d0005cd036a0189017b6b6fe4533b923824b231d90c4c415443692ebd019f406960312017346e24b8b96c250cbf42f722f6d77ac867511d6a1ba50dd48dd7433f033fc0d040dbb067f01a640c6486247a21413542b02f6310a723e14467d033fc0d7206d2036f01ba80bdc863a5ea61ec49af287a6865fb0481573c867c467da33f90d02b98a467d019f819fe0682036901b781b7606ea036c82f6d18ecb4eb3bdf2dcf17b2817b917b6ae6b5adf257586dfc1b49337ceba680dd0236820e4109467d019f0821e078a42e8b38d9e5301e9916bc0b9e67150f0f5e530f47836901b7a080c13b881e48f8f42a08229c33fd040281e217ba16bc35e90b9208c6820021b791b7e96e9467d033fc08040876036b01b0421f0e47a77d703b6197e8c76431d219ba06a418900ba2f7b608008bde4261026180f2c079c03c0a1e695656078d54f0c0d5820022f79091440a54261026180f2c079c03cd302a057ff033e6bd2438a3e988cbf4330819d43c7a2f6e0ac0878d44efa29b80a6a07924793a154206342e9d76441981114e40b30871237e91bf68dfe437801bc80de807150747838bc0e5009f608ee8141115bc862c578f0ab702e808a5823ba0ade43932393d0de00de706ef83839a704299c0a8009df0f1b05ce812d040146ef838d8105c89c6144f04014497211a408d4077c476fa1dc546069bf80923040144973020480e88442022203b1915f605b080a94067092d100d46fd21bf91bfe86f006f381bd81cec0e8f03a2862a4faac1005125c8414020a811a408d404a604a701508124e8e064378039d8f98d01b080ba8f3b07cf83d7d671a1f4a415240680c750f2f03e303e3d671a3d5e7da2fd9e7ffec0204497825780bbc40062007c02284538d7a416bc119608028bdf6024a2b980ae807cc43d6a229c16bc046546fda1bc81cbe0b4642d1218940bb4170118ed049557038b7a8200a2f7d688084c50263026381e6c8f1f42a1024b9114e402c427a21c450e248e264713a1bc00de40de7037a038381c5e06fe038285d3d0a04849444bb9e5182b021e39804a1f89453706fed08f23c9a41520c7643129f188b062f295fdac1259197ebbd64330819b818ec8dbe437021b852e50867e034001a080d0c06d403460afa5fc441a291a2e868c467d01a000d0406e8036a01b856f5c343d0d108cfa033f01b480dbc06e95bd70bde465fa17b92e0206d246d32369d0da886d5463b218e919f4067e067f81a000d04067c068781a580d4006ad0359035bc0dac0dba037401a180d1c0d36069f01ac00d6c06a4035a037381a2e06bc1a758fdc47fa4a2180f1da33390c000ce6194d0400424b2158117bc8cbf5fd1078ed199c85f00301018000cea0ce6033b088947f62892f1fdaa12b8088c0569440bafdd014eebf760517014b50854084f117f0400445f21181084c1166092c8560449fafe214462045602700fe980ad2852c1af18a9f82b0215907eeebf72147d0400424b2158117bc8cbf4330818980cd80cde03192307c0c1c222a1fc3824fd7f108456025c012d8102e85695fbba14d0145e0a3e420d22269f8d04008200212590ac0892f025821118102e84ce1fbb0fde80ad28a3f0b348ab682b0215887ee80a2e30c50400442723a282b028c250a6828be080084965fb58205d11ce89572cdb04004201020dc7e3022fa7e788496465fa2edc0bb83f4d1056233390da486d45d7a019d40cec0cfa034009ca00cf80d0f034b01a701a2e3efd449fa88c412ec84567e310400424b21ba11bae8cfa034101a140d1406d2034c82f6d418ebf28049fafbf5097204192a4d3f3a1f953efd9f953f35836f21b8119f40680414505ee4b8081b491b4c8c76467d019f80dd006ca1f89886fcf1dcfc704e5005ee45eda17702c2285b1467d01b210dbc0cff1118063a8783ace343c542edc4e5017ba117cb5e4117f0400440ba11610832083708c10400465fa2edc0bdc97010369236991b4e8c76431d233e80cfc0cff0313019b00dac0d7b036501b0443bc85b6420c8af7865fafb9119f406e81f78a2edc0bdc970106d3231d90cfc066c336f3eed437025c050d00828e17bc8c76431d282b11b4c9e3d433f018040c00baaa197e86c9036f0fb7518ec8bb703360b6f85ef21b241b6e06de063b231590c0006010b710bb61f6285ee82b0229d9f17c2e387d92beaf4d062bd685ef2812c65fc38196bceaffa171c3eb1105b3eaf9f4d0c7685ef232fd0da486d4467d01a000dac06e80370031d9409618ea58002bfe024a212550802892e4483812142d5a69d6176c170140eb0bde45eda17b9176e05dc1add2584519f406c006db81b7818ec863a462b282b10be006010374a16310cfc0d7f57d134eb0c750482298106fe48380b268aae21a591a5e8699467d033fc0d0406de06d78375c3ea28618031d231d918bc34eb1f3e01ed1117613cb46fd21bc00e5a0731059781610b754acf8837c1005125c8bdf5edd0f8487cc48ae60573815d40f98859442d801ca51cac86f006f3838380e6c06fe0232a1191114c3d9b09550d2f4e89952082b02a34c0ec40fa607cb81e680f4c8f8e077b81f440a2c3e361f13815817c721f5103c5214e47c28bd8c467f833e81a5e06ea1f202335c16be3dad4394a395d7bb606f0037a01d19714c1581197e8cce5d6787b5d2e72855a5823056044bf8afac3c54158114ce3e271f18a25fdf184f8b00a841e2a6b6cb5c3506616a28245029ec14fe07c05f128f768200a2d59ed8cf63119f406b91f0a233fc1a5e06ea1af6012590ac08cbf449fa2ab80ad2854c06672eb3cb9cc33f81b5ef62a0802892e45efa1981082a0469046b810400ef88afb131e21ca50e548e56437801bc81bce0e1f073b039f81d1e0e67037f09b810b7c8bbf066b2f76d0c8c0caf053d817f127960c6602c2813a8617c153911ec1005125cbdba1eed0f7510a82041502348235c0ef88afb131e21ca90de40e671370216f9177e06462f37040145efa1314098c0f365ea304f58200a2f7d0a82379d457302b9c103c05f903e62165154a8072943952395d0e5886f0037901bd00dec0e8f070f01d180e2811dd0b3b8cbe8497ac118200a24b9088408860763216c04c789071118d0b5f1ed6a1ca51cacb75f5447040145efa16590b2a8580057f816140b0c465a08028729472ba1bc00de80ddf038281251092a885f2891097a04bb8b86831705a1824b2158109dc05391ec6233e80d7206de02b4a31d90ab016192a41067c036b05481e5342f6d178e3d4c024b215817aba3d54477783cbc0f8c0f4747c7a173445ec85410394a1cb14c7606f0037b01ef91bbe0e76038a014d80aac294b04f7283310ad28f5744db0eb7c0d728d77449fa33e80d00096f035901b900dc0052c51e3864a8200a24b9088404440763216c015f615c54b0485a29dd4017346e3c3d4f42a0a8b383c701e9451a61e9a0ac085391bc1a83312c3494772a41186e4c79092e4253025380a820b9e5167066042e68ef590b30375702a08de750cd43824549621ca5165e86f00e5b049642b0214e42a408c3a061b01b591b5c8daf436ca33e80cfc0cff034101a340d240d46035401ad40d7206cd036f01a201a7406a1037281bb81a5e06ea0340815a5127e961a470305cd0b56bcf79e7aa17187a103ca603c701e940edc07566e9904ee1df58dc640a8237571459a3bbc1e5e0f57531ea1ca50e5886f0037b0377c1cec0714529718da0cbc294b85ef232fd17b6bacf066721ba10dd286ea46eb233e80cfc0cff034001ad40d7206c9036f0355c1acc06d0037281b201a9e063a463b213e018bc06300ab2a31380c0206001e57a13b80800849642b02179543961e2703250efac717205b11df9025bc0a12bbd642dc226d808d8047002388205d153e3c3202b4a299c430809ee438921bc81c7e3bd8449721981151c054807aba83b43dc4f2980f4c8f3f43c701e95af2c1890794c240c05cf3c9e8b0d35af865fa19f119fc8cfa067f81b780dd4ebb655e22af007a383cfd0f1c07a5687f0bbb03153b4a9c9ab91e82b02ed70776e3aff1c5c8f091176c3c85453b0883118760c371d7c255940ac23b9f723d0400424b2158117bc8cbf5e2d2584519f405cd036281b780c72956c51e385b180c6215654b43a333917fc0c3a02ac025bc0dd286ea459daefac0cfc0cff044b0dc641acc06e5067f0205d0c943c321dd50f1741e8ea2ce125cbc59425328b39d82bb4a8200212590ac08bde465fa584519f405cd034681a481abe06c5036f018e52ad8a3c70318855952d0e8cce45ff017f817fe055804b781ba50dd48b3b433f033fc112c0d660372833f80d5c081743250f0c86eaef0be0ac0853604df852c82b0228bc78503c2a45379a9f823a0f09c48f43cbd1f94f095704a1efa4e28e2e2092c8bde465faef5943e206394ab628f1c18bc06310ab2a3339186e0bfe061d017f817fe06e84374a1ba91bae8cfa033f033fc0d040685035401b240da40d66037281b200d320bdb4325016c4127e85b844b7811c008e2044d027f227fd0a0c16821dd50efac77d23be54200a24b9110c044405af81610173c57761e760f9f6f390401449721050094cee8277c08f2f03e30e14c7a3c2e7931ecef600f4287a643c701e940b60058405cf26dc9c738e13dbcecef44177c8bdb4367219f86d3477b8b08c15811e5e07c607a3a3e3d0ba205b0057d816590e52872c531d81bc00dec07be46ef839d80e28053602ab027bd13dc856955f682a583dc412590ac08cbf462785594723cbb9f42ac01564199c8dd7434101a65c1e429ec0a821e8a125c866042ec017641dfc04a40667817453b4ce3203b742f7976f03b9505eda89540da495d145f7a33e84e52ee1277221558031d2eb3cb944100117bcbb845d67a34b91a5e867e067f81a201aae0daf05f7a1835dbd4100117bc8cbf4667274550dd2860d033f01a201aae050c421308af824b22f79197e892f1db3233e80da406de05eda55b1097205e40667274550dd2860d033f0355c28642f79197e86d603740376c2c220bef466722f6d4490574617bc8cbf45cb017200bd238b91d828ed29189e062a0b9cad3bd19f406d603740376c17dea248199d0400424b21581197ebb1e467d019f00d2c069c06ab036180dc806e806ed824fd199c8631031ca33bd1b7c8dbf4b9ba19f819fe06a903630349c165c3b23425b022b8102e88961b0882ced107c041e04ffa1590246c2f7912ec850c423f0184064b4100117bc8cbf436281b782e728639463b25b180c6215654b43a333917fc06e9437522ced0cfc0cff044b034e819fc0817447d822b84bb415810ab005590b43859c919f45ce6197e86b946bba33e80d0006e8037016bd824b215816bf2badf2ab10cbf436921b5119f40680037401b807436333a08028ddf037c99c283692369d0da88cfa067f81a000cf80d27068b85815c21415810d2c8d2f467d033fc0d5006b9036901b781b5e056951d4818e5478e0a0e11231800824b21791c1e4100117bc8816026102618130e04c407538201c101c0be602fa8e73c7470bab642b02299c0a78053e0793a1e4933428a9733590560465fa198174ca8661066b8e7301e3cba98428a01e412eb617600c48a1c451c4c86f006f383a3c1c9e0cd648ee879080abc16b44be00118515bc89c60280914782b02e9f90ac40a6f029b01e491e4e855004cf824b908bc39ef0cff0e2480f208509422a822bd096a04aa42290c88913ec87154378037e8230c117874e0ba7a0b473a77863702cb874ec22320f35049645dd054750b38844c458ba23c821f0e47909209760063704f3c0f348bba0597054756c2a1132197e8cce43390e9040ac0ba5b428a014540f20ba171e3d3a48078f2e9400c72ba43031501e410f34ab3e15e30d7f0cbf41581197e8ce6033b018c40a5405695d1207908cff0e9150c62e91274863a160f21056042ac850a82b022b380ac40a6f029b01e491e4eb8920b63879082b0232fd741a0cce43390e86c0f20a9e11d0f81581197eba18078f2145420b2063a5ce5019d80a5405694793a2a58156e04e21c4807928537814d80f24b8921e4f0560428a018c431d41e4133fc18914388a3899444086f006f382b5c1d1e0e4f72970cbf43308e7301e3cb9db14f0815810c9439ef1cfd22b3814de0c7650fb01e490c4a079a42a80267d17ec32fd73d00c7650fb018940cd80cde03cd228e8114e35c70f250e2e4717a1bc00de40ddf073b01c494a5c15810a280ac603c8214a81e4e8ab702710194071201916437801c44c48c158114ec0655432b231f818f60792429f0267c192e852611e209ef830c0e70c567e1e6a0ac0851544770560465fa198419cc063a4637a145462b432fd0cc0a9e10c54a39d90e7886f006f383a1c0e9211dd1cd7a2eec177419a1066723c9d0b9a0672032819b59cd6b99188e684f4865fa2cb8732c8661031881e41117629e10c54a39d90e7886f006f3837e80e4c070803a48118523ba04451ca5816790c543c7a0ac08cbf4667218c90a2887da0ac0863a428a014540a8206200623396e824b22f79197e867c467da33f919f4067e067f81b000da40db7036f035fc1a5e06ea02f722f6d18de866e066721790127e8bbb062b217c00c022be80b190bdf426083a9c1dae079603cc01e700f208f1e42fe2d7a433fc0e76473ba1cf11cf686f003790379c0dec0726039903a180e5c0749037a84774726c079a459785be472968cfa03690e4ec5edc24b9197e8660434b01ac80dd00cce433903359154e0ade455d82adc09548f2744ab19a1849722f1c117635ea1bb004618453918b82b0218e90dbc86e04b80a33e80d00067c036a02f6d72043923429c818900f1a07a503d201735c9148331085458680f1c07a645afab1e82b02e0ed14ce0ace02b1014e414ec0a6f029b0e2d80bdc8bdb42ed02f1c7202a40c02e6818901e8e078e03d281e850f44906f4647819401cec96905c330bba2df538ea07a381e380f4a076e03ab03d3c0f4287a24200a24b90ca00b9e0bef84a5463ba0c8f14590837c19768e87437801cd97274e3991e5e0f3b05cf23f284972e38909500b9e6e33092e43302e335151c0a8f02a403bbc0f8c07be43dc21940173c0c8f11f0232ed1d0e86f006ef81c881cec2bed0a6138c81c280de7071708b9e4e29040144972105408d408d604a701dd11dcc8bdf45cf0194069cc17c70bef885402994e2dc24b4af251cec24bd61342f790da48da7436a233e819fe0680034b035580dac06c106db01b800c748639430c02fec714485f41b250c3e820022f79710a84c104c30261c1d4e0ed703cb01e600f38078d4793a1e490a140790455b813880cc0b5cd4388a38990de00de7039103a3c1c9e11dd15e2b5d48200a2f7917be8bef460b0183470da84c503aa01db01e5e0f3b03c7227bd16be0711471321bc01bce0e0e037f04f2c08c895790f23040144972e13470c2846a046b81dd1173c065002c2098f532e6171270aa0f4703d283d3c0f4287a245cf019404c7aa3f6072ba5a5d70cce1450f8c07be45cf263e9c2723e7c173c97fe6f38de760802892e441381108110c094f025401d7116be0b9e0bdd08c682002125946942375423028d1449fcb09849fcd8286df6376d1bfd0e0d1098207996fe705605c11a18600c748514028b0e0a90f3038015c1307909bf9a2b7c0f488f665bd510fb931d8173131ece0810f2c07c56fe738145c0ca2b7c0ec0077a03e7379d82d8332d9bf9a3a9c1dae079803ce379d9c008e0340f48dfce0802859542cb22c3ccba4de0d15be076003bd01f3816be040142c202e784c7ab4041ba333fe82002158117bc84c204c301e350a2c277a1a8c86a44352a33e819fe0680034b361e8200a2f7d6f0637c51bf321314098c078e42a081890173c263d4c3704f482b022f796f868ebe077781f181e8e8541031202e7816be263d4394a1cb14c7606f0037b0377c1c3e0e76038a0a52c13dc997e07aba1ec90a2a156c431ca2fec30008c16102f84ed85ef2de4065fcdef91f3e07a5431202e79babcde706f72876e557882e79b89cdeac0eac0b5f05cf0dd310ac086180837a18e91cec8514037801e811bf44f2a0c48de9a1cec86f006fd13cb857f92f88200a24b96f3a8442044302d7c173c05841a0208c682a0abb8849721981175e05d903b303bf80cd20f4f54f009030173ca4b20ba2a34e6f0286d2467d01b580dd010c81bac231bd0cac8600033602fbd0c92333a6ea0b76b44ab049642f722f6d178e377b4497b741865faddcc6b628692467d01b582ce48ce76eb10cbf4697a696119fe0ce706d7b7588373266f9b0e415810a2c37504aed01b591b5e8cfa067f81a481a5ed6c616bcae66569012aa0de00de7102f8377c0dfc082e444f8465886406558200a2f7d15cc0ae703e301e950a82a4e20ac084ee028b05481ad7c100553bc858405af898f56808205f0394a11950de0089f313d0496449721581197e8660425a8ae8458e0896f067d0247d2c228d27466b833fc1aec0da702f72176817740cdf0337015a518de8514028a814580c3005cd1b8f0dc7d0bb005d903b327699b8cb7128200a24b908d408d7106a877c8200a24b9104c082704a781d590a829c566e148f2f03e303d1d1eae87b242a0822ecbc6c100517beb7061a74b704878fa988879b4dbf90a820f3f43d021e990b60d0a2577007a642c2347982002db390d2c8d2e4697a33e80cfc0cff0349035e80d8006d2163801a401acc0d7f067f01241123eb64a02f722f6d6dbe3624058fa2c79083c0857102f040045ef232fd130c04c404038203817cc05f50583816350b6a0afa4b43a33b819ce052a0903040045ef2d8886c943652426082618130e0ea7076b81e580f30079c04038203817cc05f51b42ada616d7236b70f1b0560428b360b82a08dac96d6636286b6336270d250b1e42c6a18606d4635b142482247d0da4846e047d033e80f248d5603590d991b32c1a491a4c8d27467d019f819fe0d7b06d3817b92c980bbb15f50496449fab1c112de0cfa048fa35f82c228d264693a2c1c0cfc0cff02c6a35ec1b4e05ee4b2602ee857d42f6d39fe86d246d3a23e819f40cff06ab01ac81afc0d2702482aee50c30061e03c6aa784092cb6641b33824fd3342365d55d0812d81e4e8722428681bc06b8a1e4208dc079242e6a2e98378a1bc81c8c365d423701e490b9a8b2e092c893f4cd08ae84096c0f27428681e410ca00ab702710a6685ef2d9186c480bdb458fa2c7918de86016c6d040045ef215c00ae216360ac08bde465fad890163e8b1e431d231bd0a2a06011b1b017b96b62859a0337078dc693410010da48da646d3aaf0019f4067e067f819f01af60d2702482ae74083c2bea0da48cfa06bf0b07822e119b830e0186919cc1b050d848cff03400369c0d28d8061b9c8dcf467f81a081b4e06956c0310714c7b049645dd8255c2cf412d449fc10010830083616771e1c6c1905d1320b05ac030f35b0836f236fd0dc08cfa067f81a000d2c0d27036a0d6c45edc2ef82f641114231427b957da27be567a377e0b0a2c9e6712438a127e85580ad306de46dfa33e819fe067c034b0349c2c3483260c7086de5aee8dbf824b224bd65ac22ecbe0437e92ec086f0073b18a982e8b36a820c089e8517851e824b22ee817761d1542f2093f867d033fc0cf8161a58f105604260061716b5e9de30d73066051f3a191419ac8aba056f2148029842f7d13de89ee4ae1a269809ca46560aa05e9a174e8b6e0e22606e0cec333a197eb5b64330888613c665c060ac0b5b1429b029bd0dbc2f79416c0bdb50e39611865fa84252c5c1e0353271e5791800496827701259197eaf7a42e30d685127c0a8603ca81f20198c066417ababaed14cebaba0ac0b01b1aca217500f9210ab5720a57690a840a6e029a83ddd33c41f06125c866058f40d4b9175c0baf02ec017641e760f9f1a9b03c5d0a84049642b02d5640f788a6e195b8576864f8093f5a6a01f496ad2af0f03e122ab8643c250a42f20d3600c748c5e02d701610169c8731439921bc00de40729073b9df0820021259693a0bda425d017906658250a4279213c53d349af544cb826f819fe0cfe102f051a1aa781f09090c0c8f023c82ded1cce86f207038927824b215810a6a15da19af8c9f0127e8aae1a6a0d5053d34b21e026f0ccb0278c100117bc99ed0279213c509bc09bb0f2821808099a31bb18ed049642b0214e42c8e15da193e024fd69a8d2ca0ac0b3171a6fa299c0a720a6e029a8d4640f120f0f03c321e150ca00c8f170ca3a1d0e8c86f0037a039d81caecd066a0635090ef3a1dd00eb80f7f023c8323c092a8e064703a1bc00de40e3a18dba38fcc254c41c6a0c313862c319e21dcd0486032805c484972b8003304b7d52e764f4a114c1196125c8e8743a221bc00de40e0e070b012a9114cd3861bf486fe43780379c1d1e0745305b17370ab417399181ac41451342f792c2c32fe15cc0ae71a5987ad8391239190de006f20743b1d4847b151283822bd7824b2576866be327c049fa12d4697ccd4e1b7eb486467f81330d72c158117bc8cbf5a6706b410cc2cf6208008bde42f807a7d19f4067c06c302cb86922856042f48d1ec4a14855a1a430317c31d4100517beb460457302b9c6966b34005af83d9d1176205d164d2a540f990400424b22f790b90349d05ed2179012de04ba12852ccb065b21af54279213c5091a8cff041d833f81a3c0daf3905056045ef217a468f6250a4b9b815680c748c765996079790c0413ca17b4961157dc218a019fe1fee4352013c909e2841c04df081785ef21b791b7e9b34467d033fc18be0ddb0352033bd0c2013c60ac0b478197f28b2516f066103370337c5a3211e218ed0bdf4d42041bc2d5a2297470321c150e0c988b437801bd00dec0e8f072b83a3823ba0594432f2303cbcf41005125c866059e22d0f5151e0549075f03bbc16be334003d9222ec688c8e36471ba1bc00de40dfa039481bc41cee08c64228020b90b0c77c2144c8510462f026d80c74953a09e3054234110b5f02c2340a99fd02d7da06c13582124100517be8ddf073b03a3c105c85fc48ee811e809ac06460212237bd0df086f2037a01d100e68a8220802b41345878d06508a4046546fd21bf90de00de706ef839d81cac082e4837951384972cff109548580070721bc19e94d015116c34040232a114808a0cff2668005841a038cff908a4340408cb0771445d811911bf486fe43780379c1cec0e563be12a23151585958200a407049741005125c844204430221c08880b5f0463a37e91bf686f0037901cc41c5e2a6f4264013c90d488cff06df8161045ee18ea1c1cb3e043780114159d410051c1c870843780379c1bf40de6198e046482ad0179036540bef4da9054e036b41005125c8dfa039481195164c8452022802c3c80e410051bbe07360417212142e241005125cb3ab42348235c094c077c42d80ceb415f6056059d78cecd14fe0a7b07732cdc03ba42f7d470e1978106fa8778311030fd554c172061841da60802892e59caa1108110c04440763216c015f633970463a37ed0dfc86f206f38397c1cac2a0702c922c39549c1888187eaa4e67028f8f4453816c015f610884311030fd544416c19c5424b9664669d2279e8dfa437f21bc01bce0ddf073b0395820de5eba0b64336a19ba8cde066f286f0073b041bd38ac37e8b7ac11482e3e94f633530560453f829ec1eec87c045570ccb009e484f142660265ca3ec229c4c4485b00837aacec73b42bec0b6005e002d12231d0b4c164a197eb1aa0aca213c919f40996036f07a7c0c748c76482c818a5992c1eb464f81008475783d5c1dbe0b5f19972cd000f5288bb0232237e90dfc86f006f3839d81cac106f4c7b056042ac0ccd44a149b2a0318818e90dbc9b34467d026e9079432fd0cc21af54d68233fc137406a409e307ae457db32786a321a9119f40cff17dc1ee79527841bd469c74550cec6b9220dead8f439e223b8c5fc119108ca889f045b882e85af8b2687b722658099451f608028bdf420b01314098c098e04c781d500ed80f2f0208817e865848a6702b60576866020f1f4b238cadc0f048a7e1e4d049644972158113ee327c049fa12d465860782453d81e5108fc0aae196c8123508d832e70255238390de00e2e05032189418ec86de4d05a875991121148648e8e2e438ca1bc80de006f40381039b81d1e0e1702448c93c25a415810d248d264693a1a5119f4067e067f81a000cf806d6069f01ad81aec0dbf0d7a81a940ad2863a427926378304a428e0914cae60ac0b23f0793229b82bb432b542450cadc1e3e85b20fc4a05c82648c6a8279412590f049647078fac9f0127e84b504972198164e804aa47072383d0e1286f0037901bd81c5c072603a003a1c0e040e46073701d2854de91dd045383cd90b08328f42b502a9c19ac864d02f3014c0091217160c6c0a06456f218940c5a8555063b2335c0c881b2a036f2942919749b34467d017900c900c5f06ed8cef834b21a6519f40682036f0375c0c74b02d18ed092e433021280154c04521911246901c5c8e2f438ca1bc00de406f4038081c880e4a07360747839381c2e11dd192302b790912324f025a2c9510c880b76066b219340cf22e1e6220864d055fa2d7c1176231e0cc085da02f082f6919ac8bc70326816102e2c38bd911419810ca00530455d033590c88311064450660428d0c8840f049647078fa323c0aa00a46471f238fd0e4086f003790379c0e5a0e8f03a201c601d2e11dd065d2193419acb17405978161016be2a564229050282450c829120ec84a092c9e9a45db813783d3e8bda4278a33e80d488696067f8bee049fc24b908f21df5437803838095485510c41052299032154408ec19c10a453203023c8323cc6141259125c85604330219200ca0064d03ca214d427ee86f0070703a3c09548cd6425a8335c127ea50a4697234bd155e067e067f81a401acc06ae3c41049642b0224bc12ac31044533814e80a720a6e029a816c98dec38390e10870943780379c0dec0e87039e01d298e9439dc0e90106f4563092e433022ebc0bb00766077f03cec1f3e0f1743de21f090ca0048605c3a1cd91cdc86f00379038180de289d26346b1b95f5508174d0586de86cb2c6a06cbc19811bbe0e8f1892289d10aa417e030672f71457d898f10b601df44587950186a321a9119f40cff036b01ba01b7e551662be319a189d0c6400f0c87be03ae03db9191ec4ce0802892e4234811a811ac0ee643b4a3b7d0aa00c8f623d092e43302c4e863108a8e0547815205bf83c3e0802892e45efac5ed15cc076103dd21e25191e0479188e239995bb4399e62d007510783a1e15191e0550032831738316311784972c4511d0e874543780379c1c1c0e8f0727812a923ba59b262c2b162626b092e433021570157466ae191e3ada0ca0048662730401449722f7d0cc08bae02ec01d981dfc0f3b07cf83c5d0f7887c247afa323c0aa0047905bda39991cce8735437801bc80dec0ddf0391039d80e8807210292a135409a805fc44172327c090804e95db72de80f05183309290c8f0ef3a1ee83ea29500623b092e43d523db90aa00479189221bc01c0c0e3e0523a14651c768de7038407784255424b91c1c0e3a025521464120e19c1148f17c13bb9040145efa15d40f7484790b7d066048ee85cfc66b432e9197691dd50c2906f8717238bd0de006f237fb0e2f4379037ecef4c113825841bc1205c24b9129eb746227c37ea092c8560465fa57683bd8309d42450c3b817b485dc04af817781776305d1285218e90cec0c5f02b4a6b910d749e1b3d5f049642b022f79197e85e9185ca19840cea0ce70677018e90dbc8dbe46dfa1b8119f4067e067f81a000cf80d8f036b056501a7c06ca06e301a900d820d9706e7035dc0b6204f24278a15a5152e04ac185ea2e3c61888c07060305b98d01019042dcc1005125c846903be27ce476fc2f7960d230644f5b0b9785ef294293d349e9f467d019f00d2c0d6f06cf81ba06150063a460f813c50d488cff06bb302086df236fd0dc0867e067f81a001a6c06a406bb813c9613813c60b64c2660ac08cbf58398cce82b0232fd606c8cff067f01a441a4e0d3f035101a900d6206be03608365c1b5e0dc706e7013c909e29c40182c031d90dbc8dbe4370233e80cfc0680034b035bc0dd01594069b035dc60ba0bda583921984153c79820ac08bde465fa333919ce0cee02b4a2a5c60ce8ca746030c86983227ad857182e5e17bc8bef4d010184409bc058e13598b97824b217a412be05de05dda6c782002125917bc8cbf430102fbd0c201e9f460f826e8137c04de067d018e9102e86960353036182b280dbe420e020f81076067e069b01b180db8303a43370257cde54158109608a9e11dc8c5686bb01b441b7e06ea031d231d95f34302d467d302085ef232fd1a8c1e9f02792180860448661033b019d436a4797a197e9e78199d301e11d20bda824b21581474c32fe0800849642b022f79098204c204c30261c09880ea7076b81e580f300f3703ce0201c101c0be60278235191a8e86a44352a33e80cfc0cff03400343c1a3e0696034e01ac80dd00686034701aa40d6006ce036e037181a2c0d7606d3836fc0d98063a463b2bea45fae0781429c817200b942fe44497ad93824b232fd127eafca57dc0be1c122c0bda4337033390cec0631022c0976824b215810914054217da824fd5f8008e717e5229b80a6a07924cf10f27865fabee017b4866e05df233390c801059033b01478cf6c15815c0a079245370bee017b48b6705b3051e824b2584509746bd60ac08cbf57d52177017b4ae05033a81e49199c8a6e0239184c858b0b97824b21581197e853a05cb02e3c0f02af9444978be545f340c564330817783b9a6bd60ac08cbf4314815342bde333a1776aca6092c8cbf449fabe1c5f12079a431406b752c2206760318a25982cc02bed7c1c125908c0a37550681a0a82b0211783c3e044d078f227e90c5205610b089ed7820022f795ebe84c204c301e541e6e04f056f92ed98200a2f7d165e058405af898f53be88aff02c0017f1105c86122af906964697a33e819fe06de06d7aece971e8bd6514ce054217208bd5d74bcbbd80b9abd460ac08cbf4663019901e1c85395d772f2857a5a17501e7407c907cf2eea97a322a181e5c07c403e42ec98497215810cc0ae974537014d45e6e8baf02ec01ef10f848650024302e1d5e541cda0802af34420b2f1a8497219815de68a8f02a401ee10f7cadf5424301c890de00e062b7b2e41178f0bc845de6856047970bc6c3c141581150c2f1b1e1f056043e403c5d0a72ba5e125c856043302bc310ba80baf02ec01f205d2e853503e121940090c2ecf170f0560578223cb81e5e0f3a174ba29b80a6ab75a125c856043302bba9150c0a8f02a401f245d2e853503df212185bea924a0e450eee03bf0861174bc15815dd487c407cf0ba5d0a720a6e029a8b7503c4c15815d52aee043b2842ad2bb48a6e029a83ddd5d901f060ac0aec9174ba29b80a6ab74a19748ad714cd0cbf46a321a9119f40cff06d3836fc0bdc8bdb51a58c76892507369765817b95cd62f6e0da49ae25ce5075e3c6b2ebf116da41bd1cec873c43780379c1c0c070857af06f54a7a22cb8a79230fd16dc2f7930b886b946bb235dd19f40cff034001b5835de06a4037007a705f7c158114dc05350f5b8f6f836505b882b02b9045d3c8f0e429c861710d728d76467d033fc0cf8b1e20ac0ae97429c829b80ea207854647ae948aed017b95cd02f6e0ac0ae7046d3a1b512bb49585067f81a0014dc05350783a1a900dc0078543c3215400c748650062f0b8655c488e8743a2223d80de006f2073b038fc20de052542640135409e089b630a70bde56e7adf382f722f6d0bb40bc717322e68865fa31d90cdc864e197ea0cc12852b704b08c1005125c85604537014d40f0a878643280b8651d0e874443a321bc00de406f406ef838380e6c0e7607338395c20de2e4805bf223d811ee04aa54a8082e8200a2f7d15fe058002fe220b90b1461220ac08f164855a14e4aed412590ac0849a049b025585b908a67029c829b80a6a218402e68b8580f0c878543c103c3c0f120f1703a8ae26873b03a3c20de47fe0ca00c8f04972b8651d0e86f006ef838381cec2a3a4255241bc0ab8980619748cbb467b99bc8497219815c088bae05d7817600f8487bc432801218170e8c8f023c81cd93c422dee1c0e86f21ccf1e3445b7092e43302b7a05bd48a8e0547815200f7c87b84647811e4148e8e3e437801c880ca004860a63208517df0d464352233e819fe06e806d3836fc475a18ea5ba22dd43c6b0401449722f7d098a098f03aa03cbc0f288f264647811e40a488e3e471fa1bc00de40e0e0703acab83ca2678879343dfd33c41eea3c6a875c4cf10eb685ef2369d0da88cff034001b040dc085d6197e95da02f722f6d0bbc210a5285233e80cea434e17bc8cbf42fb02fb818ee063c063d019940ccc0ecf077f81e001e7c0f9603e801f500be20be703310331c580284ee1658ab4485b3085c616d02b6840ba02c5c0f192d9e0ac1056056cea14e56cccb6680ba02d870f192c9102e8078c96b68b64514ce054216c6188f84ab011795c6415815ad8b63a228241be5adc078c56c3a255858b8845e02e52b8c8200212590ac0893f434b234bd58200cfa067f86a5d0d240d46035a81ae40dbc0cfe082c813c909e285694c6f02a7d102e8a37042b048d82452c0b825aad6a829c8b0143c6424b90ac0ad1303c6214e420de8622073b239dd0e788e7a473da1bc00de40de7037a01bd81bdc0dfa0387038b80e4c0e87072301c200e2c0749038f01bd4095491dd16a3229fc14f60f7a56128f8682b02b4e05a4c86b2467d01ae40dbc1a9742b4a31d920b2054a03128671c3d841005125c856042aa82ab81f0c86500d4e232e909100ade4647820b912cc04b2055301600135e10920cc0993e07c32194019748c8f03220146019ac8aba0298226d82f624f260ac0855502b0873880c749dc218ed048a38732cd942e30b395096a2cd44497215810a72161a448b812300cf88cfb467d019f820de8d5f036f035981cec873c463b26a380de00de7031283e191bf40e2e039303a1c0e10071603a4829ec0ca004aa48ee832e9191e0f7a4d50828ed0f60854a338f2cdc03c6258690878087a067f233fc1a5e2cb5213905423c6905b0057d9f27965fab3550ba02cd20f192cd203c62623cf1a415810a72161a433e233e820de8692035c81b480dbc0e76439e217b917b686f006f3817680e14070857630496565a01e312c34843c043d033f919fe0d2f049fa25595c641228311e0ba63c69056056200b2a114ce05391654878c825522418493417416054b2900f18988f05d31a74824b2122858da892f1648a58690cf88cfb467d019f8173c06d206b302f6d0974193e07c3298f514f68e1e0800849642b02ae8458e08cfa033e036e858f08cff06b7035d81b4e0dbf02b4a2f6d0c74896f03192247d0d2886800352813c9343a13c608008d27035201241123e84f24278a20ecce4c12590d2406d22b91056056238b170213886965608033e80d240d46035a81ae40dbc1a974248213c90ad29059339504005629233fc19fc0d27035201241123e84f1423699c9824b215811aec0da706df817b90c748c7644af815a50aaa770a092c961a421e021e819fc8cff0697ac158200217184e2a8a670c47a29fc14f6054202e503de91f0cac251613042710d2c8d2e4697a33e80cfc0cff06a30359819fc19410c10a265c40bc1179608c1581155c047e0c9f21ac91acc8cfa033f01a481a8c06b9067d815a52c341821451b848d9608893f8382a1bd01cae98f612aca82a0d2c8cfa06a3013c93a4613c634101e320ac08539053701e3145b63dea0ac08a6e029a8678c7bd4af083d446a10c54caf995f54381923180bdf470321c150e0c988b437801bd00dec0e8f071383a3823ba09ef44f7282b432f4100525f42f7e16be574a0ba07d4609722f6e08008428160f18a94623018801cec873c473da1bc01bce06f606fd038180e1c0711038401bd55eac6e44200c81dc20041005125c85d01144812550928916c4c4da10880904042d0be804da85cf08b2d174c2ae866b4791071342b790c9c055219ad054103122bb883692369d19f40cff033e01a581a4e8326160e2c7a173c0b5f02c205ab44c7aa63b54452b2117b70496449721581096a04ba04b7812a90ad2891e42a50acf808d80fa6425a2416408a41ec2092c84ba04b71cff88f8040082002247d163e8857337b0bdf559f062a420488dfa437f21bc01bce0e8f071301d1423ba206413dd040144972158117bc8cbf55052186056708bee063b818f018f40ecf03c003cf81f2c07d003ea017300c480c3f0837a1ea11cec8e77439e239e91cf68539037801bc81bce06f4037b038f80e4c0729074381be80e200e46038401d240e3c06f50255247745672051907c32ab581f4c999107bd229fc191e18a842a90291d11ee082e422d02438161e0432456f22aec4eb416c158cc10050c6c0450041725fcd0b120abb055f018d42d5462a51cec86f006fd10e28378037e8232c29ed51e4100117bcab0c426081308130c0798159001e6917762b291595818903c6c15810a72277e1a8c86a4467d033fc1b3e0da706df82f69474818ea0b6005cc057d841bd1cec86f003949de48200a43ed1cec873c473da1bc01bce06f606fd01c200dea046548432a4482e6824b90ac08bdf5577a299c0a72053612060abc055e20624061f818880f448f4703c701e940bf88e76473ba1cf11cf486f003790379c0de8a90e0c481dba0c481d5a125c8bdf4312030fc0c442ac507a381e380f4a076e03ab03d3c0bf88e76439e239ed0de00de7037b037e80e520708037a812a955a885b0057d9de483d322eec559e0f3f45afaaca882ca225c0c5406de4b5d9fee8200a119508c88450022d082e926f8928c2c3415da0b238a8c855102aba03e903b180ef8a956125c8bdf4330216c055522aaa45d7017641e760f9f07afa17f115f608a7073b258182d14aa4d53b41005125c8bdf420a0105408d2046a046b817f115f60e76473ba1bc00de40e66073709b810b7c85da065702f69178e2e1e0802892e45efa2098104e04420443017f11cec86f006fd08c7849722f7d0cc08a8e02a483cbc0f8c0f5747c7a17f1114e0e764378038b80a048504426401894a9e4100517beaa5542d80a8e515cc0ae754d1056042812281d0a94056a031289e1463b4100517be857403d6a229c54ac86f0072f01689168c85da031282f6918ec86de543a833e84d6667fe514a24ba0f98a8e60b600b26472b2379c0dfc4f3e08028e76473da1bc00dec0dfa039481bd4164c8b0f0232a114441743a1c1c8c070803a481c78095491dd02ae0243cd4e497dc49742d7c0b082a321515a3cd915f62a23164d0bbb145b02f694d6605e54d682a3086cfc24b920de8e76439e21bc01bce0dfa03841f92945c892e8200a2f7d0b2a8729472b2395d0e5886f006f381bd00dec0e1f073b03a3c0dfc0746038a065f823ba046444f721979085c061609db29594533aa058a870cb784538315c5a34173008008bde54f1a2e5853f684c204c301e784c54a7d617bc8cbf5472231dc0c780cc7528b040042b022f79098404c40403820380f1a853e03c9211b8152e051c4358219f81a0e0d2606d3263494b68a7694efc15043c6c15047a7c15040edc075607a783d1d46b4a6f10800856045ef21308130c04c402fa829fc14f607924793a2a5c335e8d5f4358233e80cfc06b203720351c0d740da604ef215a5155e16720325017b9122e295e49be24a30b0d057685356840142b022f7d15ce07c607cf829fc14f607ba47bfa2a5c50bea2c6534629a414d3029ec0ee8a69614f61f0a0eb8a35a14f61efa0802856054c60a6351d7c0f2f131ea29fc16be205f0394a39590f7086f006f382a5c1bbe06fe142f820b908ca84511f1f28a052e5040144972158108d2046a046b829fc16be263d42c203b990e52872a472b22a5c0de006f206f38a17c0e6c0e67037f01df10b8884654657a087931ea39591bce06fe0806a8d685ef232fd17dc0c77031e031e81d9e0780079f03e580fa007d402a0829fc14f607a847bd23e19332228d31f4d056053d8a14d852828f3e07cb01f400fa805cc4e2b090e058788d750b288aff40f5040145efa27bd13dc84d1026812f885cb0195133a09a000dcd05cd14660100517bea937457302b9c0f8c0f9f14590594849721981523428b345d7817640ecc0efe079d819a41e9e8bdf431b02d7c4c7a85840394a1cb10de006f606ef81cc41cec0742038a02d3932fc09ee430a06358200a24b90ac086604547015201d7c0eef079783d1d16be263d4394a1ca91cac8e57439621bc00de40de7037a01bd81bbe0e76071f81bf80e8c07140cbf0a12013de89ee43d9226d80aac0569435ca1af119f406820687835581b3e06d514738143108aa08af446321094084020ba0c6223a40b390bda865fa2e5851b286d25327033e82ce41728036b01ba02d48988e197e8b96139a261f849722d7c517298f64c7885b0072b2379c0dfc0465422896279463a13040f2c079803ce2715926f8928c2c3415da145da8ba867d1e9f8497238380e6204aa45e7022e82d4c2e59320ca1ad45a41ca53f2c395a0b5c8be21776288717b528a0131eaa20433041005125c8bdf4573015d00ec20ef603e6216510b6007294378038380e6204aa445d02f385a7c1259125c866045d702ebc0bb005d903b303bf809480ccf13b4a2eec17b4a8874a9021b5919f406921427a12b0091a88fa02c20834531ec32fd50ea0c76431d218a00cea942a0e528e57437801bd01d1e074608ee81979197c864d2ea1059253bb85be8200236fd19fe06a40278a608509bc09bb0d9a2133440bc24b90cc084a9054702a3c0a900549075f03bbc1e5e07c60334283e82b022f79197e8bbb05ed2a13d19f406d60cffa54800cc20aaf0b2384f25365404de17df0560465fa1ae40ad28cee1285218a13b74158117be8a9702a681ee11eae8c8f0523232ed09aa5e7a0800840142b022f7d0faaa63d47df21ca50e548e5647dfa1bc00de40de703f02377c0df20e36039681cd81cec0700071f81ce80dfc07e247e3a1f951f9ca7d0467d01a480d34069e06a301ae41af406de037101bb04fac9520461d030d81b5c8daf433f033fc0d1006b806bf81ba84738048d447d023f8102e8b060417820b9161e07d953f8a2eec08940bda425822f1c152e054d02e2a1ee11eae8c9e06478291909aa17f21f1e8af602d802bec0fb08fb647f381fc41fbc0fda07eb01fa41f9e07e603f2022bc116e07d6421921f85136c0fc604ef23eb90990047c46478a468278a18e9136c09b7062f014443d941a981b0c06d60a9003ee92c8e0ffa07aba13e01fec0faf43f421fa90fd887ee53df84f3c7c7c17a00b300bbb059782f181f6e87f8059703fb80fb48b5f03fa81fc11fcc3eda125c85604330217344e6c273813a3a14e449be24a30b0d057684f0627334547815200f7c8650131ea1ca54f2286f0034921a510e440cfa0340014c10dac06a504db05480278c1ca51cae86f0037a01c880e8c0531465da23e8191e048d423707b88370273888f0c24b90cc08bae05d7817600bb20766077f01290199e07c2432827768323179d865fa9d610cc205de05ed29da50c501a00036f031d90c72952048e723a4831b01f490b60263c457d81ca50e5486f00379038381cbe0e6703a0816890b4297e50b8f862e824b294294d660bda42568257c177607d25366298f119f40729434901bc0091a8736047d0b87939d29cfc4e668766077f03cec1f3e263e0f850ebe077783cbc0f8c263e0f7d0f4f07a3a73383cb01e71399c3e580fa89cce0cc299660ac08cbf530ba331c0ce40661133a09a184e4a85394e410ddb449106d242d8a33e86c7c9c7d0da48cfa033e05ebc4bfe9c622b502700138822eec17b48bc7124389c580f1c9c5647e423874c7b06500b5685f7c2f8e97f64e1607a643c701e94470e98f23086197812ff88fc831b42387106f897484af8258e131e07c0824b215814946161a135982f690bb404ad04af82eec4d988cfa06af81ae40dbc06e20f61015a50c7486394a90230e80c4a0daf436c233fc0d0006ea06af08ee0481424e84db504014497211a411ae838645e895020b2b066051fc28fd10ca00c8f065da3a1d0e8886f0037903a3c1d2c0cd648eea3e8835001b582a4016471362a7b7d0aaa9afa197e863a535e818c40cec0c5f027093c98e711edf85ef232fd0c748c76433b079793dae8602067f81a90cdfc1001092c8560465fa33b80cea2699467d01a480d3c0d46035c81b780ad2863a425602a5c0a9a1520461d012351b5ca3bd433f010080d2012060800849642b02347c0dac1520031d236fd0dc08cff03400349c0d480d770278a15a50958048d442b0481826083a9c1dae07980793a5ab40ca017c70bef897f4125ca3870cb3892e14c780e874cd481bc1302410010ac08bde45cb029d84cb284c10261026181d4e0ed703cc0201c101c0f27532fa30ec13be9dfa0352254245edc1e354c6605ee531d82eec4c781e6a092c8560465fa993817b685ee5084a33b812be10c84a938569865fa1b491b4e86d4467d033fc0d0006d606e701b80219006554673063a861d8937c49488bf24c760b5f45eb05b02cd50729439621bc00dec0ddf073b01c512fec10f8b3ac1b491b4e8cfa067f8347c0d080d270240810f848fc30ec13be8d464352233e819fe0da73c172218199d05b0057d8229c84441581197e8b96053b05ca00bdca3a942ef15608497219484bea8ecf03c003cf80fa00f864b56819402f8e17df12fe88e1c497099670743a1bc01c1c0722025526605121e0bce4a93040152f08bdf8200a2f7d13de89ee427281390b49c38380e4467660802856045efa65e04bca84c102630263c0ea8076c03ca2194049bc0f26453788fc92a34100517bea57352ed22b9815ce0f7f42ca219400e5297431caf16ad0c6d08e1c41be257c12e90971d4b1c3c9e0802892e45efa11a411ae077444f7213940bf88646057f85be8200a1581197ea58e04f7a27b945d204c811ce83db908dc0a9712cd8333919ae25b212d7281e915fe09a712910594863d89655147e91861b4d092e4330232ed31760e8743a221d150de006f206f3838381d1e07240727812a923ba0cd642aa02af856f41ba10dd48cfa067f8357c0d5c5c0a18f60644121fa28fd178e0d5f4b930bda85efa194032ce2586065da19180bf884e513dd092e4743a1bc01c1c0e3a0391012a9121e0531516f85188200a24b90884088603ae227b909ca17ba05af88c682b0295b84ad48ea712b5875682b021e600f4a85394a8d05604b5688e1c4ac42546429c829bc0edc93fa125c8660476b83c9d0ca024b84cb383a1d0e8a86f006f3838381c74072207478393c095491dd0487866050a62851852a4a2f3c49d8335a486a9972450fa3ec8200a24b90bd024da1274016c84814252b42348235c0edc8ee643ba2837c49460c8f0328058680b7c8b7b465da942915f60744466b81bc80e742f1a49fca4a30b0d057684a148cd702ef02f69178e9486086220ba32f02387128ea911928e43ad9229424b90cc08c8f065da3a1d0de00e0e0747833594a22075c48930aba12222319817be85fc457f82d7d182c32fd199c86e84375233e819fe06de06d7854803d3e0c764ee99d15849721e850f44875606478194032ce0cbb4743a1d150de00de7070703a3c1c9e04aa48ee893ad0aa42b7a0cc08cd645e7a3de8200a2f7d098c098f03aa01db01e4c8794432824de8bd815a88cb38323c0a6098c11977040142b022f7d0a34046e054b8932d098c098f03aa01db00f2886500cb388d08298424b90b6424a803d121db80eac07a50328065e0470e1967125c23a1d0de00e0e071d01c88095485182ddf092e45efa32ed0cbc864608eea17f1301c07484587012a90de405944487839b80b74171248448cd702ef0924d2c34867c467da33f90d028cfa033f033fc0d0406b9036901b780da00d2f037501b642a408eca0802892e4aed02f69178e2487123f211a811ae07744328092005c3c100517be8ae702ba83dfd0ca005c2439b28d0073741005125ca452422102218081a075c4cbc0837c470e06501237a1bc01bf40b5f118f0bdf4330217a01c740722074781d340a300cd648ee82ae80cbc867a4c8b214c50e8886140379017f10e00073a032302bfc08f805be45bf21700178c85b00b25197811c389118489686f00743890fc65dc24b91c1c04aa4bbf21600a94c81e915fe54a619768e87437803a3c23ba7c8217be8646103d017f1161c190842ca21bd80b7407380b85092e45efa194032c41972437803a1c1976865e432304775301c05fc43a4212a9161c06f20487839b82e2c1581197e8cce437421ba919f40cff06a30357c0d7206e2067f01ab80ad2961a051788dd1147684cc0c81048d4527856982640a3f83120f4f87438cba8200a24b917be8ae702ba81d841dec07ba47bfa323c0ca00cbb4743a1bc01c1c073602552243c2e243dfc47e61f0217be8c8e41770f7651c3a09e8200a2f7d098a04c603ca260d827b424b91c1c070c04bd84aa82a906718388a389d0de006f4074781d1823ba1972148c98351977092e43b703d3c0eac07a503d0a1e89320a065006478659c19768e874378038380e1807220cb9212a932c4890f0cc0a287c4bdc2f790c728c1718ed0711438921bc00de40e3a071f8146518141001102e899e042b09de85970b3a82b0232fd199c86400557828bc51dc31d90c749ec751d202eec5ed432fd0bdc8bdb42ef15ea85cb043204430842612be15ef2ce50cbf433a85e582002118146ea84460214881791c485608200212590ac08cbf4256811b80958046d0cd882f690ad28817467706274199c89de4338218a44cf45e7065dc14d814de3dba0e528e57437801bd01d1e074641b30400424b21581197e8561066f83339177c85e411ad212d846d412360b5a22fe13bc96120a390560423f02ab8091a8569451b0237c28fa14a646cc8a37046f868704ef4100108e88a9f4201020ec0c54180f422c2283c31cc32ed0b8a97a51d0f040042b0232fd0ad28976466f823ec08fc0cce440ba325831bc0cef44ef25594270c19b8b08c1259117e846050e8a2578cd9c12d808ac20ca091d0722472321bc00de40e8703a4128f82f6215a519be2efa336c86d646d7236bd44aa8cfa033f033fc0d1a069206bd01b000da4069006bf834bc0dd405ee518601001092c8560518c224bc177604ad0b3aa12390a6c048142010215c15f416360800849642b0224fd12de091f4247229bc08e88402020f02c1c2c6c1259197e95a82bed049644ab812b851f416b917cc16102c942edd0f6422ecef4c1540133e291a123e967504b7893f8453850582b0214582c8e83fa0b080afb0b250c5e0b5105ae02c2059585efa39d81d1e11dd1155a1d190de80e5702cb216550afc5e7608028bdf516f88ac123ba8cf70747a5dcc0de0071144bb040145efa3a1d44f01d1a452c11dd114188a3417be8e06074388a25197c87084384a32380c8a0de7037b01cf0d0fc379928ea8a0e08028bdf457302b9c0f8c0f9f03d2a1ee9447405944394a395d0e5886f0037a01bd81d1e070503a301c5023ba0495465f214844f7c4775155432f941748aae0dea20ba19ee0645197d227b17bf0660432f232f90c9a064519ad1a840b5688a5d1c0c87064c45a1bc00dec0e8f0747047740cbc864d064f16998d2e84018747a1d250e9486f006f381bd81c0c0de60384a2898378038381cec225b0200a24b9092884954477811d8b03c2f7d1bbe86f5437801bd81d0e0e7b10a68cbe832f232f9193c693a0de006f4073b0389d12ec66ec200c100517be8ebe077781f181f1e8f4745d3816c02102109604172377d0dea86f0037b01c440e520e7b04f72415c40c2165613de92fa13dd0706437b214f865fa339808b0052a361f06d646d7a33e819fe06d20697970a8773260811c0c8706437801bd81cec853e17bc8c172cfb0bde45fd82ffc4fdc82787c7c100117bc84c204c38201c8c1c18a43384255c248418a4c4842e9c3c4c2e9c3a842e9c3b44119108ca845c045b14c585d387828bb010e291168496837520ac8313031fc338412d812dc19fa117f04004b060428d09e0841c08c1040042b02620d2c1821143be506604388a38990de00de707478393c23ba693617bc8cbf463b218e90cdc06260336017b917de8da74307033fd0f9487d8440886de437025c0519f4068005dda0a2865fa31d90c748c4e10352317c199c86e84375233e819fe06e20373036bc878432fd0cc206280b880c7686e70ca6836f21b8119f40680036a164c85ef232fd416c0bdb4b26233e80d8006de058fa2c790c748aef060f019d4e8ac100117bc8cbf4867886fc17de8c5f0667218a00cd805b645b7a107857bc1001092c844604ab8205d0852123a092c8cbf433a812e42f2c33e80d8006de058f22c7d0c748c1e0577a06a85ef218040c0016da0800848e44bb211d10804116208008496465fa868d0cc2066e02ef031d91b7c8dbf4b94219f819fe096f03470349c0d82048e458fa107823a41001092ca193436f236fd19f40cff068f858451a4e06c10497812b4163c848e442b8481824b232fd0c74a075033a833390dd086e9467d019f80d9a06d005df224bc2f2c46943a4c1005125c8414020a811a408d408d6046b81298129c040e1094817b90bb405cd42e70b1f43008c7682b02857d14de0539077321db942ce98a9473b21bc01ccc0c8f16f72161064788581148e91dd4bc70e3e82b68323cc2341da54288092647032381d0e0c86f0037901bd81cec0e1e071f8852c4256214f1dcd20a013df0bdf4c45a1914191c687e0ac098a903b72426014dc0ee6464785248493238191c0e8706437801bc80dec0e76071f884d10ac098a903b7229b81dcc855040c10bdf509583b990aa00a474291213540bf8864532110560429a20e2836921b512ba20cfa034003b7d0dd006e0063b218e9423a862842310cbf46672317c40d48c4e03be2173442221f380ed304f0429a810a8270c158114de0539077321db90aa0062441d906e83c350bde4f05a33e80dbc06e6063b218e90cac86554300018390354576817b69e0b503b277e819f41e9f35a106924693a33e819fe0da72c990560465fa1ba02d9a8559199d099f0a4505604537814e41dcc876e44cf814891c7e86f2038909ef8d34877485bd22bec3be439991cce86f0037903a3c0e8811dd032f232f90c8c81ea15f605ae02c20164932e62e1a092c8cbf44af02cdd03c432fd0cc278ce106e205e092c95e42bd30496465fa17b917b68bb702ee0584519f4068a036f022fd417218ea0bf886452ee704b9033a8696049fc1b491b4e86d4467d033fc0d0006d6036081b8086a41820c08432fd0bdc95eb17b706de437025c0519f4068005db817700da859220de038fa134c04e50bf90afb3bc10400424b2568c411e1545437421ba91bae8cfa067f81a080d140cfe034c95988200212590dbc86e1467d01a080cf806962b4905be42d00b7b85ef232fd18ec863a462f83078199c8b1e433701b052a1217ba17be99782f3d066e177d04392cf91e110bdd0bde465fa31d90c7497090314081a918be0c1e066726b88ce742f79197e8bef4e8aa1b590cea5bb2197c865e430b174d861705fc86478a4782c3022dc839c41c42324100517be84c504c701db01e5c0799079b23ce80bf420494a90236bd0ba40cff0fe5234bcaae431380c5054fe0b9c80da08008bde436f236fd19f40cff033e01b580d4806c10f0e013c53d6c0bef44df01844102e8aee20ab0b160fe6a11140800849645ef22d7c08a41ff51009031d90dbc8dbe46dfa33e80cfc0cff033e01a580d4c0d5606c301b580d8c06a4027c02cb81676859e45dd824fd3fb80bef4603815e8337e205e17bc8c4e0ff6a1ba10dd286ea46eb233e80cfc0cff0340035181af406c5036f0355c1b5e0d4f0362018e917de84f805970307c18be1fdc0cf305a1c0af82cea125c8e2e4717a1bc00de40e0e06fd9f928c490c76865fa19810c4a06280503233390ad80aa70339033591d1e874a437801bd81bf40e0603849060849721581096a04aa470721bc01bf40464422a822ec0f22863002ac0a17863b261ac59dc18d816be7ee20bc212d20c6c0618061d030d82a4086d646d7a33e819fe06b90362834bc1b0e0b5f059707e710aec1fb00232a37ed0de40e2f03a081409140e8aa70c5b0496449721581088a0452059da2ce90c4a062805dd87455127e84b502ad012a90ad28e0e42a501bc01c5c281a125c8596484421ca51cac845203780379c1c1c06fe0255222e823241001092c97800c41a1181320804492a2d059802e707d410c30061e061d830e8186c1f794200a24b9082804690235015083450249a3eb81f7602a118f9824b2158117bc8cbf479701e641e740bef436b236bd19f40cff035c836580d9a06d2069781ba8172e05ee45eda7d4c177c893f466f812e82b4c2f793ea28f2e03cc83ce817de96182ab90bdf42a11a2c8bd221778f6241508d3a4795015f61ec93e8f06150bf90cbf4667231590dd08cfa1b6f040145efa7cdd2ab88696467d01b7818ec86250f9e07c6cf0fc1005125c846902a10229cdfdc1005125c9f26420a011a408d47cc220de68a20a840927470321c150de006f4073b0395c0b60106f0b2d1f15467d01b7818ec86250f8e9e1f833023a3c0e9a5f9a08028bdf426282638114e13cf4503a5a0c6fdc100517be869603740787d098a04c604c701259125c8560465fa229c279e9ee446fd237ed0dfc91a4433901bc00de40de7025a82af8199c8e36071781c10127e8a9e0503a14090c4a056c063b212510dc0890604bb81a000f28851006bb81e450aac15a635ea7b5e0b0805ae164d066049e7a7b3d1bf4862c3d95049642b021b812e6e868006bb81b503d7615a6092c856046bb036781b4e056945ed2257c5df41981279e9e2646fd22efc0de061521ddc0f2e3c3f0cbf4aae07ae8197e8cce424b21581197e8676033a815a52e72895f17b5066103370797cd7ac67887bdc1b791b7e8cfa067f819f00d4806c13cad049642b022f79197e8c76431d218083ba684f2433a819d80d488bda467f82ef91aec674617bc8d46036f013c5183e18ea0ac08cbf4330833183cf00c76436f236f91b7e8cfa033f033fc0cf80696035001ab41ade0d8f036b01b900dd0068e069b034f80d9406a403608365c1b9c155c0279213c5361c856138cb056045ef232fd0c4c0cde033702fbd0dac8dae46d7a1b6519f4067e067f81a080d340d46035c81ae01a5e06810279213c52ab81c490ad31e2717b50cbf4cec0794118ac985c062f836dd35c4333a30549e4a09e3077e079d01508f22c2a9825542f7917de9b34036b231d919f477aa08008bde42668301c2a6c205e3c3a6a321bce06fe21c5092e422e0157809548aa615bd0da64ceb06d482f725c041b4c8c76433f01b7062b463e5350841be092c8560465fa19b819be0c76437025ca10d000d77036a06a602b4c54f424b4229c0b6013cf42d225e086fdc1bc0733428b8cf0416c038404f3e37f0438a341210020cfc1b3a092c8560465fa33392c22867506770257c23c418ea197e9e0b467d01b783c06866e18ed06e8024b232fd0bdc8bdb4efd033393bfc59ca17bc8db7036f01b982e5231da0974066d0d7aa544432b432fd0cea0ce7031d254a832ac381824ac6a312c9c2c9a0da49de32bb5106f0b2b06750c650bbe467d06cd83452461cadac36dc62b42d78114e231e0ac08a6e029a8f6e82c20b26867d019f0b064241c493416b82cb4387c1c6c04ec144f04014d3a241bd1cec8e7b437801bd81c0c06f528930bde43010189809e49aef467d0d4682002125917bc84c20279235190d488cfa067f8367c1b4e6d4e08008bde465fa19b83b7084c203cf013c9199c9ae21a8d0400424b224b917bc8cbf4eac013c51a8c8d47435221a9519f4067e067f81a000cf80696035301ac81b7406e8035481ac01af606dc06d381a50199c8c77031e031e81d9e0780079f03e580fa007d402f882f9c3a849d614201065041f0c865003ef23ffc3ac4895602ee02eec095a167547d322be81476048d42f483de910ae05b0064782bec0b080fb647dda1f610fb28ffe07eba3f6d0ffc0fdf47fd81fc90ff807f443fb23fbd0ff287fa07fb81f711f748bce08e8106f8eae8560820021581102e9d5c0eac909c85dd875450994315a0ab018ca17bc89b6060f814203a9a04f24e758d46824b22eec12bc1aae18ad0bde4264018083a2a8ecf03c003cf81f2c07d003ea0750438521e32080084964e890748c127e8bbb0256874a818ac84ca0e9922158313a848d4b770d6f82002205d0cf88cfb467d019f80d24069037ef0db7436e233e80cfc0d1f06b783498e4a410010d2c8d2e4697a33e80cfc0cff034901a400d700cfe0c4e8205d10766fde17bc9561197f0cff1b5f049642b0224bc155c04ba04b7073e939fe85c80e7426b411d9e0780079f03e580fa007d407c3229ece7ec247d33642f6e0b8c05c803281cf08200213850d4086a1467d019f80d240cfb0246a20ec40bc1001084a04020e74273a4e72c33e81b7418ca39cc34fa177c86ce433f1aa782cc041643260267a0800849642b022f79197e86de46df236fd0dc08cfa033f033fc0d00067c068f81a580d4006a60356835bc0dac06e4037401a381a6c0d3e0358035ec0d9c0dc6069381a900d820d9706e701b5009e484f1485581308099009b60dfa8706038fe1bc30e24a72411d9e0780079f03e580fa007d405f3819880f189c94449781560155c04ba04b705790177c84e147c322f6d091a859802128100814f605c6023a2146809920650325f0496449fa6274095a6fde0800849645ef232fd199c967242ef02edc0974096e05eda7191091a883b023a2205d0998561a092c848a0e1aa1718387e1c6543bb03bec126e184e0d9a2265809980ede43b9229f80aa004790647814951c7c8e3f437801bc81d1e0e4e23dd1c4942002158117bc8cbf4667256502ce485de033682edc0cdc05580557028bc35481c4f42f80301c09c2842c02c71b5885ef22fbd34040611030801638d88c1001092c8bda425d024fd313a0817441d81070258470e020043b3c0f000f3e07cb01f400fa8188f34110460445fa1070d0e4125917b685ee425d06138384e8ecf03c003cf81f2c07d003ea0623c174c68222ce49b3444cb013301dbc877242a81bff86fd21bf90de00de706ef81c101cac05422beb0400424b22f79197e8408076702018080a0499024e03339309c0bef44cb0180809980c060757261a90eb48bb702a8011d037ee0750453f02e9ccf843a3c0e8860b60b6004954232a61e0382412350a5012060800849642b022f79197e8cc70330819d019dc055a02ac82abc17b48bdb42e306ea837861bca443f811041d3c0ea6075d82018080a049903a823add0eb084e142e4017c0177c88bb0328029ec27780b5f04cf21468322c86f006fd046485ef213e437740bef4308826f836de6efa0800849644670233c091a1da2092c893f4db0a12b4ce441001092c8bde42f80301c180c04e146538101808580856049fa41540bb804ad02468b9782002125917bc848a0dce02fbd09c28c07060301014080c042c082a8329cdad42f790be0061104df06e391d3c0ea6075d81d901d6e8a7a348b04944a00812104174125909f21b6f0db0a11981d3e0ed603bb01de41df604980773a1dc114f404860c8986c41176c0b974653a321909920ede4200a1610117604944d42064402978187a105d0400424b22e380b92058e4320020f8102e8afa4467011a0166c13bc051d899e820021259102e893f44cb81770190c6c46127e85dc172f1aef4c3522ad9176e1af6353d153d17b50400424b2158117bc84c20aed02fbd17b486d646d7236bd0db28bbb067d019f819fe068206a301ad40d720d3a069781a0409e28569449fa6378102e842a042b0976820022f790dbc8dbf467d033fc0dac06a405f7a1308279412590ac08bde4627031d90dbc8dbe46dfa1b8119f4067e067f81a001b0c06b6036301a901aee0b2e0279215a5180e04cc059da12b854fc329c5cbc16c85df412004bb410010ac08bde465fa2fbd0c4c04cd060381330180c0c76440ba1b811376042c0340041541aee0569466f82a782e0288e60c3605cc05cbc1581197e8d7606df815a519bc31da17bc8cbf436b01ba0199c985c4cc9a35d90c040cff035204f285ef24620d4bc33e8374418a017740c764c359860820022f79197e84c203ca83cdc09e48d464352233e819fe06e806df9aaf85ef232fd2bb410ab0d5c02fbd189c0c764cc981b791b7c8dbf467d019f819fe0d86037401b180d480b2e0667213c917740c070b390cbf436b236bd19f40cff035c81b780dd4185c0b3d0c768279227e90d4884f9467f828381b7e18ea1b760d4706df1a12820021a380d60683e0ac084c9054b0a3a824b2686cd4c419400a628cba46478518825d0bdb82b0235180d720db7036f013c90ad28c76427e0c5682b022ab852b41005125c8495424a211e011dc09070242901c8200a24b91cec873c473da1bc01bce06f6070301c200dea0495424a2241c090a1a5909550401449722f7d320a1a28024aa125108f008ee041721208d1b42f7d1c0c8706437801bd81cec0e8f0747047740cbc9492064f85fc824aa1251090a1a4b423a882e834b247d4697424b91bf486fe43780379c1c1c07040ae504aa864705fc856f22a9c66b41005125c89070242812a9347820ba090c06500cf1012511c0c86f0071d01c880a3014c61c1c87094c0721bc00dec0581310104aa470721c210e1286f006f381bd81d0e073c03a504774197c864603221a1f85efa38190e0c988b437801bd80c8c0644073b064202fe4137040bc1370ced410a840bc1b491b4e86d4467d033fc0d000dba035201b8009e2863a42840632851d228ed1076239e0da48cfa0cf904b917b5086e304d0b5f0ae9a41bd187e116c445b94b88200220f84cf433e81b3e17960e108de7039e062a4badc10010da486d4467d01a000d380d1704bb222f9109c585e08f20c8f0c41052582b02351d0d48867e067f81ad81aec6302080084f1420d09df87c3211e4191e67760a548a5644dd88ff824301940c6142a5c2b4c637840bc660425541ae91aee867e034001b700dc00c5618ed095f0ad30b960b9f0654836001b480b18859a0bdd0a37153f0856102f0481091b17c0422902b790a088a1e13ed0432105d0e3f4af289268a840400867d0696857708178c54106f824aa125111de0485105d06ca16df178417bd0cd643220cba82f725424693c237808dc190a14ce0a7f03c9211b828e412a92fb4335a1c1c980e437802bfc0e520e66039c83a1cbfdc15810a6c667a08982cfa0800849642b022f79130c04c403ca83cdc127e8aae023f05298c2e2548097b410010ac08bbb054b811b814768d5f4358a33e819fe067c0359034dc328204b042250817832801570121e299a08028bdf44f7a27b9138e09c62d270e764bb9a1bc019ee5f920b0020ba2f4a1ca6125c8e0e070f81c880e6c04aa4487829990b8a8b0e058789d7849722b5c1574055c0bec04aa8200a24b917be86604c9ea3a1d0e8886f00379038381c740722073b03a3c0e9a0e3f0255247740cf4090f066b229990a62864404e7827380a3085fc441721548135c08f70a4b0e0e095509bb047f0a5785db157d823f0a5685efa32ed0cbc86440323047752ee6074842fe21bc8161c09cf073f8c2f828d01ec1322c86f0071701d001d0e19214837a39dd1cf486f2037a039180e3c6452080286360b56832ed0cbc882e4322019180ada045003168505871d01c880a3014c21bbe86f0070313d28200a2f7d0b000aff0417217f10ca260b223c01b820cc08e8e03a517918c818bdf8447846086efa1bd530869295437801bd819ec064c0743839ecba742f7d31d489070c5ea12510c8c0644070321c192ee606f0037b017f11d1e0e8e2f77092e45efa62f50c8c06440c0705dcc095485fc4477032782906125609940997153f0534054b05698388a389d302a86f0037a019181d1e074623ff0bdf46efa37990dea86f006f381bd81d0e0749073d847743152065e4c21a32f90c985d363066249a2e4a3a1e153e15a61bce07080955188b08a1189585efa1981315018a90c57a1bc01d1e11dd066b219342f8e176c2e890bdf438883a1c13de8cbb4268979e88248bdf8330239d90e7886f006f383a1c0e9211dd0c4b0cd683280cba86ef882e84dd8137055b4100517be905344f7a10308b6c193465d410052d5a188b2893186b0b3d10ca2d6f16790ac105420f190c8f023c812551c0c8706437801bd81d1e0e8e23ff0560426498168b0608bf824aa579471fc1ca41d0e074a02ca247740b82197a0e0893d846f386fe8200a2f7d15cc0ae703d2a3d9d1efe85944c0da1cb10dec1c520b6216e62a3c36fa197e86de46df233e80cfc06e806ed019c0667414b453bc31fc5f7c100117bc857002b9059c824b21581197e8a8702a205698200216711074167a1d1e335a17be8e76073f017f1161c30be09bc09ba156d056042a6051c82a881464523c12202e2c21ec4ef42ded197c968f1ccf066046efa37990de00de7074381d2419ac91dd2fc511dd4bc70e068338216d02ce41940be3c1d110de438fe1c0c8706437801bd81d1e0e8e08ee8cba84e701210b9ec100109e489df4427821dc40bc586809e4964702660a9f8b0d04f28200a24b908d2046a04938769827109ee820021581155c053630090a9613f70bdf4388a5f1d0de00c9e2d2306160bf9089609fd0bdf470721c210e1286f006f381bd81d0e073c03a517bc823f014b112ec842a09c10bde45f7a30f90dac8cfa0db5059442f401918197c8cbb467b82dfc178c5f96125c8e76473ba1cf10de006f206f3837e80e1a07080be0012a9121c25ee0cf4335a0c8c16f20c880e87197d0644197d0de71c4d064d19ad0e764bb9a1bc019ee0e870cbd074a437b07098330238390e1286f0037b03a1c0e941750196f17c00955040145efa1314098c0f2f079d813d50a8207114ba18e27837f25d2d1bce09c72ba904840929045208c3056948ee8155456f417f123ba5d3217be8dfa437f21bc01bce0e76074781d14292417f20a942b7a2c60161a2bb5040145efa415c0b2c859542fe22bf80b1020ba133e14160de01cda17bc8cbf46db81b780c728bfb2f030c9e0bf90b0e0bf916971caf0bdf433021ca51cae86f0037a039d81d1e074602fe2335923ba064c0cbd06f01d1f092e433022a3c0a920f474b69a271813dc96780a21061c030d0bef83790e5f83370c568a90251dcb06410050cc08ddf039b03a3c105c8cd64587824380c9a17162c5e16520cc08e76439e21bc01bce0e8703a497638200a1979252a0746437a0389c13de89ee426812f788ee833590c9a197a0dfc974b4b6da379c09cc575217be8e0e438425c690de00de7038881cf013de89ee426890fc83220cd684538461865f219182fe4327832f42f7d1bf486fe43780379c1cec0e260b9d05fc837801bd01d1e0746251f0bbf0ce3150a17b70494453325c94703413444f7c1b340da45cc61b7c86e0433f01a000d9c06d405df0bda864b8ca78391239190de006f2039301d208f74452862b41b792e028cfa2ce506f00e4508ba0b8f96f582b0218c40ab2285e125c88a7022901f481f1e12aa08028e0e438421bc01bce071106f3169485ef218982da831da197e86de4b80a33e8177406e8199d155c17b70c4e2de906324667236ed0cfc1ba6083011322a3c1672145e14720dbc86e0467d01a000d2c06d40aae05ee85dd961185dd018a00bdc950c18df0b5f08cb061c18ed056042b4055712dda18ea121e14c619f41a4a27b21a5a26a82f6e08a412aa16be16a208008bde436f236fd19f40cff033e01b580d82081745f7a10d80c340582163d040146fd21bf90de00de706ef83898b4a417f8338410052d72082e46efa1bc01bf444f2197e86a606ab01ba009f00cce4318850a865fa2cb90b320d864362233e80d0006de06eb018e50c62333a165c8cfa1b0d04d00b5a09ef84f7a27b9138e466a08028711471321bc01bce0ddf037f169686efa37990dea86f006f381bd81d0e0749073d96a0886422e580dac93540bdd0bdf433024a5523ba0c9e0326832f90bf88c8719ad06f40e8d082e422804618ab6882e84172269c2fe439d82fe41bc0743c1bc83a2432fd0da486d4467d01a000dd006e02cf70496465fa2ee81776587a0de438be0ac0856402b0852c8282215a851341830677c10d040bc18e50c50333a0a9c27ee229e38da13de8c8f09b5049642f7212b424841259197e86960374055e849fc59502304157056f44f6c24a42bec2cb428b852bc1005125c8729472ba1bc00de80ddf070701c14223020ba2c18867c467f21a0519f40cff034101b780dd406d92a8b0426117d0401457f020fc0b2c8495472ba1bd0382c17202b5005ee45db858445edc158117bc8cbf429c8565119f40d46035c81b7809e484f1463b218e90c040c1f0314813f017de856946d7a19d8af6c1ca5219220ba0b90580a161e20ba0da486d4467d01a000dac06e8037015ee8200a1ca51cac86f006f38377c1c1c06fe0843082e849fa33390d3286821baf13be0801093f48048daf820c08178318018c417de8626199d0a4e145f0496465fa1a580dd015a5127f04004433810e040bc397d0de41caa222e20ba0de0397a0800886f04330817824b232fd0cf88cfe467d033fc0da40d2f0375056a00bdc8bdb4ad3093f82e902c9908028494424aa10c0a24419d82b4c4320aa2c33fc0dd4333a176e0675199d093f446f0490824282c3c5c341bc8703c10010b900490448fa11c011f6205e1d0e32ee0b2a95d50b5105b116dd06d2467d01b582a4056f219fe349e2a041cc61c4c27ba174e10812ae106d2436a233e80d0006d6037401b80aa2c11d824ac25dc24a4247d12de2f6e0c480afb02e885968200a27bd13dc84d20272082e84770495823c892685ef2369d0da88cff034001a900dc056ba17bc8d164346233fc0d0406a40370813c509e48c76431d2307c0c042fbe0b9005dc0bdd0bb702f20cce834615988200212590dac8daf436ca33e819fe06820345034bc0d0208bf4230222380890545a08008bde433e01b580dd0154546dfa33fc0d4804f24278a1328132c081744df0bef836921b5119f40680036b01ba00dc015202a8b05c80bdd08b702c305a882ef0cce824b224b90ac08455045d014310954855804ab093f8200a419c212c20ba09a027be18ec863a4627818a4ab2c33e80dac06e82a8b0bde465fa18c00c620bef4667236bd19fe1baa141c13e6092c8560425f025f849fc1a591a5e8699467d033fc0d0406de06d78375caa2c12590ac0914e44ffa13e50aac05580517824fd12ae147217bc8cbf463b218e9189e062905f7a317c667412e82f2c31d909e48dbf467f86a4867d03518279410b082ac1581152c04c902b4a1ae51aec8cfa067f81b580d48152013bf15111b7f05840b290cfa0d7311870d73089e117d0cfa033f01a980d5204f913f50bde461b1466833f06c683692369919f4067e06c301b18165c167a127e8456102f13540dad05800b2d055109690cff1b9d096716f511b313ff0b7f0b7d0580084906e0434006d486e7233fc6d3c277d109e13ca154c141219f40d560a190596437807298a7ea38190de00e7620df0401424aa53d4105c88ef07b725005239e41be0dea86f6073d906f824b21581197e8a8702a2015140a8c0eba03af01dd41ddc0795079703e1c0f8807ca049d0199028ca1495430c052a81e8c85160a608100529a80495423c044404174100517be8e064703a1bc00de40ddf073b037bc105c85fc4977018180c0a14c308490401480f092e8200a377ca24422dca5fc492c837c52e10b220485024a210c91c0c86f00df3040145efa41b108c886f0037f239d81bce05fc4382039580c0a049442180b268200a24b9221810fb473b21cf122d886f006f3810301c0c106c4384044dc092885b0045b812081f1c84614a4a04aa8a4614858222811489e84198123ba0cbe432f2321c0c9c335a22848e06437801be4116e0485058784328200a44409f8c38190e0c86f0037b03a3c1d1c4a3e08008bde426f026ec17de8817436ca1a08340c379c0e92477608008bde440ba19f10d028cfa0341034181a8c06d9043d82fbd132c13ca18742fbe136c14470a250158117be93ba08b603d190bf885160a18a14d414dc0f7b47b7a513d1c0c8706437801bd81d1e0e8e28770401424a2125514bc08ef252d116c20df0495423c082e8200a217c08620494470321c150de006f4073b0395c20de0b5f0b2b056049dd03d190a2c1431453703dbd20de11dd06470cbe8200a158117bc8bdf49f721860186c0c3a05f7a1b591b5c8cfa033f01ae41acc056944bf83c39174e13f60a05a217c08620494470321c150e0c86f0037a01bd81cec0e8f072b83a380bf891dd02ca2303c65f44ff127a48e06438321bc00dec0e8f0747047740ca0197a125c8494424aa241808ea12aa1ef684ec4294a387d11f4492a1c0c125208028bdf430b04a5427de082e45af909685af908189e483c3927b48dfa437f21bc01bce0ddf070701c109f1c46cc6a3c2e7c0802892e424a2125510be082e423a8241c25542d7c985433e836f438191c0e86f00379038381bde4316090c0b9f092913bc1ead05b004538465831801ec516be08bb08c9040042b0225fc0ad286b946bb233e819fe067c0352013c5086a043a102f062a08da10598200a158117be84ee097484e8113ce0c26087da40601cec8e7b437801bd80dea130b428a014540f628f5644e3020b908a00461422e014388ed410050ac08bdf497604d9526e2137607b7a4de8203009ef486901c450e248e27437801bc80de80ddf073b03a3c1c7e074602fe247f01e1c913d029b020b91ef684e208ee832380f62865c48d8a14b8107e149226de89a60378037e89884158114de05340787249247bdc2f7d0bf04a9a1bbe12a64200a1581134e09a6041723dbd09c805341ef70bdf499f84c1c268284c809a9a37e90dfc86f006f3839d81d1e074502fe247740c100b9e197d0cfa0da505604869044f4241e119a078723d5912fe114e42b4a18a80d748f8e433f016c00d520465422289fa880c040b4985c2fe82670101804f7a1c450de00ddf2617040145efa132026468dfa437f21bc01bce0ddf073b039580bf884e60617020b909a0084707ab22c9d189e0b56229d040145efa4348262089c70273018580f6291b14210020b91bbe8de643780379c1d0e074908ee82e7832f42f7d0bf88e7b437b01bd416be4bce25e685d220cf067e1aaf040045ef23058138e04e505f7a1ec51ef68dae433f01a201aae0d6624b109a60269017f109cc20ba1aee8c76434006e08200a119108ca842e041721140236e3d5a0802892e497205608200a24b90ac086180967a14500a2a07b147ab22718138e119a080c027bd0e228712437801bc81bbe0e0e0717820b908a00461422e014388cec48880f62840142b022f7917be8652093e24a990bf00bfa08fda33e80db406de061f2305c25540f0e429b029bc1ef68f6f427202698191c101804f7a40b421a407124417218e50de40581031281cf83054158123fa1249088789ef8200a158117be928e0787247f4174e12490928227bd1ef684e6030b014d01ede84d204172377d1bcc86f006f383a1c0e9211dd0cbd040142b022f7d0a6c0a6f07bda3dbd09c804e502fe239d91cf686f0037b01c440dea09ef4269082e82b022f79248e8bfb02ff02ffc24c40f0e44bf815a50d7286ba467d019f81aac06a903580142513f60a3a022a83d591ede8b5f04cf840602324100123fa124904f7a3ded24aa8cfa0687835580d6405094294a10a4457c1aa01abe09fb051d044e07ab4100517be920f42fe2217c1cec913f092904e40272920f82b0247ed19f406a8035c81b680ad2897f0787248b921908dae433f01a201aae0d660284a115416be046446fd240610de004c8073b117e85ef230f9182c0c1703060483d0a1484e4035623ded19fe0d670a55056045ef21388138c09c707bda483c1e1c897f029b015a50d728cfa035901b580dc8052a4864018308ddc100517be91fd05d3827bd22d805fc44d381820105c8ddf46f321bc01bce0e8703a48477465f4114028142e9c8c042e7c8c042f791aac06d605f7a305c0c1a142a19f4067e036901b400bca2f6e086c0876102f11dd15bd0bde435ca1ae919f4067e036b01a180d520bef42268313c4ff41b810ad286801aef04aa422e11478330233dc19ec335a125c8bdf4388838b813de8a07428121810154c05fc42552406439e446c836842f7d0bf8918d239306f01bf5092e45efa17f123348e77439e222d80de40de70230a38dc0e1004520280114484db013881ef6864a0a55044502288464888b445304ff419f8354c19f86d74118508ca84550284a35591aae8cfa033f01b781b5c063a48748c7686f3873c8497237e91bf686f00379038381c5e04aa4553050285e7897b8200a2f7d09a004d10417217f10dea86f61cf70f8e46df218a80cfc06a913fd0dfa43780e76845d84618201044d837f046585f7a33e836b419f8358419f119f4341a13f489fb4315044d889d9160841b844d82002158117be85140284a1429115e8c6e0214827ec1eac84d104cf817f11ede84e508a80f7b8812a1005125c8e76439e239ed0de00de7037b037e81c0c0708037a91548200a24b90e228e264713a1bc01bce06f406ef838380dfc0705041721251092a883f229305340a5306f00e2309fb463b21aa50cfc36fa0c00195a08ea42b60c2417f2125c8e0e071b012a915761442090a1252092a8e7643780e0683780e36845b82d7c23241c45208e86f01c1d099f1edf040142b022f7d0a28051503d8a3d59217e1125041721bd50dec0e7b087d827bd13dc84d104e385fc849722718116c09ee4230a43ed08a40e76439e21bc01bce0e06038401251090412aa0ac08450022883d591f1c851520b30b5f20cf0f7b429a026987b7c10051bf486fe480c21bc01bce0ddf073b01c101c4c10fb024a2125513dc8422042f882e827305fc85efa311c0c4217f208008bde458fa2c7921c20c1e040ba15e05f7c158117bc8bef430701955194c8538190d0bde45af022ec1f1c87b14627018c05f7c2d7881242f790cf88681467d01a080d8006de036c82c790c748c76460f018045f7c433c31d41b7831d42d5816ae10241f1d0bde458fa2c7915de0c1e17df09c613dd06f01bbf0bde430c830dc5f7c24b908a004244230a11d408b812aa0802892e4388a38991c4e86f006f381bd01bbe0e0e037f01c14208e0494424aa20b908ea04500255225dc230c1259197e85d502eb0bda824a21255120e08ee0955056045ef22fbd183e04f04278a29b84cf41259197e86650333093f85efa181826c4100521160495438221c151bce06f4037f0395c08ca84210b2d0401441f8211808ca90710b2d092e4232a1191114c045a09550401483b012510e08870546f381bd00dfc0e570232221782cac1005085a04300232216550dfc8de71cad0bdf4311030fc2fe410051bf40e060232210b424a4377d1bcc86f006f3837e81c0c0708024a21255125c84654232212c412ee12aa16ae062a18ed05b002bf059682d6018782c74100517be903943780377c1c1c0e7604172411c13de8c46031005fc8200a24b91c4c8e2746f381bd00dfc0705024a21255085a04820230a12c4255410051c0c0711024a227bd09e88620042f840b4417413d10e0a86f41c4f0bdf46efa1bd50de006f60388839ec13de8c460bf9040144972119108ca88b7045d01144114c082e4255237991bce1c2217be8dfa437f21bc01bce0e760713027bd09e88c26062385fc8200a24b90884088608c30cff1a5f049647ab03d7849fc1001092c867c034b0205d0f9a24fe

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19203 23298 == pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19203 23298 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.holeEC 0 (by decide))⟩, ⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 16 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.holeEC 20 (by decide))⟩⟩, ⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scIncC 3 2 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 2 (by decide)), (sz.scPropC 5 0 (by decide))⟩, ⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 7 1 (by decide)), (sz.scPropC 7 2 (by decide))⟩, ⟨(sz.scPropC 8 1 (by decide)), ⟨(sz.scPropC 8 2 (by decide)), (sz.scStep1C 9 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 1 (by decide)), ⟨(sz.scIncC 9 3 (by decide)), (sz.scIncC 10 1 (by decide))⟩⟩, ⟨(sz.scPropC 10 1 (by decide)), ⟨(sz.scIncC 10 4 (by decide)), (sz.scPropC 11 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 11 2 (by decide)), (sz.scPropC 11 4 (by decide))⟩, ⟨(sz.scIncC 12 2 (by decide)), ⟨(sz.scIncC 12 3 (by decide)), (sz.scCapC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 2 (by decide)), (sz.scPropC 13 3 (by decide))⟩, ⟨(sz.scPropC 14 2 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 16 2 (by decide))⟩, ⟨(sz.scIncC 16 3 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scIncC 17 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scCapC 17 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩, ⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b80 : f 80 = false) (b88 : f 88 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b121 : f 121 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 113, 128, 136, 145, 160, 176, 193, 201, 207, 213, 215, 234, 242, 249] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b56 b64 b68 b72 b80 b88 b96 b100 b103 b106 b107 b117 b121 b124
