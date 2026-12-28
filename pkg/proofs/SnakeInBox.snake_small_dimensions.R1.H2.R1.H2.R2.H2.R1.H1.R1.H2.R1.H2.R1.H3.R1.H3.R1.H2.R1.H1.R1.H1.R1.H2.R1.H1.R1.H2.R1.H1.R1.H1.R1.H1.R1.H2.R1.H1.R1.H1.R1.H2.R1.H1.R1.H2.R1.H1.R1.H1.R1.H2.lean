import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869320014209030)))) (.fork (.fork (leaf 79791760605869320014209028) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719893927177397289094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47832447049751))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 48929945346069))) (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867)))) (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 1417261))) (.fork (leaf 24741897609229) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 103915460059277) (leaf 103915460010125)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 34637770743823) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))) (.fork (.fork (leaf 64325524299827) (.fork (leaf 29140480991253) (leaf 64324987412501))) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)))) (.fork (.fork (leaf 103915996995733) (leaf 134702859460787)) (.fork (leaf 99517816152213) (.fork (leaf 103915996881045) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279))) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258007)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841255))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 96114251522628260181950494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926090784102505085681668)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 98531217821732469624815622)))))) (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964805))) (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 48933166948361))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789)))) (.fork (.fork (leaf 42336231399437) (leaf 51132727140421)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 114912724033677) (.fork (leaf 130306960629957) (leaf 121509793800333)))) (.fork (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 52232238784583)))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209))) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 119311307415701))) (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 52232775721031) (leaf 65427317923927)) (.fork (leaf 52232775720983) (.fork (leaf 65426915254343) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 122609976533143)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 1826911) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150))) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 141302345490653)))))) (.fork (.fork (.fork (.fork (leaf 141302345490641) (leaf 141302345474257)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129722695761)))) (.fork (.fork (leaf 62129722499121) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 65427854778423) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440393817) (.fork (leaf 66528440393785) (leaf 66528440295513))))) (.fork (.fork (.fork (leaf 66528440164409) (leaf 66528306077785)) (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8389615723) (.fork (leaf 8255332411) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816747) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 141304358985975) (leaf 141304358985967)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4210959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4227361) (leaf 4325665))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))))) (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4211007) (leaf 4260159)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))))) (.fork (.fork (.fork (leaf 4538783) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489681)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 4555263) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206)))) (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 98967723868206)) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))) (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 117661435084876) (leaf 14698512460)))))) (.fork (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27c98fd88294a779330e1047d4af2615421e8499e4c7554185123c98b9885da43ef609bb04834972610a609729ce4c30b42b5929c99bf087dea639328090f954872616262a5105d94bb263de20c289b64c76ec2b7526c98664822ac2f560c290bd88276279932c010fba4b3262e9624c89a64c5834119924c985b58201271930cc90bea82cd4185217a90f054bd26529237498bbe876cc17661dc304c287dac11d61d4b0ba589fc43a76283094a4c30ec2c761d4b0465854ec2bb60b131d24c7b8c12e52a498aa587d2c3a9608cb061d89fc4167638309c24c5df42d26168f05d98a74418761d4b0aa549e267a620a489dc4cb8c42c912b898ac085bc4185123899cc482c4a7b131db316c4c25cc18761d4b0a9d4e6263db629898ea58c6262a76097290c4c33242efa166304b1826dc3e1e0cfd05b782c4c3db609db0aed8752c2e9608cb0aa587cac3ed6091b06958226c53a22e310b248792441620c290f74894262dd215849c84c560413e20bb10614484261002177d0fc18310c1486380914e88c02477e215810f508333471a2089a9c04c552c50131d4b13f84c0264fe21d4b0f958b8c449a2164893f8c7b6c16253bf193788fbc45be21d4b0b8d8e7425be30cc90f958b8c418521ee90bda8ecc414353ef1858c82ec46de324d10f2449bc62d6a32f10bb68324a65e308010f6d8276c2bb61d4b0ba58232c12d60b6b0695827e43c921ec1060249dc61992177d050182d6c3eb60cdb0ea58232c2d961e2b040d8786c2e360bdb061d832ac15960bb317188a7442c921e491058830a43dd217b5060582f1414a52071857182c4a7f6334d10bbe4bec618a60c709bd8c5df42b0a1f6b04758752c2e961edb061d85d6c79a125b185d987e0c140529b18ea885aa2636309731b58854ea7d631edb1758c752c3ed536b18ea58ccc24d6308cb0aed88cc255631d3b04b94cac62efa1f2b06558752c11961edb061d87d6c79a130b18bfc856124163080105d8856042c1a1ea106664ecc61196089b1ce84ccc63db623318bb68224a7a631e2b069585cac3a9608cb0b65854ec2bb6093b12184b8c619920b19068c830a274631f2b05558752c2d961edb061d87cec48630b131c18c2ecc50631ff304b94c0c62efa1e2b1b2885df42e5624d10b6587e0c12760bb291e8c3324175217a904b987e4c6c2139d18bb685b3253a308010eb087d842b013ed18bbe8552c15961d4b0b6587b6c18760cdb1e68c2ecc140634d18fc182c4a49a30d2b1c68c232c2bb60b129868c7e4c12e520d1846587d6a7ea31f7d0fa18330c3e152751847c85e143c0a15f899a8c28e4187209d49ea8c7df43df20a23047c4954610021f4b0b358b4842b01215185ad8280a7ca315ed0ff64b9462bf21f849b28c280c4ca31d4b05ad4e94616262a519d88858ea64a316d305014894619961e6a9e28c752c18752c51861d8d1463a9615ea9228c31cc2c2629a09428c33ec742217bb059e8be462dce0b7c9bc8c76ec4f230c070b544ee462fd21e3095c8c5e843fa133918edd877ea47231f7d041187f0c1715359185d082cc24b230c730ffd8581c2d76087b05138239c2f2e1f7505be875f4167a27e09148c586477c21f75059e8349c16fa087b0f734c246159a20918aed8232c11352f118bbc8324c2cd63b1184658576a562320c10b544cc4618e60c070f1382b9c3b2e29e10b54875f42c3215bd0fba8b8462e160bf29b08c238c3c152611900887dd274230c730bbd833ec2d7617bb0ffd8265c2dce16a905f9856f43af920118f1a82fca7fc30b7d19d0876b26fc309bb0bd349f863b160bf29df0c31cc2b7a161905f987dd4132e16bb0513497863b760ae69cf0c56f417e529e185738765c43c32c0105be4fb862f66082304394db8618021f7d052c82b5c3aee0c2f065782e3c2e8a0b1113208a38611f230e18edd85e1a41c30c010fbe82df411ce0ce7057385aec13761dbb04f38599c152e08730bd98208c3b061ef50efa87fb25cc30cc90fd4821a43c153a618eea820542ac93261860087df4192e16970b5d85eec157609e70fc38760c63820c790b7c89e863bc20a110ba04ae866c420c9299d0cd4842f4d23a18ba5823ac3d092da18fad8232c167525a184cb8e6862d7608e694d0c242c3fc531a18bf982fca4343177d0aa58aa844c4136a18bbe87cac58422aa18ea58598c6b0122a18fbe8250c2e8608729a50c346c16361d4b0ba587b6c3a7631209f90c5824126a1e189b90c200468020cc89d90c232c3e952b218f16820b266431dd5060a879927a43082d0b364b48612720b789a90c26ec19cd252184dd85b1a724316bb055d85d026243177d0b898224c2cc636218fc5825ca4c43154b0fa58a8863a9608cb0f6d82cec40412c218f9582aac3a9616cb0f6d87cec404309730fc58224a5f830cc90baf830a24f830cc90aaf830a257830c990f4c85aa2478309fb0efd85aec3b76099705738a70658021d7c98e0c7df42f4615a30ec14bb0619921fc904b949b063f1608e306494ab063e9208c904848f3062ae217409660c7b6c3a961d9a9260c5d2c13b538c18b9885aa42ef620c18b5d87fea7e830a030ac08336c2d960aca9da0c30043efa0a79051185d0414421ef89aa0c25a416f925418ed185be272830ce30b894a5062d761dbb055d877ec2e8209090fa4499063b2e2c011fc04a90618021dfb0bc38910411920a21047c49106180215bb0efd85d043c121f489fc0c23ec180e0ae713c0c5cc416621d7d05be828643ad216a896c0c5aec157535818f6d85c4a4b030b43047c4e606122a1ea30bbc4c6062aaa1fe50bda4fa06180215bb0efd87d2411921e091940c25c42e8122818ec387e1c2d7617bb0ffd82fec2d520a090fa4482062c8a16849f80c7b8c16aa16049b80c21e42e812701860087df42fb21fd90ec18279c2bce1de70b5d876ec10f6177b060387eec166236018b54857442e813a0185718581254031dd50b9a823143f893c018f2287fe25803300106394d0062b020c290fa58232c1955300185258792c17e5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23d584a885d027bab0801066489954116a3955116a85a042d221e9104db8a6a43a960c3b12d44ab564b420bf2996ac768c3b0522d5971887cac15561d4b0b6587b6c18761f3b05d985df416261663141849d56137a16a89daac31cc186a0a3511aac5aa417e61607043d85e5a4aab16bb04cb4e5561002177d0fcc821643eae2e3111d0822aa4cab08010bbe8d15412021f010f7e877f4434934558bbe8bc54652a39951e8a8258c19fa09fd05898fd943db615db0ea58232c1a5616490f2482ec44ec939958400833242d221e9104db858041602229910d28e9446e9132958400833242efa16631e8a85a443d221601058088a645e9221a4978ac20042efa0cf50680822042dfa15fd10024f45619923d310b24879245fca0bb10bd8876a417522299160a8a8543a963c14950ac30ec17661ff31f2c4f0562a763a48960ac2c4c13b615db0ba58232c2f5625511ff2c27644bc92fe584008db9443ca31e51d02825cc7aca38050f60877044bcb160505898a79649820b6a98f2c2d54471121e58bfc8bb927dcb0bc505d94bb96740a3a489b72cdd9445ca3a0517b2830ec706122e58bbe8582c4eca1d4b05ed830ec17660bc51072c7e0c14a53f6593328e9e25ecb1d4b13b24dd9650122765866487cac3ed60c290bea894227acb0bb3061d828ec2c761d4b0ba58232c3e560cbb050d8e3242f692665840085df43e02088113d28598c16261edb0aed8752c11961fdb0695858ec2c9220290ed949e962efa0a031e9882d6c2eb616490ea585d2c3be215f1061d820ec7f9121a5840085df4484a0cf51a528e9e43f3208590f578ce145f0a30a49a52c20041992177d05408afe2614b08010bbe8e9e42f321f99042c87abc670a22451a9282ecc3fe621589a92c30ec14761d4b0ba5854ec123609730b71858326c4b3c4506494989617660c3b051d8c8963a96174b0a9d832ec684b1e0b04b94909610020cc90bbe880142f321f99042c87d5c19ae15770fe7828bc115e0aaf0f57826bc2f5e338505648be145c0a1dd511628752c3c561d6b0f24876a4780122c58664858ac2a760973192282ecc1476093b10d485d2c2d961db10bd4832ec2e561e0b0b2485b8c10120d2f0f0e824f45c8a39990f17823b474892e458eb68e9146f521e2e9d22c7d743c1a27689922c7fcc448b0b131e22cb32413b52c45856385b1c2d7609bb0ffd8265c2c4e2bc11e644be1619920b3505d4879245e0a1e2a99c2c3324750a0bb3061d824ec3a9616cb0f9587dac2e560c290b2485f542dd216849d42c3324510a1e490f158752c3e561f6b061485f543d0928859c028f814166a27051782c752c3ed61e849382c33243c56164904b9874ec3e76174b0b65823ac155616850b74830a2420b1f0b05f94f816740a09729702c5ed43d0a2eb1040d4e8161992153b0f9d8752c2d96081b05558f4e2480b17d506144e01618160853179c831c2400b0801066485df477323af90b408afe6136e1ec905018f4c416b61f5b0f248752c11960c2b061d82cec176609730429831c275f30801066485df474f20af5123c833342e361f1b044d8326c3a96174b04658332c3e561fdb0bed8576c16561e3b0b24879243b660bb3173c830a43de209f10ee94b9e62f620a53133cc7fcc16253a79840085df42b02154b1f688752c2cc627f0923cc20042efa08f50b7a858dc17ee0b9f041f828fc3c7e093f0b9f8277c55b225390bc98eae46372215894dcc75542f6931b98ff987d746de21db11bcc89ae616da1dde9d5cc33246a720c0b04298bce418e21e490f15834ac3a9608cb0f958286c7a712f398664830ac14561d4b0ba587cac18363d39861485f542f6935399bac833224a730cc905d9830ec1476163b049d886a43a96174b046585b2c3b62162b0f9587dac2a760cbb050d8576c2e56164919ec830a42faa16e90bda8c2c4162533d9866482b24175217a90bda87d743baa097304048782c3c3a16e30eef87834127a2768956ccc36417660c3b0b1d8b3663a9608cb0a9d8576c51b33a4906494c366199217931d2c885646eb331890ea5878ac187616490ed9825cc3e7616cb0555830a43de2315984f88c7a242b329891f2cc78ac17b61e490bd88294a74b3080b0ff98324c3eba09db0aed85d2c1196159b069582cb43c921ddf0ed88de663c1a093d1f344ee663ada32991ccc8b6644b320a3e96ccc20044342158092ccc5bb413bd39998bbe85b3440d2171b064d8598c3a960ccb0a9d878ec706132999bd4891a24533177d047e833f415fa16fd0f7e8aaa460623ed10b248792462321df10af88dfa44bd20bb3061d828ec3a96174b0a9d832ec47a131198400833242b021ec91e0c8314c61a20c710a9d8752c18553c1985d9830ec2c761d4b0465854ec2bb60973047182c4a5fd30cc50af24dfa610020b010b788a1a257d30abb0add85aec3b7608e70ecb8a7024bd31f931d34876cc63d309730ee9874ec2e96083a9b74c30043efa29e10edd856ec2d4e0c670f338579c2e821fed0ec182f842bda164d0ae64bda618ce1e671f2849da65ad22bc114f0876ec18ce1e6710b44b5a63ff60c070b5d876ec14ce0c6710b4c57b410393e698b0e8d0a414ce20c115e04e9a62c7608cb0aed8fec244d30bb30f21828ec2e960ada9234c24dc2dda16b69434c332465620c289034c5b3441220c9297d4c5d2c2b3537a98bb688cc4412216cc95d4c30ac18762fb105d94f6a618e2163d0aaa8782a4b5337491bd84e6a65b42097294d4c7dac2b0931a98ea587b6a43530c3b049d8752c2d961f2b0b958c2a2555308010664822c419621fc90f8785a3c4f1138a99d188f4c461532e310f24482a62efa0c4304218dca61766272995288324a76531e1b0b064aca63b6617c3061d8752c2db52d298bec824826a53093d0f2e8e4a6180229e10edd856ec2e8209510b9885dec19f616bb0bdd8265c2dce21e09614c26ec3df5342994f08587470531dbb0f334a0a6164a1de49814c294c176520298af88bf227f931dd30ed94bf263be21dd29be4c752c3c55) (ReplayFast.packedGroup 6 0x1595042585ed26a870ca70b5387a9c2d761dbb0bdd8279c132e0ae70b4b88ff274871ef105ea8799264871f2b06558752c11960a6b0fad88bf42ef1284384b98c10e3dc608049021c5df4138609b897c1c2b8c42a13783912885de24f071f7d0fdd8e20c10f60ba304d18779c3b05358385b0856024b070b550bda4e60e100215810b708860e2a961d4b04e54ba0e3e560c289b41c2aec2b7616bb0edd827ec180e29e104648d20e12d216a89241cd14412c93883855d856ec57d216bb0edd8325c3b2e2d4d14f04ec0e3b520a049581c33ac2bd61f450f324f40e158a16bb0fa34d40e3a8a0b6e9281c20042eb608db066d85d2c199616cb0ef585bac159632029501cc7f4100132038ac087d142be21e649601ca78416fa1dbb04738339c118e16bb04dd82b143ff609071bba85aa416e2176891fec7df43dba0b7d0ebe8b53473fb09a305d18760a63fb154b125a856027dfb0b79040085df41a722d2105018ccd42b0122fd8bbe8228c58f92cfd85ad87d6c3a9608cb0f6d82cec74922ba09fbec2d642b012f7d8fba8289c124e16bb0bdd8a3d419f617309ebec79ac5afb3d5d0b244d5f618021f7d052c8596411f1317d9d9082cea42fb31a90f954f9f6177a097c973ec31cc157615bb0b5d876ec3f2e1d9710824f1f67d5a29e0963ec2a8c1405347d8ba0828e43d49387d8edd8765a50fb099705f94c1f62bba1edd04a74fef62e8a1f7497dec7d2c2b0137bd860087df411ea1ef504fa8560c146e1df705178767c2f3e163f0a9f874fc3e7e08bf04208790412061f0315168793c78ba094b0ba28dcf2497b0c730b54828642b7a1e3105f982cf43ea1373d846e8acf24e7b177b0ec38f072567b0c730b0989904595a1dbb0f6382a5c607a1f75046a8335474220b3110ee8ed7414321d7d047385aec2c2e0997052b8284c17e617d305c54c0f63f6a0a351dee8ed5412a6153d10704ef7618e62d5d0b98859a43ad229dd05be8254c55a939dd8b788560253bb17b3047282a9243bb0bd11d56831cc3ff608070b0385aec1376087b051387bec2b8e17970fba8335417e617d313ae82a2417720be493aec2d745a593b5d8b548201c13761d7b0fe84f57619960b2a96aec31cc2ef60cfb0b5d85eec132e09270b7387dd4146a0bf30f9e8237416f9325d85dc85e1244bb1d8d0ac04f17610960d150ba28fc7418ea0a4b16008265c2b2e0b970bcb85aec137617bb043d85dec194e1d7b05a38785c2c8e1607059885cc4513a329d0b5482f442cde164511d64ca762c260a290aa8857e43fa20bb91c4ec304c3f09289d8b9185a8c3b9a15de9f8ec5df4483a166f0b2288eb42e4616a3065187c8c2bbe0a030ee682d6c3eb616a704d38752c11961dbb043d875ac167608fb04238f0762e621ef90fc8897d2483b0c730b09820d4177230ed0514823543eea0a270f138249c1a4e2cad0b5d876ec2f76087b06238751c16ce17870bf3833ec3dce16f9047c85cc418c615d90eb4875742bf2157d0fc28562c177930ed9eb687dd4144e09270b5d85eec3ff60cfb19b6c5aa417a20b309eb6cd9b417a20b310bbd823ec2d761dbb06238751c2f0e27509b36c584c2d52386d0ffd8b4b42d761d5d0ec382f9c48db0c630b7c4e1b62d521ffb040385aec13761d870f7d8571c11f20a890f1287b92475b2ead1ed6c577c3eba31ac9ad6c5cc453921dac9cd6c2ef42af929ad8ea8876b2635b26410ae68fab63b7616a69756c29747a5a2a4914e84eab63a8a3e7505984cab62ec21561152485602595b0a2704938349c2d7617bb043d87fec19f61ee713c04dcb614520bd10598833ec742217bb19864f4b67baa166e9696c31cc3ff616070b5d821ec144e08e70bcb87dd43afa0cd51d16c7af417e52a2d8ba2890b2645b08c90fa4859c442e92c2d8fb68d0b613c60c929216c584c59ea21f50fc88c5341a120a090fef85aa43ff616070b5d821ec2cf6177b0ec38289c194e0be7064b85e5c16622c0104688212c599a24f504ee85774619a15de9666c584c2a9215cd0aef88334619b0c631bc648336769a1f751daa85b9412a617b29da6c31cc19aa1f2505f985f4c2f652d4d8639821cc3f660d0b0f4582fca629b084b1a7a8584c3b62218d0b5d859ec2ef609fb0ec382f9c16621f490468827742bba175d0aef8318c3fbe378d8b5187be42bb21f510bb6826343c8a0a2d119887b6c3a960a9b0ecd8f482431b1ffb05838271c132e16a9160087da4186a208d050c8b2d413ba15dd0aef85db42d463d0c9046c31cc16621e19067d856f42f760bf31986c249c19aa1f749e86c332411a20bd1050c859bc2c8a36a11198830a43db609db0ea585d2c3ed6153b0f5582dac67ea1dbb0f1382b9c3eea157d0b2a82494107a0a690f72822d457eb1e390ec24cfd62c2617870bf38318c3df225f58aac8e7d67e02097294fac232c2c761db290fac5cc42ef608fb0b5d876ec3ff61dfb0b54828243ae21d48967ac59c469eb0cdd127ac232471eb339113204a3d618020abb0ffd8fdd62e8216510b544ddd618021ebb0b6385d0410421fc104524f5d610461de496bac5d4c2bc61f0a92bac7cf43eea0a3505f94c5d63e7a0bf290bac28242d513e7585e8820d42d522675846a87dd274eb1d830b928f54264eb0c010fbe8584c2b761dfb0bc387b1c2fce17410bec825c43df23d51047c8752418c60ce511dac550c2d493db5860085ac43d620b490ba2877ec3b7608fb0b984fad6152a36e0975ac27ec2d7609c6935ac300445021f49047c827ec2fb23920965ac8f043e9134b5979a82002496b08010bbe87dac16b60a0304b18bcd6579215849b9ac5df42cc60b129d9ac55b416da082c999ac23642ef123358bbc8232c2cd52d359ea88760a6a6b08010b248792440523034989ac74f42d5121358f06824f46f3208f11b74498d661220c929d1ac7be47aa232358fd18760a446b1f5d0b8685732586b17bb0b734d0d63a861d82921ac5cf450a13835843c87f6411f1303593e485602406b0c0104cb8765c2d761dbb0bbd856ec2e62))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edb061d8324c3fe60bb290adcfe6c16ea2c0104cb8765c2d761dbb04fd856ec70b62c5b8600878442fc217409c2dcd4ac14fa1e45102dce0ac7da53f9b8ba28ee6a5f371d4b0f7187b6c19253b9b9acd85b3c2c8a0b111f694f66e3b2e2d9b98ba8a7826b370b11134d4966e157615bb0b5d876ec144e29e1174dc2da43ee9369b9f19859aa4d370cdd154d4ea6e120e1768954dc8a6c3ada2b2a914dc7914613609cf16998926e6312389b8ea58a26e3db60892984dc31cc2ce208d50464827ec2bf61dfb0b5d826ec3b760997042b8789c3eea311b0f1a8c68262370c730fba878d417e61f3d18c48752c3db60c3b064982ecc3ec617930f854906e16d624c106494a06e18e60b690f6a8e8b412f92feb9cd58c5ac139e2d331bb587d2413f615fb0efd85aec13761dbb0ffd87d1c138e17c70f1382b9c2d520cc50b1a87dd451d6172f04de825f42a7a1df904ea4a3ae5ed61dcf0af282b4c7b112f6b96c48ae8a6ed70c010578890ac7ec616a90ffd8301c2d761dbb04fd856ec52d73cc104644c5ae1802246b0578890ac7ec616a90ffd8301c2d761dbb04fd856ec650208c89235c31cc3e9209fb0efd85aec3b761ffb05838265c3c4e16a90b1a87dd419aa0bf30ade82f443c3139ab8b0a83054139e1dcf05dc8a904106a22810edd8301c148e17470f1385aa43eea0a0913a885f444d6930ab8edd8301a415715d5041a8998c3b9d372b8b0a8273c11aa380a9595c8cac40e6212a9195c28a46d0638f51a95c30043e9208c91215829c42e81212b86008cc443b7615bb0efd87d241192242b0ba0825c4139e16151939490ae3c1235b29c15c31cc57e60a2912e587e746b9609fb0efd85aec3b7609970f138a7845802254a9ae5c79c4119125cb9b19831cc671609cf0b0a8932c77660cdd0fa4827ec3bf616bb0edd8265c3c4e254b14f04932e5296344b066e8300418e636830fa485d0413f61dfb053885aec3b76352304cb8789c4a970b690f9e8984252970c01063985d74738617410538823246a4609fb11e087cf42d761ebd143e4d12e18020cdd1b4185d0414e208c91a91827ec16d216bb111185bec3d11338b8b38823547016350b114582bc45d161f750f13876ec3bf63f729745c5754106a1dcf1861879942eba39329145c31cc76e61d490edd827ec2bf60d070f138765c2d7609bb0fba87d1c3c6a083505f982b143e7a37750bb44d42e18e63bb30ea4827ec3bf616bb0edd82d9c132e1e27057387dd43c6a0bf30f9e855f416fa175d05de4e02e182a1dcf041a87dd43c4e1dbb0efd8fa0413ba3bd295f9c81cc6d66267317b9876ec2b761dfb14798aecc3ba2175d059885cbc2ef62d730b5d830543ff60b0704cb8773c2d5208350f048823251e70c010ba0825c47ee70cdd04644bdce11f60c0719b649dce17a216a89db9c30042b761dfb0ba0825c43a912d7398d9877441662177b0b5d87fec160e09970b54858d44119267384e78585419ba327386008cc443b7615bb0efd87d24119215711dd985d0240e72c010bcb821ec2c0e21e30b544eece121229b295d9ccc443b761dfb1f4087d246b671dcf0484830545367172f18d9c2bc43c1227629f59c7dd419aa0bf29b59c30043f3a33110edd856ec3bf616a70fa48232479820c01060482984121216a90b9787fec10ba16bb0f178239c2b9a17ed05be4b4ce10a63253181982eca7267172f0af58f14457452133844d8f8ce119615db04494d8ce5802263384cb8765c2f2e16bb0edd821ec2ef615bb0b038974a70670bb305128c0ce1476174b04f54ff4e18020c610bd0831124fa717a10bc24ef4e2c2a0c1504e78773c2ce232750f04875224ba70c01059885cc43ba20bd11fba4fb4e2d9e2be30eb68ed4c580209970ecb85aec3b76177b04fd856ec48a628d38fa48232441a70c01059885cc42f421fc10ba04ed4e68a61f6912298a94c2d5233110ffd8201c3b7616bb04dd877ec2ef61d7b0fa48994e18022b9105984a94e3ce224f49929c585410a6155504124b14e3a962c129a29ca14c48a709dd1c29c5db43c5d285386648ca4c4d260c290f548cc443b761dfb0fa48232415e21db104b9854ec3a761d4b0ba587bac3bd633210ee78fa0474252693855585b2c3e7609729949c824c139e34930b38893d2692733110edd877ec51271d7104644c24e107a1e0a9049c33242c2a08530aaa820943dd61d4b0f95857ac18521ea91988876ec3bf61f49046482bc46c261dd50f324d84e3b9e157112204e84e139e161504aa87f1244270cfb161a82df258271f6b0f688820248271edb04ed8752c2e961f6b0a9d827ac3d0a0b3512e48209257c708930f6d8276c3a96174b0fb5854ec16d61e85059a8a10a43c70c0116008265c3b2e16bb0edd827ec2b760cdd1e71c7d2459c708c906048f30249c70c010fa482324181232809071c972417653f638b04828242e5e27638ee78ae8c13a62c510eb248d8e18e61fe9049a87d2413f61dfb0b5d876ec132e0ae71731c2fcc2a7a097c9331cae8c13a62483061d4c98e12e62da105014f18e2efa154b05658752c2d96171b0f6d8336c119a0c9304218280a4f470d210ba04ee8e17721f8495d1c305413a61db291d1c2544175a29c90b984d68e185a0bac92d1ccc443b761dfb0fa4820643fd22ea38ebe87dd44d471ee7043d8349a554709270bdd833ea45471f7d0fe68e28c12861d829251c20643af938a38fbe8573418461fcc9051c78ec17653f23855d856ec2d761dbb04fd8239c180e08c91a4182df25a471e510b984d48e1192339114f04e48e18e61ffb040385aec13760a2704738309c3eea1d7d0ec5834d244470c7305388232413f61dfb0b5d876ec132e1e2712ba8a7825f870c791eba85be24f870821047c4ef0e157615bb0b5d876ec2ef60c070b98855442d5139c38639856ec57d21dbb0f5e8301c3b2e29e118ba85aa2558732ad04004cb0e100208e11ac14f30e3b660c3b0ea5833ac2bd628c38fa28259261870c011b4185d0412e22c030464827ec2d761ffb189a48d0e1992) (ReplayFast.packedGroup 6 0xa030ae18224c3caa17b50ef4827a476692acf8400833242efa0b990fcc8216418b21f570f3b828bc3d5e09010f8087bf43bfa2f370f548e53c2e2a08950ee78273c5a66228e9ca7c8ddc551e09cf0f228913c509e165504b9854ec3a9617cb0eb587fe4100a09e305284913e2d9e1e5518074a13e6d1e1f75051385aec3e8e09c70662825cc1992153b0e9d87cec3a96174b0b65830ec3bd60aab0ed9830a415a634c69b47c3324106a228f0ee74aa3e11aa1e45184748a3e12e61d3b0f9d85d2c2d961deb05558c2da611f0c0106648ffdc601e16cf04b98a05c2a761d3b0f9d825843a96174b0b658206c18761deb0555876cc5c620c29056985ed4748615d50ee787dd45c760bb90513857642fb220f69807c9a4c5c623e049ffbc2cd418020cc904b98a05c2a761d3b0f9d825843a96174b0b65830ec11d61deb0555876cc18521df905698e90c3b9e31e90f4285b3c41560bb9171d87dd42fb20a27107bc5aec15760c470ea38271c2e8215f913e982f9246ef17f316998273c11aa0b55066487df418e61e45165b8773c756e28970ea587cac2fd62e3106148dadc2f6a15d50bea87dd42d9e0a2705dc85aec188e1d4704f38265c17e629b70aec87f642bf21d83040987e12536f2e3b04b088b9c17661793135b4dade5cae0c1a935bc7dc43d493ab7863982b1c588a16bb051a8a1f2596f24b70ea58a25a496f0cc90f95857ac616f3a430614482de144e2d811b9b4bcde3c8a25369b9bc9e841801273786398789c3b2e3b5b0fba48cde118e1dc70662827926a6f0a270fba494de75ae36d7111b85ad412e61f3b0b8a822542d961dcf04e782aac786d223797eb825ca786f0cc904aa8c62418521d4b0f78878ac18763ee506244bf5e1992153b0e9d87cec3a96174b0b6587bac3bd60aab0b8a822543b9e09cf1d2187f142f620c289b6bcb4cc112a09ce9d6bc3324782e16cf1eea825846a0e30970bf98b4cc139e20471eab82cd42eaa160b06058c72417660c291629830ea7aaf1d6d1988876ec2f0e0c670f338579c4cae0a3b172bc5d2c16d63042932bc2ecc3b6617930ff98a25c3a961f2b0fed8b8c4632e080505b585dac2e9608cb060d85ed43baa1dd30f0e857b4642e1f7d049e87fb4183a088d1d3a4c65e18e62a27069789644127a16a905be8239c3dce16bb043d8265c1a4e249785f9824d43ee928978eb58c10a612f269318c48b8c43a960bdb061d82ecc408e1d6d168b8b61c14a52d17859a825cc3a760b3b0ba58232c11d6208104688fb6c16621f6d1428834ba642f0d2f0fb68fb6a782f08851e338d41c12c23ee7140bc25cc2a761d3b0f9d8752c2e9616cb0f15830ec3bd60aab05d9876cc5c6222a692f3c5ed473cf161b06658776c112521e79c4d87caa7dcf356717538956c3a961f2b17188e59c608522e78664858ec127621a9046585b2c3b620a1b0b9585ed42c9215d50f7487dd4588a1fd5051382294134a3d029ab3c5db43e221e2e9cb3c33243ad60b6b0ea585d2c2fd6092b060d828ec2c9217b510d3876ca78cf26a70bf98a69c66223a110edd856ec3dc633a705b6834bc2eda1e2f0f888d91a674f2ea706498576c1196163b05d987fcc6c4929a78eb68ba9c4e8d21a7853287ba43fa92ea78b058302c6e5126a7905385954714e1d6d124d48a9e19923e590b24830a4748631589c53ca51c1a5e0b6d12a34829e704e372713498b8c26e4f3747159349c9e3b663b2795288224a564f0cc914a3834bc4c4e31890ea5878ac10360c3b0b2485ed43b661ee9053288f6a4c4f096119a38a89e3eda3edb16568232c3eea0a1b0aea85ed2704f1fb51ba38cc443b7608c70ee389a4c5c6229890664878ac3dd6081b061d85ed417661db30569825cc3a76174b0ef58c31c12c238c704e7833143f8a17b106148d31e748630470ee74e31e19aa3a1112234c31e19923e590b2487ba4185137478eb68ed1a4e8f1ee31b124ed1e480e0aed06974cd1e66221dbb0add8b91c528e290692a3c278c6c0d39478a9e82df2528f25910b54858d445222ea29723c59544c8d3647957d830024c8f240706978a144127a0b7d047385aec3ff625d29223c75ac3ff21f910b984c11e177209e49023c5b3c7ab62e3110c385954720e2d8704e78335474223d3a96c3cb4cc63123e050ea585ec43dd61fc490c3cca1c15da0d2f130387dd4112615d518834ca1e199221070697896442d521f691148830a43afa1d550f738d89410f61ee306938c6243eea1d4b0aea8206c2f693507996d8e01c720f0aed1483c841c1a5d31079f5887a12420f240704f182d546c0f398906494981e19920a270b5d87fec2d521f69061487554480f09e31b124e01e1802237b17b9876ec2b76178704638771c2bce3efb0b1a85aa43ff616bb0bbd82cc42e621dd105c289f0c2e813efb967d8d6ec2caa36250f718926a55f70b310b988774447a93cfb9c4d854ea59f71f7d04e7833145a661e5d0b978bdac3b9e0bb9047c85be413ca0b4304118760a46f716cf1ead8b8c442f609cf0fae878bc4826233090bdcecec6b7615d513dd87da42d521ffb0b5d85dec16621731046887e442d0a1f6b04758752c2e961d6b0e9d8e7d24f770cc90614875546c4a17b50f718a624103535bb860087df43eea2c4505138789c124e16bb0edd85eec15761ffb04f385e1c19f616a9059885cc42ba21741041087f047aa21ef90f5289cee2a861d829d9dc59546c4a1ee318d88ab6a7a7717310fc887fe43ad60b6b0ea585d2c2a7609db146c4b8ee3efa1f7516228289c3c4e16bb0edd87d1c13ce1787047c8f5443df20bb90ec182b145fb7154306524df6e19920c3b10d48752c2f622e8291edc25cc2a761d3b0ea585d2c10361feb0fea85ed243b726db0fbe4fb6e3b96166b0ebc85b824db717870af38e8d255b71f5d0f174cb6e3eba3852916dc24f42af93cdb860082cc45a461dd10ba04e36e2c6a0bd10fba8aa8c16613f5b90ad82c4440e61e4515ad4ed6e2daa0bf295adc5d1466b73ed3066e8bfaa7ab71f2b13498752c4ab7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e3129c0822e474f23d150b608790c11c60972aab0c200416025d0104dc877547baa097318c08555417121624a0b0c2004199208b105589bc029cc30801066485e4c3c8a45c126d0822c419620ab104bb877dc3e1e53a10bbb82c5411ee173925d08292419c21ff70b7696f043a961edb061d8ae8c2c1e1d5d37a085df4167608cb0fad8280c17061f830649884d4d7430b6d060752e863c561d4b2de054e8610a654810fe285ad4189229890f15536861002772134d08dcd4e78215db0f9088cd2d3430801205094284e94256a11718832ac648608cb0f9085d845f7956a184009aa843e4216a11ebe85de2d54362a10ea5829ac55863980b150c20042a961fab0ac0876e42ec23454ba50c20042efa1dc3152487ce43b6615810f1d85d846f0550a18aeb82c543dad40a18bbe8214c18a64b41193185df2ee430b390b9c9cf0410020cc9329085ad416320d192de08752c14d639810bb08dc8415221e910eb587fe2ca430801066485df498420a910f48858043d926a210ed98599418ca5bc10ea5878ac10360c490bda8aea418163262b510c5df418760a3b0ea585d2c16b60b6b050187e0c18094c2184009c0843b660c3b0f1d8752c1996154b0f3595702e04308010b3283194b7821d4b0f158206c2c9217b50bb08302c2b02317d04b956f062efa0b5b0a9d8bc7ae783080104db8dcd43db615db0ea58232c2a96166b2ae0c56042ec23980a2e0d3d04ba027e81278094704112a081ea8e0c5df4ad822e310f958752c18761db30ee18d27aad8308010bbe923043b8616653e608f4c4117234551d3c8330418917cc1840085df4ab021f930fc1825cc60121d3b0f9085d2c10d609b8a460c76cc1876163b0ea58232c2a7615db37a0c99e412e54f418bbe8214c18a678412a409b104ea82734125a0c770c7b117341840085df41406175b0ba5821ac2b721f2113325d5061002177d045a85ad4f88246410ea5830ec3b661dc3050185d6c3eb6174b0465821ac195615b905808b8c28c830801066487cac3f562e310b4887a44160229a90f5c5f10610024c4106645b10671fe0972a620c22c415621fc4aa20cb8c415221e910ffc5e106136e1f0f1b9a85c543db615db0eed85a7c3a9608cb066587cac1a56163b0b0d8b8c43b660c650b3292e062f6a0bc5062454e0610020c3b049d8752c2d961fab0b959320413715581840085df43b861665050182d6c2eb61d4b0ba5878ac10d66e80bf40c5c54112a0ceeb740c26e43e421648bb40c2004199215810b7085a441322176d0b3652a0610020c3b049d8752c2d961fab0b9587ae499031f210b5085922a90329890f755920610020cc93b8087a0415621f0f2f8093c042e2a08f71c7f8bb02be032d3327805bc0670664f01844a85ddaee0308010664885fc2d02169104c8826dc2c020b010f648772456fe6d012e80c22543dad6d018bbe8f5fc46fe38ff04b98b4cc10a6155505d9830ec1476163b0f1d824ec3a96174b04658332c2d9615eb068d8766c2ab60b5b0515827ac12b60cbb050d8576c1796172b0b128d7fc3e6a680104e987b4c2d7a2fff05015a00616ca0bf10b5e9000412261e6ca000cf6a416da0d1297ffc5df411fa08e31134898947b5217f5069687e3414d935ff9f7f8238c4d8222691312834b47b513eff8bbe8280c3da634ff0bda876942c920893159485d342dc134ff845a8562416c938ff8bbe854ec16761d4b0465830ec3eb60bb31357876ca56ff17150aeb4cdfe73421ffa91bfc25143af13d7f8535879ac3a960ccb0a9d878ec41c5317f914f8200242ff177d0abc85c54112a3a9f106f8aefc19de1eef0fa2833ac15d616eb0ea58232c19960c3b059d8236c17661db30f698bc7a577f0cc9166f8b8c4657e09c50f628255417660c29061d824ec3a9616cb067585cac118a1ef106244cafe617e08c5067582bac3a9608cb061d82cec41c530bf8400833242efa26df0ea5857ac16b6153b04b98214c17660a3b0b1d878ec1276174b04658332c2d960a2b04f58256c19760a1b0aed82f2c1936172b0b1285ec43f620c2905ea87bc463020b650b2487b4c73be0cf5057a822042dc208cd0fb68244c7b5139df8bbe8280c11c6226913128f6a41a5a0d12936fc78ac18760bb30ed9877143f4a0c48966fc7cac15561d4b0b65830ec3e7620e2906fc5df42ffa16630f31827f42d3e081f14af8d57c3b6a31c917184d57e60be0ba50fd28857a52bf0ab504e28872242bf265f0ee282ecc54be163a932fc31241a562a5f84658286c3c8a17b49e2fce70c137a2be89a2fc33ec742217bb0a9e8be4260bf1db3061d858ec3a9608cb0aa587f2c2bd60d1b0ecd8556c2bb637350b2287cd416ca1ef10af882fc46fb616bd04e88aa7a753f1e451b8f4aa7e53a21f8d0ab648a7e17620a69046087922693f177d065582aac119616cb0fad87cec5e3f30d105014dc7e763e211e938fc79542f693b1f9b9a85a7c103e1edb04ed8752c2e9624b704f5825542f621fc4908fc20042efa3b6f0ea58552c3e5615eb05ad854ec5c6209731699833bc3dde24b70baa8ebbc14061ed30ed9875941476163b049d857c42e9608cb0b65856043d5615db0b9582ec43c9208c105348282c16253aef8400833243f2608e305d9889a44c4a0a3b1054834b42f52174b10d48246c53a216c106064edbe3c561eeb040d87b6c17b60c3b05d9876cc62de1ff313f84c5be199209730e9d82cec2e761f3b0ba58232c199616cb0ef582e6c3e960aeb0fad87a6c15562e3110d78f73c18522daf06778cf3c12aa17b1150085ed25b5f29b90eea82994555e0c490bd8831ba435f177d0b178573c179e26af862987b4c14052aaf8400833242efa3dcf061487aa4679e2ba30f698b8bc2f6a0a65062485924198217b104b08294c17de09ef0f7787e0c2b020c930690875b46a520b6d0ef74b8be1992177d1e1b82ea413de1eef0f248280c12c229d10fc1857bc19261f5d0b768fe0416da1dbb0ef7856ec50a2364699e7c8f6c12aa0cee9ee7c33242efa3a43068f833bc18a6) (ReplayFast.packedGroup 6 0xc010fbe8232413f615fb0efd85aec13761dbb055d8279c18f617c70f1385d043b061f7519a882482b4930d15060a8213a949309b905b25c926182a1db2a924c7df418e609930ec983072b8931f7d3624c760c2c723d50ba24c30043efa0c1d040e8330ca0921769061082ab42d195049863982c2c11aa0cd2bfc4c5e6c10b67b90b7c4ca7842a7a0bf2bbc4c30042b761dfb1e7151e2663821ef8bdc4cd50411915b898b34875a411920b7d12f0877eac7130c730ab987cf473595d89906987d22db1317e90b54536262cd24650bac4c5aec2ef620d2b2c4c93d43e921e6910699a62618e60cfb1d0885eec2e162f90a0c4c2aec3ff63600af44c760c14f21740a744c7be477921730ab44c297410ba1d4ea344c75c469e97a89867a82bd411996a898b6996f029513177d04f18d89419260a431b2887b6ab913177d0b4987a4c2b66084b13945922610020cc90b0282014152209f8a444ce36c3eea2f7d0493877442f766650af84c239c5b025cb0a784cb8c41891770984038974aae13264116569fdc43b7615bb0bc38319c3cce15e706399dbc4f0120bf30f1a87dd4dc126109067385b9c137617bb0be3833ec13aa15690b985842616fa1d7d05b4856f49de16e099b96823542d523a110ffd8b4b42e6216bb0af6859ec11ce0b7d060087df4127a1f510fc087f0418420821050e8234c5a6978098600831ccd7e2357d2e5882df42e1643310f9e87dd43ff616bb0b3d85dec1662173105c289f0c3ea16bf1859e82df411ce16e70b5d85eec3ff60cfb059885cc417a229b0aaf8c30043efa1613063a8292c580215971319826ec2cb21e59044182d1c3c2e389ca778d6dc42d5176f1a5788d5f4b9623cdb05be85dec41824330a578c31cc17e61e350fba82b547422357d1e6d5b3c63b7617871abe5d3c618e60bf30f1a87af43eea1d7d056a8239c742216bb059887fec4ee57f7184cb85e5c2d76087b0bbd8239c2c0e2780a3b8c7d743b7d7b718fae8253ab6e31ffb04ea85aec178d73718fae8277aa6e3177d36b882ecc3b660c5319285b5c6eae2177ca6b8c7d74157d7571865187c8c14056571b7f0829da8ae317b504b98214c64a609b305d282312a2e31d871abe585c6c46243d135385f9c63dc60a050402833645cc20a50ab38c7f8c17596671860087df43dea09f51ed65a9c6a90244b1124d82db42eda298904008332413961e2b0eb58206c18760bb30ed98314c3caa57b12ed8822c419621e010b80829dcf8820a490eac85b82af630801066482a443d2208d7051b824dc166e1ff92d18855643b7621daaed8c33242efa4d3104b9874ec1676173b0f9d8e3fc2e9608cb066585b2c17361f5b0f4d82aac1406082d17188570c2f6a23db0ef4827a42ad96ab18465832ac5c6172b18400886a42c9237db0fd88e772b96308e70b7385aec2f761ffb067d8974a8963166f0f67922c2b1631e0d049e856b2916363310bc98c6243a961edb044985db416da1e6f04b787d743c1a093d13208e4a4635a1dbb06268bda2a66308e705be58cc65b120bb2a198c31cc3e7a170b1c6d85aa29a631e4f05c78c6c4129e29890f6d830ec11260bb30bc987d7416da26410aa7876ec127a1e0d1c948319c3cce1fed2e188c6b2b46308fb17b9928c63aa21730b918c2ecca46326b10b1d588c6110a3d3115249b0c2b8630c4d0af65b0c618021f7d0abc980c43dea09f5051b877dc475a1e4ea418c33ac13d60a1b2ae8580c6100263d106408580416020b571eea91f44fca167d18ea5939428fa3085305d9858ec3c7608cb06658576cbca163d1b0e890f4610a60bb30b1d8232c2bb61ee305895574619922e310bda877542faa08c5061485ec4184951d185ec8760ac3a3495118d887df4e9a20b8f04a78c6243a961edb0fae8224c4c820b6d0edd8553c2d4e15e710ed8783471461d8305a187f32e9a33dd524688314c1766163b04658576c40e148d196c4876cc63121d4b04e585aac3cb61edb0449820042efa0b6d051e8795412e61d3b059d87cec2e9608cb0b6582e6c3eb60aab05018b8c42b863a0518bf9da042f6269518b908312292a308010f0085c0414ee2aa93f28ca6249ca15e51919882f2c2dc14e5184e587b6c466216e0b328c33ec1661465184b48884c2e615a51840085df42f321f99042c831643eae1e77102d5714618021ef90b7c820846e0154518fbe8584c3b060c6304f385aec17cd48518b0a876cae0a3177d05ad82b641405405186648765413920bc90b8c88d0aef230cc905ca82312cf231e4f05888def2f72309ed044e56e4641ca0b12b5c8c20042efa64813588830dc2bee1e3f0440857f4ab221db5116a55646f3221715068f516462dce1d7cbcc8dfc44cd220bb3061d858ec3a9608cb0fd58286c2af209b9044a877544e3e1eeeb348c55e4a52146919b2387dec50a209bb0b9e8754475355291844a87bbc10a650910eea912443b66163b04658286c4e3d44918b32825cc2a761d4b0f158206c9701509184dc821ac2e962ab0bf88c5914128a09b929c0821ac112a0bb30ba587bbc3a7625c8b588c5df49cc20bb3061d828ec2c761e3b049d8752c2e9608cb066585b2c2a961fcb0f9587eac19d60a9b0ecd8556c16b6153b0f5582dac13d60adb050d8576c1796172b2e08826dc3e1e09fd1b9a8b8c42c8a094529c057046c7c267e137f08231488222b7f2c08510462c8a094525405604610025fe13f4092a0470661fb11e8a87c842b015fe1ba5095a82dfc308010664822c419620c48b3f0c5ad497c27c41047b82c542eed4be184628b8c4104a50a0b1f0c20041992177d20b09dd842e720bc3065c85ae4f5c269e10b5a95102d3c3080106649db842b027f6106608312410ca6ee18f788cf242f6976e1ae80825cc630215a516995eb8610021db5055a973842c025d01041285e94ed021648ae70c2004199215813fb08330418921ef105f8830a413a2317f04b985af414163b3506895fd86199221a90b2482ec45d9177618bbe8280cd6c2164504a2876d4a7016b618400855e4aac2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c8b67cc5fc417aa2b02ba7cc7b4cfc3154f9855d856ec2d761dbb04fd8301c91f308c90fa4879c42c1216a8a07cc2004199208b1065882ac42f920977048782c3c111e1e8f0f0085c042d9215c93dec87fdc3eba52790bf29e5e43e2a08f73f0c87b4c94f179798bbe929e4fc321dc3044987b6c2bb61d4b0465857ac1a56163b33ec8799411ee0b150bbb969e64936085305d9529e6ebb227290ed9549e6c3722c0104cb8765c2d761dbb04fd97ee43e9258793f0c941e44e4d5879860a8585411ee3e810bbb541e63da616d3047b834242c1d5fb98bbe829dc1a2a3b2705d9876cca3727e191e988926c2b861dc333ec8956c3fe608930ea58276c2bb61fcb0fb582a6c3b36155b0ba58232c1236159b219c546e62da66428b0dcc5df411261edb04ed8576c3a96174b046587f2c3ed60a9b0ecd8556c16b6153b048d8566c1a56163b050187b0cd17258b9053b834543b6544b98b76876ec7f0158b98b76982a2d173177d0ae18770cb67216ed0b69825cc2d7a17f304b682344166224f526c48e842f673281b0b5456ce614ee67d90b769b8e412e616d3219cc5af412da0c6d068a820b417660a4905068202c195a09d11f6d82fe43d0971398fbe8579c152e41398ec187ecc2a8617b2b71cdd8e412e54e398b5d8279aec731f7d0b718303c127a1e0d14f0876ec2d4e15e7191a87f32c473093d0f0682df411ce0ce70b5d826ec2b4e17a71ce4510e614c21740bc1cc5d942e6a1d64b41cc259c907316bb04fd5c0e63efa478918e082b0c10e57fd98bd187f642f7677d8a7ecc20543cc977d98fc387be2afb325e104be59f662e6a08b532b85ef66a3b27e193f8c83454122a62a904498576c11961dcb0ac682b84159975d98bf28926c5d4e1ff305d9828ec2e9609eb061293c02a3b3177d064987b6c2bb61d4b046582d6c3b960a03326c83454122a0ae10ac6898d295b36cd905718324c40d215db05708232c3b956cd98bfa8303c15da4688aa6cd90a4c9b3177d047e8926c4ab62ea70ea587f2c3b36155b2f8c85df4192609db0aed8776c2e9608cb066585eac16d6091b044d858ec3b56161b0ed982ecc2b8616d30429823344c6a16bd0b06825b418da09d104968ff9419c217190bda82a1414095e598639926643f2a0855062a85f5c185e179f0faf8237c3dbe1f7504258289c3c4e16bb0edd8271c13ce1787342c99e64fc320ae3259497ea2d0b31f7d068a830542c2a759905278247c2dde1d83193a831e43c121ee4b3ccc7df43d861d833acc9ae6649361ee339ccc5df4192615db0465858ec3b6615c32594898d2eb330d15060a85854149e091f0b778e0d464e949998400833242efa4e19054887a44132209b70adb87edc2c020b0104259cc6411fa609906498276c2bb6174b046582dac1236159b044d858ec89320cb50502512662efa249b0ed982ecc101615c30f968d322c13366a9278c9fc6649365f198ff99bc66764e0bb2a78cc32d41a2a09150b0a82b842b96174b0bd582dac863173198bbe9a464fa324428a18cc27643ff17d19b0d4881a4415217f5068a85854166e0aed05ab91a243dad6919aa548324c2bb608cb0ee597864c8517e19a21485df2bc330d15048a82b829c337f690a9f8212ccc33080137f485634c5522621044982b34119a1edb04ed949a4d4d216c10ea585d2c2b020a9b0b6d854ec19761f21041685f0c9652162d04b985ccc196a1e0ab7f4c5df499d26ee91e318a744d3d20c930f6d8576c3a9608cb05ad8226c140608cd259485fd4182a161505ef82c7c13de0aed33c8567a62dc60972b4f4d8aa411266a69046687b6c3c5a1d4b054d820b2ddd308010bbe82d343b1a26210449856043db609db05608752c2e960b5b056d8280c15c66ce9ade08790a99d308010bbe98aa44c4208930b6682b343db61d8d0ea58560416b6080d05015fda61002177d30348298c2cc61e6304b1856bc2ffe1713042587b6c13b615db0ea585d2c1196154b05b58566c113671690b6682b343b1a15810ae085f041809716984008a744d4d21f4f05a68228419ba158130548230415da172d063f5e9a611820ac106025a9a6100208cd0b609cb22a4d308010ac698aa4112608cd0f6d85b043a9672c9054d8ac8288d3177d31548224c159a09db0aed8570cf5516069ba54946a4bf517fa98ac68280abf5308010bbe8212c19262635103487b6c13b615db0ea585d2c1196154b05ad82dac2c7675a90501936a6101a225cbad4c20042efa0b8d0ae1856043b6615c10be0832d42c0951a9b35497aa2c353177d042198aa42d995ea98bbe82b8c14060b5b151087d6acd5362a90ac682b32f553174b046585f6c2c7616b3242899722c553171b044d8752c1196153b0aed88082e95343c92594552a6713650a8b254c5cc42ef61f7b0b5d826ec2b4e17a71ad1542a65f06177cb054cfe0449ea1dbb0f38856ec3bf6345f2ec455ca619920bd50eea830a413f26b298628828129653177d0425990a411fa2a4919618926c5d4e255b0ea587cac12d61f6b0400833242efa089304ed8576c2e9608cb0bd582dac1236089b0b1d876cc176615c30ee187fcc10a608cd0b60858342b0209d90590950a47e026489062889012a8531d853244590a6cf925028a214c280c71360b5aac14c332418d21e3ca414c332419d209d0a814c5df412e6255b0ea582d6cb7820a0305d98a9444d8167c98bbe854ec16761d4b046587b6c18761f5b12d88324a879315b50b9a832d48b916dc9846082b042c0975c99fc08ce443e9165c98ff98294a8b9308010bbe96b24118216c105608224c3db615db0ea58232c16b6089b046685634140646c9857189792f5930b6b0b0256b26426674c8b564ca7449593389b0aa55cb26100208930f6d8752c2a961d9b0ac082c842cd974c9840085854122a289b0ea58552c12d61f6b0ac08228416421f2104668224c3b0a09db04fc85d2c2f56091b2ea45ed262efa0a030b0685f0c2e6609730b718782c2c5a166caea4dd5242c1a09d912035d5262efa08430b218d8928a93) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bebaeac5df4c85208fd39aa517562fe6249abcead7b543bbe1d3d0bb487e44a3ab09e3064985cb4fdab2fa904ed57b5611da6ed584ef98aa4119976d58bbe87df42f260c530f8587d8c2c3a0c931fa887b6c3b061d4b0f6188542b9ab09ff0eff82c3c2abe0a3f0f228ec9cb1a978d584298926ab1ab0bb30ed98314ce0a970d58fbe875b48aaa6b550f5f82db410fe1e0d1c5187f344e767b54a3aac5914b6a97b55845e85872b6ab25d30eb75ad563eda4a31043f5cd5681f27055139358d563f4632d4a1aac30542c2a76451f40857ba9aab0c7305738765c73c2097ca2aac31cc13f61dfb11e085aec3b761d8b04cb8b66a82ab1e270693876ec10f61dfb0f739ee22acab1e6905b48d48a8cab1ebd04be5e95614260b8aad2ad71543b761dfb0fa487fa410321f751351825f2b8ab1e27057387dd42c32097caa2ad11543b767788a22ac31cc3c4e1d97124b5a15618020c610f445c1563efa0c73056982a5479f669e5064185a0c13e615b70479857fc4c4269953a7c87a7a972b0aed05be5ce5618020a270f1385aec3b760abb0ffd877eceb2b08c90fa4855c42e820c092ccac79c42d5169958bbe833749a2a094b3f0c8770c11261edb0ea587cac3ed678950edd8301c3c4e4c950fba85754186a08350b5485dbc3d521d850f688bf02992b1fb53b8a902541a120a09344a5e2563bf647f912205a256180e1f67057385aa416d23e7ca04ac7d2413f616bb0fa38271c5fd177159f40823543b760c070b54828243e9209fb0bfd85aec10f609c70f4b857941a4a17b2a68adc454d60a15bf3f0c85b4c16fe0d090fa4912e43bf571158400830041992177d063a859d4fc321dc30b698224c16fe09730f6d8276c2bb60d090ea585d2c11961f490f9587dac2f560b6b065d858ec13f615fb0b5d826ec15761f4704e385b1c17ca15e5066285b1416aa1ee326f285cd42e66091505dc821e42ede17410ec287d042b0209d90668858145cc20c28a6f2c3004176617930eb887a9410f217d90ba05a7969f4a0c750b3a99194fdc961e58464971943e917ee5863994b9417ba17dd2c529d3e4193e7e190b69825fc1a124ae58fa49a0e43b3952e5860087df4b1ca165904ac85abc580215973a7c826ec179e15c704f256396d8ca636516008265c3b2e17970b5d876ec10f609fb0add8581c11921f4920029719496c95b659271859c42d514b65ba7c9f8642da6089eb1b2c5df4e9f20a9f2214830043efa0c730f6185b4c2afe0973068485fcc3e9209fb0afd85aec13760abb0fa38271c12ce09e704cb85b1c2bca0be50ec182fcc198a0a8b0bce8598411a61d711a3e57196c00a2440b632df8642da60cdd36525519611a21e18b232c7df418e60b9305ff9d3e4133e0cdd3f0c85b4c3efe0d090fa48bad42bc94fa58bbe87df418e652a505c985bcc3f6e0bff3552910a41992177d0ee18224c3db61d4b0f9587dace9f216d304cf87dfc1a121f4904fd85aec3ff609c70af285754186a08350b54823bc3d521d852352c7b4418517aa58aec87d5419496aa584ee85774d60a0bbea952d0294b14a4ca53f0c85b4cd94b155d0abf532962efa09dd0bae85774d60a50a5055f562962efa08ff0bae825fca14b16d33482825ca814b0c732e928777417ba0caf047f825f415ce1dbb0efd87d24e9f20c9f06848fa0412fe17ef0b0a946e2ba4b0c010fbe940942cb20959251282f3ca24a1f4905fd85eec3f0e357ca892df8642ba61f2f0b048d5f43b0e1f870b5d85eec3ff60bfb1ae585aa2b44b0c2905ea8c602944b0c732412825cc2fe6542504f2828d4d84b0bf304cb85aeca2e1542584e38771c2d761dbb04fd93114119148258fa48bad43bc950258fbe90414dc8a16b713109d3e4153e49c50fa4827ec17f616bb0bdd82aec13ce1f8734e29f8643d861d830449825cc3db609db0ea585d2c19d609eb046298a12d38b61c50f5f527161a12157f0b699f862c38b0801060087d2413f615fb0efd85aec13761dbb055d87fec138e09e7063d8789cee8a16a93f0c9d414e98a1581053889e8ae98b0801060085df43efa1ec30ae19d4143b0662a904668560417ea0d21147a85d0410720920bba2c20042efa0c3505f287dd43c72165504b987b8c19261edb04ed8576c3a96174b04658766c16b616db048d832ec11360a030ae19ce64ea0a08cd05668560416427b48b722c5df48c8a4428bb22d79642e3d56458faa85764114946458f618224c3db609db0ea585d2c19d609eb0f6997112f88b08390ba057116118a6b053c225311618e60c070f138765cfd0a0bf2bc22c7df42da609730bf99e214ed0a7f85334287d22ff0b0c012ec29ae14113e1e09050485d0414420a711bc88876ad70b0c01200282424180e17410edd8288443b55d85863982aec2b7616bb0edd8289c11ce0c070ecb82fccfd0a089f0f5e858246906097cbf42c2824146a16a90f3487dd2ed0b1f7d046499a1613f60bfb0b5d85eec157609e70fc38760cc50b0c010fd187be42df21559041c87f6464a61741043c833baf10b0c01063985c7c157e0d090fa4827ec2d7609c70b938259c132e0bf30f5e828d42f3a0be52d82c59843c996b058aa697962960b1dbb0add8834aa60b31c10b7c58c1618e61e2705738765c3eea27e104be5d4161002177d0ae198aa4119a16c105665a41614062f9b05ad5c416119240050fa45841663821fb2a082df8643d8671390edd823ec180e44053e02823243e920c0114b583004e40b17a1060485aa42cd21630be02c7df413f617fb0b5d821ec13ce1e97209c510163efa0abb0fdd85aec10f60c970ef3904e2c00b0a09277c50016180209092f7c57fe63b160bbcb7fcc5fecf7f2087b04d187a5c3f6547f98ab882322f7f31f7d04fd85fec2d76087b04f387a5c3b060ba30fd9577e62dda2640b6fcc2a5ce27209a30fd9557e6180209970ecb85e5c2d761dbb043d827ec2b761607046487d24bdf317410b0493be614e216a8bb7cc3004192e16970f4b85aec2f76087b055d8279c3f0e17fb0ba091e241442) (ReplayFast.packedGroup 6 0x16310ee885d04191a161d0bd68248411860cd2b80ec30042c26088511989e1343fa21edb046885cc410c217a10ea587bb42f3a0a9b0ecd828b4157a63ed8416879b287db15ed2f76827fc3bfe16b7058782abc2abe0a3f0abf87fbc3d7e1e4530f6947b63ada6b54b0f6c21742c2a6b99321457bb6d5da5654b776c7c3c10020cc90b80857243fee17770b0a95362d5db75f5351652bb6e91a4b8d3b569bdb4c1da1e710e9e823246a4609fb0afd85aec13760867048382c9c2cce0b170af69d122c1db16ed20aa87dd4b59a35cab7b6c300419921f7d0639827fc3bfe16b7058782abc2abe0a3f0abf821743d7e1e710464827ec2bf61dfb0b5d826ec3b760abb04338265c18f61667058b8789c2bda1f750aea9bab410fe0b6d3fd685d043e82170d0f2282074143a1d69065e85e4c12420bf30561878d4146a0cd30eb782a7c2d8a36a116cc8305413a60c29045c9b3e478a21eb2bfd6c34843c8a0c732bd6828d4a26957ad866482a7c182a09d32f56878d43ade36a116cc830a43fe209e304288324c3db609db0ea585d2c19d615eb0a9d82dac16ca156504b98fc04197270510fa257ab6a26a0c72b756c7834117a081cbb56c30043c3a538d33e6964b412124f2d0fba9953414e208c904fd857ec3bf60bfb0b5d826ec3b7617bb0abd87c5c120e08fb0fc3910b418e61e3505f998cb4bf9a0cbd0bb453cb63c4e414d0edd829c48e5b1dfb04645ecb62ea21768ad96c33242b2a179512038317aa65b08530f0558cb6879a0a710464857ec17f609bb0bdd8241c2cce08570fc39e0b2b25b1f4904fd857ec3bf60bfb0b5d826ec3b7617bb0abd8241c2cce0857047d8789c3f0e4a2d0fba5a8b63ce27448a516c7df418e61e7136168262c17e60cbd25e65b0b61802782d0f1a945343b02442d8b289bc32f05b0c010fbe831cc17e643cd065e85da4c69a0821169a57f36180208211ea8823e415ca1632b3e6c265cabf216bb04849af3613f61f48a5e6d8d343b060823069185be2879b0c0106399d5343e9209fb0afd82fec2d7609bb0bdd82aec12ce0b6704cb8241c150e0b270b338215c3f0e174105f985fccd59a44cd0eff95332b59b16ed22aa5ab362efa166304ff91554de9a1d6d0aa68344c2bb608cb0b2d85972a99b58cd0aaf913368aaa16ed37a6563363efa5d4d37a6879c4197a634d0ec1859343b7a179cb7a6c7cf4ce9a774d8f3885da2ae9b08610b1859d362cd2155131a6971243ea6161d0f85826b42d19634d9fa882d4c2c397d4d8ac6831b2ba9b154d0b2e8a62414b5754d860082424ca9b54f90ba0515363f722540bca6c21343b05594d8bbe85a4c3d261eb2b8a6c5fd43c85514d86398262cdc99414d86008289c52821e26b726c300418e6704d0fa4827ec3bf616bb0edd82aec12ce08fb0f1387e9c15ce17410fba8762c2f3a086106269e1343a7a097cbc26c584c2c620b310ea887bb2e09b0c01048485d0415761ebb0b5d826ec2ef609fb0513875ec11921f750b34878d4de194b8daa4690a34cb19538d84f38579c3bce16bb0edd821ec13f60c070fdd9c412cb1b5a8d398692634cd1a4f0d3b86526363efa768d37468760c13ce16bb04fd8d72add1b1653328685ecaed1b480d3e028d72acd1b1e97043d85fec6b955a8db9ca87dd43ce208c904fd938e48fe9428d84b49afd2f91b0c010ba09dbe4c4194c8d85ea85592e91b740d38fa5523614e208c90bfd821ec3d2e0a710464827ec17f616bb0bdd8279c3f0e75f4b786c7f442c614f0d8f299cc32ee1b3ee10fbe55c3673420abab386c2aec3f7616bb043d8761c192e4c0cb986c31cc17e61e7104cb920e411915d0d860082eec3f0e1741053c85be2ca1b480d115087c2c5cfa1f97042b8315c2d7609bb0edd87fec3e2e15fb30f2960341191560d8edd998362f0e15e73c065e8363eea0a270f1385aec3b7609e722065883615761fbb0b5d821ec3b0e4c0d8ef39d7d2e81b1e7135fa5503618d60beb2524510362f0e780d854b9d7d2b01b1f492002878ca901b0c01064b87a5c2d76087b055d87c5c2ff617410fa4824243c121e32a3fac5fecd3ea087b0f4b5afd611924bf584fd82fec2ff616bb0bdd821ec13ce1f870f4b9d7d63efa31c1381c87ecc2df20d230ec15a7d618e6098b30825c7d610020c010bbe87df418e61e710464827ec2bf61dfb05fd85aec13761dbb0bdd82aec3e8e09e704cb8241c2d8e1667042b823ec3c4e1f870f5387dd42baa77350f5a832d4182a1615393a827fc3bfe16b7058782abc2abe0a3f054f87fbc146a0bf3373a8b3f4fcea15590fec85f643b0617410f61831e41a420a030b7c8b66415c61da3064987afc13b65fa90ba582304f5917e75847c87d9411496e758fbe875b4d6aa0b6d0f5f821fc117a176916ba8cb54b8a17275a2aa875b42efa0915060a858543a7a17690fc893ed480ea16930f4985acc2c760aed0465859fc2bb6342ca03ac5df4b16a53b50bfe977529f6b0cc90bca82bb418be09e306498a79414096bb584f18324cfdaa1f2ca9dac20042efa55b5067a82bd42dea5ed53adad47543bbd55b5860085da43f220aed295a9ac14ed6a17410b769d914197e09e3043c823e42ab225e4bb5ac30043efa1d8104109aad4746a15eeb55acddd4158a1f65047c54ad610021f7d0f0085c0481f21777047b82e0cb8a21d830ed192b643fed58b5840085df42f321f99042c831643eae1e770be787abc6e563ed2bb9ac20042efa5d350bcc87e6410b20c590fab879dc2f9e0aaf0f5782ebc7eb55d35ab1a827fc3bfe0b0f0aaf828fc3c8a70d5349a564d63aa21768b49ac31ccb9aa6135289ad175417e56135851a878d4c8520a9f0eb787b4c19723cc2ab1ad15543ada1e45040085df4b86a0cf5057a85bd42b3e1e3f059f9e752b86b54352e448278c15da167eaa1adf754199215950bca82d7cafaa6305301a82bb418bd60359d9382ecc2f2676d5057787a942ab22406abeac31cc3e7a173d05f98317c146a3b270f0f82ecc3b661ed325445f756ebaa5dd58f879ac14bbf2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50a38fbe95c8cdbf208730be687f3412460cc30ec155c8e73fa1f7cb391c20042ac217610ac056c8e3efa0c730fe985f4c3b06165305f950c8e19921f9f0ffb824dc18514d23860087df418f208792291df1143b0579238fbe85f643fb2455ca491d1f7482461d6d281e8cc428247084b24119588c2f9e1f9f34118597aac4708010bbe9508c2f321f99042c831643eae1e770f5782ebc3c5e172f042e8fd6c3d6a335aaa11df5f4f0461e4526e15e08e13be085d0bef5a08e10ba7d7ca411c300418e6538d33e6953e486fa09fb0efd85aec3b761ffb05838259c14ae0ae7198885aa42c1209bd11b1825f43c32153d272182fca9b870c012b0191d0c2d521ffb04038301c2d7609bb0edd85dec13f61d8705138239c3df617670add823243e92437d0eb8855c4b7fa47fd122085d04d0aa17a1261e9e30c157e15ef0b8f8274c764e78d50f595e30e10ba0bef0bdf9fd0cc18671dd0fba5830efe8657430b185fd0e99ba097d124d820f42aaa5042aba1c7dd41a0a08f8a3a1c300418e61f693bc4876ec3e0e1fc705738765c3cae33113d81993742caa1fb53e2194e34a9f2160904de90df43c32097d04fd854f42d760bf304b39390ef48615d1041885d042ae27242bd21c7df410660b8b0b1185e72e4871f7d0ec182a348a9142438ac6825b2f8875bfd23fe99e0c3eaa16d526aa820f4d0860cbf2821857bad087085d0bdf82fbca08708933021c7b6c13b61d4b0ba5854ec197609730b7194cb2cf070cc93941821743e6e160f0bdf8278c19261edb04ed8576c3a96174b046587cac12d617ab05b58566c18520c5105028581413f25e8304ea85fcc63115e83840085df42d8a687d277e820f414860cad0be087d344aa209d8b941c20041992177d0ffb824dc197e09e3064987b6c13b61d4b0ba587cac2a760b6b048d8566c18520c510b0299c0cd0fa083d065685f042c860a0cb381c27548e0717f304b95ec0e18021f7d0639824f4d0fa72dd2d2a9355412fa1f490b6a82c2c137a09fb0afd82fec2d7609bb0bdd8219c13ce0a870b3387e1c2bda1fed3aae85884111a6c48ab01c32d42c2a0c15055992ff42d5277890edd87c1c3f8e0ae70ecb8795c66226803049e9a1f412fa15ef04de8217417dd6803b26e87ed4effa27370faa857bc19de085d05049d37417dd77fda57e96ff4ebfa47fd8edf821742efd5bfd84df821743afd4bfd8ffd8301c2d761dbb04fd823243ae215711220833baebfb7789326e876ec3f6a1f070fe382b9c3b2e1e57198892bf49dfa085d0af795bf4197d4efd85f785efcadfb687d04f1820f419261edb19128276a95fb0c732a7c85824137a437d04be8786413f615fb0a9e85aec13760bf304ea87d1c138e172704b3831ec2d8e1d71060087df42ba208310ba092df418660be50bce82e2c3c461e4ca5bec2b145a5217d905f685a9286fb2ac106005f5f69c7a5fbd3cbe5b5f61002177d067a82bd42b3e1e3f376a5e5f61002177d2a3e9b9f419ea0af50acf878fc119a5e7d8f2298aa2dcfb727d0f22930f418be09e306498776c19966a7d8ed58586c80a1727da13e87c3c3c8a4998a13ec79142efa6b053214823f481f1747d848287dd2a8fb1f9f04df8277c3fee1e45383e5a1f69aaa0cd52d2a5c1f62efa3b270ed99c15411fa6428afdec31cc3d6a17350b0a82454182a48bd3d5e8277c3fee43550af785c7c3b760c070f838789c3b2e16a90504830d43eea0cd505f9935542b7a093d0f0c832fc11a209e3064987b6c7cea15d10ea5879bc4d6a1f6b15fa5eaf61002177d2e5e833d415ea1e3f046690af62e362cd9044d572f610020cc9358285f243e1e1e010b8085b24ddda4ad9207c522f618021f7d063982bbc3c3e1d7111408fa0411921dbb04fd857ec180e1f070f138765c662216bb04dd85aa4157609e7063d82824186a1f75066a82fcc9aaa15bd049e87864b65a08310ae8855642e821ef91ea88d0d45a514e3d8bbe85a4c3d2616b30b1d8232c2bb64c3d0b3f879146859523d8450833042b01423d85d994dc410a639a8b61ed46e44e4d4c3d85768cc44eb9224f5142892c12f07b16e3124d560f63c323f212a6e520f62dda5df9281ec93d4eb921dbb0add877ec41a665890bbd8968c562167dda8dc876ca8fbb16ed1988876ec2b761dfb0b5382324bbba1f48a1eec7b4c2d7217c2aeeec30042ae277890ba085aa414c21ffb0ae685aec2fda5330a4eec5b8c3c1571dd8639875c4edba7789396e876ec2e161fc704ea5db762d521ffb040385aec13760bc7047385d9cc5b972dd840c95f64ef1162dd8639875c413aa15730a9e8f9f299bb5ff906395d37618664094aa6ec30d42c6564ddaa2a854f4b4a978dd8fbe87b0c2da61d830f5982c342f260a1ca06ece26c3b357f5d866485b8c19261edb04ed8776c3a96174b066587cac2b360cbb0b0d830a43c1617b50bc9826a4143a0bf506565d57618e60b0b0b85830728abb5d0d0ec15e57614521ea904259857292bb1f7d04a18230c3df1615d863992bb43cd20b69046a87b542ad208c904fd857ec3bf60bfb0bfd85aec13761dbb0bdd821ec1576157b0ffd8569c10ce096704f38265c18f60907059385e9c2cce0b17047d87e9c15ce1f870f5387a5c17e6551d0aa687914d73a1d6d0b985ae7618e64d9d34ce8557cbb3a097d0f459bfe2bb3b155f140d9aa729b3b0c730eff8a06c12fa15ed0f459bfe49539699db8ce85bb4aca9719d84ff82c3c155e0a3f0ff78ec9cb63a16152c6a9aa743c3a5a9d0b2e5ea7619da1730ad4ecf8cc2cb56a9d8af692a76103a0c1d05868334ac53b0801066485df4694236a106148224c2faa1ed10f6d8776c3a960ccb0fb58766c2a76161b0ec2825cc2f6a0853057487acc12da1dc30b8e826843f195b1d860087df4dff20bd30ec182e8c10e60cc3056182484179a574d0ba05547687da281b04ff85adc147e1fef0f5f87914a3da09330b0a87df42c260c2d1d93908743ade701d0b9882b4c10661eed0f598760c111a17930b0e508764ba60c010fbe8584c3dda) (ReplayFast.packedGroup 6 0xa953af985854182a0aef0f0f83374bbe769531f40937ce70fa2c00baf9dc7cc3a961d9b05ad9a9f419960c9b0eed94dcae3e715ab040d90142c3e77e331b9b507ce10020cc9387987cc411620cb10eab825dc2dee1df704878223c3d1e1e010b8085b242b9258f304c49498c3b3217450f2285df4d4c609613ef1563ce14ee1599054a90f4ae1e779733059543ce100208cd0450932cc11820ac106568fc04b05225e4b3b9c20042fea1ff51501932cc15720b210ec254dce1002177d1ca08280c2b1a08cd0b8987fd43c5a4cb305909e94af2e744b30f5a90f22d2e7177b047d85aec3b761ffb0efd9784afce70cdd0f3e9b9ce11ce0ae70b73959ce2d761dbb0bdd82aec3bf60cfb1469529ce11ba6192b939c5ee43ba24b130b7c87f0c18895c738fbe85854b4921f8f043c8222411f20be50fec828cc3b05487385258b004132e15970ecb85e5c2d7609bb0edd821ec2ef609fb0ab38225c9e2616070fa482ee42c1216330b54826742aa2087d0b98536ce3bb21e510f82556ce180217310598857442f4216a90b3487522e367094b0aee9b84cce1a7b333be957ace180262930fbe53ace104609e4bb59c7df42c2615d9058285f8cf166174305c389484f54952b38ee885ee4121217850fa4920e43a8d4cb3840082b8443061580b259c5ee42e8144b38f2292ca2f167161324ae85f8ad16716130bc2821143f720c12b059c7914ac6540b38b5d876ec15767732b799c3374bc254f3392aa85deaee671dfb21be55cce18e61f95042a87dd2f6670c730eee82f74156e0caf061f82bfc3dfe097d047382b9c2d761dbb055d8dcdccc1945338b249c4cc3c915933baca83002d2670bb92c09524ce16224312b899c2004199217b10fd88ae22fc6715bb1c3e91f4adc6708010664877c472115633840085df44c4264331b10854ec16761d4b046585c6c3eb616cd056685fd43fea7433850182e342b016433840085df4c55216cd056685fd43fea158105c68280c16b61d4b0f6d8d0b29fa762a92c695df4e18022c5b3a699fd4a8fa70abb0fdd85aec10f60c970ef393d4aa7a70acd0ac6933a287a70b11066e93f8abba7177d27699534c3a961e2b0b8d9074c53a20b4b056585d2c2d960b9b066d9e34a83a708010f2485b3417823b28a769c5df4f5a61d4b0f6d830ecf7c57ad38aa58a744b9a6089b064d8232c199615db0f1d91f8ab9a708010b66936a4159974d38aee92fd2a9a7177d0ecd82d6cf1a77a5305015634e1002177d0b6682b342fea1ff52ba95034e16227f68bfa9de5743e922ce30b5453d4e11ba31c13dc955d4e3b1a158d1fa051d4e10020cc9054887a4410521e4522a954d4e16a20d3105e8830b42d520ad50b9e85da416fa1ded0ed65154e10965a53124d5654e713615eab4a9de574824549538fbe9158c3f4616c30fe65054ef1aa6f18bf29d718cfc32177d31548224c159a15db0ae18a7d2f4a7158d0b365694e16aa4ca30f718906ae4a7795d23ee5494e3a96153b1b105094e3b7615bb32295714eb146354337518fe02e8a70b7d2a29d3e8c3af9645386008578418221740ac29c5df43db63651040087b6c2bb61d4b04658552c2cd60b790bbc87ce47ef96793857185d645e217b938fd99ce4c10e56b938add8b16ccc1973938fbe831cc2aa61e530ec182f4c17e56d939e2f8dcda9b2738831b9b9864aab270b5b0ea587b6c3e257993924d96a4c11261ddb06658586c4b056193ab0689902832716ed0aef5fa4e95260b5aaf49c33243e5609ab061487bc417d166938f9a8926a8d274d230b7c5ea4e2c8a249aad49c76d443ce2e30a549c752c3db6529384f187c4ac52717b90fdc9148af9273d9b06395724e3d8a1f44b649c5db4125e1d6d05b682cbc2e7a1d5111099ea72d1274d89127a5224e2c260c070ba38245c2d520c130b1a87e12de271d8d04b653c4e2c2617870bf3891b2ce270c070ba385aa42c6a6b1385e88211296271f7d0bc38579ca3a208f8a189de574ca257d13846387b1c158a0ca4a689c2b44137175138ec69544e3e821580b289c5d1492462c0104cb8765c2f2e16bb0edd821ec13f616072f09da84c11916e138ffd8301c2d761dbb23095984eb6ca08c8a309c761c192e15e73afa5a84eef125994a509dee8c3e9172139660831b2a4270c73058385c1c2d7609bb05138239c2b2e1f751708825f288271dbb0add8b16ab02708350f725a04e3db615db0ea58232cb782163b0f595ff8e15c60ad90f2a8d8929fc71e4535f15df8e3f5615eb04dc879928fc7177d3df1c2ecc3f060d12b5f1c5df4ebc60a7729319378c16ea7de3a07c823f41a2a6428a6f1d078cc3c575e3b8f185e2c58021d9733e6876ec2c1e5879361e5c78e83c6084b30f1c5d1481f141e385c1855e4d8c6636304259cb8ca6c654d9068a8585414ee17770ba292b62e5c7096104498576c11960d2b044d9898c14ee0891162d87fdc157615bb0b6682b342d761dbb05fa85fd413f60a6704738301c181e093d04be826342c1e09bd0b54879c4103a169d0ba454d8e2dda1ff6b1b1d598c87461dbb22b187fdc109654d92c3c8345414ed4563860087df42b7617870b538579c3b0638a30ed185f34149a0b230ba08788415f1566384b09a98c58b615bb0edd90e8ad4c70a7731319f18ca4c715b524d15898e109209b505245f18e7c660d2aae31c3454a7456c638eb69918c3e22176d0ffb5918e2eda1ff7060087df4df461dbb0add85a9c2bce1d830ed19ae8c71456fa38ba2977e29f477ca306395de8e2e8a795d261e59e8e2d520c090ba05ee8e3b760a0913c85ae8e2e1a17cd39d1c29342e8153a39054986a440d143a386398301c15ce1d9714f0875f42a7a1d3d36515168e109a0c4d0ec187c342e8149a385da8d8842a7637c932b85068e18021fe1048885d02dd471dbb0af382a5ca14556a38ec199a8e18e609e70af385aec3b7608e706038765c53c21d7d3e51c5cf4167a6ca39cf085aa299471ee305025d28e3ce609b70f878dcd442fa2e30ac51c30044f0648a385f0858442e81)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2b0f1d8239c180e1d9717188792417662c0106388294c3d521da90bd485fcc3fe616a905f9822b42b7a22db0eef5fd6ebab608cf056782d3c171e1f4f1b9b9a46c2b76154f0edd920ac3cba1d4f0bb682634bcfa0accaeadc7df418e66a5b29cd85a0c14c615630eb182d8c2ec6088f1b9b9a46c157615bb053f85aec3b76093d05d382eb43aa21e4533898f7542edd6a5b86398777417ba0cb70487832bc19fe0b290bf78dcdcd2360895055d87aec2d7609bb047387bec2b8e1e7d0abe8797418ea097f05449b26caf35779bb71985922af371db315d19226c15a60c9f0b2282f941772156ea9cdc5df4f93616630f31856bc2ffe0cfd05398dcdc157615bb0b5d876ec11ce1d97160090e8c3cba1d7f354d831fc3eda0d1304ed8576c2e9608cb0bed858ec60516a9b849e855f4157a176d04c69c84c1a257c9b8f229726e2eda7e52b64dc30ec127621a90ea585b2c2a961f2b0b959b8cc7711489b85d9876cc2da6349f13b88b8c47a2a2108b78dc5854e2364b1abb8dc2e64115e09af0bd78763cd116621b1b9b52c6e3c8a4e1ab98dc5db48ea5531bbaf582ecc10a6097318c482cec3e761d4b046585b2c3c561f4b0555914cad2371f6d23a99d02ae237177d04018300c2f6e168f2ca69d7ac199d4e1b840085df484360b990bcc822bc135e17af0ec78dcdc559e621ba6f9856ea8437177d23f585ff4136e1f0f067e827f414e637350fa79d28c3db609db0aed9d7ac3a96174b046582ecc3b66154b0fed85f6c1a563534a3f5c5db482a57beb8fce82974ad1208cf056782d3c171e6d92a1f5c5d14dbd651eaaef5c7c4410bd6deb85b687c44cd5575eb861d824ec6fb61d4b0b65834642a96172b39585c7ae3e22092ea8f5dfbac3b3272eaa0f5c57e42f097eeb935c92bac3c6e17f70bcf830fc2c7e1d3f045f999c43eda0bdea575dfdace5d70b6d043f54bae71fe20e3061d828ec2c761d4b0ba58232c3e560cbb050d8b8c4b1d709733475c332410a615550b718782c187a5a24bfb5dbdac16da0a7eb7b5de5ac1312596b2db5979ac86d5476b84d3821ec108d5b6b86398777417ba0d0f065782a54fce5436b8bb68337416da0a0f0597879fca9560cbeb2b5c30048d561f7cbcb5da5acb2d70b6d0b9b5a5aee2d60b6d05075c5aec2d6516b85b682cdac2d75e6b373582db43f7d5e6b85b68297adcd7766b05b6879faecd761710aba949ac94d6176d04a7971acd7214a6b860787db43fed526b8aa695aacd7226ba12e35c200480d62d8905d98c6242f8a1d4b04e5878ac71523a31056085b845c626950a035c200410a60bb3061d878ec12761d4b066585b2c2a961f2b05e585cac5c6272b1056085b842e421f21062485ec42b8a24b705b685c543e3d79ab95248f4c4e9a208530aaa82ecc18760a3b0b1d8752c2e9608cb0f95920c2ad570b6d0aa759aae2eda0cbea355c59647d697aabb5559b62ab55717452a555aaae2aea2c01127a87d24eb120996a155c31cc180e0ae715e08777417ba167caa55c2a54f05564abb595972c46c8e542b34c45a2ae18021f7d0fe69168c2f9960ab8639877743fba0b7d0f068239c19ce16bb04dd8279c2f4e22a32c585acae6c8e469126c48a142a6571d452b8458cae106a3ba2a195c300413f61dfb0b5d876ec3ff608fb0b9882cc4f2571d5104a88d802d25715cd060088e8c1662612b843085d0282570c7335158777417ba462b2b65879f42aea582aa315c5dd412ea582b0b3e5a8aea456097538e58af02a4571f7d30e59cf2c2aea1da30fd195a8a98571599054a87d22a857173d05be590ae3afa08191f915e0aee6967252ac15d6a2c15cd682b8b539dd2a90571d9724e55c0ae18021f7d065387a9c134e16bb0bdd821ec157609e705fd8211c2e821f49063098d542df173cbbca59392c580209970ecb85aec3b760ca70af39f12aab9715cd065385a9c2d761dbb04cb9272e5802484ab8e5c7fecfa960c06b0e5d392ca99541cb86559a32c6d415ecb8639830bc195e086f361255b2e18e61ddd05ee832bc15fe1eff0fdf825f411da08e7057385aec3b760abb04f39632ae997094d0ae65532ee696484b3351876ecb19716a729255a32e41a26d70a465c7d1c118e0cc70b5d876ec2f7609fb060382eeccc25774b8af39492aae971d4705a385aec137608e704038565ce8a5734b85ba8b004132e1d973ea5c5aec3b760ca739455352e127a1e0d05be87f347d5a0ae6bca5c23b4cd46484b2725876ec2d4e7c4ab0a5c24f43c1a1fecbf25c31cc2c960c4b05f95392e2b762be90edd8301c3b2e4fa314f05692e3c1a22a3311c5292e3e2a61e4b925c3254cc25524b8fbe9a12cc6aa7c4b860087df43f9a17cd048683434c89773a30ec15112e3f9a17cd05869e532d097628b06005212e180e0ae70ecb9514c53c1404b8ba29562c2c9e0b11066e9de2e18026d8b04ef9762cd72674d33709876ec3e9208c9047d91fe4e40a7c8caec5c5a8ceb156d8b8b769a24c9079758bb9299a54aab177e8b24c58277a8b170abd0b5e825f43ed23134a4c5c2974e31716a336be5462e18e60ae70ecb8b98afd17154d0b769cdc487461dbb0add85a9c9516728abd45c9904b5171dbb3545c5a9ce5154a8ba45183002e517495310ed54a2e187a1e0ab145c20441a221740be45c2b542d515c8bbe498cc42d917672305bc85de4100216490f2485a843b821580b445c20042efa179915675422e1002177d2b85833d42b3e5e7d0b6653c2e2dc6080b059655c2e1002177d3d0585e6410b217cf388552c2e3ff60c070b0385aec3b76087b064b8579c2f2e4f52ba85c7df42bb23d510f7c823e43b060bb90aa19f44ae217084b0f228841ac2176e0b068a8763cb16a335ab705cfd6c559e1d8ebb05c30043efa4db3393985d02f417740b05878557c3c8a4fd2b905c27ec2c0e6f32b105c5df42b1a4428be05c20042efa154b05ad9d0cae817157920f9826543fae0af70f7b820bc3b3e095f0baf82b7c3b3217450f2295fcc109621332c6955fce12c2093304259ab24189e) (ReplayFast.packedGroup 6 0xa953bd15079e8ace178b0aba82dd414961e4b3c7382584b5ce16f723e356b9ea9ce74e72973877dceacd52e784cb85e5c406a16bb043d85dec2c0e50baba73d939c8f8d54e78ed797b2ac9cf088f0f478b002f1cf0c733fe3825dc2dee1df7044787a3c17e609970ecb85e5c2d761dbb043d85dec13f615bb0b039cd9cc8a66366b9b3c80d4ab666367ae4d829da86cf16130ed69b2ec2b596d678fec8bf6c3df175678bb699862aacf0b1129535959e18c20978a2b3d269c12c26fa73b3385bdc185e179f0ba28212c549229d1052782a54b14d7667b933877dc2eda174513108a7443c9e0a95270c5c99e3efa42670b4197e9a84cf0c010fbe97e9c14b2165904378340c1106482b0edd85e1c2fce7066a433c34e42f8570678b0985d146afa0cf90b4a8318abf4f174533535be9ed78e6fc6a7d3d914ce20977a78ba285a543eea20b73abd5ee9e2efa7fc71b10854ec16761d4b046585c6c3e961f5b0bb682b34b9a67fa8aad3c5df415c6160505218d092b34f1731121a952ea934f084b215398a9cbd4e6ea72e4d8793abd4f6bc728135ba9eed4e5c9b05c75da9e2e8a52a73353dea9c127a0b7cbd53c239c2dce16bb0bdd833ecd7f552a78ef0934eac54f5c9b052750a9e131250a7066e824f416fa1ee7043d8349c2e8a0a952b995629eae660a270f13959cc124d50a78fbe831cce24e0a830b418558c16c60cdd2b93c24f416fa08e7067382b9c2dce16bb04dd876ec2f760abb0ffd85e9c3bf60cfb3229856b4175a6f330646875443cea63fb05985c49e19ba093d05be8239c19ce0ae70b5d826ec3b760abb0ffd85e9c2cce0c170efd9289e844e5827322982a54de654227860087df43dea15f50efa8240c2b5a1dad0ff682d4448a158278437995aad04f54510f7c5209e8ea61f6d059b5409e19ba602785ab829dcff8f176d315494f4adf8f731b2de391f1c19ba0a76b3e3c5db4d60947c78bb692ca2f78f46fb0aa756f1e19ba0c4eb5e3c2624f58e0bd7057b85f3c2b3e0b5f066f87e7c9b8f084b0bbe85db49d8e289b0ea58552c16b65ec705019734c41520c9b3efd881a2bd8f158d109982b329d8f0ce10eb087d8453a267d10aa55eb1e1002177d2a6385e642aee1fcf0457826bc175e17af26635b31e1096688aa663c212c2e8a2aceaa63c5df4fa8e0bfd0bfe826dc3e1e0cfd04fe829cc137e40c784259d28c6e6a1edb04ed8576c3a96174b04658552c3fb617db0695858ec53a21db31a9a82ecafa8f75470bdb91d4c2eda0936baa3c5df48c8e08030b47876fcb28f084b2ca68e1241876093b10d48752c2d96154b0f9585cac5c62164937199ef6a8c8f6dfb04ef87fdc10be16bf0adf82efc125e080f0aef8212c2e8a4447065f87974daf60abea223c200418020c730f2e824f4157e6ffb2a839621cc3761e6f1e988ab0cf35615ef044a9ea1cad0e63fb0b5d8761c11ce157d050c85aa4100e09bb0ebd8571c2ece1fd105de933741a421fa10bd087a2c730608f905f2833044e02171f0f6182fc465624f08ab43c754411aa1f7111e45ea1e1662177b067d85aec2f761ffb058382d9c132e09270b73855f4890e16a9266e899d2890f1619040c88232b10f0c012f84898ccb462157d0edd82af42b7615e70ba08d91c3ba2177b0b5d8751cda0e171f05f88ae8c13a60c3b0ea585e6c10b609ed0f8e5b41e106a16793b5d92beaaa0f0c0104b0986ec3bc21741055d87aec2b7616bb04dd876ec2ef61e0705d38239c102e0b470f0b8301c148e1da70abe9f01ca6a616a90afc8286483757c0786008584c14521d510698876842e821ebb0add9fcec13761dbb044685d9c3b4e6389061694d4cace16ffb84a883234142235ad0b9885dec2d7615a706165afee1662173139fdc25443aa263fba0c48300287f70b8305015f7ee19961f8310515b7eefdf61d610fb0967ecddf608012d7d85602b3f708010f409498cc3f61e5d0b07587ee2eda523133ee5fbeeddf6084b2e4d5bbee2eda718aa77dc770c2b7176fb85da8b8c442fa5d7aa37dc7db4e8157afb85dc9abeab5f7176d13105abee106a09e4a57dc311c3a8e41eaa97dc5d142d2a4d9318e08579c3bce1dbb043d899043f763736a27dc2dd458024f3306985a3ee2cc217cca47dcb8c4d91570fb840082db4764e089310f39e0f4176609db0aed8b8c42e9608cb0acd8256c1a561e4905d887b0417820cad0405878f2baf70b6d04495b5ee16da6c3ca6bdd76ecb161757b8b4a9e832aaf7093d05be8239c15ce16bb0edd82aec13ce16a725459692a82f7727b055d856ec3f7616bb0edd821ec194e0ba70ed38779c45460c2d2c585c9ee180216130ba08d91c3ba2177b047d85aec3b761d470b0b85a9c108a38a306095a1ee3efa0c730b418558c16c60a8f0adf962c43eba1e0d049e82e9c2f4e16bb04dd82aec3ef60aa725459a4aaa7770c010b58856c42b1e4dbaaeddc5e9cdb77352105be536ee127a1f5d0f0682074705229e0bcddc2d6c3eb61d4b0465878ac195630a8b0ddcf7543cdd41bb8698875442d5215bd0b1a9a2caed771f7d063982d44c9521de305f18760c17e61d8b040983112c5771e5d1e2f8dcdcc9555cbb8fb69422ad9770b510ff1532ee9c9637372a5dc2df4725208e70b7385aec2f761ffb067d942ee166217310ae88a6c2fe770abb0add85aec3b760ba706038769c2d52173d06168a6b2d677174116c085deae6771e2b0b8d9074ac6774e4b1b9b50cee10020a0504e082012da770bd13e45534eef7d66f1b251d87ad41a2a164f046782b3c169e0b8f0ec787d3c199e3737348d856ec2a9e1dbb2415879743a9e176d04c698aa415994a3b8bbe96f6c10060c03054985edc2d1e1faf0b7f87ffcb29a0ccf1b9b830ec127621a90add8752c2d961dbb0aa587cac2e561d9717188592458026e3321d19ef6e3cba177eadedc20041992177d06399dc6cfeb60cf5057a85bd4186e15f70b17820fc127e173f068085bf42c9e0ccd1b9b85c6c3e360c9b055d856ec3a96174b066585aec3b761f2b05158566c2fb6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80106648e60c2e420c493ae7c31c417523b02b2e7c20047baa76cf2f678e60c16421f2104508761412da17d50b5e57b3e100216c10460832b2ed9f080b124d55b3e1622547cb367c56ec3b765c8b1988878d44b354acf8f6d8576c3a9608cb0aa582d6c2cd667231f7e5333e3d6a15b524679e33c899f16ed2a275e33e1a2a17453467d24cc129d48cfafa793d3cb81e094f050a8754c2bdd5f4f8b7685d14b8a54f4f8fcf826fca5f60aed0ba29703c197e094f2ebd82054142a1edb0b8f857bc3a96638f0a9d8dcdc816e1dbb0ecb9c53c2f6616973fec8c982e29f0c730be99853e8e060bf2a0a7c5df42d261e930b3987cfc3b7e16ed2a2785f943cea1e453e2782584d456167f05b68278cb9117c4f842585acc851e75eb044a8287aa89f17450f889ea2a889f177d0aa69a23c15261693043b8263c3f5e16df0f9f85bfc3ffe1dff0ecc85d148f1d678f8576920aa8f1f528f0bf29ce3c1a2a0cdd06675ce3ec31e0d1534c758e3e157615bb0fdd85aec3b76087b064b8765c3bce31c1043996c8c3f65698f866782c44e31f795d2e079248ac31f2c0104cb8765c2f2e16bb0edd821ec1a2a161504fd856ec2c0e0ccf050f82c44e495528f8f228212ce461428f854a8333af91f0aed2725992aad91f08fb06038789cce2616a905e8858d4e8fa1630b447c5df483ee0a630b318798c12c61e7304db876dc3e1e0c8f0ad787d7c2a7e0cff0bff833f413fa0a7304ff876643c8a7d0fa1078d40c16de520f0bf2856d4196a373504ed85d2c2f560b6b370787d3c3c2a0a153f07c2014867609d8b707d883c58021d970edd830542c2a0b110b4f8207c4c660a7d1f405483e818e57f6b107c2c44fbed420f84428212cd81d5c0f8ba29a7dad81f37350f6d8276c2bb61d4b0ba58232c2a961f2b05b5834acdfee096114e887d3c2e8a47f6b7fbc5d14e3ee5df72bfbc7d3c162247f7854a9f7dcb7ef2c0104cb8765c2f2e16bb0edd821ece4157df78bb69fda2bbef0cc91718859243c92218913b285ea43b521f6d35da5a7de13120b1138d95c7de2e6a0cb5219d8a80a83ef74770b5b82c3c2abe1e4504259b9dc13127af6a37bc7b4cb7817af78abc9ff1c1002176d315494f9c2e6a0cb50b0a98ddc10fe5d7b0f6d8276c3a96174b04b587dac2f560b6b048d8566c12b647770eb799dcc119a08a13105932cc19c66dc8a3bbc2004110a09f912038278c15825d49287958dde145a7576a1bbc30042fb215d90ba08774495f57577840085df446621edb04ed8752c2e960a9b05ad82dac105a6a690ac69d9dabcef0b4323495b9de2e9e0d1529f35d9de11420a03265982b0411823a00ad3bc29e43b056a778edd929de2b7672778bc38579cd8ed62778b048786284ef3e753b9b5f1de2d3208990b545b1de2df25eb30f7c5d1de3b327eb70eb682bb48ea6740b2d1b82f7c3cfe0c0f05978297c14fe1fbf062f85cdcb36e178b1600829f4132e1d970bcb85aec3b76087b04fd856ec2c0e1e4526db5b6def166760aa6dbd4f9c1a2a0c150aa787c7c6e6e4a4aacdbc212c3c8a53e70bf2834542a9e174520695fade946e5a37241391bec17be1e7f060782cbc14be0a7f0fdf8317c2e6e68b70bf28212ca7ce1db5054a822542e2a7bc70ef787c7cec6e38ff33f35a2de2af217452b9b8252cc3e64a72a05bc56ec2f0e15e729829348c8f117737841a8c972ae6f084b3d9b91cde12c25566bd9bdf8dc3e3e43370b0a998dc58021e452b1b50cde3bde1e4533e38b004132e1d970bcb998dc2d761dbb043d834542ef609fb0b038553cab663274bf1bc3054cc6e2c010f2299f1aec6f29d1298d558de87d66b04b31bc98cc12de164529f3568de2aae46fb0507528de18021f7d05169325c2fca1eb50ada832d4e63665d70ea082d042d621eb104d882a3c2b1e17453aeb834542c2a0c150b3b87ddc19ee461704fd857ec17f616bb04dd85eec138e09e70b6387e1cbbae2fc30ec15775e3efa1fd911da87be2ebaf0b11068a859dacbaf0c7335ab826543f2a0855062a820dc2dee0c2f0bcf8237c3dbe0d292b6b82584f74d56d7868a85854182a0a4f0b778247c2e8a68d7066e830047d021dbb05bd823ec6c8e0b310fe887e84b92e1ee5175a930aad1af1f7d055d87aec3f7616bb04dd821ec3b0e0ac70ae38779cb6ae1d83063c93acc2df15b57b6b387df2d6af5357044785d7cfaad5357b72b87a3c15be7d57840085df42eda7fc7119898aa43db61d4b054d82d6c105a6a690450856345b320a03046082b048d916e57a02b82dd414961e4b392b878dc187e0d150b0a830548d2d72578600831cc90ae0bf30ecb876ec2b7664570ac88764489f56457b42b82c446e6e5857868a82e3ad0af54e729735215e156e0d1505a782c44b6d54057863998e5c3bba0bdd055b832bc187e157d047385aec15767397068a82d3ae72f64530ba296daac72f0c012d4b82624a32e15910ec885d1416220d31047d858543b7609d70efd83374512551978b0a830548d2e0b11334b825dc105e17450bb693862cd2f0cdd3bd151a5e13de6791058f56a5e1a2a0a77062785d5c2eda7c9704b09809af92f1745270c5725e180217a11ac85325ee6360c012d0b9c85c3e6216b10b9487ca43dee0a8f0ac797c5c2f161e4529f357c5e10964917258b96c5c2cee53e70b22876d4a42d5b17854a82c44862d4b1784b09f45c2cee0a95218bc24f46a457d178eb08a74416961f4b05658a9242e9608cb0b65859143b6a5116a48bd985c3c8a6fa6a88bc20ac1736169b066d820b41992177d0bb693b4cdfcd66178f229ff1a8c2f0a95058887522b42f1d570feb87914e7cd72178f2296f9aa42f0801066485df42eda4ed3399d8752c3f960a9b0ecd82d6c105a0a032ee99f5342b1a15e905668274419360ca116be5bf9e14065dd33ea6857a413a167e78aa58752c187620e2adf3d8f9c121e095f39f3c212ca7cf47c73fe358f9e83ce0995057b820bc3b3e175f056f9e79c9b8e0b1106275e79e93ce0b7534f3d4b9c580149e7a6e38313cb78e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x174b0fb58556c2a760b6b0acd91bfea5fe1d850f1c823e42ab23f01124d54bfe199217d50614825cc2d7a0c3d0b71825b43a9a0cacb27fc75b491fe0b75160085db4c07d48ff8bb685d1416da7a2f065f503fe64a60972bfbfde4fc14ba0a76b7bfdb23c2bf26712bbbfc774cd025577f93199aaac2f1d477f86399fdc4f54e54bb25bfc75f4167a3a2ca9bfc297418ba0abea1bfc2bb4abe17d7f84f19acbc19256d7f8bbe829ac2cd61d4b046582d6c2bb6373505015a5fe3baa0b64a4bfc77041419717f97189d97aa2ff1ed90f21585fe18e60ae730a787af412e6097d0b718214c6125667fade08c24a8cff16ed253f5e9fe13c651bf3cdf9e64a94ff427f0edd8765c580243a2a13fc30043efa15bb0b538579caf5e17cd0fe682c342e1a644aac3fc3324ecbe5fbf39df877542f6a15850eaa91a92bf7f57bf3cdf93efe2f6a77bf85aa8926aaf7f0b33275f85ed4190a5bc10be185e342cb973bf8bbe99afc9d7e4a89120390cec140a08fd04ec83144c53965bf8bda8302c631179bf866482cd42faa0c292945825caa37f0cc93b6793afc2f6a17d53ccf830a29d7f0c0b124d5dafe12e616e328cf59afe19921eb3255f82cd42faa759ea55fc5df4696a4efb0f4258afe3caa25c92ae85f2fe8d261ef8ae5fc5e1c2bce21db2bd791a4aa97f0c070f1382b9c3b2e1f75140d859542d5217b50fb487f52817f783d06495fcfece466b2eaf9fd6a74baf6165d0f6d8274c3a961eb30a9d89722b67f08010bbe8278c7dfa553f239785604158216c111bf834e4d9d20a02aa9fc24741a3a486734095e4fe2aea5bf6ac9fc56ec9be6739ea49fd347c2f160c750b3a855d416ea2c0105258792c132e15970ecb82e5c2f2e16bb04dd876ec2f76087b04fd8761c168e1e170add8579c2c8e16073fef875b4d3be76df241f5a0fe2cd26d88a41fcdcdce696503fa227980fea5ce0b6d065f5ff7eafbe1faf0f9f9113c899e1dbeabefc2004199255df0458832c43f9209770efb87c3c3c0217010b64857249fc6444f254587fdaabbf59df0ad7854fc889e70aeacefc7914e3bd69df86009fb7c3ef971df860087df492be4edf3f6fc7bd413ea444f3fb753b7ecdbe76dfa22795b7ee3d65ecab36fcdcdce5be098922279857c2dda7aaab96fd0b7c889e695f04a750b7e1a2a2a491e988da6c43ce48fb346f8a744b8c65fa922349f862d1bf695f1d93969e43b660bb30af7946e4eebe0cbf057694b9aeebf1f7d0b099e0f4112640dd2a3787b6c13b6171f0ea585d2c3ed6155b0acd9973c3cde750b393b82ee42bf21f852cafc7f0c1825695f8b769cd2a92bf082f0ecf9113cf15d615f84979bccc129d7e5fb6789627abcbf0bdf04489397e11da55cabb2fc20041992177d045a85ad488be15810b6887614157209a10501825b415d20c290ad483144195a164312f25117e10020cc90bbe821444bca16d90be08280c195a15a90b8c82ba419d2096d05e187612cf3f09e1050087b82f73f09e3060256e7e127a6a1319bf82df2e73f0abb1f918afa42d76081935e65767e199217b505ea9d67e18520973061e927728b3f0c3d3ccfc3144a53e0a68b4cfc77542f6a0b553d495467e18161f933f075067e2e5616cb049d876cce63e0bb2bb4fc200418021e39043c876142e8216d12a8952a7e125e08ed059754a7e19920ac905d4876a42f520bb12ad389b244bc9549f868a8f4c41891449f8edd856ecbe3d589f8f1382b9c53c21d7d06399722c66221d8b174d57c7ed0966a8ab78fd5ebcd1554f1f8600856ec2f0e16a70af39254c2e8257af347d82be2e63f1ed325d054c7e18021f7d0f7a827d42b9a15deb68fc55142cdd4d1f860087df4889e61ef0b2c8796412ee082f0ad787ebc125e16ed370f9615c1312656ab70fc55e4ac3d4e1f8fa48bad43dc9561f84009c7ac2e8a084b2efc9fdc43b7617871abe821d4152a1715044a82e3c179e15cf35c8986bc71fe1ecf25f7876d43e6a531b383787c842e4279af3bf782ecc435e1db2bbf7c30ec12761d4b0b65857ac2e5645af27ec52fbe18e652eb059795d2cd7e217850fc282fcc17a2158b04b9875f410a608e705d985aec764e1ffb364985aa2c3df0cc9347787f243bee1f0f0b4787fdc2dda5aef053b85c44b5555aef84c49498ca5de17e52a2754bbe2e8a1f112a27977e43b7615bb0bc385a9c2bce6b912bd785564b8de17ccb477c30043efa414f24b787bd413ea7f6fa0c98577c2e8a1f1118d65ddbe2e2215cd18d68329c154e16a70f53879d4168a16bb04dd876ec2f761ffb04cb879ec11f60ae714f082fec3afa08c904b4892f292df54af0bf2879d4b75e16ed37375f9be959e0892af37c5c54109d6e6f8f88939be18021f7d2efc876ec2b7617870b538579caf5e726f8fe685f34b8de1e210b619912ab8df0c013037833e42cc21740aa37d75ec16da3b270f6d9c92417661d4b237b5c1be10020ac11cc1581be3efa57af0fe685f3419f21f0d3bd7c2c8c3b0557afb1aa87df2cf5f0b7d0ebe9eebe2a7a3a2cadd7c7e7c137e084b20d7855e4152a1715044a8253c2e3e15ef30d7962bc3c8a52eaa2d7c5714189179af85ad85d6c3a96174b136f877ac9fb161af8b229e6aa835f09612b57879bc2c8a0b111eea8253aad5f0a950b8a82254129e171f0af794c6cebd61db51718908f4a5d621e7055f832fc3ada62baaa57d333c3c8a093329975e2be899e1f9eac57c79bc197e1d453e475c2be899e09bea857d53e486fa09fb0b5d87fec160e16a90b1a82f44137a6276a397c2004164208a104b65acbecf265852a597c278c3aaa6b28a997d133c3f3e09bf0425855e42e8a722f3467968bcae121e6f3d17832fcbaf66d7b05b687b6c13b6783d1d93903743a96174b05d987dac2ab6159b32e75e8be127a4cbaad17c25846e6e66cf30dd5c8be3ada0aed10f3832fcdaf6783d1d939037411260bb30f6d8276c2bb678d50ea585d2c1196096b0fb58556c14560b6b0acd834acad9e094f17189973c13f20cc929e79c3eceb9e1e48a9e7c2004f4d2) (ReplayFast.packedGroup 6 0xca7055385a9c2d7609bb0edd8599c11f60b310b9898fec1842b920e230c300414521ea94fd08329c2d4e16bb0edd855ec3ff6096705b3823ec15ce25d3059885cc43fa208610eb482e752f819fa1860083325e34217415cd0bae84166217310ee88754411de1e7f05b68591443ce0c290bea9e64bd743177b0fbd833ec2d7609bb0bdd8271c12ce0b670b3385b9c2bca099f30a5b84843a7a1e7f0ed887dc43cfa161f7d5082e743efe0c5d05f89067ca5d61db506246e686180217230be6821842cc20b311de485be3e343165158d0c5cc43ef609bb0b33a068343431fcd0f1087be30343170d0e9e87fb37d433f810edd82bec2f0e1dc7045385a9c3cce1d6765908212c1a2ac7216f90bcc85a541faa1862682ef37543177b067d85aec2f761ffb0b7385aa43afa09bd5e1074a861802614b0f3fa1284166217316e5085c357241dca1860085d04c7f61fa10ae8877442d761de5047c85aa47246167b068287d4309430c010b0985dec19f616bb0bdd87fec3a8e16170b7385aa418261d7d04de828642c321f7f5e10acc84daf5df218600831743efe1d9d05ce83134137a17410b86828749b121fc11c6071c86180217237d90c7f342f9a16f90f7c859843c421740e590c5f9410ead320f990d3625c241b321e11085d03a643c9210ffd85aec2ef60b310b98afb042e46084b0abc85c54112a099f0b0fb54843c8ad920ea90c300418ba1f7f05ce831343d9a17415c90c7f041439d921b0d794bac11de36470f3f72487884216bb0ea38585dc842a1217090c74f4a491a12186008584c2d520c137610833ec2f7616e70ebe82af4137a0a190fbfaf0842e82c22130a5879fdc44217230be687a342e2a0c5d36b88267c2eb60bf104e985d2c18b60c9cf110c212d44430c5d36bd708862c8a08ef0bdc8311378430c010ec0825344469ec21860082cc42e6263fb050c8574418421d9d3a65790869b12f8210b54710862ef608e713c07e0861802f0210b7385eec19f60b310b9887f04c7f5f0218ebe826f5c042089506787808618021d810b109d32b00430989054aa3b042f160c750b3a82dd54782ebc10464b9f04d2e620d2cbe0c2ef43cf9e7c1855d856ec2d761dbb0bbd8301c1662683f0b987af0613f61dfb0b5d876ec11f60b310b989725c2fd228f4d1e0c7d2413f615fb0efd82fec2d7609bb0edd85eec15761ffb04e3879ec2d8e08fb0f5390cac2bca25d3059885cc43cfe099f047782db4182a16455f6085c8d5d82161f065282a94f54a17d90b3887d437d830c010fe685f341842612ad760cec9cbe7e546ec760edb042e8a75c8db60f8b05558208c97960823242e8a20d326c4833ec2d5217bb040c9164355831dfb6560c76ec2e8a3f80f960c7fec2d76177b0ba28834bc5830abb1cd0990ab85830c01055d87feccf45bcc1aebd82db4764e4ac90f6d8276c2bb61ddb10f39654cb53a40dd0ea585d2c11960ccb0fe5825ac19d60b5b0b6d87f6c2a760a2b0bd582dac13d60adb065d8586c13f217454fa0a1d03be830a950ba767d06152a5e6f044a87e3c7312177d042987acc3da6e741bff18280b4e831d9730bf71d062a8a156ec3a0e75042f6abb4185aa8c623b6831f7d0427820d417721f752a5f8289c3b7616bb0add85e1ce4ee08f905a190ddca8a20a33119b67506123216b55ec0ac504a7ce085d78a0a7a04493616e37ca087e4c10a67e0efca0c33243d661e0b0ee9830f418520ae906749090be28332c33ebf6c50727028141047f85afd210216ed373960507a7021ebf0eb7b3904daf6157f29c6bee039c8308010b2e87875b1027791054f820d412e617f30b71ba1043c120a0969209810c10a63253061e830943b820870e920d2ff43fde16a91f40875c411aa1dbb04648341c13f615fb0b5d826ec10ce09e7147a8599c2bda17693c6e999fb8883604304298c94c3eb20c3d043883093d0830c730fa4827ec2bf61dfb0b5d826ec3b760c4704e38219c13ce09970b33857b417e6f7810b458222cf2ba6f7efbc0c5df43efa409505f2875c43cf278dd21fd8760bf70315792bd7a7a04153e0bb9068485be517031f490fc385eec17f5d381bc9f9d62b2703174f0bc782d3c129e16ed2af894cab7b031f9d36bd94f9d9b02ad81866e9edc39b031ebf04ae855fbeb0308ff0ab782d3c193e0bb9041ab66043f3a175d36bd825fbb303a6810aa691bec10ba097f0684930ac9c3e09fb05fd85aec2f760abb0fa387e1c198a4377047c67a0618e6546f0fceafc05050217dd047fa9a0410bafa8104bf69a062d7e90810b76960abf5038a8105338599c2d7609bb055d857ec86f98a818664a5c04185215a904b99810cfeba1d710bf760a077102154d042ebb2052602758af640c584c2afe1d6f34b9953e486fa09fb0efd85aec3b761ffb0fd387bb44ba5b8818b2eb620613a668132f9f85e343e8a43dd0ab2920a4163a096cc840c31cc3bba0bdd047f85afc2dda1e7cdf80c5d3c169e467f67808253b5e033d51341373c06199297010614826a499463188cb80c200419920ae90674823a412da42430ea69882c3b1a77e32a068338c2b021f450599945fb26030c01063a859d42aea0b7516008292c3c96793f3fbf8265c2b2e1d9705cb85e5c2d7609bb0edd85eec10f6177b04fd8781c3b0e1e47040b85c1c168e1e170add8579c2c8e160721ff831f410fa0a5d06278333c3e9e2621042e95a2415da78b30aa78879cbaf640dd0f6d8276c3bb61d4b0ba58332c3f961f6b0aad82d6c2db6153b0acd832ec3b56161b4a00b50042f1e6c773b0594ffc2bf20845041882f443ba216a90ba085dc42ed1d40184f19d97b28038401620085ed34803175504b97100616aa0972c200c2cd5a002084f0eea9767c17aa5bc10b5e85634848643dd04e87400619927cbf29ff92ffc2f1e17d50614825cc2d7a1ea9061e85b8c3c1616a92de087c24a8ca4242a5ffdd82c17722e50a9ffc7df42c26595ea1ffd4b9c16621731046887e4414ba0c4f0aa795dfc199e1f4f11988879c81ba085d0f6d8276c3a96))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15fb0efd82fec2d7609bb0edd85eec3ff60b070f438209c12ce1f17063d8241c150e17c705938599c162e1e27057387e1c3fce0c636518874f4a15e16a90b04826f58c621d7d0ba287be42df287d1471883064186a583d63e8825e31c631e195fe887dd4106263fb0eec8b4a413a9c6318600831d416ea0c7d0f0c85cc4c7f608210f7c728c61002bbd1063a82dd5d06217310598879f411a20a19055e85aa451ea2331206e879c42ca20d2104ed825b42d1a15810ba587534c41609e30b0e85b6415b617930f217a0c610fabfd1060087be42df287d10b0e8334d9fa217d9060a85d0410f21e9edfe8c79c42ae240050b5498fec3c31cfd1860085e4c19a61eb30bec82b4c2e82090963e8c59842f3987d18600878842d19bbd184be85d14137a1ef90b7c85aa43ce2c3d10fba85da451ea5c510bdc834d387a30c01056a82354a09216390f1085873dba3093d58e8a974508a2157505ba82bb4a9f2432b40c86974615da6453055d856ec2d761dbb05d38239c180e0bad0f3e875444ea9b1d1da2882dfba3a308f5051b828bc2f3e0c3f0e9f87f7c2d46085d249f67b4618e6793f05f99104c3b2d8ed1ea6885c8d2da216a35aa865b461802fad10ac885e442d46f750fd68c7df418e6cad10b41827cc2be68450e568c30043efabcd10f7a827d42f3e0c3f416885a8c2bbd82d184768f1f41399bcd18b51a334559a256cb0b5f6b34796a2085f432863346125e4a9f04489352ba9a30c737fa882f74156e08af0657820fc187e0aff0f7f825fc12fa08e7057385aec3b760abb0b53b034556a216bee068c23b4834660aaffa8c30052ea215910bc88335c2c6e08b755a8bdd461a6e1e0d04768ff832ea3fd510fe7830bc173e179f046f87b7c3cbecb51042faad4610ba444ee5a8c23b416fa08e7057385aec3b760abb04f385a9c83465a4afea8c30043efa9e5150a8ad545f2a21ef504fa9797c2bbdb5518fbe831cc13261d9305df9852c11dacae0fca8c30043efa86510fc0859041106092f254f8783453c21dbb045382534eedda1518fbe831cc2ac60b630adf823b49af59e518fbe855351ca216834228639472ca20b99051785ebd0ca19651c528823d42c5e173f4328c2bb4cf1ee4510edd952ec3bf61e752dcf8232314a3cc51057699e3c16fa4e4b0edd8239c19ce1dfb0f3385aec13761ffb0bd38305c944dcc51854985ffc3efeb451842e9d1dba8a309b70bdb91d4bc8a30aed322995c3416f984518fbe831cc1506156305b182bb4ae4da85184a4879c44eaa159cf828c2bb53f21b051989a825f3a0a30c730ab9854f4a31609bd0b5487b54ee99bf91845a963abbf230a5d344767e463efa0c7305498264c2b261d9305c982bcc3f6e1e8f0bd782b7c2e7e17ff0f0185c0c3ae61f73774882efd5322bd910ba28fe043b7616a30efd9113c14ba4c2b05676f6461802157505ba85a8c889e0a5d042e82b3c3efe1f4925729a5cc13f609bd059885cc42d760967147a821841739a9918ba2baf042d46444f052e82174159e1f7f7f48855d5032354f921be7fa467f021dbb0add82a5486f9ee918aa6a0084159eeae10578a7f8539220ca70b5385aec3b76157b0ffd823ec15ce8a915e3085aa416ea24a2c548c3004145282910bd09725c3c620b750eb482df3052328f50f1885cc43a8a1fd0ce48e9c45a92217451fc0936243b761e67709075247b12217e9040c875f42dce17bb067d85d141661d891860085aa43ff60807060385aec13761dbb0b3d85dec11ce1efb0add875f416fab7110ec0829842f425c970ae6878c4168aaae0db88c3004151217410f4e888d34e23178b063a859d42aea0b75068aab4442d76177b053382cc42e625c970bf4bb4442d52080704dd875ec3df615c706449ebec3fa1ed118b34b84835a230c01055d85bec3ff61e8706238751c138e09670b0bb38442d52e9110ba08a3d56341e91186008584c2f420c612e4b827943ef6099f04dd8599c1826c2211fe9823bc3baaae1130a5879fb5c230b6d3cc97384610020cc90fb485fa410320b310fbd823ec13761dbb04a385b1c2cce0c170bc3b30441a421709058487dfc133e0c5d15d19067c18761d4b0aa587cac2b022e31061482ec41891cc11860085d042af2dfe1540887dfc2d120c5d3d7d8279411de1f790b229e6ac194a161ed408c26743e121ecd30a5830042c2617e3050e936cc144215f9047c9a2cc12f1dfe1d0d0830033fc30c010b91a37842cea157505babef84145217e95e3082cc57342ae61359d7ef8727c20ca70b5385aec3b760abb0abd87fec11f625d3132974f86b92e1fd0c9f0c30057342ae610ba082aedcf823bc30b5d8321c3b0e0ac740b087be31bc30c0150f0828a5c3c217cd0530a67842d76177b047382df43ad291e0ccf0c5bec51ea0a890f4e875f42dce17bb067da47862e8a1730f0f0f2b042d4da1e1c0f085d1578c181e1860087f342f9a0a61737085aec11ce1d7d040c87a742d520a8916148201bcdc30c01055d87fec2e4e17410b54aea8418423b90f570c5d1515c1aae18f5687d4395c36dbb0b3362b87bec20abb0f5d856ec2d7609bb0edd85dec194e0a6704738571c3e4e156706038fe04166217310bc5831d42aea15e504cf96925b1c21d690b3483073b1c32f730b54823bc2ba20a190b22876743cfa1f7f04a6831742b9a17cd0f5685c8ca8de1e7eefb0c30042c26bea10bc5831d42aea0d156230af1853cc217415cd0b45843cfedd610bbd85aec3ff60b070ea38271c2c2e63fb0b548579418261e196110826f4133e1f7f062e951bbbac30c01059885cc4c7f615d10430877442d7616a90477859ec158e080705b6859143ea209bb3f379ea942ace161f05ce9e6ac18ba1f7ee8b0c3005fcc20b310430878342b9981618552858e3fcc31f7b04dd8599cc2959e61860087605acc1ae61860085c8c3f9a0c210f1093a23acc38a610bbd87dec2d7609bb0b938259c2cce170d050e87fb5c0421fbd0ece6298618021731061087f04143a0a670b5d85c9c12ceec21147a6f1861802) (ReplayFast.packedGroup 6 0xfd48f464c20042efaf34904b9854ec3a961edb222782e642f321f99042c831643eae1e770517822bc155ef7491616834bbee930aed239b94b9db6922c010ee783054dc160a9534458763bb69352e71600a2d243b1e0d15344562d263e2a5a50f9a4c7b8c16aa08010bbe9113c2f3208590bb68d893fa9308013d4485df3ba93089104ee90c4bda931f7d0add877ec2f0e1dc70af38c9d5b2927cbf0f04821e410463d51141487523b2931f7d0add85e1c2bce32753e5f8760c10f22580e8a4c2c4522930cdd2189785263efa1787253b896049e25fe498b9185a8c19baee48cf24ce9243e25ee498588a59243adab64963f8876fb6c93f2490f229012b2c930c012c4f964fc3b761dfb0ac385e1c2bce4a772615823242df27cbf4a787c9278fe209bf0f229b5c416b61d4b0f6d94a4c197e0aed2cd396e249879ec498f22b5123589308350fba8a06c2d520bd15a0475127f81284f16c0482d5c189e1f4f06678212c2d462621249f82bb42a9e15790ba28879c81ba5d7b0f6d8276c2bb61ddb0ea585d2c11960ccb04b587dac19d617eb0aad82d6c2db61fdb0a9d85eac16d6159b056d832ec3b56161b7144876ec180e1f070f1382b9c3b2eed89065a82acc49360c730bf985b8c17e6ea890f057b627ed12084f5cc4822d50b12178f5e60820d418621f755a049ece30b1309730b719d97b73130cc970c485ed42caa1f75061a820d42d52178f0f54bf8241851e1898aea87dd4a97e281b0b54825cc8b16b4090b7182344f37e42432de07da27b512699f04fc85e3d4412a689863985ed42caa1f750f1a944d3b51308b50b5aaaa23d513083d232a6aa261992928904fca5c04185209a9537864a26782aa470f144c56ec2d0e17870ee38229c3cce1d670af385c5c6e6e808952448213de41208b54a44ef305c91309e35238692262efa1f7d04d29f2fdd61208b55e609da7c11f2155905a18760c3d860a03067185fd43c861f93124d6022610020c01065a8585411661f8f5384855642fb2174106908278c2c0a08510ac069c262efaaf01047c82e0c3c720a03310585f0bd6130cc95f04ba4242d5208070b03826ec10f61e170b2b85e5d8a120c2952848221453720c730b098575412e617f305f987af41866e8093d2a694263faabcc0e284c3325fc12bcc10ef4827a48486777ef484c33243efa1ea90e9e830a5fc12178f6da082ee43cd208f905a1b0f43fc1317d527df6f82610020c010fb4826f43e120c3543048786411a215d10ba087d042d7a6f130ac061826180208872909821ec186609570bce82f9447225b04f904d6924109e699f04fcaf30544130b355fc89dafcbb3dfc098b51b902378130a310618ad025f16216a90bde8a06c3ee21768da04c26f43e12d8b104be79027a8a20a5d249f710263ed20ad17c5882af48485d809c278829db30131e4529497a0263d7a0a3511c8720263e0a6d3b0b187c026180216b10464859db20130c01063985ac43d62080f04648d48c596a7eb704fd821742d761e0f04cb9eebb6fe3793f6d5875fc63b323c5f254579fc613f68ef105fd71fc63b3244cec3f8c56ecb97dfbf18b51b7e4377e3080105508810b37e315bf0476829fb57e316130499bc1453f2216ed0f3f875b4177e16a33a05821743efe81912a7c827ec2bf60bfb0b5d826ec2f761ffb05938599c3f0e1fe70631ae7c50fa21ef8dcf8c7fb4143a17bd200292b9353e30c0104fd82fec2d7617bb055d87e1c3d4e16f96ff0992cb03e30c010fbe87bd413ea0c3f0e9f82f7c9cbe15dec778c5aec2f7609e70fc3b2bc32de31f19054c85aa34de34ca304b971bc63caa17b50eea825ccef221ee304298e3241849caf18fbe91534a3a21ef8d978c7cac19561d4b046587b6c3eb66d7104497f3c62ae27c8cde78c30043f9a17cd0b10910e359e30c0104d39c0ac10f60a21042387be329e33b4132b3793c63bfe21a0d278c5df43cc6082cc278ee3c5f1e316a36a286e3c618e6a6b104ca87e5410aa0c55052a85bdc3f9e1f5f046f85b7c3c520d290679a3ac4109616a3058882a555ee3fb717b588297ce816085d0f2f8fef5cee31e2720a6876ec2ae2472cfdb8c2dd4e8ee085d0f2fa0ec4145a26211d938879c81ba5d7b0f6d8276c3bb61d4b0ba58332c12d61f6b05ad85b6c2a760b6b0acd832ec3b56161b64b885cd4182a1615048f85bbc1a124e1f346b82ee4ed3e0a6ee4b8c300540e216bb055d855ec3a8e09c704f38585c86fa15fb0efd82fec13761dbb0bdd879ec2cce08fb0fc3ac9c42e620b310fc8b69c4110a1fd10ec0bbcc3b4e30a6f04fc94acc6eea09e30b77879541409b2718400830042efa0c7d04f1b11c4123ea471053794accd8ee174129ff87d043f0a15812f598763487ba43fb5780691c6ecbe699ee238c30043efa7cbf0684857943dca0ad30411821e43d661d830ba085e4c3a8615710b0e681c62cf6177b04fd90df43e9208c90f5d824241a1215710eb8826ec123e16ef0ebd82d1c3c2ebf914dd88221577631fd17798858c337630cc90537827e4d16608d10f2ab26c413c617b505748281413521718c1d8c297c127a0aed3f3982af5c3620abb0f5d85aec1376177b04fd875ec16621f4904648234412121d710fe885bbc110a389b64d8c5df412d61d9b05ad827e48486e740f0d8d0df43bf61dbb1198823ec3db60b310ea58234415361d9b31f663ac6129677a6fb58c24f55e624b954b58c239c81660ae6d358f22c41622793f755885a8db5630a950ba290c4bd5631e953f1992c2c2e8a74d32c996cac6c8a682b10f5d856ec78be1ebd4a5860ac618e66453055d856ec78be16bb0edd828c43c0e0c070ecbb414417e594b184dd876ec186217071f90be2c6180e0ae75828762c62a7a17bd222a87ed43c31c8b18fbe831cc14c6156305b18223c135e175f0fff8580c16060b730479824cdce61ef318efc87d435e630a2d049ea3b431e63097d04de82a742d521e71040e79cc6109616a376e8829fce81626211d938217416fe0b1106008584c152a69732a7ca064413f6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15670b03a6a6418021f7d0f7a827d43bea090368e88207550a2eac8cd4ce9ac43e5e0b11247c72a663efa0a830b41bd0636533e29904178767de831e299860087df571320a590b2c8340c110674770fce821743e5e0a950ba282c4411f24f130fc3876ec2f760c0705fd923e371330c010fbebd0643dea09f50efa877dc3c8209030f819113c3f3ad1d1057682f7c4c4221e71d9390374baf61edb04ed8752c2e96096b05ad85b6c16d60a950ba282c45b832fc19748c82215fa321ffb04038301c2d7609bb0edd827ec130e4f130fa48342412f1fd198b09923e413f615fb05fd85aec137617bb0f438259c2cce1f870ff38318c2df20979068482e742b3a17bd47987a4662cde09f9630c827bc3ae208c904fd857ec3bf616bb04dd876ec3ff60b0704b38265c2cceac49050e82074163e17930bde830543d660ad304ce7186610020cc90bbe8795413c6433b3ff1828142b027c0b050183144185243dd620482c7c3b760bb927897f066144eec190f137706611ce0ae7760cc5aec3b761ffb0efd923e3e833b1a942786d066126e094f0adf8203c125e15df05df8217c1a6e1599780c66066182a1615162d85c7dda9215eef80cc5d1577d28fe90aba8b004132e1d970bcb85aec3b76087b04fd856ec2c0e645330af63fa6152a97e90fce82c44eb1597e9d6c0924fbcfd30915060a858542e3e83e90af76efa63ada93e90fcebcfa4152a431321299627be7d32c013c9f9094c3b2d93e9854a82c44a07e2c016f3460fa618e689e90eee82f74115e083f067f85bfdb3d216bf0b51ae7a4169e15993a3b82c443f3a57d976a46e7a614ba7476ecf4ef3243b760ae70b76876642af989e9e8d48212d31d21d9970f4647a63f3ab8f0f0f4c5df50dd20bfd0bfe87ff42cc61e6304b187c3c19fa09fd0539826fdf7e216a30fa79f43c16221f9d34a961ba61002177d5e7485e643f320859062c879dc175e1e2f0b51a8ba41a2a0a5d366368ba63b1e0b1134a987e74c215bce98bbeae3a42d4694e9040185a4c8f1e1f9d052ea13c4199d94e9f4749262c2c9e0b11218987e753991b8e98edf8277dd1d198e9fc78824dbd1d3d7a90ffbab5a412c23737058882aec3d7615bb04a785aec13761dbb068a8781c144e08e70b8382d1c180e0a470ecbb75a43bf2b2f10afc8b8c484ee1e6f1eea9b5c416b60cdb3cdd8752c2d961e2b0f6d82b2c2c926e33055f94a4c197e0aed0f2e9392bbad31f9d29bfaf024b13dad698fbeb09a415da0cbf0efcacbc413c69e690f3782ee4106aa1690edd856ec2f0e1dc7253bb852411f2082321bb9ebec2d761e251a9b685a6180e0a470ba38789c7cea41eaef34f4524129d9e698f8987b6c13b61ddb0ea585d2c1996154b0fb58766c16b6153b0f5582dac2b360cbb0ed59b5c4e2fe77bf5934a4524129db269868a8979c2faa097322cf90c8b84d3e0690f379072d68d26d7105ad87d6c3a9608cb0f6d82ced3c91b4699cf38224c3db609db0ea585d2c2a761eab05b5832ed50d2098968a46a1a6129e0d151718a41a4f45e7a7f065f641a63f3a7d46f034c7df4177208352444823545ee61dbb0bc38771c94eee149047c8208c3c4a7afaebd4c5a8df7e274770fce82175b01284f12b44bb124b13e7beb0edd91dfc4c42154f2ebd8879c81ba1edb04ed8776c3a96174b0665825ac3ed617eb0aad82d6c2db61fdb0a9d85eac16d6159b056d832ec3b56161b71446e6a6144e1e270b5d876ec157609e70bc3bc6a66e6e7cbed8d4c7e74e8edd1a98faeb1fc32353fe496ea4786a744520a7ed0d4c23b53451c1a98676968c303530c010ee882f442e82f3290b547baa6132e1d970bcb85aec3b76087b04fd856ec2c0e64532f0971aa71652087ec354c2a542e2a08950ba782a7c3fde0c5d297572aa76952174f0ba2a72a5be82538d378f8329c3d4e16bb0bdd87fec17f64fa6ce54c2aec2d7609fb6fa087d25cf8208c8da54c2db4baf626213b7d8879c3db609db0eed8752c2e960ccb0a9d87aac16d60cbb0b0d9fcfc2e8abf290b8a82254153e1fef7f94da3ac6311bf298fbe9aa2c3b7608fb0603a6ca415761fbb0b5d821ec3b0e0ca70ef395ebc3df217cd0fe685b0cf2999b2992e9baca6f4fe1d6ed594c25d43aeae328c594e04a5a651f329845e85dc4f659d3298ba2a0ca5c6536a8b0edd8301cf8ed8329b545876ec11f6e6295d1487eec2d76087b0ec38329c3bce1f7d2bd787f342f9a16f904869debbf2531f490464825c42ce2e7c13ac4b0b0392532e31062e87cac3a960c3b05d9876cc2da6349ee094f1bc43add81298f3a825d5ac520abb0fdd85aec10f60ca70ef395ebc3c1a1fcceb14da0ac3b76e629847d8301d8c530c0105989e4acf539ba2985989cfecf5399a29f91482aa50851aa298fe685f34121a794cf914f48a43aea412ae914f88a4ad96522af114c2dd48255a2298aff87665d85182298ea382d1c2d7609bb0403b1083d8531745343d6b0a6112a1639067c630a6157648390fa482325c5820b7573e0690a63cfa17750b3e610a7605217f70bcf87c4503e2531f0bba8fab4855588298448829dbe053089105276c0a618e6edc9042a8295413ee0c2f0694833cc3b325deb0ba2955ec2aea6a8b0edd82dec11f61f6705739ea741662095179e485aec194e093d0f06879f42b9a417b7d5087f43e7930c01055d8279dbb9217412bd78269c3f42087b042385be3bb930abb04f39492bdb930c010fbeb9b2414b216590ebb87e041a06093d0f0687c45d392177504ba875d4d9e242aaf4e4d20ac3b760afb0bc3831cc2e8a08f90aba82a54112a0b7d04738339c2d7609bb0ad385e9c182e0c2d21b3988e4535a090b06788de63cd931f11436487664a77586c98ecc948abf5930c7305738765c96fe29e0f564c792c58020c7d04cb85aec13f60a67068b823243fda1d71066960b2614961e4b2f656f3262b76684b2e5f673262a9aa4c8f664c2a547eb5acc9863982aec2b7616bb0edd8289c3b2e2c011f5969327719209af049f9d1dc2bfdb8c9f46485db4857a) (ReplayFast.packedGroup 6 0xbc05847aaa7e42bbd9c058aa6ad013d80bbdf921896b0161802e4050fbe63016dae22651040d6d01618021f7d63f8b90163dea09f520c98c6b3080b0a2d4d147e0162efae0050bfe87ff42b5e153f0bff824cc1096a9f948d4826fb200b1d6d4b24780161002eff904c082e64145e17af36c5aa7e43c5deff9eafcb1fe411ea162f3e479b62c3bbe09df0fb69de2b4ff3a9f9049b71fe618021f7d41fc859643cb208831abe85e1c3f0e1dbb0bdd82fec11921e7111409224c3c6ac9f8c1fcf77e4e31ebdf98425bf923bbf30c010fbe87bd413ea084154fc8577c8326776eeafcc7df418e61e8304c18264c2b261d930fdb85cfc3c06170355f86a7e62a9a9cf8e4fcc30043efa16590f2c859046afa1d870fc385aec2f7616fb0ffd8751c17f617852615923e417a21e88fb7cc332458420c290f7887e243c5652533e3161be616b61f5b0ea58232c3db60b3b1b10975eb95f3155518c462be618ea2c010525ab3243b2e3737353b68be6b9620bd10ebe82df43d7a9238ee7cc28548a659cf9840085df41266084b0b51a1de4173217990fcc8216418b21f57066b879dc2aee17cf0fe7828bc115e0aaf0f57826bc175e17af0eccbfde43b1e0a5d0f22bbde3fef309890f22abde43f3aef798ba2a73235ef3176d48f4bb3242fca0c150b0a8773c139e17450588977cb0ef3cd790549859cc2f6e08770b478263c3f5e16df0f9f85bfc3ffe1dff6ebc8333c2b32444f0fcea25e48ff9dd79868a82974b28e1d99249f735e762f20a630edb8323c2b5e1f5f0a9f833fc2ffe09ff6cbcbefc43e9dd97984c485664889e1f9d2dfea25e7e7d2b2b15bf86c5e7f7e2a9394c9cae4e5fcf21f29449c85c3bfcf30c7374dc8777417ba17dd0ef9832dc156e0caf061f823fc15fe1eff0acc9113c3f3a085d04bf85db56b721fbf0ba2879143efa21e7131082a5481ba5d7b0f6d8276c3bb61d4b0ba58332c16221f6b067582d6c2db6153b04f58566c19761dab0b0da5ac412fa167557dc830542c2a08b3064f85fbc1a121d71230b92b9413f60bfb051985aec2f760abb04f387e1c3b065e7753846bee7bb7209fb0afd85aec13761f470b638599d6772f5815e6082694166a08b55fc882b14bb3e17ef0bc9875c41549b3b984f19c5fcef7ec6f10bda85fbcf37e1d710bc983073bb731f490464834243ae20c9f0bf7afe452911b5b98576879f411ce0ae70b5d876ec15761dfb322990df43cea5b6af4dce24e42bfe0bff0b5b87adc2d5e1d5f0b1f9113c13321f9d042e855fc2c261745058882a54a9f2697340c894e3413f615fb0efd82fec2d7609bb0edd85eec14f61ffb05838311c120e1fa70fc385db54572164523aab74e43adda2b98400bf4e43adee4f120e5b1ce4145a23310f6d8752c15361d9b05ad820b5717216750fda9e5742d521609585c6e2e7517216a90f38822f4b269a8b98400828a42c129739585ce82e411a263fb3a89859b341730c010bbe87df42c621e1904a882af42e820c6d3ea687a3414061e6105c1969db2e730c75222a85fcc7311c7398b09821fc817e1edb04ed8752c2e961f6b0ecd8556c2a760b6b0acd87bb416621731046887e448dfdfd398b098974dba731eed5a9c858c417a281a90b54859d4f2b9b53986008254416a21d510ba0857e42d52163529596e4e62e9e0b4f449c664e612be89390aaf6a4e6121e0b0f449ced0643b320c73691c826543f2a0855062a829542fae08370b7b827dc185e179f046f87b7c3c520d2906798293d635286390522bc8e30c737477042e8797c16228a390aba85db43c8aaf70c51cc2a556471f2398bb6a13c36473e7712b99748e63c8ac438c91cc31cc2a7a1d3d11aa708e618ea16750f258b004132e15970ecb90dfc2d7609bb0edd8761c3c8e081705a3856ecdb6dc439e0ec82d5c14ee0acf0bab8313c119e0b8f0b3b8793d6352493f2b4485db563b2154f13108879c2af2174541ecb5ea42fca08952f3787e3cbaf640dd0f6d8276c3bb61d4b0ba58332c3ed60b5b0a9d8566c19761dab0b0dafe45c912bcc11b9b856ec3b76a7410aaa8926b07b30c01063a859d42aea2c0116228265c2b2e1d970b5d826ec3b761d870ae3856ec2bce37374980971cc2c2a17410fc785f6411e21ea50469abc0363b30aed2725a47662e8a373734f391dfb83b30c014eaca91643a820b410f9885ac43d6209b10ad88555c3dee0a8f0ac785e0414821629049485db563527477042e8783d7ab20aed05078988443ce5d7b206e87b6c13b61ddb0ea585d2c19960a95230b82c442e8a1f6b05ad854ec2b360adb065d876ac2c3609fb0afd877ec17f616bb04dd876ec2f76157b04e38279c132e1e7b0b6382c9c2cce08fb0f1387e1c5802d7590fbb85855eeb20cf73499aeec3eeb3cb59724482ddbaeb3177d0fbe9775c3b06af010b4687b0c2ab20a1d04f18280c2f26714ce5acefe454e8216b553446cd6618e609fb0efd88f042d761dbb0f5e8265cdf11bd59854a82c4520119d598600832442b221d910eab87f5c176e0c770bb6ac6a4e8ee085d045ba256416ea2c0104cb85aec2ef60b110b18625662e8aac59057685cdc4c4221e72ebd903743db609db0eed8752c2e960ccb04b587dac16b616db05b58566c3b56161b054a82c442c6208fb0edd877ec985608c90684875c43bae09d7060ab922413f208010bbe8795413c6433b3ff185604f81643dd05016b1661a62cc59863985dec19f616bb0bdd8265c2dce67aed22cf36657b320c010fbebce6413ea1df50ac1874fc10821e41048187c0c889e1f9d68e882a542c2617450588b7065f83246891320876ec3bf616870ac385e1c2fce4f13247c87d2418c61607068487be410f609790b1c85e5c90e639473a787ce662eda74770fce830043efa0a954278859643b5e36e0deccc7df43d06098358d482c453f21cd998fbe831cc3ada98e944cc87a0c130609930ac98764c3c0617033a3b87e7416220a950ba2aafc31333ca99594c855d458020a7d063e8265c2b2e1797249f85aec1376087b042e827ec14ce)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15bb0af395ebce4ede5658639a25943bba0bdd63a0b25952102f3a574b2c239d52cb4e392bd7725962dda462ac4b2e409412ea1d7515e08301c3b7616ed3545705963b329024c0b2c5dd48555fe65863987e5410aa0c55052a87d7c3c5217730679829bc2a8a5deb0ecc85bb410969265048f8791564c9da658fbe82aec3f7616bb043d8329c3bce444ad932e2e94145ab464c932c584c2e2abcc905dc876ec11f61747048b87e14182653ff22a6a0b145b021d86da32f219484fe1dbb047d85cc43f225d7b05b687b6c3a96096b04fc9694c7311c865b6b8ac194d5621f5ad832db5c419460b5b0fad8752c11960bab0eb58206c11760cab0ab582cec13f2cba50b7782254d5161dbb04bd823ec2a8e0a170b989dacc3f221f513dcf87d0413b1cba5dfc8b7093174b9a29052f7ce963e2216ed0ba2a90a411ce0ae70b5d876ec1576e024ded2c3325564a1f9d0f519b5c43e460c5d065987ccc16b6175b0fad8236c3a96174b04658332c2f961e2b0eb587bac103608bb0435877ac17361d5b0655855ac167616eb1718afc9413f21745565282bc42be21ef10ec48810c18529ca52ecf85ed43b4a0c25415287665554a0bbf0f88b8493554bf2a55e0287c4503e1f2a5c812879bc2bde0cbf044a82bb515f27a2ec152c7df41506bca5853fa6fc544519ca5859a825545185aca58400a9294166a156505b29724c13721f210fc46929619925d9f0bda82f5412e616bd06149f9c410020cc90fa29e0e41372bbf10f90826843f1217a90f058784c12d9bf258eea83324dae21f3305ad85d6c3eb608db0ea585d2c11960ccb040d877ac195616eb0bda879543e8a6ee11d306ac9610020cc936b882d6c2eb61f5b046d8336c3a96174b04658332c2d961e2b0b558206c187608bb0ef582e6c3ab60cab0b4d82cec2dd60acb1718ad8942be21ef10ac0830a5124aa4010bda62496166a0a6518bf825cc101609b2f092c7df418e61e8304c98564c3b260b930b8187dcc3efe0bbf0f2e85bb5d5c1b6258400833242c920c490660856043e420b215e1282cd417aa0973061485ec42f521f453c1c8274c1a6616bd0f059767c3c26a4f10f366f0964a06dc25b6b882d6c3eb61d4b04658206c1676318104b9750963eba9024ca12db5c42eb608db0ba58332c3bd616eb0fa282fc413a63a60d412c5e1c2bce21db0b7c85f643fb25e88c812c7c448cfde0258600bbf143ef9c025860087df43e2226410edd856eddf8b17870b538579ce4dd8fc586008218c2dda1f111fc0876ec2b7617870b53bec83f78b0c010fbe829642cb20ad70ebb830bc195e16af0ed7821bd9b8a172354fc824bc3ebaa6c50f3a825d4e3d65df91870833e39b8b96c50425aa7e4125eb6c57b62a9b14112a17150ae782f3c16da76fb1610975ec13b61ddb0ba58332c1976161b34758e623c38b40bf0f6d8276c3bb61d4b0ba58332c19d6153b04f5832ec2c36c6f0fb62d2a7d5589b6c585c782a554d8996c5d4fc87d74125da6c5ed6282dd43c960a4b54fc95b7bb58b09330ecc85d155f09aac5c21482cbb958b1f7d06398584c121617430bf164b162d861d82f162c203c2e8abc44e162c7bc4991982c58b9882cc4b8a2476b5f606731613128e450eb6833b410fe21e7131096a74764e171104cc975ec81ba86f90f6d8276c3bb61d4b0ba58332c3f561f6b0b6d854ec2f560b6b0acd832ec3b56161b79a287a542e8aeb457da285aa5ce8a09fb25fa85aec132e7e4af3a2c23243e920c0945a2bf3c3f68b16073709821ec2f2e7e4af5a2c28a43d52615d45a2fbaa4fc95f345efa09f5fc2e8aa94541a2a1fc5028a4a12c1a2c2a7d5d82546f0ff79232c158a1d710b2e8232413a609fb0afd82fec3d6616bb04dd85eec2f2609e70b6395ebcf24616a4d4a2c33243d520c2960a282a7ca8de0bd55e608278cb0fdc1459ae5a051613f60bfb0b5d85eec157609e70fc395ebcf97d8e45e92282a54112269730ba2b99162e620b316d22823243e92e7c110697691613f60bfb0b5d85eec157609e70f5395ebd7d81d245cb788301c3b7615bb20d1aaca3048b2e314a427f11753f21ebede22c24cd5f09dc4585c782c45f009ec458588a2e0411f1cc4584f187c4c3db609db0eed8752c2e960ccb0f95854ec3d560b6b048d8566c1976161b6200820041992177d0bda85f54f37e0c2904b985e0c18a20c3d1f80829a492fe0cacd7c2ea21412c2f88553c28567c3b3ea9f9524287e7b4f0b08010425bae1413020a2f54fca92143c5deb858bbeb4e1410061f3f54fca92143b7dd3858bbebf6142ffa153f54fca9214137dfd858f88af0154b0aad8546c28777b5b0ba9f9065fa361615da633afac2c20042d02a7f8eac2c20043d02a9f90ffb696162af2a985061b8277c162216a30b2782974b975a985d4fc824dc3fee0b111b9b8253c15761ebb0add834542d7609bb0edd8289c11ce170706038765cb13e0b6d4642924fca6fe1e4510f3975ecedf61edb04ed8776c3a96174b0665825ac19d6153b05b5827ac2c36dc85562485c7c13c6b205059a95ca3b90b1e6f34cf85c7cc57ee1e90af763216dae20b5b0ea587b6d30119485862e9de6c3c91a4858b7692a2c6d92589efc42c58bd53f271eaec42d75ec16da26213f9f6a217a10a162f54fc824bc2dda7e5ee842c2005fe0a09810517aa7e58fe21e2eff82e7015780aa7050acf878fc167e09df042585a8dce0a0a5d0f22a7323ce0bdab10b2769c161096a9f904df824dc3fee1dbf0fcf87915220a1e6f518283454999ee7e904a785c8d2009a3058abcbf415d80a094efe82ed414dae20b5b0ea587b6dea0a0cbf05b694a4bea0b0aed3d176d416c9fe36a1044996a4c3db609db0eed8752c2e960ccb0675854ec13d6161b34cf98afc2e3ead690af764416110a58af7e028345416dab2f104f18b8c5640a15d5059abd814ab266d70fb02d24fcbaf639e729bf87b6c13b61d4b0ba5825ac2fd60b6b2b94992242e3e54bf0aac82ee451c1b205aac99b5c4112639e70f6d85ed43a96bb40fe02f8014129d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcaace5aeacd42afe0c5d36bd8328cdae20b5b0bad87d6c11b60cdb0ea585d2c11960ccb0b65878ac3c36099b061d8316c19560b3b0fcd82b2d048a09ed5b9a702d63efa82c5627282aec3f760b0d0b5d821ec3b0e0ca70ef3ae3936e6b080105f88274c1892089d04d987c7412e60cc10436828343f5a4f0ad59af2aa5b4ca25d30eb782db59889d3358bf2825d4112a1715054abd7543fde0a9f0ba7a94d4dae20b5b0fad8752c1196081b045d832ac16769c34d29ae1aa59552157ec29ac300537aa1f310b5887ac41362157705fb85e04148216290494b78d508520a0ed09ac7df5f5921dbb0b538579d5451de35851687665746a17e50b0a834543eee167778048f6d42bf609bb0f3d85b1cac8a1f50dd1ae68d416daac34cd1adb5c416b61f5b0ea58232c103608bb065582ced106a0a95044a85c542cee1f77067ba70d65c62bf91138f6b0d643ceafd50b3b8b8c411261edb04ed8776c3a96174b0665832ec2c368835044a85c543eeeff29067b620d7606a1dbb6fea6c0d63efa17870b538579caf5e17cd0fe685be4161a77aeefeac25ec11f6ef310b986bf5616923db504fd857ec3bf616bb04dd876ec2af61e7b047d87d441662a5d50fe866f5727aabb6527376af563efa0c730b098562c2c460c12e9eac56ed9ba993d58b7b87f3c173edd94e1eac555c2fae16b74202aed94a2d6d4510b91b00939bab16a70af3bb653ebabdd950eafb1aa3abab1d6d62ea85bb42e1da5d5854ab56538bab09330f22b67542dda155eeceafce542dda09ff0b5b87adc161e0aaf0eaf828fc19da084b043fa0955edaa17e5068a85854182a174f0ff782a7c2e8a9394fb6ae5d551f2a0801066485df481ba26211d938b084baf686f92d4e969e43db609db0aed8776c3a96174b04658332c3d960ceb0b6d87f6c145609eb056d832ec3b96166b0b0da7d55feaa2e31062e89c7c166abf913bc8ace5412e660430429830f43d660c2506148774ce26617890ee0827a43b8615c30ad085603feab08010ba799e7d39899f55bf9fabb04ef22b7555e6096cfc2cb9b755859ab110412e597558ff7acd542e9e0999064a85d15272acb5536b88ec9cb53a8344e5aac2d6c3a961edb5eca6cd562e8a089561aa9f1dd5ecacd54e1aac301c140e1dbb0bdd8579c43b657af3c916b5563d46d884e6aac55e42e8a0895662a82a7d79921dbb047d8301c148e15470ba38789c142e1d9747ca8b084baf61edb04ed8776c3a96174b066585fac3d560b6b065d8586dd6520c730442820d41772c4010bda99a4c2fe61fd505f987da42d5208d50fb887dd419160c450fc2820c42bf215d9047cb2024170e09bb656285b1c3d4982558a9d82ced78ab1d4b046587b6c3eb66d712ebd7315610029f95059aabe543a961fab067582d6c3e8a6d711d93975ec13b61ddb0ba58332c1456161b34cf996fc73121eb30baa87b4c496e09b9050087c8418e2f6f8cfcafde543a96af958f6d975ed1f2b7e9336b87de563e56096b05ad9b5c4baf609db0eed85d2c19960b6b0b0d9a67c2f6a09f905ea92cbc4f81f3958b76877fb672b09eb0e9d903fb272bbcc940a2876ec180e96f119167f657988a1d6edecad67a43e25dd95d2cab5d942d7ded95abd7b80943f9a1e75278f87c348ac5d5958464827ed52cae7f0d2cac31cde12a1f95042a8315414aa0d2906798217d232a1d6d05b68297c3e229a28c8cac55e41096bc95053785515d3ca0a4f781485664152afc95434a85bb4d5161dbb49328247c182aaec15c4a85bbb0d2b1f7d0b9185bb553e24c2b0464ab3c43f9abcf1055d87eec2d76087b0ec38779c3df2454d49627f25743520a5ede4ac2215adca0a4f781485664152a16ed0ba29aa2c3b760b7b047d85cc41662da4569f087d23712b08fb059885cc43ba2377504dd857ec5125f0958425ae0543ada16ed0abcb30543b329615063a859d42aea0b7504a58792c14962c01043e8265c2b2e1d9705cb85aec13761dbb0bdd8761c3c8e08170f7d82d1c3e4e15670f0b8225c2b7615e70b23a0c553da2094ec18ac2625ec2a493f29bf82bb46e6e0cbf3c59975ec584276fb0f6d8276c3a96174b04b5854ec3d560b6b065db245413c677bf59347245619921e6f04fcb08e494ee4b2f0afc94ffc185268b30fc292ffc3ed21dd10fdc832242c661e4d0bce7d8562e46ac1578d485c7b2c2bc61504a782a55c589c61584c4b8b14112a17150af785c7d582a0aed065f975ec584276fb0f6d8276c3bb61d4b0ba58332c2a76bc15865d8586d7f22caf90bda6b0562e46bda4e60ac5f943b32174571628252c58021d97068a876ec129e15bb4c0c6e05793ca09894cf2855e41a2aafe5065f876642e8a4e4b48ec8dcdca6fe52e7249f8b0042e46bda5716285c542e3dafe58ecc85d1557ca17235ed285c7c2e2ae2c516008265c3b2e16bb0edd8761c2b7615e778d46af96927e537f1e2f8dcdcc9fe2c21171894dfdcbca55f10f37975ec3db609db0eed8752c2e960ccb0a9d87aac16d60cbb0b0d9e9fbcbcbe2c5662c82254166215ef70e2a8be43cdd99e58abcba79796ca08856b7272797a3ca09750accb6d94129dd1e5c8128253c152ae2c5058885d15185238f5355577b9618021f7d0f7a827d42f3e0c3f0b1fadb963b327f6eeb72fad95aecaeae560b2977ac2dda8ba50516a83941096aae4f572c7d7d82c9aae5d7b2b1fc418e61f95062a829543c520d290bb9977ac3b3216ed0ba29aa2c3b760d1504bd82dec11f61547050b82cc42e620b6d20e5a239389cb1fcd41628b604194db8e58ec185be4164617ccf472c79542f6a8c0512f36239618021fd10ec087d44ed66b7650b77683962fca0975044aa40943ebe16ef0425a3d955ecb2e3105b69072b1ecb0b6d20e5add97988ae1c4ebb2c31cc3bba0bdd0ecc85bb5e74ae9650f3e6ed9612eadb658eba9127d02c9eb658b6f85bfd82c9cb65f1b285e7c187e6d1f0f88876655809e365ceb285b7c2dfe1f6f0aa287c455aca9024ceb2ff9943e22e564d6b2c25d457828d658603876ed6acb) (ReplayFast.packedGroup 6 0x2e3106558232c3eb6d4cd7a66db5c5c899b4cdca66b5337a3520a3eca66f91342e466d7105ad87d6c3a9608cb0eb582ced819a1f5d054fb43343ade942566c0743376aca1dbb60d4a4ad410fdc0cdde64876ec11f6d1a967a6b06a410fe0b6d47ca73d372e9afd95043f833b5851ac54ccba6c75b416dac28d6314821fb0e9b1f5d05ff7ed3612329b4d0ecc82ffb369bab4d0ecc823fb569be2750fceacd343b321d5ed9a6e4d343b320b0ec9a6e8d343b32155ed1a6c76642d6e0a3f0ba78212dca9a0a9f4aa687fbdc89adc250eea9f1dd1aca1d6ecaa6f0d54f8ede54dbe3b8c2ad7991c54d860087df5cc521dbb5412765361312c14d78a68298c19febc4d04ff7c5377c9a0c370afb8567c147e093f4526705362dfe1fff5e26877fb7c9b0c735b26831cc15e61fb70f4782b7d149a0bfedb26f693413e615b7044785d7c2bfe09dd5e528212d0899da4de526a6936196e090f04afad133949b16dd713a62937449a09dd6e26a0935c4ea083f562668936169e1e4f702660936195217575e26c2775c4e9dc4d8f1b85fdc117e8c4cd626c7bfd6899cc4d8aa6a4033189bdee504ee8793b689b0d0f4506823fb289b1f9d6006791361a2ab84cd226fe135dc19c44d8448859db089b0b6d69067e1363dbadee4dc26c212d53f23d311524a0135e09a0bbf66467c1363efaa04d0f41a41363e22e04d8faeb89d3409b830d6026c7d754b29804d85ff8757c2c7efc450ba287c45a71ac8f55ac682d6c3eb61d4b0465875ac3db60c3b059d876cd9b0209d3211e946e4153e7e810eb6af3243b76e28ce9c6c5d143e22c8f55ac6a36343db615db0ea58232c2c760bb30ed99aa259b018d8de6c0b24a53319b58d84ba9f1dc180ec3550edd87fbc2bce79ab2bd7929dc3add998d8bbeb86342a761d4b05ed830ec17665371133c96e43c31b08011218830ec14761d4b0ba587cac2bd60b6b4122a9a342e2a0a9f05f88274ca93e523d3fc469a37a51a1dbb0bc38579d0fe257af054f85be494ee0bf104e9878e4d2fe1d6ee946cc4843adae28de146b98a5d919c28d855d87eec2d76087b0ef395ebc4e79ec8daebd821fb591b0bb7638673236e8ee15df0adf85afc125e09370f22a9655711a1d6d0576b5c33711b1f9d544682d7ce8ee1f9ed446c7914889e1ff70aef8217c125e09bf049bb9c3413121d99068a85d148c8e2c010ecb876ec2b763737301f94b9dae1b36a14686832fbce1b307d0425a24e38e1b0c0104a0855043d6e1db7043bb8c343f3af30d0aa69d1dbe61b1f5d069b6cc3753f20d370f88a11d3c61ba9f97206834db861b15df4186c7d75bdc9fd0df13aa20a42dda1d996bf8924fc18ba160ec686c212c764ed90d0f9482a3c101eb90d0b3ba143613ba1711713a6e437a01ac00cec86c31cd2c1aa10d04f9857cc176e15bf0f6e87665ecea17456a7a684377c1a0ca9069b87b75c819be0dd70687bfc2d7eee0d8f6eb76535c1bd60d4fbabc255d1ea1f1105df758363f3a800ccb06f68341a6e15bf05df85afdbb2ad00d449c76837a81aec0d590682bfc3dfe8a0d85a782775bb29b20d8faeb48373eeabc0d0467856642e2216ed7b3ab3dd3781bf095713a85c44159dec0d865482edc18ee175704ee85c45d8e9d40de806b80358819e40d863b87c45d8e9c40d8639a7dd5101add9504f9876643e22f6750ba2b3fd3101b0c730b7987c45b8e9d00d8fceaffd3201b1edd60067803619520bb76006c7c45c4e9800deffa9113d7feb0d154ffa77fd753f2ad80cffac76cc3cba51b926b873fd63efa0c73427aa53d43ac6176304f9857cd53f215bf0b76b3dd45c620d15517a82214be128ef5063a975ed5aaa59530f6d8276c3bb61d4b0ba58332c3f56096b0675832ec2c3609f95cfa87a7cc6561d4705a385aec1376177b0f5d9dc2373eb0cc90bbe8c624d1d61f455f7a87aa43a7a0c29125ba90a417aac2c5055e8770c9a265e92df7ae4bd42ef616bb0ffd8751cd62616a8c77ae08a416fa1d7d3195874f43d3e5d7b2a3787b6c18ba1d4b05bf825ac137a09f918c485aa43ff616bb0bbda4bd62e621f912d2968bd62ede40bf0f6d8276c3bb61d4b0ba58332c2a761eab05b5832ec2c36b8f4ea7ac252d1f8994f5e27a87bfd53f2dd94e27aea7e5d1e984f5fe228553591e9b8f5d4fca7dd5a1eac8f4f47af7655c4ea0bbee47ac57fc17fe08ff763a87afba1eba0f5057f87bfdbb29a0f5cfc8ae0559eea2e31068a92b3cf4fd9f758eaf8237c3dbe93d4e7bac233d185215790ba2a3e54b53a3b2710f38988542ea40bf0f6d8276c3bb61d4b0ba58332c3f561f6b0ecd82d6c2db61fdb0a9d85eac16d6159b065d876ac2c3609e33bdfb25d42e6a1615060a8307c3d3ef9291f409da7dd7821dbb7622823ec2ab217310fc88979392eb177d2c3f951bcdaf61db3382a823f43ba5a1758bb7b39d43b761dfb493abe4a43d3e0c1f060aabb039ceb08fb06038974beceb17e54b3a82a54119d967584c4822542e2a0c1f0f4fab05443ce2e312ebda09543db609db0eed8752c2e960ccb5e0a649d617722a40f13ac31cdd8ea1ef3063b8563c17fedc758b76876653f21ec75eaeaa51d4132a1fd70f7b8557d76ca9024ca3ae11d410ee098f75b2877fb08eb98750edb8323dd5ca09fecc3ac212c2e8a1e450600abad4192215910ec882e4411521d57066b858dc3d6e0b810620b7ad42fca09750aba821d414eaadb5049887df42ef61f7b047d833ec2d7609bb0edd85eec2e4e09e705438251c2f0e16a70b7395ebc16fa1fcd0be6a84d4121a16ad04a685c141646ac28d6dac5cddeb6a0a950bab7d6d61262177b047d833ec2d761dbb0bdd8751c13ce16170b5385b9c3afa57af044a85c542f9a09d70eebaaf5416da0845597885b5c5c621dd5747277ad6126208fb0eddac0d35d6bc3d5429a82c3c2e1e0aaf0eaf828fda7aa1dbb047d8301da66a8b29043fb2ad42e9e96f1732272ad61a2a7c777e5ab0ad42e46e2b4c95ac2db4fd25e2b5ce5ab02d4153dc2b5e554a88842afdfcb5971887cad78aa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbf056787b7518d9c29d84eeaa7e4137e0bbf0f22b79b3393b093f0affaa7e43eba15bec64ec7df5223a889d054185a0c14c60bb70547824fc3ffedd1d0467aa7e42b7e17110f22af933113bc09d055b8343c195e083f061fa887411fdc09dc38e82b5c3aee0c2f0b1785abc3f5e86ed6e8e829142c8a0b8f0f6787664152a0b114164b71130e3b0c01798e82d0417ee098f6e8eaa7e4101ec44d713a7cc773a3a1dff051f858fdba3a174f7e8ea0c762a9afc44fe8ef23d42e221ebeee8ec2625ac399d1d8600b94742a821637043ba547553f2850d069b65477fc3a1756f28ec30043efaa91d047a87bd413ea179f045faa7e56dc9a91ddb0ebc475123b173f688e7c477a23aa9f905df744763c8aececc88ec235c146e0cb70adbad875eb09fe1deb0e858dc17ee162f041f828fc127e173f0f22b5db36c3b154d6006758761802bfed7ff6bebb41802f21d0aa0832a43d6e0bb7063bacc342dda8a1dd4fc834dbe43b1579410e830fc11fe0aff510ec7bfdaecadfecc10ec30043efad41d0f7a827d42f3e163f0e9f822fd780a154d5b7275077a03a981d0faf8237c3dbe8b6d54fc85915fcca085ecc0ee407414c6084b54fca0a9416da1e457b3a7407753f29fecc80eea7e5801a09bf05df87915ead9ffed8f22a1bb37fdb1e4557f677fb753f216becff6f23d43e221ebed7f6e1bb54fda97ed0531876dc191e9aeccbf6f31b42e46c7ecd3f6c2bfdf9d9c7ed8600aefb41682daecddf6c7df418e6beed05418758c2ec615f305db857fc1096a9f9068a9b5c42b7ebda50fad87a7c11960cab1718b97b42ddacaed0f8885d1533da36c91fc0797b616ea17757f7685bb5054a1f1148f6a67b6180282c5047d876ec2f0e16a70b7cb7f846e0191ed8f5d826ec168e632b662285dbbfddb0b6d41526fbb612668eed0f5b8212d53f20d15459663bb61802084b54fc834543d46862d069b85505c81986ed8ad7bef13f5db0b410f94b6bb6151ec2eccd76c54fc2ffe9b6d04ff72bb618021d7540b2876ec2b7617870b539a12df641c2edd4fcb0034101dfced855b8343c11fe1eff7676e93b4196e090f0457820fc187e0cff0b7faa7e56159a4ed8400bc3b413021e77051782ebd53f21e2f42868763d989a8c6cf876c5df5feda08030f9fb03b553f21dbee076c55348ee2eb64ffb6c2005aeda0c810b40828dd53f2093704998212df15acbacebb6c5df516da17fd0f87854fd36da1f4f54fca1434137d9b6dd4fc826fd18da1edd4cf262db7eada16f705cf85e7d98daed6d04c4aa7e410bea44d042587a8c1a2afc2cf6b6c293d53f2085f04eea7dd3eadbe56d0aa6b56142d46f46cf2b6c20041992de6d0f40822c419621df70f0085c043feecc6d48b6829dc13ba8829713a645b62af2816d0ea582d6cdae1816d84e5878ad289aaa2cef36e39b411ea15df52268212dd9598e6dfa3685c8dd8da09df52cab69b4131215790425824cc1a2aca2ced36c253c2b326d71042582a5416b61f5b0ea58232c3ad60b3b058885d15fc922c01053e8265c2d76273cf636f0135059ac00ce636ed1b528d98c6d8425be2b3e8db084b76d66d1b619520cd75646651b61096846d0f988243dbf59846dec368555c2aeeedacec36c31cd50da09f36fd66a1b7bf5a0cb70457830fc11fe1eff54fc85afd895aee0d7c56601b7f15a174f0f88b6933bf5ba7ad45d6879dc145e0aaf04d7aa7e43c5e850d0499be2b43b1da7ad840083204146e16b70adb824cd53f2f8ad7ac2b2eb70a1a0b56c5d6eceb43beeedacd9d6e8eb55b5aedad0fae82c3b475bedad0b7b82c3c111e1e8f54fcbf4355b59edad8499a36b35b5b09336ac2a36b61002177d6356823d419ea16f505fb82e7c107e0a3f049f85cfc3b32a6ad0aa6b86b43ada498b0b27bcfa4152a404af0d6f9ab43f3a0a5d3c118593d66b23c5f79f49914c86facc590f3a85cc42eda477f0fc89d6d3cd5b176d36be69ab7a84a09dee356ea7e5d95a92ad0547857fc2b7e8aad0f88b6534119d8aad8b76b86a416da3b276a5664ab7055a080f0f5f85afd695982adde5685c3d3959bcadce5687ca520999cadfc56a52b3d95b17f70b1f874fc2bbef8ad6e266d2b7f15ab418ea56cb085a81994ad8f88a29357c9a174ee256c7bfd349a16befc56c26241a2a90ad065b822bc187e08ff067f87bfd615b16bf0faeb7653215b177d459687ff4136e1f5f0a9f85ffc19fa09fd04ff826fdee5a1ea365967dcb66e6a74a336bf87b6c2bb61d4b04658552c1a56cb2d3645831742ddaa62d0ebf72cb63ebae9e4c596e4cb4145e0aaf6996e41343c5d932df31682ffc2d6e1d5f0b1f87afc2af2b62d36b882d6c3eb60cdb0ea58232c2d9617cb0f15875ac103608bb0655855ac16760acb1718a04b412c2e2750fce85d15825a08950b8a87fbde59a0a9ee096fed356399812ddf16b58b5b9f1be2d8ff7822542e8a1f11713ab0d55f69a1f9d5a666d8b7c89ad62d8fce87c4591e9e62d8abca18b34c5b1d5d6bf8b89d30c5bca2d0beb828dc3f6e09370eccb5093545b16e13131728b63efa0c737e1687a0c3de60bbf0ecc85bb43e22874d4fc87f0b63b32c9cd6186a96543f3ae44d7a6685c8d582a0b5b0fad8236c19b61d4b04658332c2d961e2b0eb587bac10360c3b045d832ac167616eb05658b8c5005a174561e6aff33005b17150fae85c7b7f9ba9cd0b8f857bd339ab9a904b0b1bc43cde4a7705dc820d43b7616f90ecb8761c580216bb0fba87d1c138e165506629abec8ae26933056982bc4136617c5062470f36112aa9cd0b8fa673412c2f5cd0edd856ec2f0e15e73e5f7d73611f61d971600af3a43ada0b310b9889cf42d760b6d39fd832fb339b94850f2e82afb539b1f1158e6727362f3e085f0faea7dd3639bfccd4166b9135e99a0b5b0fad8236c3a9608cb066585f2c3ad61eeb040d87b6c11760cab0ab582cec2dd62e3168d487fbde59a0a9f5e64876ed8252c1a9043f82db57b29f2cde5d2b7094166a1dd504fc825cc10a67e70c166dcdc4147dfccd8b62b0d55699a) (ReplayFast.packedGroup 2 0x154d48267e677193aa99d046b858bc3f5effecd4ceec6742c6e1eb70faea2873633bc19d05fb85c3c3ebaa9f90407706777d3a0aff0f22bf3b37d3bae9d0b1f874fc117ed11cd74ee72756d3a0a93688e877fb6d3bda9d04ff82ffc147e831d0f5f82b7410961e45403676a77123aaa9d0fdbb4473553b8a9d0f6fb4473153bc29d54fc87915d9da)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa39d04c082e64145e08af0557826bd53f2d32cd1cec33259b3a1f310fe48755c12ee0b0f044787a3da239cd9dfcce820bc2b3e1d9f04af8557c2ebe859d54fc87e7b0b3b) (ReplayFast.packedGroup 0 0x1002))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 4 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b48 : f 48 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b63 : f 63 = false) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 84, 90, 96, 110, 113, 121, 123, 126, 145, 155, 169, 193, 206, 213] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 96 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 126 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h126 : (2 ^ 126 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h79, h84, h90, h96, h110, h113, h121, h123, h126, h145, h155, h169, h193, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (62, true, false) (by decide)).mp ⟨i, (coord (q i) 62 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b42 b45 b48 b55 b56 b60 b61 b63 b72 b77 b84 b96 b103 b106
