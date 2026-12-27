import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235)))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866109059) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))) (.fork (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 40134926082057) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 23641312026627) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 1155085) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (leaf 95118293049477)) (.fork (leaf 1171471) (.fork (leaf 43432789794823) (leaf 43433863536647)))))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044590043146) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 113811198713999)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893927177397289094) (leaf 114908697059469))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 29139004497941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047)))))) (.fork (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48930482233367))))) (.fork (.fork (.fork (leaf 48930482233365) (leaf 48930482233353)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (.fork (leaf 119309428007063) (leaf 123317222723171364021371016))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361555) (leaf 12550643867)))))) (.fork (.fork (.fork (.fork (leaf 14698127515) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 18144022454295) (leaf 52229017165851))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 55528894308389) (.fork (leaf 55528894341157) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120682653817520134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 1384489)) (.fork (leaf 26940786663461) (.fork (leaf 26940786647049) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))) (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898341) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304812884139)) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 61027123585067)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 91277957943849737030778894) (leaf 96218744414351)) (.fork (leaf 105015105904783) (.fork (leaf 131403384971407) (leaf 105015105872015)))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 1450033) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 29140480991253)))) (.fork (.fork (leaf 64324987412517) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702322573461)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65424633258023) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135802102669463)))) (.fork (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 132990990575935767857922200)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362477601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 97926681115941660810297348) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377182341)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630151012359) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127008023060679) (leaf 127008023109831)))) (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 40136939708425) (.fork (leaf 57729259986953) (leaf 57729796874309))))) (.fork (.fork (.fork (leaf 48933166948361) (leaf 57729259970569)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 59928820162635) (leaf 42336231399437)) (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717))))) (.fork (.fork (.fork (leaf 51132727140365) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 43435743043599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (leaf 131405532684431)) (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 1712209))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 101553901350691461298454544)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)))))) (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 1744981)) (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 134705007206597)))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 135804250415303) (leaf 122609976631495)) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 118211661586583))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804116164759) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426865737) (.fork (leaf 66526426767385) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 123709622493385)) (.fork (leaf 123709622493337) (.fork (leaf 123709622395033) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 139103053717661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15504007363) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192165) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 136905372803303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 147498100659037338362216648))))) (.fork (.fork (.fork (leaf 147498100627510491568734376) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68726792429645)))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 148707174052606756505026764)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507057856721)))) (.fork (.fork (leaf 141303419347153) (leaf 141303419314385)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))) (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300533)) (.fork (leaf 64328208916533) (.fork (leaf 112434676543674628493180980) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672215) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578019901624) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 70927023825015) (leaf 70927023825007)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849)))) (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956119745))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4358437)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227429))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4432411)) (.fork (leaf 4465183) (.fork (leaf 4497955) (leaf 4530727)))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4473221) (.fork (leaf 4407695) (leaf 4456847)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4407703) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4424121)) (.fork (leaf 4473273) (.fork (leaf 4522425) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4407759) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4424157) (leaf 4522461)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4407783) (leaf 4424169)))) (.fork (.fork (leaf 4456937) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499)))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990)))) (.fork (.fork (leaf 1531915) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13825564750) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))))) (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))))) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 9664421904) (leaf 14698020880)))) (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308633616) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1204291) (leaf 1597587)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1532067) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 11543470124))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 12550848566)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206)))) (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2656a295c0a58114559a0b2fc9094a3f9a1bf3b32b514ae052c08a2acd0597e484a51fcd12649067531849208c90724c71320109e4052a052b12fc9161e4ca12638c899a6300129409fa4c9507fb01c901d5c078203e401f601fbc46dc0ed921365097932213cbac99207ff01ca41d6e0f0e03e681f740ff84b8a1dbd4c60039701cc00e6c0e6f073f8387c8db8397e98c04c62263801cb80e6007360737839d80e788e7e473f8387c981e4c40458fc9d9a2aacc43a6301318498c44c68244cb303c93244c4498814c09263013188094a4c5f4296cc08a50b0eafa6210f06a5be8ff7a627b26480adc0ff6039203ab80f0407c803e481f601fbc0fdf07e3b2efd843e058d97e50ffe039483adc1e1c07cd03ee83f9c0ff49e5d662022c7e60a50bb40b250bce1e1ec9920e634c0925f9229580a5810104330124111c1e87084384a38591ffc0729075b83c381e1e07cd03e701f741fce07f403fe03fe81cfc86b9035d035d80d781e5d456b01af40d8a06d106bf81be81b2e4c14422a872ec118c846265b603cbd945011d61dbcc55544f782c58094b1b729812052d052b812289208873e98114b890fb34bff65be812280912212f039701cc00e6c0e6f96eb0ff607fb81c901d5c078203e401f601fbc073c644cb1839091004a5977f4bb503fc01fe40ff48ff607fb81c900e4a0eae075781e081e0c07c803e481f600fb20fde07ef81cf166824899630732411094a0ad703f532ef0977ecbd010218231997a21f77943312d33b914bcc460383018400847d2807286b906bf01be016bc91f446c7a35dc1b4e095f44af212603fdc7c860ed889ef058b46dc8279013f409f209f703b621ef586281ed293204a1625be92e24970e84f2029492411920e212f109b32e9d932407f49733072e039801cd81cde073d073f239fc1c3e056c039cb2e681cbec50b8aab0455958549920f2ea3ff80e520eb7078703c3c0f9a07ce03ee81ff097140ede427e92da4797d0cc6176c1f7993241ce2970407310737039dc0e7d285e93240f0f03e703fe896e52dee1ffec9920e814a2a039701cc00e6c0e6f073b039f91cfe0e1f93b304552561326481ffe0f0f03ef4a2aa5b4a13d0088a3dba177c4b6407b7213f096bf28aa0ae24b5d07bf213e8942e9010505d0e0fa5aa229580a58101064822383d426c86b90eeac307a515214a40a4c49044567884d993dc4307656f12bad0894045e258912c8408eacb3c252508a4d3844a257433f25c4d10be06623581063042d302bf8964486b907078191510ac0646023f3080c838806ce46cf2623408128d7606bb88a4d093a06f1036d012a50aec891f064b1724836649ef831821b211b2e86b9035e01bd01c2c0b5642d302bf80c8aca5e032308a4d8406708a0c60859902cf016a40b3a4a2e023aaf434452686c84322a1ae4193e0daf042b810b835808662033f01a240d600d6e257a232dc0c2405090325325e517bc091f09830c5f431e307100d6884094663814f0093a066a083d4a3125720111808c08d8e46bb01bd9e83c16a408ea844402302215879f61b1a118e90a9442381985198c86644667a1988198e06650334019b40d1206b006b70337c0d6a0d4e16ad92b18838884504232102a209ec16b90c2405092545c12482d72317d0e5c0730039881cd81cdc0e6f039c039d81cee073d039f039f91cfe0740070f81980942e84f202948149809fa04fa027e1241142628735439a22b3c426c856a212da2ef8813c4a4542250117808a44a874854a1985199ec1c44331019a00c620cb70309014240cda06b006b703538835e86294220a1880166e54460b5cca77433f21a012e2686620667014f0093a0d16035201aa41ace06b220fc84d742dcc10010c60988d1149b293d0b5205a6057f1297808eabd22435c8383c0c8aaf514216817d00d9c8d9e46bb035dc0de206da24a7a20b8260c10010c6086c846cba1ae40d780daf06ef83858929e857664a901915105c0c9609834a4a023aa1b250d740d7f086d059e05ab21bd50d7406cd5ea34a30423b0167808880460431821b150d8c8d8e435c81ae81aec06f8070781b340de006f6023f22d590b4d259a83e81b22088c204308c11c2245079080d196f2542932407f4942f0b5e651021764419485c902562221810ac455608008b5e44af2257d084204980ff7086e8200210544afc15c650a41d719324397a93d6c99207ff01ca41d6e0f0e03e681f741fce4a02076f30bb513de04a5026a91b7192088b163cbb06304cf021b150d8c8d8e435c81ae81aec06c8070781b340dec047542cf0111016ac85a60322a287c10ac11fa159e213661791e5d839701cc00e6c0e6f073b01cf41cfc8e7f070f9276508aa49d164dca135892088c06060388010cf04397d8afa89ef0252813588db8c904458b46c5831821154937284d60cf021b150d8c8d8e46c7a1ae40d740d7606bb8383c0d9a06f606d38257d20be859e022202d593a6a454d08fd073244f7126d0932c859e272f0acf109b215b00e72aecb24cba2938342a847602cf0111033c08d8e46bb01bd816ac85a60318268510d7206f807078191533c086c6435d01b340de0496508fd498d929b05ad437b235d81b1c6782135c0ade9209330814d1c90494d1872583182bb2c13dc058a0d0aa11d80b3c044424bd023190d8a8d8e435c835d81c1e0dcf037b014b98a9a2d5a148d25da12ac84a9429041738318223190d8a86c646c721ae40d740d76037c0383c0d9a06f0037b011f916ac86580322a10010b5c8b5e57a88105045268aef430d018600e688b7f605406235092005cd033f25cbd0cc405f042af0400420a494f830914e082d482bf82bac2c7c5d9609ee10a48bb2c080086306488011d508ec059e0222124550d8a86c646c721ae40d740d76036e036fc1c1e06cd06df0373c0dec0b5642d3019150c8c0a1f0952a14b908fc861c1021014440e6a88a605170399d09a04920430d0209dab1c1cd109b209df424d0478844fe86644959219940860067620a304624ea1022980e68c3070e6b06c8435c81b14118c8462445301cd5860e04450e690ffa43fca2b7839f42d790c60c8dd45bb816f00b7a05e90643819101c9c072803ac83ad80f080f9607db01fc41ff487fe03fca1cf90cc0048a084d323841e5cbf9a03b72dabd161e0b260ff6027b80fca8bbe855312351a6b01db9906a1f969178852d1f85923381fee0eaf078301f240fb20fdf039e322656cfc9dc8448712d382450122484ba872e039801cd81cde0738073b039f91cfe0740070f915f569ac0739458b027be2c5d1fd09102489964421221d911806602453922c11dec0f8621820f1fa456122a91d3e48a40e71074424520731a18210bd50e8d22920f020faf2182079482003226908180400420691de88608477523ad22c9a4435223e44c5136244452210910ec88c2179a19807f34079123bd1223644341dc97f341d8676aef6720800881f020810c10717c3c1a3c9c3c3e3c541df086081e4a16bc85be05bf4305820021294081a33c32408920819090072e072f01cc00e6207360737039bc1cec0e77039e839f90e800e1f1a6b01ce59096484c642fa440d0df086fa617f81ae41aec06c5036502c7dbf34100190b0870046bb036381b4c1cbd12bf06086427a1ae40da206f41a2821be91aec0709909b0e0f217f82c7deca520d472fc13c809fa44c91cbf0630641821908190c0e5703af03afc0f120f9f07df81fd81ff60fff641a320e00b1c3f3e0a884835058f8770822ac751a3d701dc18f6085448ea343565a6b11de80fc40721077b83e1c0ea00fce03e901d441f8c07c403be048d48fea1da61fec0ff7039203ab81d5e0782078301f200f9207d807ef03f7c0e78923523fa876c852b0404189be0e0f4384a1ae41aec06c0036881be890080f06226b873c833003ff80e520eb703ae03c381e1e07cd03e701f741fce07f4073f248d41dbc89ef8d8d0400458791e598f58c7e9420901c581e1e8f160398a19823d6d1f581ffe072a03ae01f380fbc07f4073f30d59246a1010476f2383d0e128b16035c835d80dd406fa8c4d040045af219808f888531029901c801d3e0f8607d781f840e70c7c8235a0fa6a3e302c583b4413f485d84e5e678647b8072f039b81cee07401a6b01ce5162c0e5f427e90bfdb4c418c18f5a8642064303afc8f5c0770458b03f3d179cd27a09fa58128ef51dfa0ff48ff7039201c941d5c0eaf03c103c180f9007c903ec01f641fbc0fdf039e248d40ed8c79748082fb188ddc3f1e162d183a47cc4792226c108cc3cad1e290cc0478d439011e2039c50c100e648e2f8f0d0fff03ef42f08200210348608079923bd10c100f280f1f03c921d1a1834d3588c24461403a8a43882a211dd10a00074c07c72bb6a1820f1ea3b823a780f8407d6576d476c421c83a5c0ea8aeda47cc4762438881c701c8c476361b98d5f9571a42ca860838ba8ea0430403cb01dc41e4e0794078f81d1a3abc58482cbc84f50f1b475263aa213c9235c2c7c85d8558685e689ef899305ae425291cb1122c0917024603a1c0ef40eff17380cd5c1dccabb543602361d23a886b9035e027dc09f206f8070781c080eec8eef43042303d141e0bde05f785c800ee8899f0289012e5218813168e388b0f2392223988e4c0b160e8515ff44db15c6858b11c7909fa126115d48798c8e943b381dae90e28e2e470d47c7849848ddc3b3a164e07f20f31aaea5189e04f2027e827dc09f244791daf08c7462fb1bbd0b2a059603aa81fc00fea2d5a491a827bc86b207e842b410dcc66ae0f3f61c791be517ded28e512a2a6b429e015810d30869943310331c0d2206a58aa346ed576d09ef8a0f0400443b810f00eb446de03a1213f4228008bf4362a363d0d720d77037c0369e17b4115413df13c616bcc6d142de01ca01ff487f9439f2198015bc34d622aa07e582002cf0c8d8c84110757a1d711cbc8660056f0d3588c141d460af11b120ad81ce608008b5e6359a14c40a640f8607d781f650fbc8738456f012280cc046b522c58fa682c702f39f3051aa91e0c8f0f4398a2b78091406601a6b1141c3be518dd0a88460a03fc01fe90f920fdf039e30e748c94469b2268ad9f9121c12d322070acf056b81fa98cac07bd427c91a448d24890e8a3f124f8d07468f1720451e8b90a21180cc286644667a19880cca0668035801ad41a9c454e579746614b90a21180cc28cc643322333d0cc40cc70332819a019ac066d033801a441a5c06a103580337c0d320d5f033b01ad41a9c2ce316ad9153818aea15423321143845b4231d08a284648a4b451e551621a910d4c86620332819b40ce0067616719143822ec846588222a2c4b9081a910d4cad32433101994112e0670033b1c52852b014b42020c5074707a2b5c0c0a06b903f5283500da207bd618a084658822095f43da2a8b12e4317d68c408a560296840411c1e8709435c835d80d8006d1037501be88c4c8660039e23f1d0add135e0ff48e7e43f3279740b1c43156e5b460e6309118681cfc848a0f2ec356a30a118580e72856c69ad048a0f2eabb6873bb183c7e341f391cdc87c44f2eb4d683fd21cf11f8e856e6af9458b07ff81d701e1e07ce03ef01fd00ff80e7e6176a122809aa04a52283a2b3c426cc33121ce90c08162e45f28b792d32424b0113556e4231d0b5c8b5e42ec91479423217214423083290cc28cc6433224aed20ca182f02e001724171e066206638199442a805b95006a19b40ce00691066f81a641abe0676030e865a459c60f6e62e12119008ec20650228811d5452688b643642285c10fc06b9036f04e58463a11b908842aea045b212015ee410018b3a97214423019850cc88ccf4331019940cd006b0035a835385ab62a2c03162af2c183e0f6e4e2821b450da486b9035d01b200d9a06f0023aa11240b3c050c6f4f451e544a8a8b10d4886a64331019940cda0670033b0b38c08bab68007b7271410da286b90364450e8330115401cbc0731073701ce01cee073d03a0115f58af8852a2285884da283cfe683994129409ac45595bf4a1b210d948d97435c835d80d7806d106ff01be81c2c110322ae115a4426c121b0e750568228f2a254545886a443532b4c90cc406650338019d88a1812490e6b172149279104439ad141d159e213642b5454c9fcd213187fd21fe58aa01cfa54587b4609140ade8a0f07f854590a1f2ab308c761ce90c088a429721442301985198c86644667b10440cc40cc70332819a00e6a8cd60336819c00d220d2e035081ac00d320d5f033b01ad41a9c124f16718a8b042a82bcb1253a11d508ec04420237222d909002bdc42140ae142154a2548a3b147a249e11d6650ebdd2545886a443532b4c90cc406650336819c00cec2ce3022eadaec8a1807354927811d508ec110a5b46231e13ee04f9039a30c5039ac16b989e285b602f48393c0eb4078507cb83edc0fe407fc47fd81fe10e7a89ae0330113c959c42fa944fb813e61bacfe683cb5134514ac052c08082383d0e128e16435c835d80d7806c0036881be81b2e44df226ea1f650cc01f7a1ffe86601fef44d6433003c180e78c4d71fcd07958ee4116d839501d700f9c07f408198e7ea26483ffc0fbc0ffa03fd239f985da84d586ad44881fcd01e501e3e0746071781cc91e5c079108a281e550f32077203cc02c58189e44b217e925c858822078e458b8ef6d186d12852e42866143322333d882206620332819a0648e86b0035a835385ab62a2c062baf2603164cf60162e369861bb81bd10dec86b906bb01b88891a84e61923b123d0bb22a2c59f38d8345c8ea9ae7d382f74673b09ff43c7226d85c602119673b04d6062782c58881489f7027c911e50e400faf03eca1f800fc207ba43d830c5196c416b918bec4352232a18240c140c16060b83af80f140fee03ff03fd91efeac71223322118535e85d95aaf2cfa675b33c3222ea1d580f020fdf47f303fbc86ea39de88a48786078b01de11ddcc4110b908cf6088a6b68054593e9c0813444b475f83fdd0e8087c043dc30c51944511081cbc073c439f01cd10e6ac314220885c85a25d10f80ff20eaf17383651a21ba3ad80e948749458b90c5060903a9a86ea8b17722b0b5e4318211d00e3a074d077b01f250f9807d003e8819041cdc8f5f43dcb0c500f8c8b1702d2816b10de88dee435c835dc0d8806f2037c01c105de087010881816e8181e8c4e02b2810d008a8745e0cc28ccf4331019a00d600d4e15162066831831005140e0504077b03e180f9807d1092d0e6ea1fb839780e620738073b81cf10e7c0740038810bfdbf441001081a040045af30efd0bb205e421e290f89091a048e03a201e041e0c8786078b02c5c6d3086f646bb0369825650f811fde7d9287b88eaf475b03afe1b9c2d790c60a0c94304818300c1a060e060f03fdd162e439f524281b250fdc86ba02b4084601afe06e003e02f271145c04a109dd0400440f8239c0e4a87280396c37399e190ee10f020fdf47f303fbc5752798e0800c3a6040b90ead1e0c878614c921b451b4c86b906bb0383c0decbf3a16bc86305b3f2a6ad0bdabea616bc86304306018381d7e0ff748b882c5c72648b6a86882a2c21c890e5c2e4232b6081306614332219880cca06b0035aa45e99ec2bf60b90c5c85108c0661466321991199e86620663819940cd0066d0338019e80d080691069701a840d60069906af819d81a0c06b506a72c4986ff30a38380d0db886e4aeda7ad2440e0fe407e947b3b0c503de418c10b4a435942cc019003cc69f64037a237b90d720d77036201bc80e0807010607a159417f604340627011505874b9c067ba11b067e10ffe039481ca81d6e075c078703c3c0f9a07ce03ee83f9c0fe807fc073f30bc1246a0ede458bc339835221a991a9c86620332819a00ce0067606678b38c2e42dc62863007e644f782c584908a48503f630cb513ee04f907b730c507bf41698864085d9106521700864c8846650f06305006a19180c8a8e0f493bb69888b88b4210dec8dee46bb035dc1b4c0d8622db05440f560b4290bca799e162c2119551621a910d4c8d4e4331019940cd00670033b0333c2e42b3aa823653e67ddab42e0f32bf9a2170c2a484f78cf615aa684460de886f646f721ae41aec0d77037c036980e02110368ef07325fcd42eea152076282c402ef9062c3cbd85da42d585493f9a1e5f42e54362a36390d720d76070781bd941544681118c8dee423c9c11831830b550c840c86039683afc1ffe8740433002c7c29fc09ee7f370400440b10b312020866003ae01f380fe811bc1cfd42c2215e214000e9a07ce473722c7c2c24165e427a0f5f87c7039dd3cc68b1f11de213c8b03d0aa01cbc0e7e5c38216486d3086f4437b21ae41aec06c8037c0363821d409ee1bd2a149809f815586aab3ef06d4b0b1f1b57a1d306d661d720ec00ede476b83b380ed00770076783b7c0ecc074103b6838980e840e5f43890198084b68ade02a20e1c10bb2428b487906b906bb837b99aac2c3c84e089ee2140210b0087086c0435c81be01c1e427e84ff36a31d8d042c41c705a805af218c10b4c06455b53a2878085805f41e8a010e116fe8d87497da8828318211d50d9086ca46cba1ae41aec06bc06ff0385c0df40e1604f7083810b5005a60322ada9d143c53e20912048a1cbf4254076f21dc00ed28e5f4330015b1dac509001cfc8740039ca19800ad80b261deca1be10df486b906bb027b80d8a06f40365016b50b58b7e64a8c35558f2e908e00fcc8b2618ee047e909e415006aab066009198581109e414fe6aab07f803fd23fd81fee0724039283ab81d5e078203e401f240fb007d907ef03f7c0e78876c42441085514ac10104707a38590d7206bc03628365c0b1a08c6444304759fd0a2b3c0adc0ad707e3a1fa983180bbe02c68685509e40a470293013e809f807bd43da307fa08e419f90cc4066120fea14da0b7507c423ac317d0d480d6720fa863c82d722d7c0a6c166d152d41f20b5d06b9036292cd893e14f1862fa18c10d9086c943652365d0d7206ba06bb01af00d7a06c506d78377c1bcc0e06070f01be81c2c41b40322a1918088c046042251071021520409424e9072d0cfc86804331033381a2c06a406b381aca0dbc63100952988d03d52247c0f409a13308f0c5f4330a33190cc88ccf43310331c0cca066803580345c0d6a0d4e031e2b56c144e5a3e0c608aa7031e8168083484b3618be90a94330a19910cc40665034481ac00d6a063c56adc12485af21178831e85c0029c84b700aea8aef42c002bf80b9806594417a2fbc17fe08570a78a1ea90f4086620268139885af22dfd17f4667e08ec09ee02c682ef881368a470293013e809f807bd43da30278088840b903d0210b08238c1184603904f482b8416a20b8a19880d2305ae0c5289ce137d06740809a7038204c1a050cd006940cd00a96829a06f200812c160448f812a50cfc8662033a07038809c13050db28d76035f082f82d721985198c86644667a1988198e06650334019f80d220d4f03580345c0cec06b506a70404d5ab60a2620a0214d8379005b94254a18800c5284dc09d305ae454b24d54c90416b918be90a942a4019850cc886620332833580cda0689035081ac00d6a042a02208b56c8248063c4f1ea16706d6c8c3e02e1012489dac18480a12062944dfa13810c4009ce04a714138e22242a50cc2a0e6408f05ae462fb03a9215285480330a33190cc88ccf43310331c0cca066806a781ac01a2e0676035a835382026ad5b0513103c081e607aa60611032008c0847e4225016642d1e16af431e2323c17be19df0c5304d0049b010c095942f7837de96af435c816640d9811fa372e07aa606aa1ae40d7a06c50366036bc1bfc0460423f210b87da0844a02cc82f78358086620b57a14d037906e7e0c608e0f206722f7817ce05f41f67064583183032008fc8b3f0322a327cdc4c1b351b3c86ba06bb837fc0db4fb420d8a86c646c721ae40d740d760cb001b600e00fb42118e84d120540623544aea17c1ab6019f919fe901356ad819880cca0430034686b0111fcf4ea21528661433321988199c066d033f01a240d1004417fa5155342c501669024500f080ec9d42428601b150d8c8d8e435c81ae81aec0d7e036401b700df00df60707836f81bf6070c06e7814b908008b5e4318300a50c0440794d0422f9c0cac051805bfa21b93e42722a0800a16d1ea11c7e85af21ed180c2850e023e811e8118c86c5436321ae40d7406d5036e0383c0de00dfb20122ffe93eb8a16d05cb0aefa02d900911c1e86b9022201b14463442a50cc2866443332333d0cc406650667019a00cda067e034481ac00d6a068806a7100f4088204441fe9023190f4086c546c7210b0341086b906bb01b5437de68aa0b14da42180e4038435c81b148fa435f80daa06dc07078ffe880489d42428601b191b1c86ba06bb01c301b9e052e4200218c17f6e0645428c1c7e8463a1ed13858968a0222023191b1c8d7606e7814b90a221a2e03d021344141e04900c46a895d0cfc8cfe467fa85f06ad806620663819942026ad5b068781ae00d14068d02180148911fc08ff0d60013602e0889be45fb018a032a442a5108e06614663219910ccc8ccf43310331c0cca0cce0334019b40cfc068903580345c0d6a068806a70b56c7f6c858a022081110118c99fb0363236390d740d7603860373c7f9407b45fe901e810858050e0d151a0882688283c092034ea426f212a1184e12dc09b1063044db01430135e052e5fdb819150a300a2f03d5225980f7a84d01c9a8f4f1126c062003d02d3a025441869f68c18c12576862c50330307c793007bd43da222383a84850c0363236390d740d7606df01c301b9e052e4517867f0e9a4d9f90bb2364c02c68fe6d08ecd8ca6aaa558616bc8630422a813d87e128484029681490149e0a571f858fcec0ff007f903fd23fd81fee0724075703abc0f040f0603e401f240fb007d907ef03f7c0e78890e023aa1b210d9286ca46cb2365d0d7206ba06bb035dc0d780daf06ff01b400dc00e1e037d036b81c2c3ed61b3f2176420640fc7421202c5879f41c4443f52fd617eb4064542fa0cddc60742ff8169e5a720b5c87a0421a813444e6839c0114201ea945440409422e21ef542f804180c62211285e10867e4340214d80cc40cce035201ac8498085b9430e01734128ed5220914090f0397039780e600731039b039b81cde0738073b039dc0e7a073e073f239fc0e800e1f023aa1b210d9286ca46cba1ae40d740d76035e01bd01bfc0e1e037d038587e2e856c109b2fb4839cc18c177b2073942120f3e80e748b1702d2816a90b3a064545ff169c838821228392ccf0c118ebee9420201014080c08d7070fa1c440e28071c071f039180e488726072701ca51cac0e5704d70198015bc382b42ec82c5df77ce060390cfbb00e429eac20650b161c0c2bd61b4c4fa640ff007f903fd23fd81fee0eae075781e081e0c07c803e481f600fb20fde07ef81cf166823ecd42b702b5c1f8e87ea42123cfa859f8c9e8260226583034327ce064fae47d9484247d933ebb07e3afb182020faf608008e0f4384a1ae41aec06c0037501be820644d7e6cfc9f7220650bbe058b3eae85878fa6c0b180fc75be982ef879f433d81f5601fa9086a1eaa0af03e9c77ab04d010ba885f041be045c5f52afa70832c231d5dd6195c433f2198819bc16f54232011450830ca160848058c1f8f06305f3122c9c165c0b2f02cc01d501dfe078107c701f581f5e07f207f301fd11fdc0fef073ba198015bc09ae0f31a1bd10dea86b9035d01bc80df006f01f3c210901f8c858e7cc70b171f3183f1916bc8b161be982ef879f43d6303f4a3d9d086a07a950ba8117508b8887e0225015d90b088c36382510326e7b04004206be5a82a721ba91bae86b906bb01bd99aac18c17b3685000282014141d2e074d03bd03bd80f840f8f07cb81f300f9c87d003e88237c0c820e6e59920198015bc0b1705af215c47b968bef1f06210905a0c87c44330a33190cc8bd9c43310331c0cca05d2081921a100d320d06037c21be50d7206ba036001ba80de806e0037f010e10b58b43c0217010a00b4207c64300a1308099804b1042b8519c14de0f37454f213440a7405810563a159109e2055403dca25d90a14f41a16bcbdda42ec817487bd80f5f5efaa1510206486f8435c81b000dcc23ec421c2215c1e6e84d10e1129cd04344a80d1bedb70683e222c5879f4324943e3213e00c0007b950b407a69eb1a2c580f889032437c21be50d7206ba036001bd00dfc343c0300a10e1098404281b5d0215c79bcf75d177c3d9c0f893d9c03e222c5879f43d631924a1f191ebe8600027c01ee541be1e9a0af03daf5ee32f671318640ca0f8884241edca1764162c3cfa1eb18c9256fa60f5f427c01ee562b8bf56181e8dfe4380a1ae41aee06c806f7016b10b4a3cfa43530f3742688f6750d7206f81ecf01f1108483da00607a1c051aee0dee02d621695b29c1764162cc02e2064f6721bf4f66a6cfe100247ccf64a0c6086f406ff016b5181c864c434b06085b590c0f82002f56108720877074381d301d3c075503ad03ad80eb88ebe075f839790cc00ade04d70e1c1162e3d7b421201d457ad2ef6616bcb04e1eb4840c80ea2bcfa0753216940b5886f446f721ae41aee0e0f1d63a1c040b7405c847e906f8437d21ae41aec06f40384afce9be98db2808b8ac775deaa1988106e067e0255212a50a40ecf27a40072e039801cd81cde0e76039e81cf81cfc8e7f03a0019807a8c8424039ca15b00b1c390e7a4b3d3642ec8f4e07a7af4de148c0a2e023aa13680892271a0ad8dcd20a24093609d30c5f4507bd2482c70bb2c39cc2c5c7a62856c109b2f3e839cce4387a4a07395e7d02c587a4289a6026a0399d1ccca0fe19a40409881937349bbc2631829141b317a8c84d9c9a4f3e13cbaa12f109b22b7808480ffe075b83c380f9a07dd03fe3cfa85af22e380b9220cd4260a1c351aee1b6a1c1e8e16435c81af00de80d97116c8b568463a33190cc88cc70332819e40cec2ce3023722898112e241e0d747716177c0b1643413cf6429631dc85af218c175b83ccd1e64a2c3c79b8860c030703ffd1f9e89ae1e6f811d50b3c05ad437aa37b90d740d77037803618216215da080086c8435cbca19e6c01f990fca09ae48713cd547fd226b9c8acdcd16d3086f646bb0375c14de0a9e45432f4e83c203c390f123c911def0b5e43182f08108443c954304818300c1c075e07cf83efc0fec0ffb07ffa3f3d5a0c89ae0330a1991199e86620332819a00d6006b506a70cf18494ead5b031621638793007b85e5121ae40d90047542cf01125dfd410010d800ddf021c229bc104c2bba08009f210437220f84efc16b918be99696d7b3c9043a821d641d6e89ae76b10b171e338f09079143c211b9a07e682ec8f20d78ea9eac44d701f741fcef2060fc407d21683219850cc88ccf4331019940cd0068c0358019d80d6a0d4e78c5103207ff01f741fce07fc16832df4c0cc286644331019940d1806b0035abc5a87cb01f351f0e89ae0f563bd996718f1680fcc87e407e701f94135c206677373c2707ff01ff01ff404005e1ba2678149c052904d3813481e8c87ac56ad818b16d308c1f037a21bd50d7206ba036401b341b7c343d023aa11d82036851402912283c1edc84490272a209c23f4b56c0c58b69858270307c0de88dee435c835dc1b0c04385e140100114de082615df047c20bf09ae0f560d399decc3fe90fca89ae69cd09ae77e73bee42ec8f071135cf06677e22d571e0a83ffc1ff407e642c7373485af218c177e6860c030683e7c1f7e07f607fd8cf196fa606a44353235395a6486620332819a00894066d0338019d8199e045d5b8c021f86d00efde0b5a8576485406f58204a1109089a047676f738705a7307e583ac83add0ebce1c276aa89ae1df421d410eb2075e76b13be447db03efc76b01f4a77c0860903ff0ed607e74ef1077b40f8703f101f91deaca2048824ef61dbec40c9c3843e7c0fec0ffb0204a1985198c8ccf43310331c0cd006b0033e835380b5ca066095daeca1173e04a042682eeb9dd88eefd777a8f9f07fdbbae87c381f91dd74eeed1f2ced62775c85e91c38240c90df086fa435c835d80de806ca68ed07f103fb0ed603f14ee79126e0837024e8ee916e2c045c5b650ed7109a29cd277343b9c5b8b0ed6108b8b6ca76c13b9707e781f955db4ee607bb413444e68edb2162ee48a118ebb6a433f21a010cc40cce033a0359c19cc06b216718117108ba96f3162d81128089a087e0237211d85ab624a7431621870183e3b7b1dac21639c8ac2d790c608c1e03e021ee109f00475436421b250d7206ba036f01b80138c8a4613bd09670268b6918255212a5318804d1051f8148062b83b3c1dae0ed610f7c87b647abaebf83d141eb90f4887c05d7f07b89c38240c90b1c7ab21ffc0fff075b81f340fba0fe703fe03fe80fccb7161d870eca562b80f7e5d9b812a9095298c404cf013440a4007ac47a32ebf81edcb6ca163ba11750cc404dd248b067e467f21a0170f206620663833380ce8066e06730164458b636d5423b13979d8c016b90812866146632bf602576af3743310331c16be067e03580357c0c4484a942e2151a82d72859c095484a94290010250cc2932d433101710922cebc075f8045c5d84a273ce48cec1109a004094667a4285775c16b908128cc6495da331c173ee3da142e04f85a6b05ae43382339d421821750331019a00cf80d6706b301281173e929e0b5c8937049f020dc62b807ac5699011711efc84d202dca33996d940cce07b721a0009f01c4907a32285d69ac151008483ac544d381348135c0ffe07ff83adc1e1c07dd03fe03fe81e8c87ac458b02ef842ea20fe10bd05c6990642d7929e470660b5cba77420402458122e048c074301de41dfc0f0703c203c390f1007890403016d470e085d90254a19f90d0086814331033380cd0066c033a01a181a3e0d5706b3833980d640694167182c58118e845d422e221f87512b9df10bb8227808dc84320777a11d810fe077659f6a4388142e04f805fb8ea30371614ba0a220a2e0264077496ad8cfb50c588c1f1d3d215050ad0054d429a02c5c609c36984577a1bd10b3c418270b885681cfb077d82d72e41d748e8a5e052f81d380f8207d503ed03ed81f7c0fbf0403816c80b68385942ec82c58152e869143492349d0d2886620663833380cd00674033e0359c19ec0ce6035901a0459c6045d422e2cfa912ce2d5b1253a18b1749004a944ab2273c09a0128209ba12560b5c8c5f5d1ca18240c140c160637818e00c72075d03ff0e1c10bb20b16675b05ae462fae7cd0bd2063a063b01d601ff605b005b3031980c6a387042ec815e0162c3a0a5d0f0e8312e62307c47eb23399199c04350340063107ab41a450d248d2743310331c199c0661033a035780d5c0ce603590710859c62c5b03110dc60185c315a0a98856873f139f41cfc22af855b88b171b4c21bd10dea86b9035d01b200d9a04094332219940cec2ce31c3b845d87eb2d0150b4a11b05e3d17120ce108c75ce6210e810ec046a046b01d640ebc04021c382176473b28589045ba19c119ce866203340359c1acce77a0ad094da21c4319f56ad814f468ea18b20b5c8b16171ea22dd157c06704673ac67d0cc40668068f8359c1acc92a6177c08c7462fae52908da046602340319c18dc0b161cb32e65dcdfc13451d3c10250cc28cc643322333d0cc40cc70332819a019ac06700348834b80d4206b006a3819d80d2c0d4e1c7b815480b4839a4429a814d82316853d207505ae454ba90c00a7a042a08202e6690b840c2602ce055d862b218b10af2bdde089c053e1cbb214d40a6c397f1cc2219880cda0670033f01ac022e688b74290828fc0884862c426e8956869b834fc1a8c0adf02d20af682b407fa42e62903a4348a30fc0cc40d37069f9c3782d7248512484123c0348a349d0cc40cce0673045cd0a420a3f0316212a912ac85c46da10b17124281f150ad028950953283580d228d27434a21988199c0668034c0351819cc068105a3865700812853c1040016b934ba8ac7449f0173852d812aa118e8c5f5c9b216500b2a059603f881fd8119c0469031b0e1c1162c2e9544b38e4e40af0e4e20ad084b60fd085a55d510b17724f050e39170b1610d0339d820021bd10dea86b9035d01b200de0047542cf015d1082c15da162c21a01c8a8ce75490a1fba6d3086f4437aa1ae40d7406c80366811d50b3c0448042b0a2050a4c11fa21348dfe4380a1ae41aee06c806f722da837c21be90d720d76037a01b280e12cd4e1ffc0fff075b81f340fba0fe703fe03fe871ea38ef42ec82c5871e40409524281fb10ad064aa0cfa1282161e0bbe1c782106066e6ccfe67b0e26671728b1605df0e331094c38964331019c00cf40691069708dc90ad038df420e8c1f9c4c4231d0b5c840943322333d0cca0668033b01a581a9c2ce302a90117108bab89942260d1bc4732389e203738c5420c020dc083a2d32169a0bfe999fc10250cc286620338019f812ac84d003d62e26542ee356f021a87ec9c4322c58712c86620338019e80cfc0d2e05df0231d0b5c84aa4268828fc08bab8980204a19910cca0676034b0e26542ee356f02372d1bc0aa404780477012550a6c0b860abb2f6a5fab041808b9b33f833081a905f8e388a5b4c21bd91aec07061c3903df945082f581e8d33d80204a1060650ecb7e177c0b161be9812a50cfc86804331033380cc206740673011712e30c8320cfcace46e3f087e023aa16780a1c042c08fd09f606238c5e9c2c8e0ad1c4e0715074381cc109142d0b077ba27b870c68b0f058b385f9c30248d070ba1d8270bc36af0ec104550212385a8254a48b82a64cd5d9f6c16b914bc0a5f029801c781c7e074e074f01f040faa0e6f42450b42c0fa489ee05df0e11870588b1670870b0f1c2182c7c767c231d08aa04241b4a02a5d1f4e869143492349d0ad006620663833380ce8069806978339859c62598022ea11b911dc0478156d165e1d9f08c75c0a21010084a08d7070fa1c440e4c0e5602450b42c0e42b81a04f70e06d162ce05e2cbc1c4a161e09ee702f33490e313357038c21345b51416b918beb7f643050305818de0638031c81cb00eba0ebe073fa12285a160fce5bfea2c3c5aae09ee1bff82c7c76fc11540848ceb66fee8455027b01090162c2d57675b36af1dbf37230397039780e6c0e76039e81c4013dc37e507332d5ec6d5837e844878475858bb698858f8e5f88d0047584b3813446f8884841beaa2c3c2c7037db072fadee82004b38d08b208af022c0da7c678ca0366f9837c56f972ce3433b219940cc806a616830cf19b8b416380e72b7c81765b752839cacf09214442a66e66d1b60800b75e45878de1c2c7037a35b9a01ce508480e5f5b4c2c1380de886f546f721ae40d740d77036401b341bf607010304285b46f4a85261aaaa16780888047e420a0aef84632111023acdcd00e728b16072fade70118c8444272f0c5f42930d55509f404fc1765816780e6a87344e11216b52aa0867e59f38327c0cc4073a46b38895d0c7885f16ef1048904878397d08ea86c8436521ae41aec06ea06ff01be8162c06084607a5c7439cc1240141e376a19e3025596d1e867e467fa14500cc4066506b381a345ab6148a0d4886a64331019940cfc0684034601ad4129e84b956ad826182914dd695d96073942c8b7579ba282c5c6ea4b7344487811d50d90b4670d95073952a2a8b19121e0475436421b291b2e86b906bb01af01bfc06fa6aad374042c8816480e7284241cbf372b1b9a0951439cc1bd10dec8dee435c835d81aee06f806eb81c05a314da610de886f6435c835d80df00dd702a82d2742a8c1224121e0e5f423aa10900d9086ca5a33873982002122867860817576d067e434021988199c0661033a0339808ba84406d2b05ae4290828fc59c6b460433a219d90cc40665033f01ac00d4c095642552315d0b888a620b5c867e467f233fd0d008662066381994199c0661034101a540d4806a906b3819b80d0a0d1e069781ab81ade068d069b01ac80812ad5b1b6aa1428085205225b68a12446da005b945370db65166e05f116942b4a912ec862802a0012c5130e174618be863c46170329c314c231d08dc8442044b045a9b66852282d7219840d488a0218be92d94c6304bc82d72317d0ce08ce74331019a00d480d6706b30b56c32d224a74316218f10c3a4446115cda0209a2188d42480283c96cc34b80d5405f20abd36ad2bff063042d6a421c2d64584813dc589a09e8597a0de88dee435c835dc0e02d8361d8c84d16d430bbe116b2134525642ef92a2c1da5177c92b20d4886a64331019940ce006761671845a82d6abf390b3c67764342231e157c33dd19f3b43a99d9282699e3245e8463a1240141e188d4a75a19f919fca0fe10bd01988198e046e434101a140852713e5c8e10260814d51e0ff007f903fd23fd80e480725075703abc0f0407c803ec03f780e78b651429501220121c076c423aa1b210d948d975abd81ae41aec06bc03d021b440dd40dfe037d0385813de06084607a486c2e4007aa44cf8d1400f2ab6531a4b0fc785df02c59ab0cd5f908ec364a5b26027bc3b6448d413dc1e566c48076c491a81e5566ae363b07e3a2158087086c046c3a1ae40d78070202c810c188d80d5806c5e90a94667a19a01a9c2fc702c68d8c02de21ed209f847ea6c52850c027e047e9161e0bbe450d07b45b12a2c3c177c5bc6177c70b208aa35df1b05ad8480f2a8b1619ec0cd5c0f4091b01ab00a9ad0830333f57200a8b15b14851e2edb33571b07a46c1ab042c58177c8b4e0df00e0f6ae50fc75abe01e5566ae08561a51a1e81087084d1036021b050d848d87435c81ae81aec06bc036e01be01c1e0dbe06fd8375c0e041720030421ea92e3aa16d058785c406bc60409449b8253d123e049003da21430111ed58e199ea0fe4334035399e341001118e85ae45af218c1154e35a307e3ad5f00f2a842219ab821580812b4a343d0210e1198c86644667a2fbc09a206c04360a1b091b0eb3dd0663819940cd006b9035d035d80d7807ea4687019d81a9c06f80707837ec1bae0702023725c800c1087aa428a010c0131e849c02dca17003eb80b7f45f7217580c980a9f420b1119821205c85108c07954330a33190cc88ccf43310331c0cca06680336819c00cf406840348834b80d60069906af819d81a0c06b506a702c585458206603dea13e422fc2d89169f010e152fc07a042142c43820021029ab84d3587e3c1b210d948d97435c835d80d780dfe037d038580c10b45d181f35646947058919e00bf1d0874359d0d6a86620332819f80cc806a617e3995c8830b55c82722d474272c10912eb4cf743eb210334c7d921b823aa365d6aa686bc19ee87d641c2c486e148e052642b904754364a1b291b2e86ba06bb01af01afe06fa070b05c80437413e0278410016a50b53203042164414de148d02a8a10e11bac8dd744130215c0d740d760378037ec0dec216d02d6215f4577410010e00870246bb01af01bae0d87021c210500b1c15460800b51c030421c010e048d76035e0375c1b0e0a9f420a0438827c04da8200218c10b220a6f09ba815410dd48dd646eba1bb10d7206ba06bb035dc1afc0dbf06df01bc01bf606c206e781bd80e000dc60707010e10b58b4764607a209810ae082702b301400140e050402828579142da086e42790139015dc84cc11d9215f815fc04550278818b44ffc1240141e13820b5c8491214906304643819101d6c07f9484d212281bfc8701438121ae41aee06bc0364037b81b0ea01616bc863045e70d32d0bdc0c87032203ad80ff2873e424534a382002d2c0695687c94737212280814058e0a46810e1104e041402a8a1ba91bae86ed435c835d80d780d7e037b01c000da8343c0607a12b9099821ba0f020fdf473ba122868b6798e692a0eaf078301cf16948852a0487348082c6349e8607a37f90d7206c80c6a847589bab49a85af22a180a702dfe14de055146eba35d8f40c1630b8ec100116bcb4854246812380e8807314245012b90da28da6435c835d80d9006c2037b280582002205c68f0890f0295011d50d9086ca435c835d80da20dfe037d34779a2db46d9a28060882c8a2da82d72317d0d480d6702dca184031e4231d10fe405e0b1c05ad42d62169866aa908e435c835d80dd40dfe037d018212e3a303e0a422ce35086862c85af24a0031841bd10dec8dee435c835d81aee06f806eb81c040c10a72c181f0b5e44af2257d50600b9716ff073957e92ce75545884f904fb81a910d4c8735439a219880cca0670033b2cea82cf105f82d2816382d64cf882acc33ef03042303d17bc0bef05ff0180067e033fd19f50231d67f433ed1a0681e790f24875007e701f880fc804d119d921774678c86a44353235395a6486620332819a00ce0068e069701a680cec06960667815a40aa40409539d822582374d0290e8aa88f1d1d340545df0b55c0f2c0f275dbb3403574a8f2782d72317d6762860a060b031bd9d6c40cd0acc13a216af08c7462fa14040a040a06079b21e950870842e02142d3b892b103386ff21ae59b7c3bdd0ee2a88f1dcd079043e92a23c3ce41bd11bdc86b906bb81c057764bac967ac070146bb837b97e7c1b011b0e86b9035e01c097764cf005458c02a5d648dfe4380a1ae41aee06c80707837b86786063059e481915169c7d5a08008b3e040b847582d722ed80bba16e6109e10020e72b3b8495906a446a72cedd0cc406680243019c0199ec0ae5aaebf1e118e86a6569921994089848c24e689d8a673a87a143cb21345387cc11958e80c564358235990cc406680330819d019ce2c7707b7a27dc09f007984e210f7f85538cdac0e7485a51812a291c66f0073257652ce091bfc8701435c835dc0d9006ee06ef0383c0e1c0dee023aa2a985054b38145ff019650af82b3a5e3ebaca0c608dfe4380a1ae41aee0e0f06f701915167c2d5e094a840e5104060005bfa2598a20c11385a642d34029f2ffa83640bbb10e0486bc2357057819b4264019b2492185eb82adc420c3300858f0b38849060f265169acd480b5885ad42d3042391aec06fa08750215c5a9e10e20d900e0f14150475837a237b90d720d7706bf01be01c1e07011088086e8268a54584cf014b0228ab30819920bd68665207fa44d7073c86278ca1c666a07f903fd23fdc0fb20fdf039e226b9942cccb90a58066007ff81f780fe80ffa650b330644cf0451566103324199303ffc0fe8cc8a135c0e77663307ce44d70e6e998c81d701ff40e7e44d383d19501a27340b79b20c8463a26b8134c04d4072f01ce91cce8e6642d282c5c42ea280d02d625bcc08dc86f4423b10608388226b83954100166008410047381ca00e5aca160c60b2df42cc01e041f5e07f447f7831f81cee9e6343f4acaa90dea8dee458b81ae81aee06f00703836180e02043503d4acb800f28a0df10ba81ef160f804f8183f0c2b87b3c27dcae9418c165b88c8665150630596c0ca150c88ca3e08008b5e4318214c814cc0a67074f83e180fa887dc03ef22dd8162e05a502d621bd11bde86b9035e01b201bbc06f203820383c0dd20ace4583a161117fc0c4e44eb813b008eaa1860c8b08c7429a8bc1d166c059a1780230985efa8662033a0359c5ee011ba65248fe603fa23fbc1cee9e6343f4a1bd5575206ba03ca21bc0086a07a94268085d423c4307c183f02a5d08ba8534043f02c5d1f4cca3d0f9807d16493328a1942a3ad81ff49f5d0e7d0ebf03a0292183f74231d5f3c16ba118e85ae462fac8c90a780a7e020e01074106c2d3202dca14d86478867046732339d421806620667019a00ce80d5e06b381a001acc2d5b1253a18b10c448c2702e20329c194c04a91446011b908ec324711f30c9540ff48725075781f240e7887ea43caac771738cc93920208660070b21ca80eb807ce2375040059248c919103c30460e55074d182307ce90ab30b0992121d710e8cac8f1d4d047557e901b210fd886b902d2a0e0822e222dd090c2ce3433a219880cda2f7d46130309c221416b918beb1db039501d700f9c07fa473f2c770640616f31906219d10cec8cee4677a19880cca0cce0334019e80d080691035801a981a0e06b6054ba1531494ead5b029b015a0155c0aaf0316216e562bcc79e21228476023aa1b211b2e86b9035e01bd01c2cbf3a0b5c8c5f4338219c519cc8ce758cf81988198e0cce033401a080d480d67067b01a141a4e0d6616ad8929d152e854c4316214d80ad00aae0557816e50fd8861d058b816940c7885ac4309019205eb004940e278f4688de101098e7240410cc00e0f470b21c941d5e07c9039e21ae40d7806c006cb903391f30c6b90e9a07c95812ac7081ebeb1bd50860c67c0f7284f91e3f04f804fb81ee51e3eb07e62b90c5f58572148459c6b07e033a233bd1e3e86620334013e40d6006b603dca65a58a44c4a80e4a0eaf039e2c51c0fd4b15a03caa708d60fc09b618ae01ef509f0319043382339919ce86620667019a00d480d670693835985ab60a9743162315d0a6cc57a0b5c96f3022ea117161c0844a041b814d80a6a30b34331019d00d480d670809a16e55ab6047602e68c59119fc86804663833380d5c06b203162315d185c861c0323011d50c6086c946cba1ae80d780435036801b801c2c09470322a28bc27846310095487aa42688180031021e8219ee06816013044d1086045c862fab9c509f209f703dea1ed142182cea57238c2b90ce88cef4290819880cd006b0035b070782cde315e118e85ae42b40a2540a98a0d60348a1a491a4ea15403310331c199c067403520359c1a5e0ce616718929d2de6045d422e2404d106e04190477011e05f0a157a080085ae462fac44861de85211671ac1f80ce886764677a19880cca0668034881ac00d4c06b6054ba929d0c58853602dca188187cc10010b5c8c5f4338219c519cc8ce7508601988198e0cce033401a901ace0cf603400349c1acc2d5b054ba929d0c5885361804816e50c3a063c43090c3c542ac2fd2443b810f983b41d186160c0962de6045d422e221f80894083702268c274604ab0ae10ab0c2c15eb430b718620231d0b5caef5054ba1a450d248d27434a21988198e0cce0334019d00d2a0d67067b034bc0d6406810237215485ab624a74316223b808f0055d42e130098463a16b90a6805361859a1988162e06740352011b90b72847602e6b0b5871ba13e071b490345eb88b4e0cfc2106426884aa83c7213e03c6c16b918beac77562dab91c0cc40cef434881ac00cd00a974cb481ad80a6c063c5253a18742dcc1001087c0471046f039790e94b09403a3213e58394bd681d4c85a518468bbd45e1604351d1f0534058b8c1380b5886f446f721ae41aee06c8037901be01c1e070102c222a1d1facb38d2764bf8e0838041d022e228fc59c692cc095505ae454ba14d833bec176118e845d422e21070089a305d054ba1a451a4e86620667019d00d64046e4477011e0162e304814bf03a9942a8443e0a680b1718270c12015dca97e07532307c512a054c506b01a450c58866206b3ad5b86efa1bc10d7206ba070781bd57e741694420016b20b5c8c5f5812a1828182c0638039601f400b620e7f563a0c0e50bb2b49e18ac86b04358a1ac91acc86620663833380cd00674067b01a0019ce302a08b91173081329af441b8b16c5f521c4c0f31063057e92281c0a0c071d07c78237c1cdc95e44373237390dd086b9035d035dc0d9006f8036c01c0424b20f1f45df0c02d28822ef010d021a994470f3798032fd982d72317d5e4c16e60b5c853e0227045b15a642d34029b014d40b728adf061f8453057bc231d0b5caf5a17f1845cd0ce08ce650ba81988199c06690336034fc1a4e0a97429b014d40b728adf049f091e9083c890610cd05ae451f8b38d0ce88662033f01a4409548a97449f14bb8204a198542b0a1142425040957b3a14d979bc10010af0084f5f9905a516af0630458b938497648bcf45f4685d917e22a4682d722edc0bbc16e6118e8bbe151621a910d4a86a656992b91c0cc40cc703328225808380419033801a640cec046e5671811d808ba88ef171f01ce90ad00b1708822fa895d4aca082d62168420be8ac7435cae3c97b98bdd9118e85ae57c0a15a0325420d610aa014f03da286914693a1988199c067403520359c19cc2ce31253a11752de6045c4237220dc083208ee023c07d3d0a6c05b9430e81738f3fc3c990e74aba9058ba28e833801a440d600a974316210700a42117254d6af5c42b417899169abdad5eb4bd725ab616f343162339d0cd0359a5eb885680c950a270953416b90812866146632bcdd0cc40cc705af81a440d200541152f0b1717ac228e82b4064a97a141bd10dea86b9035d01b200d9a047542cf01438085a5c9616bc86f4437aa1ae40d7406c8037c01bc008ea8b7f4224016788f2415a0254ca10e4693a714cb79c16945ddc85d91781a12945d98bc820b5c8c5f4330a1991199e92bb4331019940cd0067a033f01ac00d6a0d4e16ad816e50c58861d05cf818f1095484a943091c4a97808bb293eac8b5e431821bd10dea86b9035d01b540df00e0f036c0bbc1171c0c0e430002ff812cc0645450f144182680bc215dd685ea09a0bc122a1c8c260308af0092fea0e2908081cc9162e92120b5c8c5f577a816e514fc0a974348a4a610cc4061d06b3863c83522b4c90cc4041c03488a9785af2a0c85bfcbb3041c206f85dbd05ae4330a19910cc40665033f01ac00d6a17a104ab2b56c0b7285c40c590e0f24370f1743c62267c545886a546a72b4c9198e066806870333c0812ae47041b810645c7c851a131f1f580e030bbe0e65288e1ccd08c7462fa16500b2a05960467011a40c6c0e76573622af80b4a2e6f173883c9d5d2a896717540b53c5d648dfe435c81b20819c2d790c6086084607a17d017ce0bfe05fd8191541ce2dfe23602e94421a81ea142ea18c44268024dc0cfc8662034101a1809602e7c45f781315098c8a37020c845c94470f3f84b384194086a07a850ba813405cf88bef173fa19880cd80cde034101a18086404b0026322639126c0a370228845c866b019f81a5cb9e216bc8c0e45c708384e0cc16b92f4204d002dca25590b8a0b86381f2d894fb9110382ec82ef85b123c9e0fd08568144a810250b5c853c1728883583da2a12d0348a349d1e4e866206670a6900d3006a40673042150ac08561429b010640b72845c42e7125782ec82ef854588f274352aa690198e0c0f434c82fbc2b041a910d4c86620332819c00cec2ce358b70fde0e23aa2c96ff2e3b84f7aa3c86ff2d588463ab5bc5c542e2b42790b8c113ee215643da81d200e34b6c6118e874503cb038b85b661e365c4eb8a612ceb7e21e2ead49203911aa14d20b6245a7c04384607ab7e00850042e05f781e811d1c07a1038c03cf913de0b161516215a00d4886a54353235390cc40cc70332819a00ce00699033b0333c59c617211515a11710a78044d0563a1e690b42209f3ead0b5e4318217b41e5c87b644fba9ab8463ab7a1084c084e071721c980e3489f714d5a2f780bb805da151627d300d4890ad12ef2dd216d121d151d5c874844fb846a85b12043843a9227bc162c2a2c4214015a0547886a442a482a380cc410de06972bb482d72317d0bd40bd605eb817b00b60079643daa27dc23542d89021c23f5913de0b160214010b80ad02dba156e22a385a70907c0ac5053c02b121a610cc4067a03420b5444bbc13e00f1caa2c458b01a910d4c8d4e4331019940cd00670033b0333c59c61721022e28281672c231d5aa609ef02ee0a8b1162c06a44353235390cc406650334019c00cf40684033b03418199e2d8c024a0713d0852868617bc11b00c1109ef5b111f7258cd08c742ee0176854588b16035221a991a9cad324331019940cd00684033b03418199e04094226822583e98215602372a6ad08520bde389f08c7462fa16500b2c07f003f883c9d1ecc89f714d5a46a854588bde021c21a9108500662069701575151e157224c4317e1e4e92351dad0bef181f05ae462fa2db818deb49e545890a22e4305ae42e0849485af218c10d808d87435c81af16a0c2d790c6086c046c3a47500d7206bc078ba1be01c1e0702250511aa08d20b14821c4267c213890c412ed0cf60342812504bbc28b9695c34dd5a601a720d4886a64331019940ce006761671845c880f852e82b4815482ad417c4325416b918be8b6f030481828182c0c17031c018e41cac072c075f01e280fa007e007f701ff80b62063407ff23fd91cfe86600245026b815bc2d0507e72163826ea126902d6241d42d6c1088204cb4041dbe923505df0798822a827bc59c2856803f6a2ef8591e1e6259e08676433281990177c2c7403cc2117109f21c3b1eff0bbe03cc213e413ee0f7f47b7a231d59c6045d422e221fc112e11ba245e239b118f04fe412b0bbe03cc2b1d059680f6f44fb8a6ad17bc2cbb1662219c10ce28ce743310331c0cd00682067b01a141acc04940315228f8234811aa021c210a058a41c4f1e8f045c565d01025089a0f7f48d2046a80870a09f3cf3172148d2046a80870842816290b15c7a3cb27c593497214330a33190cc40cc7034481ac058c08d1703152283c0a3809bf422b013a81efe84f9104f82c5d186cb1c41efe84f908bf0493c819c117158ee866203580b1810c548967028e01480591a2adc508002c5c81b4113422e616f3162da10700832083707bfa19d509f20cc714d2034380d320d470607a2d1c17de0ac704c781fb50c001eb60cc20674162d84098463a1214090cb18e0ce08ce74331019a00cc20d1606b3010250c54844d028e04ea94d20303d17fc482e0a42046e5086a952833d01a240d60092714e1862a8463a5bcc08ba887f08dd06615628a1988147c06b052a5042c08eb06614332219880cca067a0342034180928713e57442c43562003c991e4e2a2c581f0fde03f52a8b160fca8b05842ac3b47238b05073b4819848bc12bb55e5885585868ac1b0e4508c7560a039780e620e6e039c039dc0e7c0740039d21cd5249e2be7423aa11d808dc844202428120045b43f9c0fd8a066122f04aed5796214f15f3ab0590a6c288d0a95200d424a297f833002b78581c87f603f7281995fbc1001102e2bc616000b02040ccafe6118e8c5f42ca016540b2c078007d7081dc3f442d790c6085bc02de817b4190e1f7053572bf443ea291782576abcb57df245e095daaf2c57dc877e42172be788d504964087095e402170af9c0fd2ae9e118e85ae50a787d5457b88464028508195389e951a42e204948463a317d0884046e4242822d909042bd042a3029dc3c7a86310c4505ae42a522b1d0a6c05ce0b730c5f4cb4818f1401a8c272a3504f915e081ee40f7807be576d08c7462fa8199164e059402ca816581f1e08ce02348ae383f44ae34574e10e2534829ab4607a2f7817de042e02af22b1d0b3205a105aba1bd123501bda162e230d437a21ae40d9040ba0850042915160231d18beab854593816500b2a0596072381d541f1e0fde47f3a11a41ceca12f03f42198040f886c046c321ae41aee06c806f7011d50b3c75be118e846e42428adb80e648795471781e640e8c0f2e0797a3c7c0f282131079321980494ea066122f07d5455d48536058ba2fa9253a819848bc061c15af01fb80fd4a13607eb81ce90efc07d403f623ddd087084f923a905ae462fa853c3eaa2aea45af817000a6c062242a52327c0c62151a428b019480a74059c060f8309c0ab4844210ab02afc116c844a158b8ac79567e872d07ffaaca03a04acb81cbc0731073701ce01cee073e073f21cd51cce86600250828b83ffa84f04881a714437041001109e2b2803ae03c3c0fbcac9e0cc0ac7e56429010433003fe8419420d41efd2b1f106529a1856f2b1687fb81c941d5e0f0603ec81cf14192a682133e793e087086c04360a1b091b0c8d87435c81ae81aec0d77035e01b200de406f80707836f81b4c06e806f701c0847d8109a15758abec1fee0f0603ec9192820022d790c60a98e0f31811d555dc11924322a1234123c0eee450f84e285af218c10c1ca62653163abe118e85ae5006a16e5196e0a7702e7018b10a94861202aa811080ac08482116d05ae462faa8f0556a8bd605eb818e818ec0e4f03fe23fec0ff0873d47eb21e850cc00ade04d7015a0558c2a43144787968463a10a4081286614663219910cc40cc70332819c00d32067602372121408b8848202400ac68463a16b918beaa6b4304818e00c72072c075f01e280fa007e007f701ff80b620b67031903ff91fec8e7f43f6a3d1d0cc00ade04d7015a0535e85d905df0a26d544e84290204a1985198c86644667a1988198e06650334019c00d0806b0033b034181a9c2952423721470147c052002908117108940897024003dfd09f229c254d202f78181e8bef0f27812c40f5a84b94250817f8145c091f0256a47fd410ca91d159e0568039101fb80fd487c503f403cf90e7487ec44d701980548c2a5a15218a23944dc16b90ab00aaf0204a1985198c8664495da1988198e0665034881ac01adc0690035a82a5d48d40b9e0a832a454832aa2c88328a7f952141295515ca8f4513805ae42a6aa280a5dca2583f44231d0b5c843a043b01d600eba0752445ba15a00ce08ce64331033380d480d270c91a43582d74a89c1e8e07a1144b8f3e82d72317d531085ea05ef017c40be029f1448f816b918beaa00460b0305c1ffc8ff6473fa198015bc29af42ec8182153568700427c835d81efe8da60204a12b90cc28cc6424d01988198e06b0068b8a5490a3813a653f429fd544b07c582d721025537e428e159e0568039101fb80fd487e9075303f5c0f8aa79a523c29d64567815a00e4407ee03f521fa41d4c0fd703f681fa00e74877e03ea01fb10cc029de0fb7a9ab827c83ddd081285ae4667a811d0cd005da23c705ae462fa10250cc28ccf4331019a00d1206b006a70a6ed538489f714df816e50c140c1714a923dbd147c26fa0b5ca9be02dca17694d943ff91fec866053730e7f144a873a82d72a6c90bb205da02dca3ff915bca6ae535e289503f4200d82d72317d0c140c164baf0608438021c091aec06bc06d30361c8b6c7f7c6ff41c4115bc1caa1ffea6620f5487bd4250828b809e08dbf435c81b444af41f380fe80ffa03d623df9145c7ff608008b5e424681238256c100116bc8a6753130400421f02c5c2c2ca5383c8a05ae462faa5ad0bd81e3e04bba147425d42858e27c2b3c0ad0072203f701fa90f8c07e9075303f5c0e74877e03ea01fb11eee8660058b8a204234811d60a40315e0b5c84094330a1991199e86620332819a00cda067003420353c0d600d06035a83538389e8a3e12dda14d452a4288602dca17685108917a0b5c8c5f4305030583154231d0b5ca921423302338090c292814a2a16c1493416b9528485b1524d08c742d7210250cc28cc643322333d0cc40cc70332819a00ce006b006b70a4951abe06b506a7011750bb805c4023c04aed40cc151a1235062282d722d7c2e240670033d0117510fe12525188291c43e503e78512e1f160b5c8c5f5486a2f5c0c740c6607eb215a02cdc8662069701a84156e855c429a859c9442016b918bea8da430481828182c072c075f01e280fa007e007f701ff81ffc8ff6473fa198015bc25d742ec85c48118e8670034201ac00c54851c051f014800a420976422e21025198c86644663819940cec0d060237212c5090008970f27a3dfd17de0b17027c8303d51024186118e85ae4204a19850cc88ccf4331019940cd0066d033801ac00cec06b506a7011b90b72848502ee0249808baa45e088505ae45b302d9c16be289703e281fa0513805da1450210250b5c8c5f4330a1991199e92bb4331019940cd0061d05cf019b40ce0067a0358035b80d6a0d4e054ba91780c78855612dd832dc4092192a0b5c840942a622e7895dc5c48348c3c990e8a079603cc015a0081285ae4667a64a90cd005da02ee11e385df01345395c2afc55bc5bcd090a089603382241d0cc419e20bb80c260b8d07e842b41e4c90c40b5e8a7d218c10de886f546f7237bd0d7206ba06bb81af01afc0d9f036e036fc0df00e0f036681bc01bf6070c038081ba450ca850e0297228bc0c8a8b3e29f10b5e5422a229c50b085ba14190a16d143e052e4517086e83182191517f4869e16bc863045bfaa0fc0c8aa1a75186032bc0c4a0bff026c814b909dc847a023e8251d0a720aef4881952b85af2a0e016fea83f11860136541ec2cf8143e85be0c60864550d3a32bc0c4a277a0c4c283004efa136546188b3e505b05a505fd9c1985af21750175c303e0a18230c444795418318216b10b5a85a6211708c754018a03408dc96f347690b5e431821b200daa0db6036e036fc0df00e0f023aa12c8099c84ed45bfa2ffc09b2864542860186417cc86160b5c8674433b219880cca067e033201a99141410e10b1c4112118e85ae462fa119008ec042902850121808b8845d4225021f810fe0478022009dcd4f26867e467f233fd0cc40cc70332819840ce80682034301a900d520d670342835bc0d1a04095050010604bfa0837020c89e7409788976448f81244096285b94261017e8131e85cd02e8a14440a380515030e018f10c948c1f13d809f05213487be43db237f909f006b94f3f27a807bb21ec509f0279f4dc581ae40a5c8dfa06ff0838141e085a60300a11d50dfc86ba0d930400421e81d290e9284f813cfa271d0d721b7a0b1c1564482fa16980d720475437a037f8274416b61b3e0dbf41e305ae462fa17c40be0063c42dca17e00ba286500653852282d72317d09549c22041b810250cc28cc643322199941fc0662066381994199c0684066f819f40d400d06035a81a7408a284a0425882b7c14fe0b9f04bb215e90be205a20c7927700255220dd1da419f919fc8cff43310331c0cca0695068f034bc1a6c055202b4815710be09cee118e8abe13a4219f919fc8cff43310331c0cca0661033a01a540d0a0d1e0697834d80812855202b485bcc08dc8429028509ced0be00491097908c742d7212a9389222a20204a24f8106e16f302dca11710d4c8486246308c742148121808ba84780220029b855b416b90ce08ce64331033380cc206a40340228282c7171d8463a16b94be88abe1387a2038101e043a043b011a811ac075803ae822dd0ce08ce64673a1988199c0668035201a001a4e0d660255271240b728b9f498108c742d729ab914bc0a5f0298016e00f8207d503ed03ef8100e05b202da02a5d0d22869246932349d0d288662066381994199c0668033a019f00d04068606ab8359c0cdc0685069781ab80d1a0ce6035901a04095489564c4689b5d096a04b6025a012c50aba8986136d811b9090c966618be848502912323894dc231d4d9426b54214825b808dc8485135f8117117ee0480044b8120535b4231d18be85f104b7818f14d7e046e42430117508800c2e2a3508c7462fa12140a2c045c42912225c0900065104c704a084bb215750a3c0a3e12dda11750ae418b2118e85ae530589a31122c048c03bc83bf8100c05b504ab219f919fc86804340a1988198e0cce0334019d01a3e0685067301a504d1c046e50bb815040a988a97455702abc25d410a40a1412e24c522687462fa31dc0fe092b2118e8c5f5332a14040f940466023408e9c46e4a66f054ba14d80a6a0aae0557898c94a6a06620255219840ce806a40204a24f8820499b009549c494c49067e467f21988198e20f54342817c083d416b918bea4ac42f5016c018cc26575312012a90cfc86620330819d04bfa10264c6486620330819d00812a63e4338a339919ce8cc70667019a00d0a06ae03400349c1acc188d02a622a5d155e053504bb230b8147c18b2118e96f30237210a40a14048604bb211710d0a88370663833f8255419b40ce00684034881531152e8aaf029a896ec4bb4231d0b5c8c5f4503017b12564231d0b5c8c5f42e80107420ca040942dca40e80cc28cc64332217a80bd806620663819940ce006840348019d80a82a1770237210a51b9c16b918be8b6f0305030581cfea602433101ac062b419840812a5f50c62010d43d6c231d0838041d025521a01199c0ce60b79a5da888d868082d72317d4bac8b6e05b781828182c0638031c81d740fda85680463a97600a9886914693a1a510cc40cce0334019840ce80ce6034088e78204c11b9090c11720a78182f18ad05ae52ad096c84b6e867e467f21a010d0286620663833380cd00661033701a1419cc069412dc215a044fe854d448b012300a6a25bb025ca156425c41478141e050a4983077d4ad705ae425526234389209174b2708c742d72297814be053003e081f541f4e8a9742b401a450d248d2743310331c199c0674034c034bc19cc25980237210a4090c0ab6423c045d8463a121408b884800241056182d72317d4ad685681141a7fa40bd40bd605eb817b00c740c6612b921074081286614332219880cca066d033801a100d2206a1033b015350a6a2575421488e68821495a112ec850a0b39054c4348a19880cc206980204a10682b141f141fac07e8458d05ae462fa1740083a04094832819850b72866202f502f5c1fac8d2e02b4055c8463a16b9101c080f021d021d80eb00752445ba15a00ce08ce64331033380d4806800693812a93892054c42e805b98463a92b1084c084e02360387d0e280e3e0394a100408ca08cf1256a1090497694ae14ec153219fc86804663833380cdc06850673025d90a3c0a0f498305ae526c8943d0d4886a5435321988198e06650336819c00cfc069103580337c0d2006b5025526234494e8b9f1288022dd08848535054ba6e282a6c273c228c16b90b72a4ef1281a1a450d28866203340359c0d0224a745cf84aa82d729301173e062005cf012a945460a97433f233f90d00853503310331c199c0cde03370339808a20442116f05ae435821ac50d648d6643310331c199c0668066f019b80d000d270673812a9311a049e02e801144152e88b7429a844282d724498496e05b9429e830fc152e854c429a82ab8498086b1435923599198e0cce0334019b80d0a06800673825d9311a051e0221045d9253a315d1ace8cb70331247882f80124438929215097506a44353219880cca0684035801ad421d08a1602f889769235871291b388e9c494a92320a828b9e062fa498862bc1a910d4c9065433101994108e067e034201ab40d600d060c4687124095498c4020e812c4152e854c429a82ab8155e0976451f02858fef49191164e075507c7839d90fd08b1702d2890dc2d6416940b5886f446f721ae41aee06f8070781c051dd411380a7c2bda0b5c867e035681ac0311a1c490255216e50ba00b9f054ba31590a6a30ba163e597a42b090e842f8028580c200cb70c9524314212042a50cc286620358245782d72317d25769244031e219400c3a8b62162e040051d9090f146a8040c11d988ef0489aa0664897073a4b2f07ec881ba1bd10dec8dee435c835d81aee06c806c70361808ea9033022201cd5114c11821dae076e072fa1d08461a86f446f721ae41aee06c806c31033921622c682d722a5d2478053d41ed23b9433f21a010cc40cce0330819d01a2c0ce60204a2c5c118e85ae51f2a8a102de6046e423b0121808b8845d42250107010fc087f054ba14d00a6c05b942e688f9808008b5e42d2816b10de886f546f7237bd0d7206ba06bb81af00d9006f2037c0383c0de00701037488fa447d823f542990299c2c2411d508008b5e421f03ad80eb88aee45bfa2e3c90dc3d7d2bc884f80f7306304597016602bac103020041001476405a502d621bd11bdc86b906bb81b200de40d8611ec010311e4c100116bc8532053381ce10ed08b0742c228eb5086a061c0225012741e9c851213ad23b311e283b5c2066397e4778103310d108a8c0e6a87344453013e8088a85aa0fe8965e1cef10ea243705ae4e24812a90b72893e11510409919b0e5e877b03e180f9c8e6e4b2f0ece820022d790a640a6703dd222982c2416b90d2286944331019a00cc206a40340842a5141412a9106e045c4242a38d8221171b8463a8e310cfc86804331033380cc2067406730102542ee11734243046e8463a16b9389204aa42dca24f80a7a0b9f0bd081025152e86614332214d4155c0aaf033101994414c8684033b03418089804b10237214284bb416b90848054d42a6214d841ea8662033f012a90ba0041d214905681141a10902152866146632333d0cc40cc7033401a440d4206b006af83538162e040051aa010311a9c103420048d3d1fce8e764b1b8ed6919f839781cdc0e7710a48397d40cc07354453011890d8a8d8e435c835d80d9006f645b52336119da1fd12c6e3b5e467207ce466f16370767015e119a41d712c6e1d0a3d58232c076f281981efc88a6027d047cc8ccc58dc0edc2066095da8b80461a86f4437aa37b90d7206ba06bb81b200de00dfb06c301c04087085ae45af28be908ea8534029b0167808f205b94577a173442da144216ff10780b590630437a21bd51bdc8def435c81ae81aee06bc03640383c1bf607010374811d50c8aa1a7428610eb82d72317d0a948a7702dca18890be00c9f031888b950de88dee435c835dc0d900d86023aa10e108ec042802ce1f4f8318216b10b5a859d1143907582d7214d40a948a7702dca1244ee2416b50b3c11d60b728c260c5907a04733289cc7a348a5c458c079d077381c640f408e6647a321e901e7c848a04d70198113b4134445060722075301df80fa807ee03f481f180fd48fd7039d21fb1091409ae033008a194520a284031828a8c0f64850c0286886a50d908d97435c81af01bf40dfe070b0869d0c8a8cae41c1226218bf05ae4330a333d257686620334019f81a9c1c49025522e7c2dcc8a4d09a22283109b07ea83d02399915bc3d1a0ed4a1a2440d05ac42d6a16980c60859e02ce886a531f619160800884f44fd20dd384521b60b5d1c4902552426c2dcc5cc4204c89c80f3a0ee703d0239991e8c87a4079f215a03254219e10eb8ec682688893144a2226742b40868044c0a04403b0a895c09f83bba18bea1a350d1013e00f6497044318a19682b40868040882149512b88960434c84f80ec904fa44ab14eb42f819ee90d101ef51efc87c043af07d450d0086880ed084fa0f75222f110ea3a7c1f0c07d447d781f650ad021a010d1081100ed087ba47a722c7c114c0a2e029721b991b9e86e9435c835d80d7806c806c7037bc08ea919f08c3040045af21238123c077e42b4086804344204403b0a1de10eea88a60517014b909da86e6435c8dbf90ff088600e748e6742b4204490fe088140fd207c603f523d3d41fc0b170204a106010dc8d7e46bfa1ae40d7406c0037a01b24822c2c7cb1a415a0434020440763a1eb80f54a1d70f5921f650f523abd0eb88ebf07532868043ae1d0a0e78873a50d00397d434407354517022980a5c8dcf46bb03638f72487002bc8052e4266828b84346856810d008699439c21d610ee886887bf418c1434e863e03230875c29901ef6163e58de0c60870148d8235dc165c0b2f07efa37b85abc10011bf48dfb435c81ae80d9006c10363010e1104c08560463211d5163e3f7e0b5c86e6437421ae41aee06c806c3010e110ac21a942b4064a8081297314348a1a510cc40668035201a04389204aa449f05b983f481f1823ac42690d2c86883b2c2d79154e429e1eeea1673845171a08dd05680c9508439254c84850693a1025199c08960673045c82d7262352e08867e434025595196c066206670309c0d4806b202dca187462bc30390ba41822143e14ba0a5c86e646e721ae40d7406c80386011d5167c327a0cec9a5e033a219880cfc6572090a044c08b90670467321988199c06610340195c85f30833430442d790c608aa721a905ac48c784618cf82317d0cfc86804331033380d480d670359070780c788c3e252104fa04ff013f009fa52e6417e16ba0d4816e609f209f71ebd0c5f50a7880b9196e0c8f0c5905ae462fa17c00be2202050099298862fa397d09f404fc039aa1cd129a490a94330a811d265a86620318832dc0c24203d0284814d826247dba42660e7e42b5073a856f02b583f641cc915bc3cbe1fce8ade1ced04240c9504a990d228d27434a21988199c0668033601a601aae0ce60340865704104043102b0a2b1914ee17f20ad021124330a4cb5408e866203081f6590640c5f82b41f55887505c80607c15a105cc483033a4339d38b68668065b030f81acc315e0cf4067e024a84a9873f21cc93eac86f450760dee82d721985199e86620334019f81a9c17a10e2485b982d7219840d4812dd0813094709e10b5e4607a3039171c7d720d720d77037c0383c0e02494225081c260cc40cb7030912459033843888f10a97835c81bd0fab4109033e0867e434021988199c0661033a03398e2147b4538d61aca1c1e8709435c835d80da206fa22f10b1f1dbd0b5e45c782e3864f47964feec7964fa3c83190c6282ee334073320b5c8a760893043f9251085360667a4aed0cd00c3f23c71c8c3da306b9342908c74212013d8325412a64348a1a491a4e869443310331c199c0668033a033d81a5e0ce6034088274237433190ccc8cc7066701a800d3a70de13cc70f60de8917c0ded0486022e2117510fe0478047701025106e82260bcc11d908b7a1ae40df0119246d32369d1aec0d770380038388fec16b9095484a94268812550a6c0b860abd053c02b0a1068083204aa451f845c821c210b80850056148210ab68f68a1985198c992a43310331c08480d2e034c83c9d235404384217010a00ac28546156d1f581b0d1c1e408f08c742d72317d3da28661466321991257686620663819940cf4068406b70357c0cec0d06035a8188908dc863c45af8142808520b37065b81929389e861209292042254b0c5f43322731495dc64a8ff6c4180362c317d187c14c8431e2697c854c16b918be8bdf0647832dc0c5886b0435921988199c066103520349c215217a20b7305ae462fa80810d2286924693a1988198e0cce06b3835580d64063c500a05f2900ea14f0108c15320b5c8c5f4c17810250cc88665035a880350c7885c22a350691433101a901ace05b9430e863c82d72317d081290650e48a19910b728665030e9cc38362a36390d720d76037c01c002206181a0c6084a104af21b451b4c86b906bb01b701b7e0e0f06e7813b50c8a852e428684d982510b7f88f112a6838121af01b0e40720d488d4e4331019a00d220ccf0204a4a680a781e800ec511a80e010c2e0c590ffe039483adc1e1c07cd03e701f741fce07f407fd01fe93eec856d056b079750fd89f990fcaa2918189e040045af218c1154e1f7c435c835f80d9006d506db01b701b7e06e5037c0383c08ea8b7f42e902e980ba804ac4369236990d740d76036681b601bf6070c06e787b8c12cc086e443781060107c097e02fb07e6d13be8a2f026ca42380c8a847e42708c9e87bf2279ce6144041197e0e0f435c9f7c862782d793ef886b9036401be008ea8b7f423b017340ba804ac46d32369d1aec0d7706e78363c0a5c850c023d071b01edc8ede427a9d9085af21b441bee04ac42ea0bcf883006d18fb90799d0a880c4f3d4b06f8481011968fb107adc881c317d0c5886b04358a1988198e0d6706b78192831e432dc922c3f7d15bc7afa0c60864403fca2b780cc011b0213506304553819345f742b5c8cb435dc1bdc0b170b590a7608930755d0a988c3f095d97218887a15790a78791a0b5c85b9424a21a910cc419ea3e808724472701ca50bcc0bce056f1ea585af279e10a881ed8456787c010df086f9437d21ae40d740d76035e81b140da20daf06e381b981bee0d7f06db81b280dac07090256240400ba815e40f9023f7d15bc1fd23cbc1002189e0bcf456f02b5c180c0c0703fc01fe41fec0eae03c101f200fb00fde03f5211d510ac0400431825c90107e086e42508265c0f7a852e44f381430143e07b44322a327ce44c100116bc9dc20ee422b5815bc07ce07fd02dfd0ba405d4025621b450da48da6435c81ae81aec0d7e036401b541b6c0e0f036681b601b9e10100f719c7e858f8462823aa21583dba850e0297213284bf412c8099c8a46028c04238b92c7b3c0ff207fa43e483f7c3b9091d4232d1721094c8409831827af83d72864407fd2198021348dfe4380a1c090d720d77035e01b201bdc0d870f3c843883fa277090cc006f8493b9e6385af27a2d0df086fa435c835d80d8006e6036501c24087090100af2102e837c21be90d720d76037a01c242020412e16bc9e98435c81b200df01dc205bfa440c0ba807ce0256240cd229a369a16bc86c0036881b980de80df7025621750179e866008d2057903cc640ce16fe910302ea01f38095886d146d321ae41aec06c8036110338b90854c834c035180d520ac742e8a30fc5a3c2c5c8224796d3cba1e600f33a1be10df486b906bb01b000dcc06f4036501c24087090100af20798c81742d7916fe910302f107e6831822cb8165e2d5e1ff48bce0fcb083f10dd0ade02b687e683fd22f387e3c100116bc8630448f8255c3ba885ed0f1d2301c23a840b20cfa0d0e049f898f8463a317d0b2805960753815712e2434ba118e8c5f4280828181d2c0f3644bba5c48342434b80d42059c0abd0ffe039483adc1e1c07cd03e701f741fce07f403fe01fe93bdc1e0a03f3278003c2a07ec4553877dc16bc8aa7036401be016fe85cd049783db909ea1e18076f272f90d8c86ba06fd9df587b7211d508ec7642154e0ad60f05a1ae40d901033449701b050bec86ba1bf70aa73c070b5e4553815b40bc40b7f437c21ae40d800dfa0eec043885af22c3c3be807e642b68178816fe86f8493b904b835c837e8125c17da162c1dd7076f2474915ac086f3bd10aa70808232f81c1e85f5435c8dfa85af211d53a8886c54363236390d7206ba06bb035f80daa0db6037c01b341b9e14f23b3904be0bed06c8435c81b14e5dc75910d720d7e036401b541b6c06ee06ef01be01c1e10100ee301fe422061fea125e77020d9a11fa0b5c9d200b730fe6088187f485af22a9c3adc110305bfa3ff80e520eb7078701f340f9c07dd07f381fd00ff80f6e42e6817880ba40ba7055301f9909ea1d97458b072ed1dbc86c646c7247490d740d76056b01b341b9e086f023aa75cd0b3c04440523047e823aa11d83b0a0ede4ec801fb115ac74860b5c8c5f42b407400305e106502dca309c0c588cb6065b9a6188e922b5810de1cbe4363236390d740d7603668373c3ae68a46020021028082a086e423f21460847410010a5c850e02591c7f858b85ad820022d790c6085ee07fd22b78181c8702435e0361c81641b000d8a06cc06d781b980de80df706ff075591ff487f9433002b7884d4719ce8e472e01ffc0729075b83c380f9a07ce03ee83f9c0fe807fc03fd273d908ec1d4103f3274d9161e0b160e4d0ede844388c685af215b40bc4043845bfa11f00df48d760384840400b1c16b60a8874be104e10020c6089c6464f01369145e1916189e0bcf42e68748d09ea09e704f783db91efc8ede44438229845fc7458397c3b7a0b4a2b3a24880c26062fa4578a8dc16b9224c11ef4204a14d8851c2c5c2c3410010b5c892f04970209c1edc8f46421c22b3c15ac07ec4e80010250cc28ccf4331019a01a9e0d4e02dca14d8184e455a0a78084602a621a451a4e86620667019d019cc16f32123040045af218c108ea86c94365236591b2e86ba06bb035dc0d780d7f06db81be81b5c0e1605bfa17880ba407e64e5d872f81dbc89ef0c80024b8104e04b2021c22b3c15ac07ec4437213390a300a2e0322a3df90c8c1cc9429e0724139188c3e25310c5f4204a72450cc88c3e033281ad431e4317d0a328f7e464f9c36858f99f2820a82c7c46342c3c162c19e01dbd06304881a1be50df486ba06bb035fc1b6e06ca036b01c24202015e40e52811d5165c0b2f07efa2b785abc11c0393e850e0e45a14b90994259a09640856021c22b5c180c72660888231a080086304c80021b9099c8415052301460cfec4aec204c15310a949721429b132d8e158c5f821604c0821005d8820021e810a2084b2047b811e838d8076c4e3ea255c099c040a10dd04004256220fc10dc84a10417a1ef50a681c5b0e3527199184e05f0049305c850b8c92e50cc3058d118d0cce1a4f1c5b099685c84e33429d88c74231d32541c3d0204a14f0089a054c422e21a45090a066224d90c5f43382339d0cc4066803520359c1acc7092199c339a387a404e0d741be6125e257e0978897744cf84b18255212a509a2125609a2049112ad06a44e1d2198833841ed109e870b2118e84240e1e811b9112e5bca090c045c422684098c152121810fe117615be2bde0812866143322333d0cc40665033401ac00d6a0d4e384919910f6906914693a1988199c06a406b381ac8383c18f231801ed209a2095642552124496e416b9196e0c5743162188087742d79154e06ee06ef01be0154c0ace45438b7f86bb8361821c410a82aec2178113e6b020b5c8b5e456782b5c180e07ea4df321ae40df00e0f05bfa66600b9a1bef0204a14f0093a04a94249016e50d4a86a64663819940cd406760809a2178113e107a0cc286644667a19880cca066806a781ad41a9c65820d7a06c5036601b840e0a1bc1062fa10250cc286644331019941adc0676035a8404d0c7885090de3a27f80ed8889702240311808fc862d42cc8307c2d5e9bae429b12dc84ffa2218196e0612023f2166432541274085c1bb604ffa221808fc846042cc8112835809b99373f09fe03b62113408900c46023f26e7d15ce18b618be8670033f035b8095484a9451f81480146c051d022d21928136e063c4a8804e8821706b01105e8662048f819f8254c19880a685abe09a009360289012a90cfc8662033a01a080d0c10134258010c026244180373415a02a0c6a78162c058a03b6213e80f7a885705af26af0367c1b51435c81b541bec1b69436c21ae80d820dff021c2181915ae0bef05ff82fe80fd487aa45bfa1340126c05c00d9f84aa820022d79098084c144b322ffc0c0c8dff438021ae81aec06f007038363809920446024c820b808c08b7f461b8189015dc8aff0bb10b5e4360036bc1bfc04384260a181915ae091f05f782ffc17f407ea43d522dfd09a005c004ab24440a78c2d79364c8ba605bfa17240b900b8f0260a1b610db286da435d035d81aee06c603788379c3652844402302160057742a9c0b40044615df040045af22a9c362c105f435c836bc1bbe0de60703013050b4005c90417030dc082a2bbe08008b5e423b05bc508880acf056b830180fd49ad4435c835f80daa070e032ca168435d686d8436ca1b690d740d7606bb81b180df806be06cf0118108fc842e041f0166410dc84c20d77a17340bd085c9029c882f82d72536834da99a7281705ae45af2130109828966448f8172409840b7f42e6810b829b41a5d4cd3819880b72866d033f01a24184e044104ab2147427041b141b5e04604260a10b80894091f0d60219880cda067e034481ac0088209564254a4ee10a3a09ce031409be8330819a40812853c21d3040045af21be10df286fa435c81ae81aec06c506d78377c1bee0dfe0703038780dac04c04260a259917fe06064969a17240888082e061b817a108c08aee431217058200227f813ec076c43dea311834a286b90366036bc1bfc07050d2ba1be50df486ba06bb038780d9406d6042b8130109828966448f8130817fe0659460721684169e0acf03f5211d5082a0476023f21664085c1a6d453b812780952867e4331019840cd204094226841e82d72317d29b419a702dca69750cc4067e0b57a12a517be049d031e210250d6a86650cc90661034c0355c081285fc029e0ac785af243a80c0c862d45fd030bc5bfc1b540df00df60387043a810ae1a4646bb01b640e001a2609810b5e4383018b5185e0b7f42e682fe80c0c865946ffa1684169e06ba03f521b600ad004c044b321308085c04c90a6d017610a745c4634249a16423b01438d1241b641b9e04c04d0b852e830322ffc4b342c580ed896f1422202b5c118c86c546c721ae41aec0d7e06e78640084f414604b3466a120c006c533c104c233b90630458b01db13410105f435c81b1433e419f842fa19de8318210b00a1c0444046321b150d8c86b9035d0383c0d9a047e459f8645836c21ae80d8c231a0c608daf0cfa22878cef41305236811d608008415118d04d0049b04aa82d72283c09a204900c46a53ad25b2868142ac819a0334e069402dca29dc817c1118463418802dcc19152374385a17bc14eb03d02675d091066a217ce05f40969816b916bc8630455382dfd0b9a05fe0217010d408ea87ea436421b251b2e8568035c81ae80d7806c503730377c1bcc0e0606db838781c2c05a00322a6660193e05180cd4814b9097a04ce424d02ebc095286594249016840b7294da334f199f058b076c8352235390cc4066803488333c205e853c081309fe061b81890088c0659423022bf82bb419f919fc8662066381a901ace06a8327f18c003b62122032048acf056b815b80fd48fc74c84062340f40992a0c4da1a450d248d2743310331c199c06a406b381aa00d641954042b8659c32e88528323f195e450f0317d0c60847546cba1af01c2c0645464f818f1196e06120c59047543652365d1aec06bc037d03858c9fc1be01c1e64fe32b690601b5f18c4081304c1448f8255909a007aa483001b98c97c10b00a1c191f0a7c81ef509f408a60ca5a1ae4ca4c1b14110c22fe1afc0409420c021b9110c0a2e045fa14b91b1c8d761b9f05ae45af2317d0c608bde05f3817d016fe864542e68327c0b72863c4249014d80c2a171a098084ca0297253e409f41ef60b5c86614667a19880cd0069106a7015350a988536053b85b9829282958202086040707a1c210e12870a435c81ae81aec0d770a7c836bc0dc006dd06d701ef5098084d904b321324114c13b60cfc86814331019a00cc20694313718f90c6d98ff82050400882fa1ae40d80101c2e650e16435e0d978c6d816b918be905f435c81b0008708428080e01e81141e04d10248062350cfc8cfe496ca1988198e0937034301a901ace06850c68212f10be205f0031e217e42dcc11d8233886b90707840400b1a5bc61c1e1010042b0303d25f810e218be905f435c81b000870842e021404b650978898f42f88145431e413408ed41be10d7206c0203905ae4c010622d0a10087f0243011750ce08671467321988198e0cce03308343c0d48068a03400349c311a07a04c4d86259081292d30bdb016e50b9a17a1049f01ea909528600048f8606c0fd497311f8f0acf056b815b80fd492a61f8f040942d724b4c30a605b94249012a509bc849d09b104d10248095682d725cf02f34171003d0260a8305c18464c40016e525a6614e0b5c8c5f42490255909528a3f051b01474093a041a041b8107408b886704338a19c919cc8662066381994199c0674033c0343c1ace0cd70345034bc0d440d3606938404d120e84d80215026f90c2c05c205c381854152e063c42ce02d180ad2157a16bc85cd049f02dfd09528be7048f841801b5e0dfe0607214a010ae13060b5c8b5e4c1a016e50b9a0475436421b291b2e86b906bb01af01bfc06fa070b02dfd20200be7181d049204ab21480184e062c4b8906b082d72609c0b7292d32f6d08c7435325f50832c17342f4207aa430001fa9301e893e0254a247c303817b71f8f12d305af22dfd20640be7042b841840c1085280808213051c1e86b91b5f17aa07e3a11d50d9086ca46cba1ae41aec06bc06ff01be81c2c10322f8305ae45af211d8121c173c03d0210b02f3417954b8e05f001f8e90320bed841942e2017b602dca173416fe8be70204a19850cc886620332819c00d6006760809a121408ba97dd432d05f7009528b9f18af17170c1104dd0c5908c742d725c402f6c17d102dca1a992eda86650242923085af21734127c17a105bfa12a50f548be7048f85c911b5e86d8435c81ae81c1e0dff080817208bd7a5c402f6c17460255213400f54860003f5215a0bc242d790b80049205bfa25590bfc04d00f550b5e4bcf05ea816fe85c02f3f1712033f01a442f4207aa430001fa90ad00a770a9904d0024e04aa885205ae82e682fec2e9c85680fd50acf056b815b80fd4978a1f8f1793483790108b8e010e11b0e86bc038103039181e90320bc08fc78bc205d3908128a770330a41d82a644a690d2297361a4f05ae45af22f78171c0b7f42e685d5d2e201765451f814802eda05b94613812480a6c062c42e321ac5198e1aa20d4886a64331019940ce00676022e22258809c16b92e6084aa4249020dc0b7286a44353219880cca0670033b01171090a404e0b5c974e42b401fa9086a07aa426805cc1092442920b5c84094330a333d0cc40668034883538a5e416b9127c093702dca1ea90d488600033101fa90d225cc609a204900b91a25590cfc86804331033380ce80ce62de917230f4105682535095642d7219f919fc8662066381a900d5005b94613814d82e34112023f41438260c134409205c52108c10260c6092cb05ff8645885c8b5e88ce86f88242845d824281171112c10260e0486bc06c390b284ab219f90cc459ba2e1240be0cfc86804331033380cc20674067316f58348a19880d300d5720f70afe0cb30c5f45078134409200956433f233f90cc40cc706878359c0d1404d8031e218484df41025202688960242845c831822a9c189e169342cc823d808f8047d084b048d408708795436021b050d8486b9035d035d80daa06ee06ef01be01c1e070e086081b600de00dfb070383638154c0fc7446321181148e04fa022501ef5167e064545af218c1154e16ac457f032b8169e0c0f460721fa917bc0b8e02b4030dc17dc8aee44b3814d0085c16af4331019a42cdc849d0423814f020f433581a5c042a0abd0b5e4b4b01fa92d388bef05ff82fe812cc07aa45bfa1340126c05c00a20853c521581e8216bc8c0f460721965171c062416ff0bfe056722c1832cc47e90a4c0886042b111982d7230f813ac8629424f1111862fa18c1141c0a1f0287019150f408c9f02688124012ac867e467f21a010cc40cc706670359c0cdc068a0359018f1196e06120316213810b141106187c18f20cc210260b5c869143492349d0d2886620663833380cd006a406b381aa00d64068109aa85b98b2c858dd0eb40f9703f9163e8318217642c9284740503814100e9a07cc046f858480800926142528563109f409fe297306304b1fa2cb8165e05ad4b03a13f40f288bbe09358fc68b1e85848b134100110ee043c075b011812b3418c208009622040b810010c6096120b1585899140e050403dca13e8ac6418c1165c07bc42d6a13e8b03c48d429fc1561427d13c782730586d1d3c07c203eb03ed82c2458562bca15ff0b0903d9c0f6c0f5f091a853f8271e55860c6084fc0b03816b1165e16044af22373d1aec0d8e044708c6820021bd92b1237ba2ac294fd02d6a11f0229e468208008630443b810f0087a0472047303ad80e9284fc0230a1b150d8c8d8e435c81ae81aec0e0f06df01bd80b5885ad4aaca18c10c9c0c97138d09b62bc30630450381410297418c1189e15cf45970166018fc05ad437aa37b90d740d7703780381c1b0c0701021c21001104c516e2b988e8703bd15c88ad3857182b9087cc24c314fe091a95638200221dc08780472075b0103811bc0746427e84500118c86c54363236391b1e86b9035d035d81aee0d7e037c0383c0dc80dcf06d38440c23da121b029722579132e21ba080086304252855742b0a1592443b810f008e40751475b049ec08c086c546c721ae41aec0e0f037b01c00211416b22ac6840043182281c0a0814b902972373d0dd08d7606bb836381b0c42c2080086304ab3a281c0a080506038e03a5c0e9a07cc03e8052e40a5c86e646e7a1ba10d720d7606bb835f81b6c06f806c70361808c484384225010b8107c140028031563440b84008a908c5f888205ac8ab02149823e611d608ea91f3452394b9846f853f40b5a847d2ab105a60c8b14fe039f055010b4c059e2aa1061402c5014d4a8cc18c10b5a86f4437aa37b90d7206ba06bb81be01c1e06cd037801c040c8a84440a95047e820022d790b5886f4437aa37b90d7206ba06bb81be00d9a06f0070381c040b3c0444023f254a808280aef4a218c3782e50608820022d790c6084140577a32580c300c0e4a790608833f21a010cc40cce06b381ac80c788cb60c5914ba2a1d08f602d3042391aec0d8e06eb81be8a32445402dcc345d198e1ad218be95020922018b1196c063c46b3a1ad50cc40665034f01a7097b41ac125f41ac61cfc8b1f0a7d237b91aee0d862165059e0b5b056829a50b5e42fa03279181c860845c7817485bfc16b90d4806a902dca188014ee4ece141e04d10248025590cfc8cfe43310331c0d040685025884b98268812400be2095643252464c67f416b90a6c054502dca1a95198e06990356107b8a64232dc0c24062c435821ac90cc40cce03308349c953416b918be92a5461f018800c788d67435aa19880cca06910353015350a6c16e60c424f2a0b5c863049e3a14000a0c071c074b81de80f8407c947cb81f300f9c87d003e8831fc1cdc8f1f47afa1ee5163e148a42ec82ef8176c05dd03e2216e50d4886620342052340870842802002105010ae104e079ba1821141e04d1024802f7825e41b091aec0dd72911145f4a309487853785518223051f9290486b9037a1037837c040c8206e85422749140a02d6251c808c086c546c721ae41aec0d7e06db01be00d84500a28ce86b906bf036d80df010320a008160808708550485706c28375029bc0b042a7a08c0903202c10550820c010b89e7c1f1127d6844a022f14598200251185af41001085c083e0a0001f190ad0140a02d62168415fc040045af250ed0d7206c006ef837f81c0c04384a1ea105015dc85ca05c7860885af22f9c0c1085c912ff0400461b93a785af235f81b3e0db6037c021b9280204384360a1ae80db006f00703850801e6e84d1024804f54283484a842e6829dc0cfc84a40331013390d304382080084c044bf22f9c105c0c3715dd14130204a211c0a7804aa420f24bbc33f416b90cc28ccf4331019a00cfc0d4e0254212482dcc1bd11bdc86b906bb835f81b6c06f806c3010e108504f7e157c043503d321340126c0512095901025108e04aa433f219880cd20686068b0355c083c898f44eb229f8187c2fde085c13e842d29276820024b041afc0db6037c04b400870842809e802d7910dc8857026103cdd141e04d1024804b640950849a096e213390b8005fe16ff0418043381e9909a00936028912b3830a014d42484315a27888ffa4830909a89df83ffc0ff48e7e458f92e485af218c1274c860c030703fdd27621d02276a84a9461392dc8270228f8314c12782e8c405035342c7c25888400422f011d50d9086b903600377c0870841415dd138f09cc873c837b242b82a8418c10d948d9746bb01af00df40e160819041a430442c7c9cbc1240855418c108ea86c846cba1ae40d7806f4070b1384831824af9089408be09c101e5508ea91bc036421ae40de805ac483385ad89ba2176426fc0bbe26ef0630423aa46f00d9086b9037a037f8963c3f1d08ea936308010400497201fe01fec0724075701e080f9007d807ef01ef50f68934c07e3a4b4c20640475436421ae40d8006ea021c210502a8c317d0c4005d144eb217e00a38063c43090629862fa309c092405c644ab22f7c0a40063c461f0629897e81fa90ad013314229011d50d9086c9435c81ae80d800d7f021c221b908500857026101e8109a20a0f024804b6409508956496e21520184e4bba26508536099684c4c204c16b9199e92bb4334018808f1c16b918be93130204a19850cc88ccf495da19880cca0668061f018801a9e06b506a7018f10b728612024902f7c2e3410b897ac16b918be869106a784a680a948409453b81991199e92bb4332819a0187c06b506a7018f10b7286120324812482e344a3c23ac361d0d781c0a0cc40cc7069b834f80ae02b9a093a0847029e04a69083c8691433106698268812400950849d0204a4b710cc285f002e3219886a7c11d5237806c8435c81bd00b5890680b5b0a7e0b7305ae424e81278852419f919fc8662066381a080d0a42820df48d76036504758361235d81b1c044608c1122f0cfd0b5e4607a18210bfc43b20b5885ad48350608823aa10010d9086b9036001b149374100108ea92b90d910661492412a2835c81b000d8a043842c682098230410250cc28cc6433221988198e0665033f034381a0c04a842622124025844a68204c4a6025340409462fa19850cc88662033281ac00d6a4a46196c18f2108e053c0a990c5f4348a349d0cc40cce06b381ac80c788cb618af06c8435c81b001bfc04384217010a0942c15a014ec10a90a99043525070d760df5085724590c0f4304217d017ce064545fd0b7f82fc05b98593040c90df0905e435c86f48200216b10dec8dee46bb035dc1b1c0d8602302209821c419d023742c980b5886f646f7235d81aee0dd706c30430c2a8c32d88cd418c1140e050403e8839b91e3e84fd029721b992350373e0a42315e0d948d9746bb01af00df40e160881921b836421b290d720d76036881be8220645e20cc40cb703580c578358062c865b8184431641ac10d6486620667019841a4e48da0cfc86814331019a00cc20694090a0409827e91d2858f8782858f816407e3c19940cec11ba0cc419d20d0286680d2907a043d521ef5141e04d1024801448126c04a8433f233f90cc40cc7034301a14131e907d09790b5e431821821181e8bfb05ff10ed88ff0cfe8423814f854bc19850cc88662033281ac00d6a43a20cc41ac216bc8630488181821181e8bfb05bfa2f98172e064544afa383d0d721b46198e1a1621d4060848800c0f88f9811d5216486c246bb03638110c231a0d9086b90360046d021c415a014ec152a16bc863043042303d0c9a0645428822fe817ce2dfe171e2bbe1a9c16e60d2286944331019a00cc206810204a211c126e12aa1c1e8709435c835d8234245be0d80919b235511bc08080472c0ff207fa48d2046a8819c470408ea91be4361236191aec0d7706c7037b8163e46820d9086b90360010e1163e46e21c2c919e035e0365c23ac46d008ea910948cf1010820021b210d7206c5215f0dfe438121ae40d7806c806c39033836021b090d720d76037c036988c941b2922e28d76037d11038463223d82d6c383d0d7206c02165109f20210cb70c79046246c7235d8885c1be91aec06ca20670cc71adf110304af240ac4afc437c37b427bc108c11260a9905ae466321999199e8cc70667019a00d40069d06a702b7c0b728c3f0af506c0436121ae41aec06f806d302d7912bc895f44a3012605bfc2118089c11720d9086b9036001b44205a257e0b5c9126054ba21180812866143322333d0cc40665033401ac00d6a0d4e21e705ae46b3a1ad50cc4066506a781a980b7285f00b8d0b5e44ab81750105e85c816ff0bdf0c95043846c7235d8361416b90d40912e4663817700bb406a50b731142426a826b8797c39f909ac1cca0800870046bb03638117e88770427837f90e008702435c835d80d7806c806c70361c08ea90b1117f0d3f435021988198e06b0035a043a1196e315e0b5c8c5f4348a349d0cc40cce03520359c0d6410e8431910f2862b23338359410e10d8086c1435c81ae80d9006cd023f0475861385b98331067e82af215291a5e8cc70d2506c2037b1045823aa411108f206f6486f88c6883006f485af217840bc82dfe16bc90d20c6105ae45df027b80a9486914693a1988199c06a406b381ac821d08cb7062ba18b1187e06100b73064545f30b7f8657852e88630b5e824e841e82d72317d21c4063c43050305862b432d80c3c315e17de2b1e1aec363a0b5c8698434ca1988198e06910352815290bb405dc0b730c9602e50bee886602dfd0baa0bfa031723258322c2d790c6085ca05f3018b90caa1916178c0bbf16ff10790d090438420a040085af21b200df00475481901821181e90b502a8a1541172c05d616ff0dd746bb01b0810ac10e208f210e208708826118d0d761baf06620d0904900331019f82544211c204c1ae837843039181e8b8e17dd040942dca333d0cd0353a096212e20d72383e0a5c851810dd099f131d093e08130b5e4318217b40bdc303a0e049061435e011f01b0e10e2118e87cd07f3846e831821b280e1240d6167c19160b5a86084607a1930195c19160d22869243310331c0d300d2f02b02156917de418a198e1a660bf82b1e092212e60cc41a1a0b5a906d20eb06620d23063042d3011d5167c047c0322a10e12040383e1b2e86bc070b106882d301930322c18c10b4c059d0c8b0d4e4204a19a0667c2f78607437f90d7206c808eb0400437c21be90d720d76036001b140d94043844278411110ee043c08c108c7439b039d823741c011aec0dd70aa306f8437d21ae41aec06c00365010e10b5a847c08eb0536053b8231d0b5c903a023721fc00fea16e60b5c87ca07cf05b9858f816942d641915167c11d6205c10e216bc8bc702f00b7f82b40a96842b047582002209c21c4100116bc86f804138126008708b7f46c3a2eb80d780702181f06b90d8106e846bb8361810ae10e2118e87cd03ee83f9c0812846e43322199433b4231d0f900fde08dd0630480381fe40ff48ff703e483f7c0cb8065e0c8b0630432e832f80cc00fff03e701fd01ff41916

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 15552 19647 == neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| pos 48 ||| pos 56 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| pos 48 ||| pos 56 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 15552 19647 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 8] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [16, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), ⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 2 (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩, ⟨(m.sepC 6 (by decide)), ⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [9, 12, 0] (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 42] (by decide)), ⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 3] (by decide)), ⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 27] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩, ⟨(m.upC 12 0 [8, 28] (by decide)), ⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [4, 44] (by decide)), (m.upC 12 0 [28, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [8, 4] (by decide))⟩, ⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 50] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 23] (by decide)), ⟨(m.upC 19 0 [17, 23, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.upC 22 0 [20, 18, 30] (by decide)), (m.upC 22 0 [20, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [20, 30, 6] (by decide)), ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [24, 17, 57] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 18, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [27, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [24, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.upC 31 0 [30, 29] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [30, 63] (by decide))⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [29, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [34, 48, 0] (by decide)), ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.upC 33 1 [41, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 43] (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 3] (by decide)), ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 45] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [46, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.upC 41 0 [45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 42 (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [40, 46, 34] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 58] (by decide)), ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 42 1 [40, 58, 10] (by decide)), (m.upC 42 1 [46, 34, 58] (by decide))⟩, ⟨(m.upC 42 1 [46, 34, 10] (by decide)), ⟨(m.upC 42 1 [34, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 35] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 62] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩, ⟨(m.upC 48 0 [49, 32] (by decide)), ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩, ⟨(m.upC 48 0 [52, 56] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 40] (by decide)), ⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [49, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [61, 41, 25] (by decide)), ⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 42] (by decide)), ⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩, ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 42] (by decide)), (m.upC 58 1 [59, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [62, 50, 42] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [50, 42, 26] (by decide)), ⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), (m.sepC 59 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [58, 57, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩, ⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [62, 52] (by decide))⟩, ⟨(m.upC 60 0 [62, 44] (by decide)), ⟨(m.upC 60 0 [62, 28] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩, ⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩, ⟨(m.upC 60 1 [61, 56] (by decide)), ⟨(m.upC 60 1 [61, 44] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 1 [62, 44] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 44] (by decide)), ⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 45, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 30] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.sepC 63 (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 4 (by decide)), (m.bitC 2 0 0 (by decide))⟩, ⟨(m.bitC 2 0 1 (by decide)), ⟨(m.bitC 5 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 0 0 (by decide)), (m.bitC 9 0 0 (by decide))⟩, ⟨(m.bitC 9 0 1 (by decide)), ⟨(m.bitC 10 0 0 (by decide)), (m.bitC 10 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩, ⟨(m.bitC 11 0 2 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩, ⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 17 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩, ⟨(m.bitC 19 0 0 (by decide)), ⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩, ⟨(m.bitC 20 0 0 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩, ⟨(m.bitC 33 0 0 (by decide)), ⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 34 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩, ⟨(m.bitC 39 0 0 (by decide)), ⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 42 0 1 (by decide)), (m.bitC 45 0 0 (by decide))⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 46 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩, ⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 0 1 (by decide)), (m.bitC 57 0 0 (by decide))⟩, ⟨(m.bitC 57 0 1 (by decide)), ⟨(m.bitC 58 0 0 (by decide)), (m.bitC 58 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩, ⟨(m.bitC 59 0 3 (by decide)), ⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 0 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.conC 7 (by decide)), ⟨(m.conC 8 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.conC 10 (by decide)), (m.bitC 1 1 0 (by decide))⟩, ⟨(m.bitC 1 1 2 (by decide)), ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 1 0 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩, ⟨(m.bitC 12 1 2 (by decide)), ⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩, ⟨(m.bitC 13 1 2 (by decide)), ⟨(m.bitC 13 1 3 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩, ⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 1 (by decide)), (m.bitC 21 1 2 (by decide))⟩, ⟨(m.bitC 21 1 3 (by decide)), ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 26 1 1 (by decide)), (m.bitC 27 1 0 (by decide))⟩, ⟨(m.bitC 27 1 2 (by decide)), ⟨(m.bitC 27 1 3 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 1 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 3 (by decide)), (m.bitC 35 1 4 (by decide))⟩, ⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 1 1 (by decide)), (m.bitC 41 1 2 (by decide))⟩, ⟨(m.bitC 42 1 0 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 50 1 0 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 1 1 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩, ⟨(m.bitC 55 1 4 (by decide)), ⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 1 0 (by decide)), (m.bitC 59 1 0 (by decide))⟩, ⟨(m.bitC 59 1 2 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩, ⟨(m.bitC 60 1 3 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 1 1 (by decide)), (m.bitC 61 1 3 (by decide))⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩, ⟨(m.pairC 4 0 11 0 (by decide)), ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩, ⟨(m.pairC 4 0 25 0 (by decide)), ⟨(m.pairC 4 1 25 0 (by decide)), (m.pairC 4 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩, ⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩, ⟨(m.pairC 4 1 38 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩, ⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩, ⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩, ⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩, ⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩, ⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩, ⟨(m.pairC 8 1 11 0 (by decide)), ⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩, ⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩, ⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩, ⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩, ⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩, ⟨(m.pairC 11 0 28 0 (by decide)), ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩, ⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩, ⟨(m.pairC 11 0 52 1 (by decide)), ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩, ⟨(m.pairC 16 0 25 0 (by decide)), ⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩, ⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩, ⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩, ⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 26 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩, ⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩, ⟨(m.pairC 21 0 52 1 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩, ⟨(m.pairC 22 0 28 1 (by decide)), ⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 44 1 (by decide))⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩, ⟨(m.pairC 22 0 56 1 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩, ⟨(m.pairC 25 0 52 1 (by decide)), ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩, ⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩, ⟨(m.pairC 26 0 52 1 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩, ⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩, ⟨(m.pairC 28 1 38 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩, ⟨(m.pairC 38 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩, ⟨(m.pairC 44 1 52 0 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩, ⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩, ⟨(m.pairC 47 0 55 0 (by decide)), ⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| pos 48 ||| pos 56 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b8 : f 8 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b48 : f 48 = false) (b56 : f 56 = false) (b60 : f 60 = true) (b66 : f 66 = true) (b68 : f 68 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 16, 65, 77, 96, 112, 121, 133, 136, 143, 155, 158, 193, 213, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| pos 48 ||| pos 56 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 16 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 96 ||| 2 ^ 112 ||| 2 ^ 121 ||| 2 ^ 133 ||| 2 ^ 136 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 158 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have hb3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb112 : (2 ^ 112 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb133 : (2 ^ 133 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb158 : (2 ^ 158 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      simp only [Nat.testBit_or, hb3, hb4, hb16, hb65, hb77, hb96, hb112, hb121, hb133, hb136, hb143, hb155, hb158, hb193, hb213, hb215, Bool.false_or]
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 133/2=66 by decide, show 133%2=1 by decide] at ek; simp [b66] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : assign p 48 = false := by
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : assign p 56 = false := by
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b66 : assign p 66 = true := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : assign p 68 = false := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : assign p 106 = true := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b1 b2 b8 b32 b38 b48 b56 b60 b66 b68 b71 b77 b79 b96 b106 b107
