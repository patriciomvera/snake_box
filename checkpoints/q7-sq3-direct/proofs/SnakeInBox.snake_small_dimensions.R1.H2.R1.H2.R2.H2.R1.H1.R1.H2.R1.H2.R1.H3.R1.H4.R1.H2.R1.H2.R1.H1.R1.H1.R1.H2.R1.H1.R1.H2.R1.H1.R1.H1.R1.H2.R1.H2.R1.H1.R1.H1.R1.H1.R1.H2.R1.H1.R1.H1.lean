import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (leaf 2348900355))) (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))))) (.fork (.fork (.fork (.fork (leaf 9060786307) (leaf 13087367299)) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 79790579942186610048679940)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869319544422404) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113810124955783)))))) (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 1187857) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 30238650327047)) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782145159)))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945329673) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))) (.fork (.fork (leaf 119307280507029) (leaf 88520954912905)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422878472489566344))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (leaf 154))) (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595979) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125905692565637) (leaf 126945623585576177102004386)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127548389367904913555996806) (leaf 127550160291368085293949090))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 128104447402149) (.fork (leaf 128104984289445) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (.fork (leaf 1400875) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59927477723179) (.fork (leaf 33538124849165) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351))) (.fork (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64324987412501) (leaf 64325524299813)) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (.fork (leaf 34638307680279) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (leaf 1531963))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 35738221912093)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 117111747289221) (leaf 125908377182341)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 98531217821735768159698950))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128107132035271)) (.fork (leaf 128107132035269) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 59929625469003) (.fork (leaf 59929625468997) (leaf 59929625468941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (.fork (leaf 131405666967751) (leaf 114912858267791)) (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 1744981) (leaf 64327672045589))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 122609976631447) (leaf 118211661586583)) (.fork (leaf 135804116164759) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 119311441666201) (.fork (leaf 119311307448473) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436))) (.fork (.fork (leaf 1826911) (leaf 69825498701855)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332555800609) (leaf 53332287299617)))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))))) (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 130307497681061)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 128108608430249) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)) (.fork (leaf 147498100659037338361987240) (.fork (leaf 147498100659037338227769512) (leaf 1941613)))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 62129722466349) (.fork (leaf 139104127590573) (leaf 148707174052606756505026764)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856913457) (leaf 62129722695729))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (leaf 67627683438643))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104664461525) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 113039213249465437307715638)) (.fork (leaf 140204310323415) (leaf 135805189939383))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 66528440393833)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66527500640313))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523833459) (leaf 8523833435)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (leaf 8255135803))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980598971) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 1252872095844639916863203786938)) (.fork (leaf 141304224768245) (.fork (leaf 141304224768237) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227337) (leaf 4260105))) (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4342025) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (leaf 4210975))) (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (leaf 4243773))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (leaf 4260167))) (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4211039))) (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211055) (leaf 4260207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4211071)) (.fork (leaf 4260223) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4596271)))) (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4456839)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473223) (leaf 4424077)) (.fork (leaf 4440461) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))) (.fork (.fork (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4456863) (leaf 4489631))) (.fork (.fork (leaf 4522399) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4571561) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (leaf 4407727))) (.fork (.fork (leaf 4456879) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (leaf 4456887))) (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (leaf 4407755))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911))))) (.fork (.fork (.fork (leaf 4506063) (leaf 4538831)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4506089) (leaf 4588009))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4440565)))))) (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4407803) (leaf 4440571))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4424193) (leaf 4489729)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 745483)) (.fork (leaf 1794059) (leaf 1138779))) (.fork (.fork (leaf 1794187) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 942099) (leaf 1990675))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 10201292824))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 10201489432)) (.fork (leaf 16308699160) (leaf 11274616867))) (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (leaf 745507))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 11275034664)) (.fork (leaf 14698217512) (leaf 11275231272))) (.fork (.fork (leaf 16308830248) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 12080537652) (leaf 16308928564))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 942139) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x9ef4856303b503c380f5a07ea03f701fc09fda858424bf13de90ac6076a076b83c380f5a0f5e03f503f580fdc07f003f893fb50a68058402c101ef99ba8079c42b14fafa7bd2158c0ed40f0e03d683d780fd40fd603f701fc09f8c8555278c13de90ac6076a078701eb40fd407ee03f81374516be4fd203df2158892fc1e729f1e4f7a43ce217989ef4856303b503c380f5a07ea03f701fc24a6d3de90f5a07ea03f813e109ba2847227bd2158c0ed40ed7078701eb41ebc07ea07eb01fb80fe007f102e693eb80f7c844c27d14dd0a7bd2158c0ed40f0e03d681fa80fdc07f027cb01e7108964fa142ef48f1a7bd2158c0ed40ed7078701eb41ebc07ea03f701fc00c6ad37e9ef4856303d681fa80fdc07f0031aac7a82f193de90ac6076a078701eb40fd407ee03f8018d49ceb3c469ef4856303b503c380f5a0f5e03f503f580fdc07f09e310401430033ce5082604d9026e81d781d7e0ef603be01eb80f6007b503db01ee00f724e7a27182134009a6058102c185cf11e5c86a546a72353d0d50868b068f0347c0d2206b006b701af80dc0068e035e036dc0d6c06f027a093d390897384a9cac4c9403d2214e89e8c862e0cdb93d103d945ce45833049a9e8405d06cd305de91d7056202b0843f80f4887a96475ad9d417ee8b3a080284ab677ca1044089c04520229825dc1d6c0ebe076b01db80ee60eee273d011c89e36843327902112c0898075c43b0a134c156f39060ee085ce26788a53c58f1363a9e304dd645afcf1482680134c0b064e5699c54f1042f1817366da45eee71fc1d7109b04f0b43170173677f53c1c0ec2853a2780ac778507018d40ab84efc42e8823bd0e0a8def0398368ba64221779bee417345862369a6ff14ef643c603fba72ac2ffd0cdaced94328819480ce2067203ba81e489db84ee842698160c9ce25cf20b9a220465fba10cc9dc0849c273c0844a69041e853c54844b031b0ff7829a016100b0537569d4a4ed2429a016109cf4ce73273c87fa82e6936589ce64eaf023913b0d0ee20f1e03fa01fe921b68f3f65fe836bd99fa1f060954cebe425903add0bc736d20954866d65fbb3add0ac8056503f44213a6da217788f848bbf02f1811300f3a373b6f6b040045ffa207809b409b604db81d740ef407ac03d9ccfc824e12fdd08664e9e429a016100b05357208008bff6746a207809b409b604db81d740ef407ac03d9830380b9a4c184268813480b0739ae9d0a876c03f401fd00b9a4cf126d2a1784d4d539c80896044a23cd1123c894a443003e0218d40b9a4cf1666105849c1d4bfd0f834bf742ae01574f1541a392e7b25ca0b9d365e9c81346a0d4a868b037492fdd0cd286353c5504aa65fba10cc9cb6844b02251123c894a04b54352a1a2c0d602a432678a173817ef14ee9b2c8796075b81de00f3a0bf791d7059403b681e281ebe07e903fb01fe09c9284d302c201e799911374e9c1c4dd36645a157497ee8433022603dfd0c6b38fe08972fde080085e324b4325ec931a4965068f012890942850b428623778106c042a24b7881f8200a180109b204dd026f01d781d7e0ef603be01eb80f6007b6270d81e919c3e07b242e74c8a85af81734990685de929b4e18667f01736641c14e80b9a4c8342ef0178c9c223cba98661eca09b0044a208d8a1f8200a18010a6205320299814d00b044def426c8137409bc09be03af03afc1dec077c03d701ec00f6c07a447a7a1e9977ba4df203d9217389b1c8562824d044c050fb33fa478d37a91dac07e803deb2ff63cd537991d7c07a365ffcdb5a6f0a1db00edc0f7e667c4dba8200b37550822044e075b03bbc0ec2cdd65cff21360461b23c688601dc297ee84339ab907f342e74ca1a21807ec8255b373509752fde0956cbf7425e0158c0ed40f0e03d681fa80fdc48f142f08178c0fd8879c429d0136069d4111c1a792d2582ca01db80f6007ea267b4da583aecc298200336a90818044e076fb36b50a6936b29b564bfd0ec10a0e6ddb4da04507014d0994236ed43b701e240f1607f507f7cc57a6cda1db80f1207f5261d8f7ea478a3ad80efacbfd0f1b0b5f9b1d04d302c203adc0f3c0796079b83cfc1e5d33c69ada47c226c09360c9ad20f2f47bf01e8c0efa076003decc5d826c81ec2619c14d09af284d903af03bd80f5c07b025670f2ea6bba1fa261e4100117fecc59426d026d8136e075d075f01de80f5933f20f6607f40f17933fc79fd1f089acc87e88f35448f2614930cd0b28076e03c481e2c0fea0fef2616ccfba68b22d7c0b9c4d4c26a0a13640ebc0ef603d701ec00f6a07b803d2323c5089405e21e5d056303b503c380f5a07ea03f701fc00f7cc8f14225017883ce5346508944d34269e23ffa695d34ad179e0772078f81ed00fda07f5269607a0822703ad81d7c0ed603b701dcc1ddc075c42f148f185ffa19b58f844d1a268fa19440ca4067203ba81e480f42aa0c0cd5448f225291e7c8f344c29987707fd895d0f7e03d181f0e21849cd49a180f7e03d181df40ec007c103e021ef492fc7992089818180225063c01dbe07fa03f601dc01fae078d03d8817348f85317a0bc5316e0ac48b021a3cb012181d306299ec4cf82678cc5782e712ff43f9533d00bc61e7697ee85e1022687f282002134009a204d202698160c99c4876e03c481fa8080c040903ceb2fdd0866434e995eccdb478705cf11a9c8d1e06dbcc948200a12ad9966173c4352a35390d50cbf90345834780d2206b0037001a381b6e06f00b8606189193eac190320031dc582284330dee92fdd08a40453022a01dc10eca8763429b0567d0e068704437a01bd80e4607202ff50eb603bc32fdd0897118a994a88f6075b03c381e3e079303bea1de10ac4442288c1173c4352a353992261aa20b280ede03c501e301fac0fee2649a134c2e788d4e468f036dc8422970c6d3d4c8442ef1321d929a85e214da21e790866e55699101e7a0c6c2c8552b3044b8b1d4c85424e421182f1879ea1d64c358200a180109ba04de075f81df01ebc07b626330dbb5986607b2429d130d01e5c8562026c0287d0e30871a471b21bd01bde06f9038481c140e1005d002f3105a82199317c0f48cace14a783cb908961eca986663c20f1d317257d3316e0ff9316a16bf08421fed315e16be06368421040045ffb30ec91e285950597010180812060607bf214d0987807f242ae018d4953c8433262206dd83cec19b555faaa0c0335a33f80ce886ed5ff206f0a617066d8507130b496fccc322619930d0c04c1748eec41576476c2d7e218530bd16be34f58a5d044c0fe534f588b7058225bf323c508991f0208008bff440f0136409b409b604db83af80ef407ad0607130610a6807a3660912fdd08673022981acc1203d1b2fdd0866063547834bf766078178c3cb411340bc21ec697f84bf74f13a9cdc0abb122e0cda853202c10789d5418273711e2aabf519fd11360b9c07b142264bf7829a017340ab87b921a9cac0d2e7304ab433732df9179e0bd605eb817b00ee40f1f03c881ed00fda07f507f703ff81ffe4bc865e501f090bc848f242f181e810ac44bd64298814c80a660fae43e6a136069d4111c822b4bc765dba1560156c111c43f321f790e808499024581bd00e0c253e0a680635970f44301fed4b954317018d421fc863403e1236dd1fec8d1e06a705cf00bc805d225db81e810bc723c20ac405a825d821bd068ec85a225c985b9830021c180e300e5e02dca16840b444ba2030932e6888188512424581640254c10050e828744437b037d80e7a06fa0cdc0bb78200a180109fc062b0c0d8414a5c612e125c3439791cbe86f4037b0d1d91cec048a0bab05de24758db650b9c05e41fed4b852475b68882ef0178c0bc20ff64239017346d3cd37e0954866d648692d2d0bd005e902f5019cc0ee20f1e03c801ecc0fe807f603fe81ff80f82c4ae429a018d40ab805cd25b312d9079fc134c0bc6dbb609b04b5442b081f7596aa85de25470173496b437cd0f9910534270818f8665e88b6396105cd8ca705e6254710d3c887005d01523a16a092a885a216df04aa4336b2b350ac8056502b302b380ed20786078781eb00fd007e907ef03f7c095c095f033801ef58f348534031a8157016be267e079bb2b9809b04ae702e682f380ba04b0d436d236d90dba868b034681a440d6006e0034c01ae41b7e06900829832791f1e8539258aa2afc0ac207e0657207d9820025bd12f2e8c3e24afa1911082a1a336cf30bff5b5912bf82de897975b54030f80b52495f47c7a1829797a8415031e02cd9c19c2ffd161c0abf02b081f810fb2cad9064fa32790c7806400305230f82d0615a143e8a1c0d08dc06f40399839b8377885bc2ea905d195cb0b9e4c8505e692590400436d236d90dba868b034681a440d6006be036001a40ce1c10010dc086e1437121a2c0d1a0d1e0345035fc1afc06b23387366758f50bff4336b2af10ca2065203ba81e480f868534031a815700cd286e9434581a942e7805cd4409040045ffb29890b2805950597018240ed8078903c583fbc080c0409030303df90a68063502ae12a780fe485ce02f08ac050d9886cd4345834780d4a0daf0b9e1bd385af929dd0bbc05e303cea11c809b04a8e2546a134409a41005434581b806f9a10530f9305d1925905cd25450df343e4c414d0c7c06e0437121b8d3902868b068f0347c116e06ed034a01ac81b1c100542200d3800a188a360b0b498202e6929b07c4c46130335a1e75821823c308298df383e4c19b509a204d20b9e26189200aabd80345911350dd27fae08008bff6507a1368136c04dc03ae81de81dee0f5f0202810200f468534031a815706d4686b04358a1ac90d6686b4434581a341a3c0d1f034881a941afe06ed034f035f81a6c0daf03710375c0d2c173c251c819ad0b9af7aa0954866d42ef01784177e05e303d8a1e590b9a1053199ca327d193ca26d4264012b02f6c34e00220216a0090a05fd4cf3a19d10bdc0b7f02a32adc819fc0473465783d390a9c046403d522afc09324a104cbba8eb5091488d693732502080084aa64e9a2278113e075a03b681dd80806080e03b03123d0a68063502ae02d7c0b9a49eb42ef0178c1d6ec98224f9127cd09a005811b4c0df343b1411cdbd7c1a690d38868b034881b680dda06e458f944471b76a134c09a8044024c68327d193cc9d90336a19d10dda8dde4345834780dca06e906dbc2188336a33f80cd686e9434581b69cb8410010954c980447b023dc08f8078a03c981010101e077d6231214d00c6a055c05af926690bbc0bbf02f181de1936805bd02e68b0c408e4e0862b4c85a202450383944382ebe09a004d405fb02fdc0b7a498f4371326a91a3c0694088106e04370a1b890d16068d068f036780d9206d203590143116ee37cd077f218f809c666ba888e497b24c081de192fa84d0026a01100931a05e602de8414c6f9a3bfa17fe86e2468f01ac81bac050c4285a19b10cd68c2f03129add82e8c97c826984a0a48d125990bc723c60b9adbb60b41259e0d4086a2435221a2c1a3c0691036d01bb40dc525a60d14868b037001a290d20868b034881ba40dbb10820dd910820d1c99da0bc924ae92a523c60d6086b343458347c0db406ed887d04014300241840828846b083325a950de80c4e0399816f19fbc16a0643469660bbc05e105df9252d0efc85bd02e6c946a2c7016f40b9a4946249b07c0829a018d44782ac85161885ec9c16c1005157e0499221c06965082887064238027f80de8aeda08e449304298814d01e5e84d8925f373b699b05341b4ea1f11be641680080284ab4e06239791cbe8730620321bd00dec0def02c802c3c0b1606f30384838780e0ad98a0b08173c6475a1a951a9c86a845fb81a2c1a3c06910370036dc0de1185e080284ab4507123a1082408f6023f023f80eb40ef7078781e2c0f20079403ca923f088601e3a91e485de02f181de50ac4094f438321bd00e80111c591d48eb02e9017348758403a67f333f962a343ab82c1816108aa65cf28dea85310299014cc0a6a058402bf016000b0405cd2395923410b28076d03c503d7c0fd207f622c72178c0ba4403a431a116083f9d1fa916be489e42ef0178c9184c8c707cf11bdc3cc52301163c04d80ba9a1e894aec1f608dee1e660c00a9774637831b808dc48b9244f86128300219b90bf20654032b019d80f448562221c069650e0c8e0e4707a1bd00dec0def0384838781cec0e7f0382910a831c22c8c42f9816d82ea4d9e83a04100117fec88142ca82cb80c12076c03c481fa00fe80fef0203010240c06060603e4a1f4d8aa8488a2437879da40122af80fc4be260335af66d197e06ed5a89444aa43d21ecc21b686d6434581b6821fd1da20800c86c242e210340f260efe43c0217488074c37003bc2158809b00bce90a3040042552102c113c0451020181748807486310325843f90db4868b036401b44167e170a907c485847b783f7e3f6521348fd887a547a721e590ac404d872cb13200898865b5228865160954866d42b302b380f58095f03e8a3e3d1e6e8562026c0f1a84a72051245e713208255219b50938480742b301eb01fbe07d147c7a17488074862e062f018c421fc86da46db21b750d16068d034881a800d5a06be036b0357c0d80069002ff217d090348560055f01f65785886654e1d36bc1cdc0e6ac31a6196d43f021c61798206f4027c01bcc0e78054d42a72b2310bc8091e032f0f1a42eed20048fd88f6f03d2a3d39736ce9ba157c47ec420022ffd136c04dc0202810200f549fc623f721a2c0d2406a0036b011040bfca1351533a3c28352835fccd6c17488b0500ea891e44a5225711ef90ac40560055f11f008f3447c223eb83cf90f6207fc03e5a1f71882c43ac02e93e62820022ffd0cdac430431a01368136c04dc03cb21ea9889806744376a1bb90de0868b034681a440d7c06c003542b9682f08178c79f41fc90bc31e7e8f5085de02f08178c1e7c87fc03eaa1f2d09b0296f621c069650e0c8e0e4707a1bd00dec0def0384838780e0a442a821f479f23d223f7c8ecf1e6e8f2a47a047b7910c03fe51d763cdc1fa00fe4a73823aaab01a3cc21eb088603f5e8f2a079622180f3e85ffb1da5181c07b1431a0f8980cd6c776436b236b91b5e86d8434581a341a3c0d1f0697834f80d4a06ab06bf81b280dda06f106bf01b980d2806b2036681b8c5414ae9a17fc85fe5ef5261b50ddcc488208601a2c0d1a2afd432621b2c40d6673e875805d28075049c23aea12a90cda8566056701eb00fd0095f033841b2820022ffd8e98859502cb01fc94e7005b0436621b350d9c868b068f0347c0dda0dd71ef5866b826c11d190c5c063403eaaa5bc3e5c174808008bff601d2136809b80405020401810181c07b1639921b591b5e868b068f01b280d2806cd043fa04685ff217f90be0186d434581a74090a4dbe17fe866d4607818200ca0065103290194c0ce2067203ba81e480ff0060207d7a1f398df8066a4374a1ba91bac86ec434581a341a3c0691034501a941afe06ae06bf036bc0d48270e02ff23ef90ac004e9237e83fdd528607a1426c04d7d09e404fa338b39b6745305de02f08178c1fee87a15caf8158a1b342ffd0cdac53c45af91afd181e06080328019440ca406530338819c80eea079203fc0181419bc05cd236fa15880a7518520f4284d302f18157433a2a0554335218b80dd28dd6550621a2c1a3c068a0352835fc1b5e17ae05ff31b10095485f0025aa132834b42ab54f850fce825522af81f9ca9400ccc04b58200319808d6046b2235c210300b9b1aba0800c4aa2320a10380f26466d8845075d03bd464183b681e2a320c10010954c671444f0227c08a00451025901dd80806080e235021588179d19961d6e84d302f18157458f4c54622a49111c0c5c0c5e0318843f90bfca936036d236d91b6e8441034581a341a3c053a21b5a1b200da206e9035c837788cf205d2059f817900b849b95431f062c00ec487645cdb297782b002af80ecc8ecf5b0b016150a8435aa372b44aa2320a1e4c8802855502b1015800ef0878242698178c882cf0c68cc444aa2330c64183bb37e083c9c4018255219b50bd005e903d981fd00fec07fe02e69194d0bbc05e31bf08f3f82fe21b591b5c8daf436c21a2c0d1a0d1e068f81b680dcc0dd60371843f8193e8c9e42e9018f0888512a88c2c84d002688134c09a80afe02c085cf10d4a86a646a721aa10d16068d068f01a441adc06e0034c01ae41b6e06f002e68100117fec618230ba26d8136e0f5f07b7810200f2c9df803d2a23380ac4053a05278e9b87a7417422c6443f963e417340ba1183e179d18420aba457f62acb6a29cafc366820022ffd0ba445f5426d026d8136e0f5f07b7830388bf644e843170179057fa8e5e437a01c240a7417535a6105de02f181e5972be056221a7abfd82de915fc8b18458d42ef116388bcc862e22f4a15880b50434f0b7507a22200a163964dc12a917fe866d56188b21485c2382d6218b0f190c7845a303d1110050aaa180762d6032792e88410322de219040aea06810305217f50db48db642f802dfc0d16068d025aa1a680d8806ac06af81b006e14047342c2a13e009925ff2080084aa4336a19d170aa86ed4377210940d16068d040fa1a681a7e0416024921324239c1b816ed6868b02df02df816fe06da037681bc4e49c1588880284014300219b90caa065621a7816a088700b6f42d108b95082886f4024c01c180bb89a59439ea65cccbbce5543cf516099fcc16501fde079d42b102f38869e2bfd5034b08d4135cda1e18bc063122bbc3ac82f1815748ade862e062f018c48aee454657e5040045ffa16500b2a0b2e07f7810180813155209548bff5b442dadc0c06060622ac82ff90bfc9bd34de801a2c300a86a0037281ba4099a04ca033621615094085420cb506d855e88347c891006e3193d062e6ca906a546a721aa10d160d1e034881b800dd20db703784420836221b198a86363a0dac8daf436c21a2c1a3c0d1f036d01bb41bac06e3884145238a5f05830b9e21a951a9c86a84345834780d2206e00374836dc0de113da0ba5143a08008bff6218216540b2c040602048ac0569e806cc5f1206cd85ffa19b5181e06080328019440ca406530338819c80eea079203fc0181419bc0ff742e7018d00bc22111611b0668a24791294895c44aa226c1138c0cdac4f442c185cf10d4a8d4e435421a2c1a3c0691037001ba41b6e06f00335b13d90b9c17a0193d07b103f94420a27881ec40fe4da220b9c445e420022ffd09b409b604db83d7c181c44e642aac48ba245a157488f41e5a4e701e30087f21b691b6e868b068f01b581a9c173c02e6c3ab82ef017348956862e139c02ffd0bc205e30333031780c620ccf03d881ff00fe60f3e430521588887006da46db236dd89304490034581a341a3c07d543e5a1b100de40d4e06ef05cf00cda86744ba202bb80d08858542fa815b484cc1ecc0fe844300ff544a943f4c234a251a17840f6207f26d3d04004206c46282f08178c0f6207fc03f981fc81e7c8562224691240887a1f2e869a1a594cbba1c250e1686f406f781c62203c14e2217c1001081711920bc207b188bf448722440775c64f51144336c12a90cdaabd815e882ff90bfc85f00de80b104096a8674464f215da234c19b50afa0aff02ac02ad8254a07aa43d421e950a7004e922342af4422f285fe4321819d13120e56a1e9c84fa050fa17956304103088603b7e0800840e2218078d83f944488336a77610fe4ab01436621b350d160d1e0376836bc0dc40674561b05fea226a1a0419fc17060bfd18930cdb0575065f95b08336a601608748f0e21e41a490d2886954345834781a3e06da037681b881baf108284f30d460b9a18090239013619a241bcd1bdc86f406f781c180e16197734b31d6787f505ce843f18ce0cbb8e0f934a241100e0d04014255a88d808c218c3563a212f509147f2a16be05cd88030bff4336aa7b121fc066c433a232f819fc060a430a064d835021a910d160691036d01bb40dd810fe11e22f778335c1c540e3005124288a14e0278c1d08cd041cc13f8e8def04d781c15a63d0cd0868c05bd21d7217788790044c879504004255219b587c4064e464fa43f90c6206da46dba1b7587a4868b068f01a440d02069a036b035380d2005fd4f30a65d80be05c260c7843de21e9243fa1eb41b691b6e868b068f01a681a9c047545bf9d998336ab0c43b441d5d193d066d433a26e550dda8c5e034590b840d34e1020bc6053a5937044d029d4366864fa1b810dc286e4434581a340d2206ab06cf01bb40da4069c05bb8dc2c080084aa4eb3a207d084a04240239a1164096ab4e05b4f439d61d290e9821fc8631062f036dd2036da82292e1b5a080084aa447b90db486e0077845e7014ea10ccb0c485c22c3505ff217f90be02c7a21c9ada21179c1de2080084aa5c16b0de111ee0404040790db40ef0c3651b6ca77450ab00ab6037121b910f088782468f01a4452b08694034e014e008840efe422d04758255212d5588217b642660327d0d160b7f2fe5055d031883178ef9410cc329e855d02f1812896db294970d4135024200a18010b2019774384a1c290e16a40f165621bd00dec0def038c038bc1bdc07420cd0014490862062c0a0d37b55bb73482872f2703960c41c190e1086f4037c81bcc0e800e36334104aa42680134409a404d3022610cdd867404b546a7234781b6e43fa0ef0853a02f32bf59b4f21de10a74d40e0c5c0c6f0637044714afc074043a0a1d090e8886f4037b037bc1bec06fc038c038fc0e500e5e03a601d580e480e6f038581c780e6a0754037d108e0862a84d303bc369ea189ab1e83bc4b1e80bc837b559fca2efc859c857c02be812a90b7a2c851618816f00b5042d8613c10b8485f4868b036d01bb458f8b4e0025aa17c1bb5c19b50d34069d035681af80dc006e503748327d193c863c034105d10820619f6033a219a50ddc865a434681a60589605434f5721531c2ac1a951a9c86a84345834780d2206e006db81bc163e476883ace1a3902fea32790be806401bb68172d08c811d284e28ad6057f909e40f30853802de8b214586205bc02d410a590d16069a037001ba4193e8c9e463b818f00c801744208181e650cd28caf2157811d13b4404640c1805fd820030a9c08e68456020b01495103e842326cf04004200a19b908c8042402e5a207d0be80bee020a817f50cf2841442f7027d80cfa85890a610400435281b680dda2c7c43722759d0d22069c2144011cd66828424020c081f820021005095484ab422b01304082c04b5440fa1320084604bd420a24d9c0b444ef23b1c84004829a18f808b42dc7437021062131509b90a7042690f314260613481e610a2ab3f8848f1d8e42002414d08b417024370220bc0d1606da2fa34239212e908483cc41920848e868b036d01bb458f886e3468f836380b0a8ab602ac01e691e6c84e9056f0287d09f41e904517832dc18fe14860d8806e002c2a327d156c0558063b81e691e6c84e9056f0287d0a4284fa145f0b9f3fa3049c11e1b95f9b54973c824420698255219b50ac6056402b283b580f5807ae03f403f781fbe05cd210a108858440a57e132183cdd0bcce57e843c0fd742f0c215829d0990c1e6e844d02f3016a165dc2ffd0ba436c30cd906348421056213218f37822d159083c641b18200212a981ec855502c10160c0afa0aff20fba227808a204b2025981748156c41050ebba1b850dc4c10c0346834780dcc0dd6032d06688200212a983be84b002588203c17fe9d775c1701b810dc286e2434581a341a3c06ca037301b341bac410c055b019a10cb4860181f10bff60c61072921b6a92e436b236b91b5e86d8434581a341a3c0d1f036d01b980d9a0dd60371832790c443976222104aa4336b06ad8360856302b302b381dac0f0f03d701fa40fda0fdf04af819c08372c1b452b307bd522583cdd8364a056434528114346413620405044c3cf475dd586206e04c47305bc2ff506a45863063a09548bff4336a257c0ce0419c064fa3279832c9ecc434581b300dac67ee0dc086e343458347c0da606d828db05fe436b236bd0d160d1e036d01b343b60182a17fcc17a0bfd0bff4300905e0442610db05ff217f909548bff4336b05e912be06700f410327d0c2a05b44cfd06cc8c36a1a2d117419b50866416e42b181fb83aeeac310c43a6268c4f41a2cc36c12a90cdac14a431e8327d0dc086e343458347c0d1406d814ac880fc21b60bfe42ff3054430da8566056703b581e1e07ae03f683f7c12be067003dea14e91e7c10050c008b2f030881e300fd20c1e82030401430030501165e061103c601fa40fec0c1e163d41018c4ca1b810dc6868b068f81a280db02959086d82ff90bfc986d476b03c3c0f5c07ed0255219b50acc0ace07ef8257c0ce00f8f43dea14e11e7c10050c0084dd026f026f81d7e077c03db01e991e9e844a77bd0718471b21bd00df207090384383e9a77a4a88cb6c3b781fdc3fb71eff10ff69df1bc4707b067454da8bfe8336a1b810dc6868b068f81bb40db0fa060c78059c39030bff6058866d8200a18010b30059a076f03fb80ff2060c1c81879e85a7816702d841001095485d2201d10335096404b30407103940cd686e946eb21a2c1a3c06da037681b8963e42ffd0cdac0d3437021b850dc4868b0346834780d9406da037681b980d9a0dd603362f778814219d217fe866d464f233f80c421899372b0bff6038019ad0cd8c07f20610db65329886c44362b01d86c74100109548bff4336a134009a204d3026a02bf80b02409e42580203c815e0c9f464f2185019fc0621372b0bff437021b850dc4868b0346834780d9406da037681b980d9a3dde1139232f80cb48c2e72b904aa4336ada790ac60566056703b581e1e07ae03f481fb41fbe0670079bb02000f7ac088437021b890d160d1e0345294285ffa327d193c86140310818294da61bdd72eb053a807f04aa45ffa19b50bd005e902fe21b591b5c86d8434581a341a3e06da037301b8db62c12a90cda86e946eb2375d0d160d1e068f81a280db406ed0363036bc0dc406b303670327d193cc03c42680134409a604d4057f0160480a885e802f485fc8255219b55866856302b302b381dac0786078781eb80fd207ed07ef819c01e6ec04003dea78c40ac436be29031bdd429d0a0e0f1881588a40c653021b6db660a6205320299814d00a6a058402bf016000b043d0f1fc2100a0804688f603ad03c3c0f203f7f0f1d044e075b03b580ee63f7f0ee13fdd6009a1dc41e3c07b503fb01f310f8290db43fd2fded0dac844a034583cfd0d14fffe0954866d5ff8a1da40f0c07ae03f48257c0ce00fd743dea3e3d7b089e3142198ffed0d16068a0369851b51b5e8d1e035101b35edc42ffd0d4006cc0374816cd0b68866c4312030b82e48f6e27fbe07c0476f81ec80fe6078d03e5afb457ef686ed4378210cc3012868b034881a800dac06a852893ed14d54be108335a1ba50dd48dd646eba1bb10d16068d068f0347c0d22068a069f01a941afe06da037681a780d5c0d7e06d781b880d2a06ce03520436c17fc85fe5fdf8f295fdb41db40f1407e907f701fcd1efea94303cf21129caacfeb50ed2078607eba1ef51f1ebd844f18a10cdedbcf2657f520edf03c6be278200212a917febf9242050100c101c04ad04af01d897ed89e28421981285094485b34243212517dc0865802a0018290c4c4dd2080084aa4336a19d10d02064c4c36a2df811ee047c02020203c0b6884a010ff056303b503c380fdc07ec5f0821a2c0dda3ed17c333d841fb60fa990d4086a2435221a2c1a3c06910376836bc0dd810db0335afb28336412a917fe866d425981dc80eec0edf43b22fb480cd686e94375237591bae868b0346834781a3e0d7f036d01bb40d5c0d7e06d781b880d9c0bfe42ff217b80be83f041f9e019d10d0205bd0326261bc08dc0c7705bf018290b608c3e05a7018987d9e89d61f91bf1d82c9016302ea687094386a63090de80df603ab01d5417fe86004336a19b90ce8867e0340819e50c98986f063b818290cfa8c3e061b3ecf848f02a7c1d9e84fa049b8608c50fcfc2113ec3f14437a0605d08bc08bf171f215e91c2410050de607110399839b8082885bc022f0172d11dca2df4296099f850fa1c61309286f431bd0bff4336a2c78163e0b0e02c501580157c196a43b323b3d7dc08caf032c019d10c14867e03408193108dc0c7705bf0e5850b6086f605a7018981bfe0704054fa23b9123c045e045f8b8f913ec10ca17fe866d433a21a040c98986f05bf01829527805b042da21898151c849d153f3eba1f650f8a4336418010c9018d943092562031c4f7a90dac8dae436c21a2c0d1a0d1f036d01b980dc63dde05ffa19b50ce8865a467f112185ffa19b50dda86ee46ef21a2c0d1a0d1e036b01b800dca06e906df836dc0bfc8cff1f53a18040c8861be7c002ffe080084aa45ffaf99511ee047c023e812c41e3e0404040781e350f00bc3142500158809b03e735f3c019b17d0a86ed46ef21a2c1a3c06920366036dc10fe05b342da21890185c182a0cdabe80434581b58789417fa1afe06da1eef01e0909d2135f4279013e8cb941ba51bac868b068f01bb5ef5c19ad0dd286ea434581a341afe0d7e054f01e1109f4135f4270013a40a861e0a7cc487fe1f1087fc85ffa19b57c4607fa07fb01f557c4e865e1f250f9410d1606da03768f8a40cd8ba13030521851cd9c2ffd0dac06e0037281ba47bf619b20956866d429f0f8b90dda868b036b01ba417fc85fe4336233fc0cb01b95433001f91157c0578027d09ccd300a9864129986649099006f4025ea1c0cc70c19b57c52066c5eef2f128eff437591a3cf7ae0cd686e946eb21a2decfcf6d87bb63e10434581a281aec06ca036d01bb47c303da00cd73deb468f01b341bac066c5edc0f77814ecf7e217fe866d436b01b800dca06e902ff219ad0cd88cff033a237791a3c0db71efe219600c14911003120673c32642ffd7426065a430a39ac820022ffd7bd23deb468f01b341bac066c5d0981829185c05b0503505b486d78f12c2ff412a97bbc066c4375237590d1a0d1e06bf069751b5e27480a8b0bff4336a196151142f3c0fac90db436b236bd0d160d1e034501b341bac066b4336232bc7b700f3f426c0f7040fca84fa09afa13a413ac13b843eea30f80cb0a4ba0a9606601497219600bca07dd4d2ca2b7809168ed6407e201558f3040042b101580157c3d98434581a280d4a06ed1ed1a80fc094484a15ed2a1f950fba84907abb298314cdaafd879f8601d7b368dd6468f036bc17fc986d0bfd066d4335a32fc33a419b50dac06e9086d817f90cd6866c467f819d11bbc86f0468f01a440d1c06a814a18601d0f348660032c1b958255219b509680566056701da40f0c07ed07ef8257c0ce00fd743e8af5510ac40560055f03cdd0fb287e05eae0f5890d1606ad0374819ad0cd8ba0846db21b750d1a0691036001a41e66c10010d140d7f101f8f305b3f4121040fc1a810d48868b034881b680dd8066b5d04066c85ffa52050b1804d80ba9a3cdd0e12870b437a037bc0e30072807270f4490a96053d1e9a21a810d4686a443458347c0d22068a036d01b380dd823cf163ca19ad0b688624337504005e8e21a2c0d5a06be036601ba40cd6866c4657878900fb2ba68432c036d90dbaa93c034681a440a8686c00348012107982207e0800868a06bf88f3c798204a2440fa120409081da50fb307e0427d0e589384c12a90cda8b5f1e5e21b691b6c8db7436ea1a2c0d1a0d1e034881a800d5a06d603748357c0d800dde03480436c0bfc866b4336217d00cbc0cff033a2158c0acc0ace03b483b580f0c0f0f03d701fa40fda0fdf04af81ef51f1e87d142260f334735639b61e35094e432dab6bc0c6981c610fc086f4033001bcc0e7834ce42f2065a078d205dd479ba2478798265120800856202b002af81e6e87d943f0219607982081f42420f0689b7c1001092004a14213054d99a60b6f9cd28f0450dd286ea46eb21bb10d16068d068f01a440d140d5e06bf81b4c0dda06ae06bf036bc0d480bfe42ff2f2887936875e077b01eb8c36c10cc3cc8844b0dc4011300f7a076054193c9703de81d800efa61b6080284aa4336af12478283c6242b302b380ed20ed6078781fa40fda0fdf04af83e3d0fa2b9b81cd58f1a84a7236bc0cb6a634c0fc08718471ba1bd01bec06f306ff01cc85918bc6902f2016e5321885a2061f010510846046a0219213e0123c153609e4561a0b5805ab02da84d9c32da9823423619009e2fa1db40f1461b678b80762077f186d9e2ca1dd80f2661b678aa8eb61e18a2f39bf4cf13c73fc186d43ad01dc874dc1d9230da844e03ad01dc9cdb419b519fe19d2163c056202b002af878623c141e0c8f0b0787e876d30db3c3a1cff061b50ec8bc390ec5077630db075a03b90567d0e0685e4037a01d002238a5de080084aa447b811f009401de2080084aa45ffa19b50acc076903c301f650fc08f3742a722a790920081f427c212100c0205434cfb04a28255219b519fe227244af85f682b181da81e1c61b609568bff4337219ad0cd8865e06578efb10ad0056907af03f580fe207be43e921f2108983bfb42b002af80fb4abf40fc30bff5dd401f690cb0060a433001f8509f40551439521cad0de806f6038c01d05cadc10050c00bbd1426e81378137c0ebf03be01ed80f4c87a447a7a113077ac0a1f438c21c650de806f61b3ba1c800ae08b0617fe8560055f01ea557e81eae080284ab45ffaee7d0824047e047f023fc09000f0f03ca81df91dfe87814c068eef50ac00abe03c1aafd03c2c2ffd0cdabba803c1a19600c148cbe0330019d10f0a86ed42bc017900d160552436b01ca917fc86f402f701ce82eb4789109d207284394a1bd00dec0740038c84470b7ac12a90cdabb2203de81d800efa0f7f03e201d840f8407ba47bb2ee1908661e64557ea33f80ce886ed437821a2c0d2206a0036b084d4ecb42ffd0c00bb3603de215e076703b3007bbae84c0c1486131db00174008dc3b6e0ba98567d0e0686f4039181d000c2489ff03230530830021c290e16870c437b037bc0df20e6f03a101cd80c2485bc02d4819182e4c10050b4005d102308ed452ea687094385a1bd01bde06fc0381837b808f0846a7681040143002568d66980703438221bd00dec06f3039181ca80e8006fd0309227fc0aa8bb3e020a21239bb6410050c00846a0218014c1189c16e27660055e1eef0bff4336a32fc0cc0060a430a3a2685ffa19b50cb0060a465f019d10dda85e4034581b5817fc85bd0c02a132149ec12ad17fe866e5d71a2f580bd80774078f81fb41fdc0fff03e6a3eb908983b0f42b002af80fbcabf40fcd0bff4336aebd00fbc86580305232f80cc0067443f321bb51bbc8578027d017900d160d1e0cc921af00de80a77038c01ce8143e85d64270012049b7c100509d20ade1d2da15e009f40a1f438c21c650de806f6037981ca80e52055442a5212391dbc18010cdcbac0465703bbc1f3c87d842260eb3c1f7e8560027482b780a9087284394a1bd00dec070903822a3085ffa19600c14866007e7a2af80af004fa02a8a1ca90e5686f4037b01c0c0e14a8c208028bff4300219b5750e8b2f02cd03b780fd207ca43ea2606075400fb7432c01829197c0660033a21f8d0dda8abe02bc013e80bc8068b0cc921b580de80bfe439d017b82ea4158009d20ade1d498567d2ea687094385a1bd01bde0718039403939d4541c0d0e088705437a01bd81bde0726039481c680a908a1f427d053d9cf40e7f87418044c1cd58e99c74ea07c542f2017405a60911c43a021d110de80df6038181be9a6742ffd74dc07c6432c018290cc039791f1d159f4eefa40c918de0c6e028713b89384ba08829f0e9350ed20f8f43e8a13a415bc396308190e96d74468c6f6d790401430027a00143e996d4314827d82238901203a0210510de8048e0394101a85ffae84c0c148613030a0e8e1747a85781d208e8a513ae367a207d04e9056f0e58c2064e88e095687c54274840c80ba0af7a0c00ba2c03e2a13a415bc1e8008190287d2dea86290809017416464e8a01f1c84e90819159f8336a32fc0ce886ed4345b9ae82bc013e8143e8718438ca1c690de806f606f781bcc0e460740039001d340e5a24930b270bff4300832f80cda865a433a26aa4372c1580157c3a0542263a0285ffa1f6557e81f8217fe8f9f55fa07d082f20567d5a60911f0e0704014255a114808a6045403b1a1d95089808ee4381a1c110de806f6039181d000e40111c0c72a2c380b14052d428685208200a12ad17fe866d42c401630163c39b542290114c08a80ed603b1a1d95089839c21ce4214f80cb0060a465f019800ce887684376a13e80d161992437001bd00c988e3f475f1e1847672447109d207404dde852085ffa19000c420a5f430521c910cb006f60f0c21d0488e43e3d0898295d2ea7044c1cd59753833a233f819fe064c4b7e05fe836b01b80313019320e12870b54ae81bd01bde29530f8b04aa4336a2f3c0bd005ea03b981e400f6a07ee03fb01ff80fac87cc43e0a436d08980dae46d7a1a341a3c06d20373037580cd6866c432f0e62052ba175373070bff42b002af80fbaabf40fcb0bff5cbfa1850185c170217fe860a432d219800a7c07e542bc013e86cf4664a166e16c20db486dd434581a440d209b5617fe8dd646eba34781a3e06e203598327d193c850b431e1c0a82f30c4dccb747ff0ef0413a450fc19b90ea6aeb6626e911c49f9197785a785b0888e1946835c81b501b7e1dc1052786448200a18010b280b2f02cc016680c22076d03c503d7c0ff2060c060f01734720685310299014cc0a68058402c0016080fa887ca47bfa158809b005e51c99218b80c620c5e087f218d03272db920c90046e1c858cd4c11dc959f022b01fcd0bc2390c437a01c180e30073a0747812a109528638024c812040916051343f1a3edd09c0390d4657817510bdc0bfe46d7aa8281a3c1dfe0c1aa37580cc0a7b2383419b20e12e2fe117e08ee4381a1c150de80def03848383dc1f4179471fc84d01944a18d1b4f4e3bd0c5c0635031a03dfd0fe6856202dca39790e6286f4037c81c240e101977707d05bd0255a19b9590a2c311c1a0e0b570ae87f3450701588711e38bd437a01c240e4c073c03a90e0f91c1c8e0f438421bd81bde06f9073b03a7c0e5a073102dcae2fd091005d545d7217b80be4098e02fea19e50cba85f405db2d09c0d0a0d0f029e8164d143cca3209569c1870b704aa438301ce8707c84a84254a56980e14891e024581f8d0dec0fb742ac01cf40ea03855433f015d4197e066405db217d00bfa85ee02f801751195e06694374a37590d160d1e035281aac1abc0d7f037881b180dc404b5454fa8e486d04ab72023284f882c4065dd135c0709438521c2d0de806f606f781ce81cfc072b039e81d401c9c386442fa02fb80bfa85ee02eaa17510946048b0657817711f6e853c032f01991156c066942a821ba51bac84f2027d01a2c1a3c07d443710af702e8e60f20cdc85f905dba2ed9093204a30332217550cea17ce09568709039e0cd5425ec3dfd2f648f0617fe866d433a26a200dda86ee434581a340dc006c0036a0327d193c863c03052188c0c420a9f4df1015d0300a17f608ea9da23b3310d70957040143002105116bc046b024c0aed931c206295ffb05e16d110c9f56e3a1b8508b8868d1a5d0bbe586b37f9424e0df7070509b7e666104ab5c108d30d097004b904d701749a624100111ec0ef6078701e281e3e079302020203c0f1a84d81c0583bf90a7205d011aa0dfe10aaa055c083081df52262d33a20a686e2468f01a500ba0044002d40e0040efa855c6fff053a189babf5850708b2c0f0485610f072d319b4dcb1e9bdac12ad666636d942ef0178c0bc237b55bee0df743c0837e91a61a12e0097209ae698908f6077b03c380f140f1f03c981df50f1a8562029d01360626ed40a141cdf6209568eb604b78ccc1a61cdf0511ec0ef6078701e281e3e079303c6a3bf9089604d8029c812ad0b5005d0169828d3d66c604b60497011b4627e8b0e6cc304ab59980d30d12dc04b8025c826b8651237b01a6f81ff06688c1821e7c875c03bc03cb86660d37e0f728b3a080084aa422702278113e0450022881d680ebc076a03b681dc80806080e03b023add1dbe844b026c0dddc0ec485390336ade150d160692035681ac00d8806e0037481100193e8c9e428627aa10c780682067f013a10b0a85410cd304ab4336a1ae00dda06744c58016a00ba0233443b2212d8125c057a0238b661831f0da6139028ad7059b01d990b5005d002b09bc684d734c98f66869a827704228200212a917fe866d437021b850dc486e3437221a2c0d1a0d1e068f81a441a5e0d3e06af01ad40d700d7606bf81bb40dcc0dd606c701b600d38067442fea1a0c0bea0681067f85ed90b0a866942b6815b009820515032d229d808ea84735627a1804084819c76d85066d4317018d421fc8631062f0333c0f84077e03df03dfc0f48076103b001f040efa0f2f43e021b691b6e868b068f01b100d9006d1036b035381b3e0dde033a2dc110bf404aa42f8012d569c005854c0125d101eecb70d456b83ddd0ac21e640537a70f83dd214d9b844a580cbb4124408ca133a3cc804d802e80cd3155ac12a90cda85fd4341817d40b0a84b542d4012f80ad804c107bba79dd0b7a0561024582cfd082a2dd9111a8799032ee05d061d705d21b6f218d421fc8631062f01d800f82077d036d236dd0d160d1e036b03539b504db586db2855c03b001df5b4442ffd3b749f9b0cdb0bff486da1f050dac8dae46d7a1b610ab8068b0346834781a3e06da0373037580dc6066c464fa32790c284442080085284294a10a027cc327d4798327a0954866d42b302b380f0cda9a0d888d8f434581a440db26f4e17fe8539053783e3d0fa296830305218f409c64a8224a01a962b5c8c3e4c5d095f0338094803dec1570fba42efc17bc2ffa17fca70d0bfd36942e790533029a07ba85e72d2782e685f19b45410010954889e022815908352a35390d50868b068f01a440dc00db70378367c82f31f0c9b4421779706417359fcc2f38583004a955fea447c383412a90b0a856c16d384b5840fa1210251417346cd0618a276a567e0a16b4cf149f04ab4384943f8200213840a1299c602862207d105c04161a79a147114ee84f30a2d053a599d2c33193f170c455b8a8810dba965e2f7734d66cb704ab423ca1c0d0de807090e0c1e8b825ea11800be208ef44c7a11ac091810526a1684d302f20d6986c908534029a819286a3caafd4220a7c3834a417480aba063507bf2d8d86c7c868b0802a17c06a1e2ffa0cda8692036b0110417fc85fe557ea1a04c02c12a96b9c1005425aa1a2c0d4c86a8434d01a800d8406c4036881b580dc006e9034681a4417fc85fe434c034fc0d8006d40378017b86bdc36151b0b016150adc863e022d05c293c9066d8336a70340cda8585456b89d7d0ce887c9467f81a040a702bd94327216a0195e0542053f831dc16fe04a042a7211cd589e891e0279011900a4c0512438c21c650de806f6038e8aed90e400e760517816882e9a2ebe163e058a02b002af81f6c87e24200a19b50cdc9e6802c2a19d10cfc0cff03408af650c9c85a806578150814fe0c7705bf812810a9cabb30239a247809e405b94232016895e0c12a96b860bfe42ff2130c0cda986d434581b100b0a86833d0304aa436b236b91b5e86d9434581a341a3c0691069f01bb40da406e60351037581b1e35af02502130012fc17060cda84945ad4819d10cb40cbf0cd5056c02c2a15d5139412a9099004ac1a8f017480cdab55e436b236b91b5e86d8436ca1a2c0d1a0d1e068f81a440d560d5e06bf81bb40d3c06c3037301a881bac0d3703718363c0aba35605028a10f81efc86744bdb02bbc0b0ab57942b002af81f6c87e2448f832fd3adc12a96ad684c9048f811cd0fc4b571429f27918336a15b90cb40a3715eca33f832741281099c84864233014f815ae0a7e0c05813e00a9a292a0fc506351a878f7e825522ff90bfc85ee0266817d4099804ca02d4018d4095686004336a3df930da868b034901a680d3a06a0036201b800dd2055d02c2a84d509408ad60220a1204090c86744239a150815ae0a7e05bf81bb908ac2bd943e4a9d690c9c868d032f014e00c8006c002a6a13c86a4405104289213a813ac0b1e162ca1bd00e1c098f579307184c8621bd00e8c18b60a660534029a8192c0c942afd4220a1a4d0d1a0d2e0369011702e141a2c0d240441426b0daf468f01a500882ab120f3a996c1a83218d40a743dfa0c6a0f7e426c0179852722cbb4d2ca16b00b5607064384266300de806f90717038d80a0c144a16be9ce209a8629a09c2150e08029f0b42e8b3fb8200ab2251c6c86f9038434e38200a1d010e8886f406fb01c180df404a9425421228cdc49d80336c12ad16be34d91a66a12e469741e82095684b81a5d079c8200a12ad096c046d05f787a2d3f2423be57ba10020a72b2320ba405bd16188cca1840c5e580ba4d31608c062ba62c8c86a0b7a3344610334ba475f83d780f6c07b242de8b0c40ba43328666504014255ad285082204520229811541dde0770426c0174011de87034382a1bd01bde0e6e03a001cc03e18860042d402dbd0b928c37239904014255ad2090824047e047f012000974097603ca81e3909b0094e4383238390e1086f4037b01be40e800e76039881d28690e2c311936ad2e82e8816803e168bae488e1c178255a19b967e88bd605eb817b00bda0fee07ff833bc1fec84d868e50401437981cf02f481052080285bd02e80d15d0aaa058e02b101584157e07c243ef21f994782afc103e6a16a066c6345a5a230105108d605c8423ca4ed4737410053ab817c80b75040159fca16a0684e07e642ac0d0e80f9a853919b18cff1688c04144833211ac0de80e6e0b910600432401bcd0dea86f4037b01c0c1cde0e9e0acf82e3d189c323e095485180bed8414d0c7c2d85437021b850dc684ac034581a341a3e06b806cf01b680da40d8e05bbb4238ad3212640e0c98da176f340a19fe2d0600f849131088e211e90e8086f403808c510231c2ffd0c008a0e11e0aa5806342332f43ef2138c0916060a563b230f8186e56320800853a053781f0947708fae54b0015d8103eb32f42c2a1090084c0519149f2cdc0803108d083c17c899999dd8834586b58200a1bcc1cdc5d5a0956866e59ab22b3c0ad0056902b503f580fe20cee033c01fb109b0339802e8010010802b3bc025421c191c1c8708437a01bd80df206f303a001ca40e6233c5420801054674c853a029c81ef90f90a3c1515d8ccf1084c055c16bb01425091407da42700a8f8200a1801082885ac05b7a16e9186e06124314a2eb824c012640fc2b3a6429d014e414de07be43e421f49155c22bb0279815cc2e4417474284a16150dc084e3028c81a2d1f8c16a00802b39d437a01bcc0828848a02d106f14254c19200bf2072c03ac01a242c9c10050c00864802aa816380ac40561055f81ef90fb487e151e0a16f458622fc11701a1f210ba005a819b18c86866ee8498020a21bcd0de80715071f839780e980b6f461b831fcbf6418010c90094e59b521bd00e2a0e3f072f01d3058360b6f4290a30dc63fc10050de60dfe0399839b8082885bc66c3045e02d1334582002108c08d61754599e210c90c80082f0279032792e50142609b0cd52125c2ede6688ccda095687034382a1bd01bde0709070797e7872f21cc10de80def037981c240e0ab232582c11ea0b7a2c3102e933058352836780db406ed03789d8f82002207d26641102095486b051291da482de8b0c40ba4c206177eb0d60b7a2c315c5f2e31587b0400437021b890d160d1e034501ac8e6ac1005095686005982a164009b009af026b03cf90f3c0779079701e88097a85d002d401c290e16870c4fe381bd81bde06f905b7a39bc1bdc0742039b030dc0b44111c02de0563108288c4e476d040143002cacc1e7c879e03bc83cb80f4405d002d40cbc065a68c3705b7a39790e609fc7437a037bc0de6070545a70400429d014e414de0f2f43cc21e6547829053431f0b6150dc086e14371215d80d16068d068f01aac1b3c06d2034a02ddc52c00440421281090099c85f5313d32cc42d102dbd0e609fc746f78117499dc10050c00a315196021bd00de60733073701d00082885bc111b86128255a1c0c1cbc0479423d22dbd08da0456059b012f55b8e88bf031f07988200a18010c9032891936a137409bc09be04df81df00f72060d060f81ec90ba005a8194a8c3990de80706038c03a3c653685620c7304a9424581ea5651a07a4429d0a1f82440ca300f52b28d03d2215880a74104109532e1847830561056f87578254c10050c008b2f02cc016640b34078c03fc818300fe685d005b7a39791cbe8731437a01bd80df21fc9473b03a7c0e10048802eaa12a5175c85f202b0865d8200a12ad0c0086481929a11f811fc048003ca81e39129c85d002d401c190e1086f4037c81cf00e80073103a50177122380b6f4627830dc31cc100509568600589b228384782b1e51901a17400b50321a0d2ca15540b1c0b1f058701628157e2d67118a82dbd166c0c371911a1838187c3224437a01c0c0e1c0756023ca11e908d6046d022b01051097aa38216e3a37b9091004c6031f037bc1f1c87545bb106f35bdd06004337219200c72958c4747a19540cac06f445cb04014300219200e0c8e0f437a037bc0de60dfe0399839b80e9c0705020a216f00930046b021925d510b908479431482fb8fb7c10050c00864803fe0c7ac63e21a59438321c210de806f90379837f80e940414424c011ac582410ca0c0085551754a182c0c262fed607d0401432402d780b5c0414530306f38255a1801082a048a18b201ff0638a85ae18e58694434b286124383238391c1e86f4037b037bc0e120752037e838780e0a318358c10c628a44c15540ac2158c43ee2c6bc63421f2e0c90319e42aa82c7c161c058a02b081f71634207cb422f0c6bc18ec958c58d3a3a3d0e9086f4037b01d481c3c2df5131f060043240182c186e2d86431d21bf50dec1d2209568648063b256311d1e9bff5e8704004bed881fd6bb412ad34a21a594383238391c1e8708437a01bd81bde06f9038481d480dfa0e1e038281d286304318a18c304bd8264011b45b0a30c037970648022e831d961421802080084ab45ffa18010b220b0f02c5814e414de07cb43eaa5f6c20a6ad85440fa1b81099005760212010980d1604bd435c01b6808ba098f42952b7d40c8411040c2505d002d401688378c86004324016380b143144437a01ccc1cdc05bc0fe4a1174121c047a438221c150dec0def070f01cc00e92098f45b7a17b8186e05fd431ca17d0189c2e3e08028703072f011e9107c2dbe080286004830810510930046b0b52a18a4b54c15890804100509568600586c8c4540ff807c042b1014e834b29a510383238391c1e86f4037b037bc0de60e7603828105109300b5e023585aa511dc862903092bff5186c0c370244013185d7c12ad0ba005a81875a12d86202855502c7015880ac20abf11c103ddd0f7887ba4829ab61515ae06e342ba14418200a180134b29a510de321c191c1e85a1037a037bc0de60733073701c14082885bc023585d5108f28c4e029d01f103094b76461c81a59438321bd00e6605bc3f9304ab42c702c380ac40abf118a8b8f90f8804bd42358b91580741228617e30d042e8016a00b440b6f4de321638fe3c12ad0f808562029d069650e0c8e0f437a037bc0e120705025ea132008da2d850477211783e5c12ad0c0084b6022e8c2210dec06fd038b039d80e82309403fe01f010ac4053a0d2ca4c800e0c8e0f437a037bc0e780705023d26f2d0b8a186442e30c27c0c24861c061b84228300218a4189e0a1f42eea13a813ae049903e5a1f7160c61f920c0085d002d401688379404224de3244700c38058e02b088d3c4efc1c101c1c1a5942c70158808f485d00f812e2f03c701fcc0f64077003f603cf90ff804d817188c1800f808562029d0696534a2132003832144d0a2486f4037987eb43d6a19a0105901f2d0fc887d543ee2414d0ab00573591b04ab4300228384782855c17c8a182c0c262fed181f21054091405a5182421bd00e1204bd4264024b85b0a094e43e5a38392b1ab61a0df8070616c3069650f968561055f81f710fc896655aed04ab43372b7645ffa86f4038081c0c0e0c07560d2ca1638163e0b0e02c502afc5c7c8b5e0235823b908c6b00e025ea1c290e18870d437b01be41bec0dff0717839bc0e7a0750039b01d540864850342de0c0450be80bee02fea19e50bdc0cb63cc505cb42eea3238332419b917de1a41438921c4d0e2886f606f781be40e68073e03a881ce00b7805dd42e5a34383324100509568648037981c240e220733073701d38082884bd42de02d7808d60bef0ffd9a418200a12ad096c048817db0bf4c08288423024c02d7808d6094e43832383d0de80def03848aed90e0a04f217eb01f2d0a7263860800a2bb0bed95b28379a37b90de80def038181c181c7e071e0d2ca16380b140561055f81f710fc8afbf445f81f2d5aec89ee5afb06004477211b830c88a2f02798b5d80f96ad77458304014208010540b4a045d17d2a1bf10dfa86f4037b01c240e3a0e0e0d2ca2afc5f3c96650fc9040056c3010890f9684e0115d85f6ce6ac16380b14056103ee2b5d80f9689de16c3264290dfa8a2f437b01c1149f41005095686005754a104009142f7b42d7018490e8087424d28a1bd01bde0abf038301c2c0fc8894e4497012f508babb1209568600579a0bdbc0c24874043a121bd01bde07060385857104a7410050956866e4324030f85e86892e024c812f50e12870a438621bd00dec06f9038181c181c7e073a03a6038bc1d1c0e3e0d2ca16380b14056103ee2b5f40f96845e11aa223b908dc0b8e0281028bc0c5a85204291a176808420c7f467b8bae8255a1801129c8706437a01c240e660e6e039e012f50b78046d05f78172d0c5417760c00845d1786025390e0c8e0e4707a1bd00dec0def071701ccc1cdc073c03a001d180ea40eaf070f01c140b780612578b8263d0bdc2ef042fea198c0be817760cdc858b02c6816180ae41bcb423d219e50b8c0b8e033106888300219b9093207e4576221bd01c5c071d0399839b80e80074603a903abc0b78061257780bbcd0b1a058602b9019e517dc06620322868897728263d316469660cdc85ee02f9017f50cf285f40331019140c5a85cb42370502833721638163e0b0e02b08b7d40fb8898f470f2387d0e2086f606f781be40e080e77039106f2d08f4846e05c7061910a040a2f0279818b55aec05da033101f2d0bac8679467b96f6832401c0c0e0c070e071f81d3034b2858e02c5015843796898f43ee2119030c885f20279815cc18fe2d7603e5a5bd90a4a851402700293d3468142608028600571c0b99d09102e90424c010510de686fa437a037d80e0c070e03a601d1034b2861242c7016280ac20c3e03ee2b5e85afa1f2e080084014300219b9129c8706470721bd00dec06f3039e01d000ea40e1e0397039d81d5c04144309216980846046b061f0aed90c5605000280817750faa87e442fa02fb80bfa867942f7015c8175eabe5033d0207d0830b7620956860056ec8b8d10de80701038181c180e2a0e3f0d2ca1638161c058a02b082afc09e007e4571f211ac11dc8463428c0b92c097a8bef17228646430941c31460406f903eaa38f809e6b5b20c008bef0d20a1c4d1bde0700039f2ddb8200a1051470886f5423682fbcc6ec10050c008b5e02d713638200a1bcc584cb7a2086623c13c092ce91715a10cc4782799208028600570621374137c0ebf03be03d780f72060d079721e9109b023c1570c01ea50ac2048b108b04a98200215645c1aa2bb0bed818f809c219c6040fa1060082cb71e39f41e9a080284ab5701a114808a6075c426c0174052e023be0c00ad2516e2218400f2a07c443d128f0509b01f0c560c21554161c058a5acf066e42f7017c80bfa867942fa019895ed4100509568414424c0253909107066080284ab430021bcc1bfc0709039e01d00082884bd43092237c17de0432431585dd824c2c0c85ffa19b9131e845616e3a31dc0c78060a4dcaa1b690cfc0cbf0345819e50dd2067d46578669864fa720530641b82080084aa56d301e781e5eac9b51e0a14e414de079843cca5f6c20a6863e16c2a15d80dc086e1425601a2c0d1a06ab06cf01b4816ee2960040fa1094084817b6099d04014255a180109b02d2e16c3a2cbc0b30059a02dca17401cbc8e5f4398a1bd00dec06f90384839d80e102d8b42c7014e4095287ca42440637d6c2c12ad20fe9fc7426297039694ad30822f2386825525ce420a6863e025aa1b810be008b73fa122bb0270867196ba419b90c9008bf460b061d0a4722bb0270850982002414d0c7c04e1056b859350dc284162dfd0a2f0290a31dc193ea2cf0dc104014255212ad1cbc8e5f4398a1bd00dec06f9037981c240dfa0e1e03840b50c0828842302d601260129c8488025ea132008d22bb64f45a13c80be805fd42f8012d50d4a868b034901ac033c21102080084ab420a816880914094e4497012f5097c045d02112263d09c005ee1612817f5103e99c651c286b08200a1741605c10050956847e047f084584a741638591c2c1802e82bfd8200a12ad0cdc85f903c403f580fe204b80677019e00f3884d802e80aff51cbc8e5f439821cc50de806f606f781be40de60733073701d380e040e76073f83a7c0e0a070802de017cc59f6858e029c812a5091404144231811ac477c10050c0086480eae0567c082885a2084104235175e894e42eaa15840bb2065d42ec0182c191e2e3e08029809166ca3b5c0f100f5e07eb01fc40f388562029d013600ba01d5c084685f215fec10050c00acc4426e83afc0ef80f2e42b1014e809b005d00b7aa1c610e348e36437a037bc0df20709038281c2082d410050956ac9c422981d710a7404d802e80a5c023ccb2b032ee1a510d2ca1c191c1c8708437a01bd80df206f3038b038d80e622c89594507094385a63380de80def038a81c601cbc0dee03a10144d0a2485b95059016840b4413c60a74b2660802877958051dd8564aa1e790ac464e60802ac9003bc816a00ba0a7e20ac4270f508b193e856b94428255a11e93f9e615a08028600428927ea4289c1a290d1c86904345834780d2206e006ef01b74193eac33193d2c3157d1203f0b67044a0ec304d8204f04a9510e85d58200a12ad0952870647072383d0de806f606f781bcc0e1206fd070f01c14446c08ee425ea11a4082884ea45a90718471b21bd00df206f3038481c21115c10050c0086f303a001d1808288612488e016b409fc18b608008473423aa1090234410010954ac45040fa121512fc5fa208008402020c8b0ec239c1b810dc6868b068f9d90821988f04f31c1001103e88cf44170106423ac1a0464f42f7858622ffa17fe9d460cdb0bff4336a1b590db0868b068f81b680dda06e3064fa751864f42d7820a419b50d14868e4345834780dac06e006ef017f52f4a327a0802ac140c0123ae193d07314be52c0e8382a419c5b7c1870107e13c20c5218ea17fe850c4df917798efa04a98dc9970c8497238495fea75701cbc87304fe3a1bd01bdea7c20d1c0db757e705d015fea39790e60a9f43f8f0401430022dd90b7485a202d0816a40b544d8e0ac49c3e0cb04dc22e18af9a0bc610fe462f018c40bfc8db74dcaa34781a9caeaa0bc4aeae0bc6055d3b7717bb4783066d434521a390d160d1e0370037795e547089176c1090467415d815dc60160c8a70460aba19aa0cda86a5435421a2c0d2206e003782bca8336a1b590db0868b068f81bb40dc62b720ce904bd438521c2d0dec0def074701d080c5a184a576c86f403ab019f40cf2875343aa21bd81bde0dff06f719c88200a1bcc1bfc67220cdc8e5e472fa1bd00dec07520757019f433ccaea14cd412a90beaabf2336e965f407f040045ffa207809b409b6026e03af81ede0405020401810181c2b4c15bfaae580a74ae3e0aaa0abe02b001ea90f5099ad42b619af8336a19d10aba066d4239018d00f62844115302113019fc06820321815381e9cab500f55066d55a5819d156e42b7815ba044cc3d2c1554157c066b465f87aa95ac015755b8414c80c86327a0cda8f4e4335a32fc0cbc0cfe03d52abf50c988578027d010cc18ee27334c67065b515bc04e9038c214950de808bf0379891ccf43c38fd0e4086f4037b01bcc0e8007190f129fad82e8011b8481e1ddf55b1062e568d066d4298829b8193c97ba1e9d2b3d02ae819ad0cdaab3a433a233f855faab1b0883066d429a8acdc64f411c8566a866d5139233f91e2c12a90cdaaafd464f211050a64057e02c0016080ce886844336232fc563e04b54467881ac099c85b0424e82cdc0a86196a095484ac024a079e4cda4ac380bfc86d646d7a1b610d160d1e068f81b280d9a06e3032622df9581419b530da868b037001ba40c98866b4ce7a33fc40d686744c4806cb903585b0820022ffd0b2a05960b61055d55f72129096b294d14f48a830547a2af503f92a2f9579213640f60a8ba55ae862e064f214c40a6405341571a3af81dee07ad07af81ed01ede2a43556d0f4e9517216500edc078b03f501fd41fde0f7e43e9a95f8546c44722ea611e608008bff42390aa2d0b28060903b701e2c0fd407f507f7810240c060606155a03df908982ac402d42ab0825521b591b5e868b068f01a940d4404a1555b81f89123e04b542d42ab2855f07c280bc87c320a680635193d04be02f21f978255219b517fc85fe5548012890942a3c2426501a950d4c9a3b434581a3419fe0683036201b941a7e0d5f0360019ad0cd48494431a8174c0cb4854202a0016150a9c853209f106a04345817903f2e84be2f6d040045ffaa98017fc85fe5517226d809b80ebe077b81eb41ebe07b407b781020548685d002260a9b8094286a04345816a00d4a0d7f02f8066b4549a8abe0f5504aa4265012a90be004b5435329fcd0cda86a64d1da1a3419fe06830360054e836b21a2c0d4a0d7f151723af81dee07ad07af81ed01ede2a434507011300ba005a81526a2af83f8ca9220bc81f9742dd212f83e1419ad0f55040142dd22dd90b58666608008bff426d026d80f4685340a1106b0435921acd0d160d1e068f81a954bfc1d010e8486f406f781c0c0e1617532b3f07b105ffa19b5543c86d6434581b680dda10fe14f6219310cd886140305232f833a4a7ad540277fa095485fe550d212b14d8419b5542423c2435021a2c0db417ee467fa9ec8336a353934768d1e067f836dd4f641ba53388a5f60cda86d646d7a1a2c1a3c06ed06eb019d119fe19ae0a6829eb4bce81b691b6e868b068f01a801a9c8f0a0b749f97472f21cc1135e06f406f7875700de60705020a2117423d443f8335c14d02e188f060800a9c54352a1a991a9c868b0346834780d4006cc036b084d41a7e06c00347012890942a9aa05ff217f9539e299a02da216cd106e042b103f040045ffa19b5136c04dc0204060150d060cff02a70494820022ffd0cdaa97d14c18a6a8534c840806070a6bd536486340335a33fc53661edb47851aa90dad0534529d1f0e0d4504aa425aa8e1509ac17f90dac868b0365018d10234100117fe859502cb05b194cd016d10b66864c4ce621b591b5e868b068f01a280d44805653328c5f3ca30bff4336a16d10b66862214c6a1a040c888dbe434581a800dac8f0a08008bff42ff277f8372486d64305210ac0d16059e2d6306cd4367234781a3e0daf0351a94486eb21bb11a3c069106d781a914a2410050ba0159f4e16a75700e0685a22f8f10683e1904014eef8633832da8718437a01bcc378804144235027d811dc98e109afa28fc8e5c1001082c04180b85070b4c67237bc0e84447237baa53e3bd023d5520781c6121fe782a0e300dee03a104470cd0417380c6c8f060dc086e24371a1a2c1a3c0d1f035281a880db023c20bfd203f478506360deea1508255212b10b7c11b8c70c17411c141001139e99f637a304014cbf09d10ad34100109548bff420602278113e060a4e0f847385ffa1fd021b697070c1504015421a17780bc60bbf033303338523a0ece07bba1f710f34a40f4e8f066d54460a2e051c62911456b819d10dda868b034e81ab40d7ca2a20954a8fb434581a941aec06da025aa29dc21fc9a5d43b703df94e70879d43468903c32ee1a594362866300b0a85760fa70400425522ffd0d24069a034e81af80d8806d602c2a17f5300a84cb0f30a11cd082c048502212151508120a77430521af51a3e1b720954866d5427a1a2c0d34069d035681af80d8806e014690161515de0682025aa19390c7ca2b20800857c056b8a31c14ee28c94cbb220bc105c151a090a09cf0a8d0d77435ea1a341a3e06f2036e01a1121fc864303b703df94e70879d43e4a65a03e9c12a9513a8ad70bdb21a2c0d34069d035681af8515085f5025aa35394f620d1e0cbb28a18200219b50ce89b9546ef210181a3c048504e781af014ee151a0954a88e144a21a2c1aec19f9453b813342e1e6976095486c402c2a1334096a9ecf0d4d066d4341a7818255219b50958056c1432217e850e8868302c2a1b110d8a86c646c721a2c0d1a0d1e068f81b680d5406ae06bf01a501a6e286b21fd0bff4cfca1a2c0d24069a035481ab40d7c13e14200212a9080c04090bfc225f808b079da50a818b30200212a90d24069a035681af80dac05fd426001308151c84754239aa144cfb4a13d0d1606d63ce709ce02120442836d01bc421fc876e07bf29ce10f3aa40f0cbb8696533181de20fa70400425529fad095827f24203010241f6c856c1410817f90dac8daf436c21b650d160d1e068f81a441a5e0d3e037681a881a6e0d8f02c2a89c915dc0468024a0798508e6a7ba44bf04a08336aa0110d160d3e0376819d10954866d434181a040b0a84940363236391b1e8d1e068f81a440d2806a2069b81b8c0db2064e45ff22dfc09800475425004428255219b50d24069a035001b100dac058545ff21a0c098004c2023aa19d1088486ee425021a34fa0c2ffd0cda860a46dba34781bbc1f300ce904aa45ffa19b54fc60fb60305236dd30e477fa0800a7c513e5077f80bfc90fe436b21b610edc0406020483df94e70868b068f8903c200a8d371028879850f3a84660cbb81f4d482a651a095497b6434589cec3cc012d6080084aa53d389ec4096aa7ba4bdb217d40d161b95434927a98200277f80bfc90fe46d7a101808120d1e034a0442820021a951a9c868b068f01a481b6e10fe420301024221412a90cda8439021a09e44096a9005435321aa10d16068d034881a800d8806d60374834fc0de005fe53af816150d0619d24f16a77f07bf043f9372a85f53bfd278302ff21b590db2868b034881bb41b1e9d8a095484cd02c2a8e14362415f015ae275a0eff017f921fc86d646d7a1a2c1a3c0d5e0351013e4307807d342bc013e8328c8718437a01c980e541992429e019780aa099d1448f01508250419b50b0a8aef0ce9066d433a2125019fe2749094104aa4336a1334099405f5033a25ed90ddc868b034681a800d8806e90374012810b0a866102a1066a82600bfe8cbb8696532fc0499038421be41c6c05124289a13f009fa250d082904aa434d01b58f29418d03f941e8d089878c21fee844c0f8704014255a19b90c9005f90c698903c328c9753038c21c650e3486f4037b037bc0de607260395066490e40072d03ac814f00aa0a4730477210b408d80414425ea13a80ae0052542c9a1a1419ec1a2609b0828633e81002095485f00dcaa17d425ac12a90cda84b402b2015940acc0ace03b483b580f0c07ac03f403f7812be067003eca2ad84d6c26f1431a018d41fae87bd42262520936009b194cfc0f375365813604dd00fd74225a6c785ffa17844cbc26d30dee885411a3c06e2064f29b550d1606da0305218840c44066b42d9a375d1a3e1b3a0d6006cc429d0bff434521a410d160691037001ba40dba53620b9c0fd7422581360179c82860f7aa5205360a173808983f5e4c8678c60a64053403e8a1ef50af004fa1290210cc3c6285e34b1706004317017344cea84f2031489aad0a64053403e8a13e83dec98a44c860f37534e01ef509f407d15350244710e80997c0e850fd742f08941d09a09976080284ab430021920141c158c430e030dc09b015d6031d23a3d0e908749437a01bd81bde06f30384838b80e8006fd03828570c082885044a7386f2d08d810d4084504d302f1865310d8886c64345834780d1417bb427b0bff530aa16200af007d14299098a44c860f37532803f5d0bc2265d532105a0c4cbc060a49c721b7509e80691088ca1a40deec139499d41ef52902a56a426a065314a0e86c4436321a2c1a3c068a036688f3d0a6499100f7a911c43a021d090e8886f406f7837d80e0c070b037d256b9321263e8269a44c826a0653147829bbf0d89197e1316a1bd00e1207260395014f04c6005534497898b10e0a8def0707a56b83002313c0bcc5bd20e0c569a080284144a73a2e08219898894afc07bd51e0a134c08963cde1fae85e112cc83cdd3c6206004324078690de686f40747818e90c1631da0c00864812cc01ef50a682604421988f0509a60f374225878694b4686f3430581bd01d1e18ea0c00a5c752fa06531478286c4434581a282f6417bb079ba13604bd685e6062785ae4b6dc180109a004d3026a03cdd4bd68c4f12ef21778b7a466490de8070612f0095ad0e14870b437b037bc0e560e4e332106f54ccb06f885ffa18010cbc0c4f0335a56310dd28dd6430981a2c1a3c06da037101829193c86400ad0a19080e0687d1437a011b80e4614c2080284ab4300219201fae85e112cc83cdd4b3a84d012d1a182c0c380c37031d23a3d0e90874a437a01bd80df206f3038481c980e5406fd0384014f02b1c8550424b024bc094804bd420a21174211418010c900c764ac623a3d189e66e63298a3c143622684cdeec134d225c28384b2025431299895f109a0197712260f378219895f81fae85e10f18a134c3c4a86f5437c21bd80df2072b0727814f00aa28550432f02478f0f4447126c2663e4a86253312ab0287d09c0256a488e21d010e8886f406fb01c180df4256b079ba134c0bc6911e179c815e1fae948142f0813502a26133a0ca621b110d8a86c646c721a2c0d1a0d1e068f81b680dcc0dd603718444064f418010c900718438e21bd01bee0726039501d003324874b029e04470189e0550431c2184c29ca04991e6f05320299814d40fa28f8f42bc013e84a6617530a40a31bc22388c6e03a024ee00de844820c0086480384a1c290e1686f4037b037bc0e300e8f0395839380e840a1f429e044700c380551462786389207892f01fae85ce1278a13c809f804fa03e8a14c84a240f37426981789225c65dc290284d4127e0941c3ecc10050c0084ed041f818492332129a0bc20634055b065310d8886c643458347847e28dd6032c066c8200a77a047aa8718437a01bcc082885e1122583cdd091293820a248718471b21bd00df206f3038405d4c290284d4029a8937d0bc2244b079ba12640916129a0932129a0fb2a4c9079ba815d0bbc0ab6031a065310d888d8e46c7a1a2c1a3e06910345034dc0dc606d9102b0327d17fc8b7f08eb05e2043f01568329886c44363236390d160d1e068f81a280d440d3740a72427079ba134c2ea605cd121ea1c610e32871a437a01bd81bde06f3038881c8c0e4c072a03a001d480dfa0720039481d140e9a07050396891310a64053302c101f451f1e8578027d077800bc6246d456f013a40b26a4850300219b90c900612523aa10050c00845e045f891cc08289e874235018a89a0410050956866e42d0819700c3c854a467b01238091a0679420a212f50d0c046a024d099f8292a33d863fc10050956845e045f81051093412f608008401429e066490aa0865e048f091780cd686e9437621a2c0d22068a0352245582002100521fc86da436ea1a2c0d2206a00348012850940848104170207d08460414427501178b7ec178c488e855d087f25c34ca642ffd0aba194c4a72a1b191b1c8d1e068f837580dc649f60a269946028928f5409c007d14279013f009fa07d9429904d9c0ab4194c47c7a1b110d8a868b034688fc51ade063d0a3b197702e6890790a64053303e8a3e3d328c85e621e524164379a1bd00e30051251ea81f65482090124828a13e1c6d05124bc681f6547dc84d4480b0401430021c250e1686f406f781c601bdc07420f5885138279185e830028fb90de686fa437a037d80e3007440ca3014490fa284f2027e818490c2623f1434581b10156c653217fe86da0a43917b85ffa2ad8329886c44362a36390d16068d068f81b681afc06e3087f032790bcc2057438421be41c6c05134ca3013800fa28544432111ec83002144d0a24978d4276013f49b1480fc40ac19701e6f0bff4537014e00fa28f8f4321018f430541574335c157433641798ee147888255412a90cdaa24551dda12d00f5888ea44da222d115f015711d2424dc20a411ac2e4c1c191c1c86f4037b01c980e52652218ee148e2f7419b632ee89ae0385288d5470886f60252827f81bfe10ca0954979d116b88b24096a8bff518622ffd0c021bf7434588e4d0bf41ea8457788e440c82327a2f6c17f60c82720a17fe86e0437126b750d160d1e032081bc40d6406844312850b84ef0422834597b68200a40d8255c10050c00a34f42d5016a446d089af0ba9a7f1c0e12870b438621bd01bde06f90381838fc1bdc0e3e020a211780b44047845bb25fad0c3861b2080284ab432408bd046a804bd445f811e90e068704437a01bd80de606fd020a2168809181c2d42112277831cc1c25462a86f4022f01c0c23d410050c008648119a226bc2ea69fc70384a1c290e16870c45b7a16e90de806f606f781be40b4205a20747839bc1bdc0736031ca1051189c046b462d22f4119682dbd0e609fc746f7822fc99dc1005095686004324016840b442315025ea22fc08f487034382a1bd01bde06f30399839b80e60041442dd211ac0c728c4e02de05c98200a1c250e1686f406f781c0c1bdc22d008f305e30eb91a914577817d435a6060a4d7d05c9836d46aed131e867c18ff0401430021c290e1686f606f7837fc1bdc0742020a218490930046a028004328255a3a3d0e9286f406f781c240e0a04bd445f847a8200a1bcc1bfc0414424c011ac219410050de6073c020a212602ee4174023d412ad0e068704437a01bd80e12072009a084bd8bb2a1a2c0dc0414e0b48108a08f2847a422e811ac20a41a2ced4c1e990ba405bd3ab504e1115d850c8352a1aa10d160691037001bc0193ca27b193f0539457f05e31e5d08bf0a4104aa42560157115a41ac10d64868b068f01b680dda06e22e61179d02e908a0d1a3c068e0359036dc1b9c0dd602862142d452c0c9f437021b8d0d160d1f0376836380be005fd45ffa19b50ce88cff0341816150ad806694617865a820022ffd0c2c060a431286fdd0c4609ef034583279103e86a506cf01b850834041c034681b48371879de0d8c06d5037103778193c8c9f513da1a2d138c2ffd0cda86b00dfb814310c2c2272434101a04d7d419d0336c89bc3cdc17f609549e700cdb040045ffa1368136c04dc03d9810200a1486b0435921a2c1a3c0d2f069f01a940d560d7f069b036bc0dc40c9e464fa12a90ab805e31128a12b00be07faa0954866d425aa8924353297b603410190cf01412a908ea9e6145bf9a0a820022ffd447a84da04db01eb00f66221b0a15066d5116888e10ce0055c4455055c44190c4e2eab0462383b07094385a1bd01bde070606f705e204a7c1b80ebbc436d0ab85e7632ee815e17fe994c436221b191b1c868b068f0347c0db41ab4035901b8c37e8182a1c1c86f61ced06b0435921a2c1a3c06ed06d781b883b24327a17fe8daf436c234781a3e06cd03719dbd8336a5e7417fc85fe4dee27aa10d160681220b0bff4336a303c0c1006500328819480ca60671033903bb80f24079403dc01fc00ff00ffe0302833784222a1ca10f4217780954855c0334a852d0958859643cc055c34fb04aa4256087840ab821650cd3211242ae019a50bc2212806eb23fdd1a3c0daf0371032790c8004d80225869650e0c8708437a01be40e120733073701cc50d4c10cc433885de02f1815700cd285e103d0a84a00dd28dd647fba1a2c1a3c06a50369836bc0dc40c9e43200136034b28706438421bd00df207090399839b80e6221a9084ea17d8f39c12ad099004bd4244086800bfa85f402d4017410b9c17b820a607ce42b819f18255285c10958219550a201e85156e80fa0954855c0334a80f80dd28dd643d0a1a2c1a3c068a06bf836bc0dc41bdd02ff232791fee85f402650190009b01a5a02d4017401f9c8abf0ad321c190e1086f4037c81ccc1cdc073105c7a2dbd0b4016f20ab885ba097c801e095486694374a37590d160d1e0352836bc3c5612d6080084aa4374a1ba91bac8dd7434581a341a3c0d1f0345036f80d8606c606d781b880d6605fe464f214313464142e0d6406cd02862142d37c21002095486e946eb21a2c1a3c06a5109904b5833421ba50d16068a0dee817987fbc5f28ad3410010d4406b20251212850a18850b441b19cb825521a800dac5e3e095486c606d781b8817fc8c9e464fa130c3768161608e4844e0bc6066943d0a1ba51bac8abf0345834781f9c8d7f06df01b88193ca11842ba068fc322467790ae619120e1086f903989f0c825f1fb582f187a183e1a81540f4285620f15083210bbc20ff5081265dd0e168def03a1044700bc23fde0bc20ff74d28911c906d82efc34b29a51038321c210de806f90379838d80a74040142552144d0a2484e00279082c81f7c8ab60334a1ba50dd4868b0346835fc0d3c0d7e02a2215190af8097f0242a1538082a17891f9d05900cbba1c250e1698ce037a037bc0f9c871806f701d080a2685124270082c81f7c8ad7055b04cd4334c82404140a0b342c8065dd0e12870b4c6701bd01bde07ce438c037b80e84051342892138041640fbe456b82ad899b482c0334410052a2e18020dd28dd646eba1a2c1a3c0d1f0365036bc0dc406ce05ff2327d40d6053a1036209382e81797826c019a11bac8dd7468f0347c1b5e06e2036702ff9193e853a104003fdd0ba005e62f2f207e026c019a11bac8dd7468f0347c1b5e06e2036702ff9193ea08007fba44710bcc694616fc16d2084c207e0cd086e946eb2375d0d160d1e068f81b281b5e06e2036702ff9193ea06b103603fdd223885e637cd0b7e0b61040044270b4f8200a12ad22388bce03a021d090e8886f406f7837d80e0c070b037d065dc097a84a84254a1254afec6e04200c75e020041574403880fa08ea9e6c3cc304aa5024817f9372486d842648347c1a6e7986095484ca02661e6785a785b3834581a340dac06e0036a07f882ff4516020041001095485e30334a67450dd28dd6437621a2c1a3c0691034501a940d6a06b806df01b180dc406a4084ea3279193e84cd0265013300c8885854250a1281105c081f42130293d0a341456095484ac025f011c8400e85e21008866c8200212850b68842b222304004374a37590dd8868b068f01a440d140daf035219d285ffa19b53f6a862e0ffc219440ca40cde02f1815743f4a19b20ba27f860af40af7064785cb8336a17c00bc6055d05ff262380dac8daf464f21a2c1a3c06ed06eb17a1867f066b835821ac90d160d1e0369836bc0dc405fd4f370c9e8200a14e80898111c43a021d090e8886f406f7837d80e06070b037d05d4c08f4907d3f9105a03781183239610401429c811e908f2845e023484148fa484ab845f04148fc304ab820022ffd09b404dc0202810200f46856003d4212080ad8054346bf21a340d2606a106d71ef785ffa19b53e888aaf0fd1a19440ca40cde3f4f0401430025bd50a2489d60275151582f1819a933a299fa0dd31fa04fcf217903d8c7df83f22066d42f187e650dac9f28313905e30f981ecb8200a12ad0ba01f0c4fad1f6d845f19c98255a3af81dee07ad03da01ec50f46844c029d017403e188e5e439821bd01bde07090382812f52ea6708a08008bff450707db909b409b60fb9a36bd1a3c06b2031a85098f6d2178c0c6a1bd00bfd0a6f191f05e33e370e5e439821bd01bde0709038881ccc1cdc0705025ea5d4c17de046d02e4211e511de85bc4587822f8ce5412ad0de686f546f721bd00dec0def072f039bc0e16073505b7212f50b400bef0236816f02e441c241cdc04bd423682fbc2e4419b53e328cde3e810d3f0929040045ffa178c0aba1f30426d026d8080a04080f98a18d40a129bd0035925be42ff47bd8f15c12a90cda9f2802ff22ff93b768683026194998336a1b591b5e86d84345834781a3e06da06eb01b8c21fc066b467f0c9e831a87a70f0fc2ffd0cda9eed450707c0d0ca2065202f1815740cd48dd6468f017c0de1c1740f0cc1744bf3439790e6486f406fb01bcc0e800e373d6b066d42f1815743db884004202810203dec17ee434581a480d4004412fe306d646d7a1a2c1a3c0d3e034a01a88092804410943040045ffa7b200aba05e30f6ea1368136c07a3431a814250d6086b24345834781b5e6f4e0cda9ecb4c4e06d6820022ffd3d9684da04db01e8d0bc6055d031a86f4d376a14260d1a06d437c5068b03699e6e8336a15742e7e79ca17fe866d4304019440ca407c342f1815740cd486e946eb21bb10d160d1e034881a281b5e06a40bdd97f18200a18010a7416f54289213f409f860460dda8dde4345834780d7c06bc311f066d433a21bb51bbc868b068f01b801b6e170c0dfb8327d37726e562f76868a434621a410d16068d034881b580dc006d4036e85c30f3ac10050a1c04fc02a52123820a412ad0e12071104cf84bd8255a1c240e5404bd42bc85548cfd06e08ee18674838c21c650de806f6039301ca40a7a7892090404830cb50b770b8309cf151d0c9e4f37017c02fec178c21fc76ee098617a82fdd066d434085f68200212850944884f3b271c0d0cdb1e614250a5e6469b4112c30123cbe18fc19f6173c11d20d4a86a6434581a340d3406d6037001b5008e8847542ff22ff916fe1dc10c9d1d940bfd19b7436d236d91b6e9dfe434581a341a3c069d035001b300dac06cb06a70377817fc9e3402f801001095484b5426501285127e855a024321008106e0b4f0b6304aa4336a5de0bd5c112879bc18d03d8c1fd00ff490db4b8399b782f80bfe83d0a11283e1c112875bc1e8d08941e5a3362100615bc04e90a9104a14bf88132825ac14d0ed7c19ad094286ec434886a48cdb040182d405ba8200a12ad08a4045403b0a3b390ec68538027482b78c73c12a10952892e024c1a3e8200a12ad095084a942448243cbd7c602408961f020cda8cfe046781538d5c41b691b6e868b068f01b581a9c626e08008bff426d026dc9874122809105f96080084aa45ffa1034081c08f7023e018290940985f0db50706438421bd00df206f3071b178d832182bb83424634cad1c1c0d0e0a86f406f781bcc0e80071a33411dd1437021b8d311c868b068f817c0ec8419b5193e8c9e431e075b50c8206744376a37790d160d1e037281ba41b6e444233f01bba0bca3cfa0954866d4340813302fb416d10c2a327e17fe9bd3434581b800dd20c9f464f219b10cd6861403109d6d831105b38bce817f937a69bd0034586fdcd48c19b50dda183c4577067482748a8f834581a9425ac2ffd0cda9d67064fa32790c780b7f023aa702434d412a908b21a1c096b06a80bf884b582660474820c881f8336a5e942ff41b60be4c2ddce49c1001095497740ec005cc10dda8dde437821a2c1a3c0691034d01a380d505da6080084aa437021b910d160691034501a94bbac21d8bf9c2ffd0cda8c9f464f262643ada86410311019d13552673e17fe866d430526e550db4868130af0400425521b810dc8868b034881a280d4a069c38c11950151f06810bfb05aa0235906a8200a180109ba04de04df01df00f5c07b003da8183409b01d45431b05c310f648db745e70347838bc8d4e2e79063c2e5705e50255a19b939f407b2429c87480193e8c9e4e3da626418ee06400ba2022fc1e9e9d0e42370297908ec11cb439221c950de806f606fb038fc0e14073403a981ce40a4284bd42de017290ae205f80cf3040045ffa1b810dc4868b068f01a280db406b2036686f740a169bfe0305227bc0c4c081f42ce90518255a327d193c9899063b819002e880f4f42370297923968724437a01bd80e0c0e3f038501485097a858a2a650b5f0e3fa1158080084aa45ffa14e4089605d0045f872dc39a80c9f437021b850dc4868b0346834780d1406a5035a81ae01b3c06da036901ac80a2a0b7702e12170d0be004b54e4f818290c300b3e0ce3081f85ffa18f0395e86ed4377237791bbe868b0346834781a3e06b0036401b440dc006b906db81ad80da00c9e43052145416ee062303208727c33c21805059f85c18255a38fd0e4086f4037b01c240e08708e32de327e0cda866e463b814850ce8858a02b8819f80cf2875243aaa1bd01bec0703038301c3482d412ad099004bd4384a1bd00e0604794232011b81e9e864202bb0529825522ffd0cda9c81431e018290ce88641064f21b850d1a06d202e0a17c037b604b54577832f83424327d329a170a0c900539022581740e23c12ad0cdc8c9f464f231dc0c7806400ba205d291e9e8e3f4391214d80de806f9038481c8c0ea407100297216180af40af6025ea19e5091005f2131f04754e1084748324018b80c6c0633031805c310f6486da46dba1a2c1a3c06c40368835381b3e04d8029c8112c0ba00b770e16a2cd8387e047a438221bd80e40074d029025d290ae231fe095484ab422b022fc0b8485c1463b817c0372a84b5426402bbc097a85854384a2b580de80e3f0a4304ab45bb241fd1cbc8730445f81bd01bde07090382812f508da11e632ec04592e1306da4345869a82b8012200be2263e26682a3a380c8bef097b0600432402dbd16ec8628061b0639833721d481d5e642e22ac65de0d066f8a0b500b9f16df06230c15068b036d01bb4b95c1005095686f3038481c4408289a41097b092e2c4506e0437121a2c1a3c068a035901b34df6c2ffd0d6006e00285a188c64f42ffd2e7898624352a188cde14650d0a16840045ffa13980c301723103f07424d28a37bc0e1665de2e5212aa0b6885b342160107040fc67f020041bb40954866d433a25ed90d02068302618510864f417f937a05fba083816d20cda8681067f832792e2019ae111c23ba0c00866e432a019585d7469652f962dbe111c4d0e1b5e2ffa0d1606b00a1705a816df068b034517b2837a0e3f871701c8c0a0a14c217fe8616028626ad10d161ac208008bff4336a6eb909b40f6e35270bff4336a6e8c0a1686b04359a1a2c1a3e06ed06eb86e3833a42ffd0c460a4e0dce8143137201ac217fe866d430b06e550ca206520dc801ba4334c2ffd2e8019b61a3c36de094299b20bfd068b06df0644832881948334c2ffd3706060a44f79b7d8200212a911ee047c049f077885ffa30bc334c12a12bba092f0829044b0f1b040042552207d096a84e405ef81968334c100109548bff4336a6d310aca1b560dae21b810dc49add4345834780c08068a06e781ac81bac050c4285a1398185e081f427b062d10d0019a60cda8c9e4341068b8350090db31b7040045ffa19b50b2a059603fa06adc193c86820c6d9a80820022ffd0cda9aa8466f819c036629053431f01b810dc286e24371a1a2c0d1a0d1e068f81b480d640d8e02862161509b40a360bb2a1654165c170a08008bff4d8ca16500b2a059603b701fa80fea07c94d5b819b5193c86810d5b012a91a9c06c606d7816150bfa8ad602f7017c0d7ec12a917fe866d4d6986b74193c86810d7d014310d6086b24345834780d4a06da0363036bc0c14858542fea3af80f5a0f5f03da01e9515ac04c302f7012d5099004d834130400425522ffd09b4179d0305217f50db48db646dba1b750be0068b0346834780d2206b0036101b100d580d4e03480142d0b0a84b54cba8207d0850042a099d040045ffa1b810dc4868b068f01b680d64060a426d050c825522ffd0c780c9f437021b850dc486e3434581a341a3c0d1f06cf01b0c0da406b206c702ddc0a188585430c013940b8484c10add0715071f813c0292c124c26741b891a3c06cd35370bff4336a1b680dda06744ca6266890d8c8616068f01ac828641a2c376c100117fe866d4d4c86a450b2a059603f401fd00ce886ed434581b3020a2044b0fe5040045ffa19b509b407ac03d98143131381ac217fe866d4bce8436c3510060a431e0327d334462760cda86da46dba1a2c1a3c06c406ef0653033a436fc0d6206e1344b04004255219a50dd286ea46eb2375d0d16068d068f0347c0d1406a506cf036f80da406c6037101acc213a8b77064f214310a1686444527013d00b0a881f426181304083817060800869e06bf1a2282ba0a9e8200a12ad095284a8424501220125c0498206d04014255a1d010e848744437a037bc1bec0706038581be8095284a8449701260347812f6092a08df133f04f30a9d04014b1204ab848704148352a51c4353412a934389a12069ba687c2c2c45d8358413d040fc13340c888585427a19d3836b236bd0db0868b068f0347c1b7c06b203718142d193c8a4e0c89054442a2a20d8242c347c099a06d80bfb04004255265d808e884cc0232817f5103e86d64345868a8255236391b1e8d1f0348834dc0db20474426605fd8221810050956888e020a21bcd1bdc86f406f781c380e1604bd424419e8821c193f8ce605b4834581b4c2fb41a340da817da0800882f139f054442a2a20d84e7c12ad09528706470721bd00dec0709070f012f5117e263e0d6286b24346834780d8606c632e304004285a20bc284c15840cd28fbe4374a37590d160d1e035281b18213a856c0b0b1975103f14582fe305e30c5b066a836601b580b608b7e17fd042a103f099f449b04148219041482490a9e8b7c040082a70fce834586a58cdfa13900a18882e0a870400440fa59b909ec04e50a13059c0c1506f433250498082918d517ff088e02218414825022ff92df21a8a111e0444082904820a870b3f0b810aaf0200212a917fe89b6026e01eb00f6604b542ba0247c2a6c65312e1853be0802860045370144d0a2489f704fb181182d1041482ba0247c54f41bd80df2072b07279990839301ca80a78154608028449022304148200a1c190e109925437a01be40b4206f3071b01cc40b72851342d6013b420a41bcd1bdc86f406f781c180e1615a64bd504ab845784758271013902b741bd8385415343c2415b82c2c1360a40c65342e1c4c802204609a0ac406351efd0eb742b107608c670657d091009ae0254a1c21324a86f904eb19478255a655d097a849804fb016b011bc04d52d5304ab4c6706099097a8e36426a824b8c8e45e88394c1de1089a1df62e141b860954866d42b2015942c2c14f42a4c38d8289c29b8c8d44b2c88e413e02a6c10010a1885094213010f440fc10050956847e047f0253c3bcc1005095686004597816601dbc078c07eb01fcd1fdc05b942f1839790e62879e437a01be409b00709038410d7830021c190e1086f4037c81d001c6c061244fb8512837c81c20254413e8289412ad0e80874143a121bd00dec0def038181c480e1618e1025ea24d84cfc63bc30041a2033cc1005095686f3038481051097a845e02460148126f0108a080284ab430021c610e3286f4037b01bcc0e120740037e81051097a8612422f0168c9de411303d941c611c6e86f406fb01d000e64061242d085b98289a5e7c29041c15317c8def04fb97988ba9822fc4774132025ec37f821941bd80e24267e312019d20de81cf20c0086124c27263003a0418c818be182a0e0a98be4c2aa37bc09fc5e620c0087094385a62b50de80def038c01d080a26851244eb111d8230980c8384a62b50de809f6254706004381a1c150de80def03a001c68316a184a2df417fa13ac144e0cc219a60d165fba1c1c86f61c3d06430577052982e8847a8200a1c250e1686f406f781c601bdc604a09a204d20269840150d1606920366021fc2d8c19b50dc0868b2fdb173c0bfd06810bfd063c30c7066d4299016100bfc86810322219d11b7e868d0ddd0a770a8706e04371a1a2c1a3e06a5036c05cf05ff4620c0bfc8bfe42f8187b85ffa1b590db0868b068f81b680dc6186f0c1504aa45ffa19b52f6c868b0370061bc0c148db7468f035381bbc5eae0c64063c0c9905f02f6d04ab4337211b80ba0047a42c6014810ad428be08dc1f560c64327e0b08173c4c2c0c9e834586a08255219b50ac8056605670534cab74569c352c554c2ff422fc25ec10050e068705437a037bc0de6071a3025060049b3818490a2692a10e810401438c21c650e3486f4037b037bc0de6072003828105108bc04ea301f066d435a81ae00dda0515033a2190c294417f5305e86d645bba1a2c6cf417d02e5c2ffd0dac8dae434581a340db406d20305218f02e1c144d0a2489f726cf0401438c21c690de80def037981c240e0a60560dea8bb6437b073d822607f38381838fcc07c10512ea6045e11dd174808290414427686128292a1630477411303c745d4c477429b80a701f160898044a1e7d0562055f0f368255219b50be05efe17fe860a46db219980d1a06f20d090aff02be0a9f8291a161852fc100108ea84c4424f020b8221410d840fc1a68239c12a917fc84c00945066d43768674827805218324039781d1e5e9e2fa411d62b8812a20b402dda080284ab472f21cc50de806f9037981c240e1011370829068a434721a410d160d1e034881b801bbc06dd2e61042408e70400434501bb4103e9730421217b98398a1be438445ed82ff4397921fe10520dac86d843458347c0db406ed037197a6825aa19d10d5086910de11593080106430ce90473437221a4434e412a90cda86a5037697ab8200210d40874207e226c105208008439021a081f8bbb04b5826a826b825ec1a082c2c18e45bb443f8b9841a0433a412600b582ede0dec383a0cd68cfe0ce90720437b0719836b21a2c0db4170c2f0b0d1e0d45071a0a2510782ea106d6436c21a2c1a3e06da037681b8cb9841285099417fa0802851342892275c09f81052080284480222841485ffa36bd0db08d1e068f81ac80dc6050b42862327d193c8623030b060a82f002f7c5ff417d433a41a70bb4c1001095486da46dba1b750d160d1e034881a681a9c0690023a211d5115c04582e13040045ffa1a280db406ed0b9821b891a3c06b202862142d09c404e3040fa27bc3054105108d605aa0b9304ab426b026bc25ec100520c2108d08290401420e820fc0a48858b0a4504ea0a270c9f464f218f417fe866d43210190c0c14867446dba34786ef412a909a204d2096b06a546a721aa10d160d1e034881b801b6e06f005ffa19b5193e8c9e431e818290c8219d2099a17da0dc48d1e0d65068b0358050c8b2f860a8216105185ffa1b111b1c971743458347c09c606da0371818290c84327a0d8886c64345834780db406b20b8605098b8206e282c2a1a34362c4cdc36242ffd0c60583e0d1a1b4a096a8465103f15530db50daf4335a34786eb413182eac18f820a6845a0370a4e4051f4168821141b8d1a3e1b621bac8d1e1b5f05094213050c82b80523829d05138255219b50ac8056502b302b380ed20ed603c303c3c0f5807ae03f401fa41fbc0fdf04af858382d08862e0b4b81ef50a6816b902ae010050c0096d70b6404a88200a24782d9404a94245010512b1c07e04b6601f4514de44ca09e616210a9b0401430021c191c1c86f4037b01bcc0e8006fd020a2184929ce061c061b81089080286f32bfb042302ae011ac2d588a6f03e8a5ac00b545aa60d14207e123c092f03f0213ccb3fc5a950b6a04980254210c90e0c86f41bfd040143002419908f286f40382a1d001bde0612470781cc0186e04a842180b6f8200a12ad0a741131088e21d010e8492cb437a037bc082007060385845540950846b024a823b92d0412f62d0059c609ea45ea08ac08bf2b4916772385040042a6a35fd0d80868b034681ac00d1856ca0e0c86f406ff011ac093005ac086504014b2e844c8aec410012cca054d49ba21a2c0d2406b00285a10942204100117fe89ee027b01829103e86dd434886908298829bc0a72053a03e8a3e3d0f7a9640427a859390c661487450781a2c1adc4c3a0b9a56ba08008bff440fa1a290d20868b034881a480d6006dd02200182909c61432080286004b1921c190e1086f4037c81bcc0e800731020a218490b4605d016ed04a84254a24782c56162102a6856983f04100509568aae02ac81f810fb2849604878122481b4455825ec100117fe8d7f436021b050d16068d068f01ac01b6c0699035d0293d0a5088ce4212019080a1686330c1504014255a13c82bf815e24537814e80a088e2e4717a1bd00dec0706037a81c28095095c60953048a0829040143002217c086204a8438321c210de806f9071701d000e6206124af1214c414de053a0281a1ef52bc6862e061b82dbd0ab805cc2b8705d00b75158603dea14d00ab806352bad04ab4254212a5092c090e097b041442e8108d8ace83cdd2b5087034382a1bd01bde06f303848383c0bcc04014255a12a10952885f020a22438125c12f608008bff43002108c0a0209fe030921f450c26117a030521b690dba868b034881ac00d20050b4ac8850982a724944335c2ffd0c7c1053495021b8109c64ce20ba0549e0d161b82093205e6095115901f1f05d10230847a832101f450ba0046e08f304004269816150d8886c64345834780d1406b20285a21b810ee207e105e207e0c7c139120a70499095106f60dfb06004324018490c728740437a0e8f8200a180129a6156e4287018a42238903203a021d110de80df6037d054b10a64053303e8a3e3d13ec0414422f023b908d8052b27fb14d50aa925570156c07d94ab28144d2910055d1e6f1561427601bd00e0654c60c0086f303a0055680c2484fd02ac07e08200a13b409d8041443eca13f00aac1f820d161b5a080294f74270054481e6e951802e6854ad0c26153144fb813f80fa29383420f010510de68dee437a037bc0e0c070b0a9c83e3d0c7a4a82095684e9045f81f65097a933a42ef024b8254418010c24874446fb01be80ba053b22a4a115a09b384a947c7c53b1179c418608008bff461f027dc09fa060a43e8a1f811b6c868d034c01ae40d8052d6179c44c609d809d70309213f820a4196499b42ffd09a605e302c2a1b110d8a86c6434581a341a3c06b8036d035bc1bac066c4335a53ec0c149374031081f810a5004fa0fa30bff499d01850296e1f660a2685cd0a4403cdd09a614e542c2a18f01b1c8c9f468f86e38200a11e508f4842e020a2117827263e3e17fe84d302f1816150d8886c646c721a2c1a3c0d1f036d037580dc6060a4335a188464f41005299e12ae080284ab4317052e90a64053303e8a3e3d13ec09f709b3840c80a268718438ca1bd00dec06f3038481c800828845e0477211b00a564dda294007d1431894b2828e813a47c7c293d0a9a884f119d14874345835b821fc8db6434681a600d7206c00527a11900ba004794381a40c90de804e003a0130d827d027d80fc09495079ba134c155e0585436221a2c0db443fa0c620558087f24dd11b6c868b0346835b80d3006b903600179898d4117425ec179899042ffd0d7006da0305230fc0c4014a217fe8fd742e704e501e6e84d302f1050a028ac07d14a362317c0c64060a436d236d90d16068d036b01b500bec17fa28d4055d0b0b040045ffa1b110d8c8d8e4345834781a3e068a036d01b340dc60c9e464fa19080c14861502da221bc0878207e287a06340a29215749ef43e3d289e12a6143f0718437a01c740e460a2e0237014b514bc8578032001f81193c8aaf0371a16151a3e363a097a846c239704004279013e80fc08aaf02c2a1b110d8c868b068f01a281afe06a20366815350920081f421e01289106e06340b6906004299014cc0b0407d147c7a18d027bc84f204fb027dc09f4136703f024fc5082a045e09a121c0d0e088705437a01bd81bde0740037e81c800e3406124289a184c0c340c370292a108915bc048109ba21f650d1606ad035f0273c2a1c12ad0c008718071f8144d0a448520430d015c00c2484bd481987428200a2ffd0c008414437d237d80e880612430984dd10d1606d60374817f90cd6866002fb21829271e1b52278413d6050fa275809d213b849dd84ed03ecc100509568718438d21bd01bde06f306ff01c240e460705020a211a811dc847949a0222fc097a85c4049b0432827501178143e871a46f781c149a1412302114138009d2133a0fb30600430924d309d141bd0381c100117fe8c3e030521b690dba868b034881a800d7c06cc03480456d0908081f4437816cd0856128609568600430924d9d0e828742423501bd81bde08ee439201c2c117e0a3f239105e52661045609a81135894f051e83468d6f83468db685ffa45e80c148400436d236d90d16068d036601a600d72499e11dc84640527a1ae10d72868b034681b801b6c0c9e48850c9f8390a37bc37f412f50ae0148217fe8d7f036d015390cc0182a0d7c06d6037281ba40a860bfe433622f7832d410050c0084ea04eb010510c2486fa46fb07448200a12ad143e8718438d21bd01bde06f306ff01c240e46070509a18105108d44d2a0dc2863e0346835bc28f41c0d0de81d0211dc847949a0222fc097a849502e20432822f011b8477415c0292c12ad11dc8530445f815e825ec1c1423d42ad80cb04cda0c14868b0db5066c42a221ba90d1a35fa0d14868b0d250bff497ea18b818be0632030521b691b6c868b0346835b80d3006b9036004c7c0a249158256d04f2098d2108c13ec08ce22030600495b04b2c0a2684e0098681f4513ee061244eb03e3d0a66063e0a3b04004300214c8149e8528446721924109e051d07c7a275809d2061243eca13f425481f820800860048f584a701f1e8533095304ad80a268a1f4314813c82596061243098178425b286da46db21a2c0d1a06cc037001ba40d3006b906df8327924d08bff4293013e80fc085580335a188432242ffd257e860a46bfa45e80d1607d1437001ba409f40c9e43f0218840ab019ae080284ab43a021d090e8886f406f7837d80e060706038581be895542ffd0c26060a48bd01f4509f407e04330015602a74100509568718438d238d90de80def037c81bcc0e120705038401051095084a9420e92438270018f8950415582a6c1c6028941bcd0de81c620a3a8c9f46b7a1a34370c100517fe8600428c043c82484124f093da13a813ac04e9020a218490fb286f3461f01bd00e0c04a9424081784156c10de435f235f90d16068d036d01b840dd4060a464fa1850336410010c008513450fa13c80c52061243098178424ba86da46db21a2c0d1a06cc034c01ae40d80126303e8a293d119c8429021205b3890b813e8095087e0448f0156087ac2ffd0c14917a03e8a485c24ac891e095104fa03f02156021ea922646bfa1a2c374c10050956874043a121d110de80def06fb01c0c0e0c070b037d10e5848710e08324014c80b0407d149038144d143e89f7027d01f81242e04a84254a2478090210f546bfa1b010d16068d035681af80dd20db60910a1bd01d1e063845ffa184c0c1485e10330066b8200a18010de60740020a21849082a048903098273c86e410050c00870647072383d0de806f606f781bcc0e120740037e81c1408288612461b90fb8200a2ffd0c0084ea04eb013a4082887d94379a1be90de80df6038301d10095286124240830f821bc86be46bf21a2c0d1a06da0375017840cd886580c1504ab43002108c22b011c508e3214c80a6607d147c7a27d808d40a1f4289223b913ac08bf051f8472d0de80706025421254097a870a4385a1bd81bde072403a102979189c184a095687090391812f50af414b608d647060e0a8def0707812602544180111dc845608ba84624143e851242700187023640f8f428e235bd0d1a06e120a70400451f813a40fb29197437021b850d16068d0345035f80dbc081f42ce846850c7806580c330bff43002182922b68c3e02408184909528740437a070685ffa1801193e8c9e431e019000c148c3e0321018490fa28741452f21bd83924100517fe860042790217c13ec04fe025421f450e0c86f403a0018490c26060a4321032790a5086e0434586b8820021b691b6c86dd434581a340d2206be037001a600d720690040fa233820a60f8f48b1213c813ec440e08008a1f427481f6522b6882e02f09119855b10de82358174023cc1c61209e86f40e1304014300214c80a6607d147c7a43c822880414437d237d80e88111c0289a144913ac09f70c2504ab44fb011a80a2488ee488e222fc0e808742437a037bc0e0c070b02542125425ec11781f1e853320a705d020c304014381a1c15206486f406f781bcc0e800e0f038d04470095084a94289220fc10be10520c2819320e30287e0de80740223904fe0c2506004637831b8309410010db486dd434581a440d98069002da2167440fc2ffd0c1486210335a19a1156c196a17fe846e03e8a18f00c84182a0dc0327a0c26182a149e1f4613ec144a0fa28532149f06f40de70bff462f018c4305412ad08bc042244772243808d812f609e404fa02a687e08200a12ad0e30871a471b21bd01bde06f9037981c240e0a07080827812a109528414448701178097a899e11dd04e002748150c3ecc12a90cda85e802f485fd8254212a5125c0488097b040045ffa112808961023429a042582156081f434521a310d1c8690434581a341a3c0691035681ac00d9806e00365835380dba1099484e817380c6c0c9e464fa42c50c02061505a7905185ffa18290c46050a4285a1564274410010894044b0811a4258103e868a434721a2c1a3c06e006a7042650c6c414e0954866d4338819c825ac12a90ff40fd7096b040045ffa16540b2c07e803f92401520a2868b0d9904014841012a51c1e870846f781be40e0a0731023d220f85bb41005083a0420023d241a05bb412ad08f484794230011a425ec100520da04a84707a1c211bde06f9038281cc408f2885e0b7504014216810c008f285ba4382a37bc398410050e060706023ca10b425441bcd1bdc86f406f781c0c0e0c070b0254212a50956847a423ca1314133c12f60b9a063e193f05ce031b05b28200a12ad0e348e3646f781be40e0a07080254212a5085a049504772131425ec287d0e1086f91c6d0401437981c740e4604144517027f808d414b6082884bd46f7237bc385c18010e068705437a037bc0e80071a0289a287d0c520c6f0c2504014255a114808a623ba080084aa43de83df80f82081f425aa1a391a3c353a0c00854a4547a30d80a7a86124727a1be43a1c18010de686f8437d21bd00df20df603940393c0e88053d0309230d82a4410010954868a03528207d0fe812d6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16397 20492 == neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16397 20492 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.conC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 5 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 5 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124)) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 77, 78, 86, 97, 106, 113, 121, 124, 128, 145, 193, 207, 213, 215, 234, 248] := by
    by_contra hno
    have : (neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b38 b39 b43 b48 b53 b56 b60 b62 b64 b72 b96 b103 b106 b107 b117 b124
