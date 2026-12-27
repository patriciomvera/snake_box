import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 24740957888517)))) (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188135269071143044) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113810124955783) (leaf 113811198828687))) (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 31337759285257) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 12550660251)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623549545180858433668))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 1384489) (leaf 22542605918217)))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 95119232770189) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 105015105904807)))))) (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 105015105904783)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 33538661720085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 99517816152213) (leaf 134702322458773))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 34638307581975)))))) (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)) (.fork (leaf 135802505322675) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 17248559293)) (.fork (leaf 17248559289) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 42336097181701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 1630279) (leaf 56629748359175)) (.fork (leaf 98531217821735768226848834) (.fork (leaf 98531217821735768159698950) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (leaf 127007486173319)) (.fork (leaf 48933166964745) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 59929625468941))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 131405666967755)) (.fork (leaf 131405666967751) (.fork (leaf 114912858267791) (leaf 122609573945487))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405666967695) (leaf 131405532684431)) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366))) (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 102158438020456222074355730)) (.fork (leaf 1744981) (.fork (leaf 64327672045637) (leaf 51132995510293)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 134705007206611)))))) (.fork (.fork (.fork (.fork (leaf 117112149942421) (leaf 134704470319253)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 135804116164759)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287332425)))) (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026649))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 1826911) (leaf 69825498701855)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 140202699514015)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690018385)))) (.fork (.fork (leaf 53332555800657) (leaf 53332555800609)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328745918563) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915945)) (.fork (leaf 136904835899561) (.fork (leaf 147497805479605312215908520) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 2007157) (leaf 68727597867093)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582258228)))))) (.fork (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 69826975162423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 113038991888536552793096246) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956300021))))) (.fork (.fork (.fork (leaf 136905775554777) (leaf 141303956300009)) (.fork (leaf 141303956283625) (.fork (leaf 141303956283609) (leaf 136905641238745)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4276489)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))) (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))))) (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (leaf 4227385))) (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4260159) (leaf 4292927)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549)))))) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4243787))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211027)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4276569)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (leaf 4325725))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4292959) (.fork (leaf 4325727) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4211047)))))) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4309357)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4309359) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (leaf 4440485))) (.fork (.fork (leaf 4407719) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4555191) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4440517) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4440525) (leaf 4407759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4424149)) (.fork (leaf 4440533) (leaf 4473301))) (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 286731))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))))) (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 942091)))) (.fork (.fork (leaf 1138803) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 942099) (leaf 1204339))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (leaf 10201292824))) (.fork (.fork (leaf 14698086424) (leaf 10201489432)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))))) (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 942115)) (.fork (leaf 1335411) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (leaf 11275034664))) (.fork (.fork (leaf 14698217512) (leaf 11275231272)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 11543666732) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12550848566)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 12214755382) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 942139) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 745539)))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 942147) (leaf 1597555))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 13422714952) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 13691150412)) (.fork (leaf 942171) (.fork (leaf 1794163) (leaf 37716295688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37984780302) (leaf 38119047188)) (.fork (leaf 38924746820) (.fork (leaf 39058980934) (leaf 39327498320)))) (.fork (.fork (leaf 39461732434) (leaf 40401535092)) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 42149421623))))) (.fork (.fork (.fork (leaf 5227125) (leaf 42954826297)) (.fork (leaf 5309055) (.fork (leaf 5325441) (leaf 5390985)))) (.fork (.fork (leaf 5407371) (leaf 5472915)) (.fork (leaf 5489301) (.fork (leaf 5554845) (leaf 5571231)))))) (.fork (.fork (.fork (.fork (leaf 5636775) (leaf 5653161)) (.fork (leaf 5718705) (.fork (leaf 46981849669) (leaf 5735091)))) (.fork (.fork (leaf 47653020231) (leaf 47787254343)) (.fork (leaf 5898951) (.fork (leaf 5915337) (leaf 49129595467))))) (.fork (.fork (.fork (leaf 49263829579) (leaf 49935000141)) (.fork (leaf 6095583) (.fork (leaf 6177513) (leaf 6259443)))) (.fork (.fork (leaf 6341373) (leaf 6423303)) (.fork (leaf 6505233) (.fork (leaf 6587163) (leaf 6595163))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173b055d82cec3f760cfb05c3859ec16820bd1045885ac476920a51043482f3417120a6091f4c7d6410a20cf90b8382aec2cf6374894f4c58f4137a3cc917744fba62e760c7a9774c27242c7a09bd17e48329c154e0bd1045d82aec116217870b7d82944120a2b909074c200418020a3d044182a0c13060b830f5e87a6c1336179b04d982ecc14e60c0b0f8d828ac2fb60c73061e82a74455216f9068382c1c2e0e173b045d82aec16761fbb067d82e1c17f6167b1cd482d0412420bd10bc085ac4769216e106a4838247e9139a98400827242e8208510bc0822c416c21fd105a4821a43ce227489154c28e4157217ef05718319249530c1d1ec44e2a61b8a16a49454c2d0c415130a985d98266a41530a3d178889ca43d793729925882d024e5308010f4d8266c13660bb30b3585dcc3d962dd09294c22c43d621f510b4285b2c3d9609b305d987d6c13363ee10f914c8a6130e0abb0bdd4f0a613920c7b053d85cec11760cfb0f43821a415aa0d0497e4c30042c7a1f59046c8af26168233c984de87aec13761ea696e4c300413920cf9068385c1c2e760abb059d87eec19f60b870b3d8bd2416820bd11a644f32618f62cc98b9d8229a699308b10b588ed2414a2086904448fd26179a0a6097a4c21446e930c31045849d2615aa0ae89da4c272411621745052882cd410d12d498500836426a930801051e87acc3d36178117248f92616861ebc9724c7ce45e213649851e8bc443f861ffd0f9187e3419b62c498fd9825aa68931ebd1224c26cc3d353849851e8332c159609b305d987a6c11b61ebd0f91837f45e21338987028230c1b213d89851e8d02411060a8304c187af43d36099b04d982ecc12e60ccb0be585dcc3d9634890b7c8f8446de13489845a828e47e1209210b5c82b4452c13f098400822d42c7a36f119f887be43f3222090fd787ae4157209bd0bf78236415b208af0fb7823141c0a16e50461820942d820d909104c22d43e8a17230f424d026116a163d17a888cc4115e08c51bb88dbc43df20cf904818afc6510233f1860082724114e0aa70f5385cec157609bb063d835ec2df61ebb18784dbc6180209c9068385c1c3e0e173b055d85aec16760cfb0b3d87dec61e30b41056485b243f8228d09bb8c30042c7a1f9905a18230c3d3e28b11bd8828e47ce209bd0b6c82d04115a37409f38c2004147a08fd0f5c87af43f5e1e9b04cd826cc17660973066585dcc3d960e050b428364414020ad09bd8c3004147a163d1558826f411fa1ebd0f4d826cc12e60ccb0702836442e820b41059d85cec45423ab1868385be255630c010b1e85b641afa0b410b7c892c6167638b18b9d8341a51630c01045387a9c2e7609bb06bd87aec2d920c2105a04ccc6176608da9198c30042c7a3a6117688ef443eb208d90bac82d04137a1f6f059d85cec1af60ac90b64838243ce224311fa84d0c62f7a17129218c22d414720db90bf785b9410ca3ea10615826cc2f953bd18b1e87be419f209031868826f25ba31685056882a841a420a4c94e8c21a42ff21efb0b5d82a1a5da30c0104e48229c154e1ea70b9d82aec13760c7b06bd85bec3d762fa09468c7bc4674130d18b1e825f47b413f51862185be25ea309c9045a858f412423e1111c88e6443e8a08c50fd7822bc2d720bd1067c85be4116208d90528824146f22173b06bd82b2411120869057d85bec11760abb0bc382a9c1a8a0c0304de4de4613920cfb05c38ae4610d20b350f2248e462cf60abb0bbd8d6463d120ac892c8c26cc1855399199888da44622131918b648229c7d23173b06bd4ba46117617869b48c3004147a163d051c87e842d720bb9056487ebc1af6173b0453826f41b7a3f118f5e8bc463f861f230f4287d6c136616ca9988c266c176617730f6582b4462220a390b5c89582622322a10b7c484462e760b869f08c341c6082173b067d49846111208689d08c5be418421fa105a048846177209bc9e08c20043d36179b04d9829cc1996166b062d831cc2c9a17810be087fd4181a09c107028330a7bc30801051e85934149a3ce104fe85e04181a1ebc9f70c28f4115a0c310f4f87ebc1a861fc30f5e48b86115a33009e70c28f43d660c7304d9829cc2cd61f5b0bcd829343e4609fd0fde87af276c333610f914ad863eb61f2299b0c28f42c9a0a4d04068d58613fa1ebc92b0c5a143f5d39618b5c85be252c31faf0fa285a1242c3173b059d4f986147a0c830f4187af24cc31fd104344e986180209c9068385c1c3e0e173b055d85aec16760cfb0b3d87dec60822fa1856485b2416821ef104288ce8610d20c1904584f68645421ef91b2082c1c10a217f1045d82eec1c413ea18fcc85d64104a1f6e9350c7b2418a60d1d058e87f72454309c90b1e82a543d6e1f8f0f8f8367c18860a4304de8229c154e173b055d835ec2df62321856485b2415120df1043449486116a0a3d0f5e837f416f2177906f282d626c433e41052687bb412192a218f648314c2ea61f5306544b0863d920cdf054f832a27043163d06be87f62604309b30b35480861802163d0564835ec2ef61f7b0b9d82aec2d760b3b06938229c2cf61f0705a087be42df208210b6c87ac4116209bd058185c0c3f9a0aec9e60c27243d6216b10b288374410d128c18600831ec1af616b105d082b226e830b3b065d85cec15760c7b06bd85bec5a830ac90b64827243d6216b10fb48306410d13e418b9687e0c189936418600858f47302173b059d833ec114e0b41182087be470830a430621826f260830c0104e485c1c3e0e0abb0b5d859ec3ef60ac90b6482e84111208b10fb4821a273030c0106bd8341c15921ef9067c8310c3f423a8185a08aa062c7a0b3b0f5d85cec13760d070f538e2063df228818521826f261030c01059d8221c170e0b4105fc85ee417a21e449980c3004139216b10f5885f441062390186288594462030b410434832ec5c030abb0b7d4d806180209c9048883444116132018fd985c2a44031ec90457836bc19513401840087b243d660d0b0bc08797c1951) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d304694add615fa173299bac2004147a0a8304c187af43d36179b04d9829cc11e60c73069882cc43e823a7584b085e0254eb174304694c9d671620b86913ac7b24187a2c758f3482d2268eb1ec906298342c187639150654481d6126a17749fdacb31415912fb58f5985ecc18e609b30fd9829cc3eb6163b0bcd897926b6b38150bd9496d613da3395061e87a74436b3235041e4fad6116a0a3d062985f94692a09b30b2582aac3eb61f790bbc87c8c10fa0dfd0fa1828143d7a0c7506cd834cc55a93b3584f68df52566b173b055d82cec19f6167b1e6082d024a6b0ca904698222c14e61e3a909acd51410013e3599008366a5c6b1fc30411898d63d7a094304694a8d61b4a1ec4991ac7b2418a60d0b061d8d0d65b2a0ca8921ac20043cc208e10bc04c0d64c220b40901ac20043ec216610bc04df563d920c530f5985ecc13661fb30f8d85c2c2c763395061e820f463ab3d95065448756136631149f6ac3004159216c904308db1275ab0d33063a4ab563f66163b046948b563d3a3cd584998234a59ab0ca905b882d2249ab08bb05bd4e356100209ed05a4835243ee209090bc04dd563d0e08bb05834ed563e3609b30f4d8e69468a93d558fd98382a5aab17070b7c4d5563e360a9b1caac26cc10e61e9b061d82b6c4bc92e5584f885b226cab0d4906f4820f274ab0c010f7c85be419b209b905a04b1563fe208c89a2ac28f419360a9b0fd9821cc12960adb0bbc87de43e460dfd15cac21f43d79339584f68267418793d958f4e8b6561aba08d29acac7bcc65292595840087b243d360d9b0bcd826cc3f660a73047985c2c18e63295859885cc419220a9118d24d25610020a3d0f5987a6c187625e5066d87ecc12961f790bbc8316414b217811e8ac5ce43d792d159cd2897926a2b09ed061e494563eba09189c8ac5e7411a529158fac87be2622b1f5b108ac7c8c16861f43150a4d85613661e9b061d89792542b0a3d062987f0c10462c158f5e8d05611a60d9b1c0ac7ecc2c75281586ce830f2602b1ec9045a8346416320ca89bf2c342c2e16088b04d987ecc14e61f5b06cd878ec4bcb0a3d062987c8c16861f431f72c7af42f8608d29b72c7fa416b926e585ae87f7275cb22e504d982d0c49c922e584008e59414792ce584d98592c3ef124e58400828f43d661e9b0bc087af42ec21739064685de43c960b4b05d9829cc2f560b6b04618d88272cb164b0fad87de41af21f230bb0837f4168634249d32c2d2c14e60b6a9932c26847c812265845a8295410b23865063a4919615d208689c32c2aac3d5609b30fd987a6c129639a506bc49e966d4a0cda9dd2c31d4176616aa99d2c9124155523a584d982ecc2e960acb12d2c37e41c0939a5851e85a0c7d8931a58654823442f013ea5992287a6a5d4b08d505744da963f66083a9352c7ecc19353aa586bc85c843ef132a5856a87c12454b0a9b041e4f29618020d7b05bd823ec2e7608bb04dd82cec3c8e176705a082e4c17e20d7505524cc961802390104e44f4963d6617809692c294c72b208530fc98298c624b17e306694849615923e2586bd823ec2e7609bb0fb385d9c4f0932258400828f416720d391a12c7af42f0238258bcd8a09614e60c729812c2aec19ce39589fe2c58f43d762bc504dd87a9c13792bc5852982cec197628450b9d82aec2fc61e6706738334c14c608529f62c360c3d792ec58b648db162fe20b409362c2724159216c9064487bc410d13cc586bd82b22598b0a8904344d3162ef2394506bc4e31613661f5a9462c79443d6130c5861885ac2418b0801045a85c6418ea0aab0f55826cc3f661eb304a585de46a8b0d61057085e02728b0cc10bc04a51610021f5b066d826cc3f661eb304a585e04198217789922c26cc3e35224592c882aaa788b0a8905644b11615b20cd91222c26f417720b409422c2cec1976173b055d8799c19ce27859cac87e4a770b3e9105644ae1672b2085299c2c7e4410d12385851e85b2c3d361ebd067e85bf43d092985845a828f4153e172d125482fdc2e320bed1ccc8bee43f5e270505418260c3d7a38858f4d8266c610b09b305d987c6c1a36370585ae820f24e0b0c01045a858f475f20c7504f282f942fde1f6f1a02822bc46f21759051c826e41b722a81105482d041b7a085104de8f3244a5134058400828f4168638491cfc826cc2cd61f5b0f9187f0c3d7a20a904cd82ecc189608b905b082684149939f98400828f43d3635490f5e8d9242f8209c107024ebe610020a3d055587aac135609b30fd9821cc3d661e9b04b582b6c3e461fc30f5e87ef42c9a2b7985b085b842f01237984e4822d413ca0be50bf787dbc2eb21f55067c8341c160e17070b9d822ec15760cfb044387d9c3d0e16c70bfc8e5641a0a177505288fee6126a086897dcc856473b229190400822d4147a163d04578d0e419f216f90fcc835f4168608c3199c831d4155616ab0f55826ac13660bb30fd9821cc3d360d730565825ac15b61ebd070287c8c13fa0d910fa082704109933398600822d42c7a0be50fb783364188609bd065382a9c3d4e08bb055d826ec2f0e0c870f5d82fe416820bd117ec4d0e61a0e173b044382e1c17f20c3117ec4ff6672b2177497ecc22d43c8a0d45071a82f0c2fde1f2304f28b76615b60c750439826aa73b309c9045a828f411060a8304c185be43d7a0d070b8387a6c2e760abb04d9833ec110e1f670b6382aac18ea09e505f285fbc3ede0e351cac85dd43eaa08d505fc8d56610d21fd11bc84e56614a616b305598334a42b30801045a828e4157217ef04f2831d4155616ab0f55826cc17661fb30f59830ac15960e0b04b582194161217810b7082d241b8216c105e0838142c9a20e904574e666116a163d0fa2823143f5e08af148c85ae43d722fc9128c821446e920c7b0b3d85cec157608a70b838e202413309c90b1e8341c2d0e1ef90b82834142cfa0ad504de821a45c020aa6928ccea041801391998548346a523323e9130c833e42df208d906218a7a24c330c0104e48341c2e0e) (ReplayFast.packedGroup 6 0x9350bc4833925c470c010b1e87be42df21eb90b5c8cbd2444708a71b2e85cec2d663e3c9211c27243cea0d35049a890f410d13fc3867d821a25f87169d1a8a4df0e108e0b4704e287d9257870a530bb385b9c71b93dc38b1e82cec3d7630fd142285cec13760ab306f18799c3d4e369c9361c58f46e860a891c4182b2412c6166306bd823ec6cba173b04dd826f43ece176714ee4dd0e1392163d1c418258c2cc631bd1b2e821a4137a0df10ff18f8942d913143862c859642ea93e438b728295418e9364384c48304c1c6a0ab9067282d1c2e8e173b045d8341c194e3b0311de4c10e1a0e1f071ede85cec2d7609630fb382d9c570933838b1e82cec19761ebb0b9d82aec13761e67067387a9c72b23b030fc98c3f410a60de3134e4ca0e7afa08c89141ce3b43ccd3c83863e8209259071755063a4d20e7afa16c89241c5bec10d138839bfe8d644500530838b1e8341c3cce1ef90bc98236449b93b039c20858f256070a53045382a9c2e760abb0f338339c72b2380306694c40e2c7a0d7b1bfe85cec14860c431e7a4e80e16760b409501c34e43c720a349101c30042c7a36410f7c87e0457e1380385f182e4a50070c0111068dff45d893ffd9cb08a4325ffb0c9506874dff61af608fb0b9d826ec3ece176715c24f7f62d922dfd926a8791a6bfb0abb0b3d497f612ca0c149cfec7b24116a0c530b4a87a5418e92efd8fb38334a6dfb08b505d18795414492afd859c824e4146922fd845a8795410492cfd846a83714154924fd8b368214c59ea0a26987ec294c16760cbb0b9d82aec3cce0ce715bec334c72b23a3c91bec304c77b93d7d86bd823ec2e7609bb0fb385d9c62fb395905c9485f610021f7906bc85c844cfb1ee10bc04e9f6426a1f791f5a879642ea93c7d909a87de258fb0c0104e4821c418e20cc905eb4c1f62c7a0d7b0fbd85cec2d7608a70f83826f4677b1eb90b7c48ef6157216f89edec58f41a0e3bdd0b9d87f8c79e929bd8581826f2637b163d067d85bec13f6173b055d826ec3cce0aa70b738e772797b09c904538329c154e173b045d82aec18f60c070b7d8977410d20b89048c4acf619660cd2999ec300413920b3b067d82d0410d2085104048341464520e209f1ec598c3cce08529b1ec7be46eaa0d049d1ec598c10a52a3d85f18334a647b08a71b2e85cec2d661e670fc9490f614a60cfb04fd85cec13761e670b738e674132527dd92ee821a277bb0d071f8e87c1a67bb360111eec59ec453a0abb0f5c8b5524bbb0a5104584e776137a29dd9cac8ea7263bb1f1b10eec8b7418793edd9d9a8bb76426a3b549b6ec5cec1a4d26dd8f61823643df23755058248b76147a0c53062d82ef47cb924dd8ff1826f271bb0cd31cac8378c3f2520dd8b1e826f4539a3e9d045349d762e761f669daec272414a61795042a85f3c5e5a16b90b7c8c9d43c89295d84c182a0c3d79215d845d85f1a7cbb09d306614b97671da0d069b2ec294c114e0aa70b9d82aec3cce0ce71cac8334c17c61f929c2ec59ec453a33cd055d82ee45aa92f9d8b1e833ec2df6316d0b9d82aec1a0e0aa70f7c85be411b222109ccec598c19a5299d8f28822c2633b0cfb18b68fa762e7616b91d584da7610a6269d84b1826f2753b1fe30fc94aa762e760c7b12b648a762c7a0c7b0b3d85cec157608a70b838f7b41379209d8b9a8334a7e3b173b0b5d87d9c16ce27849d8ec2aec2cf6256c998ec30ec2c7609b30fd98592c2f663c1c9c8ec21743fa5291d8b1e8314c1646166f0bfc89db41a0a1f05046982df415a60dc29e0ec28f415ca0c95044a824542e2a0c0f06178287c2dde21350bbc87de416721e590f5e48fb613420b789ef6c23643df12ded840d87c6c5dd925ed846d82b6c17660873060d82a6c5ddb1f9d0fee4dbb6168e26ed8ba385cec11760cc704738ff6279db343106614b3b63eb62bad04d98d1d271db173b05a34a3b6192a0df10b6482ba416f608bb05fd49db6116a0823041a8361266db09c90f288294413be099f0434495b611be0adf0b4f88b8262db0c01067d85bec2e760abb0683832ec43e92a6d844f8257c45c20a5e9e36c30ec11a52c6d980a820f268db08b5062987d1410ea083d04998feb6184608d306ad82ecc14753bad8fa082642575b1f5b056d826cc10e60d0b054d8c054187939ad9986820f4187a0b9d06ce8bab63d920a3d06298350c3d7a0d9b0fd985c2c2c7634349a56c2e74646924ad8618859ba715b08b5043a8c054765a1f229f96c5e2411c92f2d9196820746d99272d84d98302a765b38c506854acb6648a083c9996c294410d1232d84e48294c3e3a0c9d1f068d0b2725b0801051e87d6c19b609b30fd987acc3d36096b0bc087af416c20a83064682932685b0c010b1e87be42df22fc90fac8340c2e060b410f9d822ec104e092c99e6c300418f6167b0b9d82aec1676170710fa4a7362c7a2fc904de87be4716208a69b66c3004116a163d128682d0416761f3b065d85cec11760abb063d835ec1a0e1e67041382f1c3df216f9148687e645f921759051c836e411fa0b03068185c0c508a1793054a87e5c2d6e178f044f82e7c3f3e086f047787fbc2d461f4506ea85b94116216b10f28834b4133e094d15868fa342e320bb5180a85fdc1a1616c904d9879c42f960d249f46c28f4761a0d9d06a187af4542a099b06cd82ecc3f661ecb0fa5827e43d09288d862985d2c2d960c3b04fc8234c4e1b08230f424ec36661a1fdc9586c25741259330d851e87c6c13661e9b1a86c350c3d79250d8fac8f8343df1290d8f7c85be43d722fc89f06c30041a0e17070b9d82aec1676167b14fa4883616760cbb0f5d85cec157609bb0f338339c3d4e3bf49ffacf9842fda1e9b1922830f277eb163d05298a11472b21fe305f18214c137a0a6306694a7d6168208510458487d6522a0b409f7ac5cec15760d07065d82a9c3df232f585a085b6413793cf58453826f259eb08bb04b34d3d618a61f1b04d9830ec54e930f58f648314c1b3a0b9d129a4ddd62d720b4093bac30f476eb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc530f4d8366c13661fb30555858ec73fa2a74951dc356c3c9608db1f454f0ee2ff21f04961dc20041be61fcb17054e0ee10021e4b046d8c52a40770c13047282e4c16c609c493edc240c13793bdb9ced822d257b7236b13618220c49363b03069782ab46db539db8b2582aac18b61f79063a82814198536db84e4822d44d360d7b05bd85cec11760cfb04038211c3ece1e4711cd826cc2fe60d0b06158256c5cb62a210634821a41512291b0fae893ac12320b1f071889d8c1baa0b6e972dc7b24139208b50b748372410d20df11fcd82c7c17aa2b9b1b0d837a4184625ed0f914fe6e14a624eb19b1834d473393b9b871a893aa573708b505ea829924737164b0be58316c3ef21f99066182164140a0bef1db58bd8c16c638a8934dc3004139216c9056485fc41be20a890f448c40249370c0104e48229c154e1ea70b9d82aec13760d7b0b7d87aec2d920ac9054487a246a3735eb04344946e11120a31048c4a46e13aa0b35049a82dbc163e361b8b1c831924c370c0104e4858f47b86326b0b6482b242fe20df105a0822247ad5301b8b1e835ec11f6173b04dd8229c3ece17671cac87e4c5a4a081304de4d7ae3de20b4092f5c342c610a0b0a94f5c272418f6167b0b9d82aec19f6177b172a821a255d7098906098849245d70d6304de4f3ae2eea16d506694d3ae3ce2336a9275c262418262f630564835ec2e76084705a38271411c93b6b8f3887fc466d70a2505f748dae65463faa9eb5c21a419f616fb04fd85cec157609bb0f3382a9c2dce366b9cac8214c12c6166310354c9ae2c7a0d7b047d8dff42e7609bb04b18598c114e206b95e1826f27f57268b161582e74535637d315108342c161609b305d98592c3eb60d5b1f454a6ae116a16e91115832d43faa0bd5046182004765609b30b25859ac3eb617790f9182d3418460b5b0b6f87ecc7c820a6b04d085a327657080104258256c18461f23046d8336c17661fb306f985e2c3f96094b04b585de419720a0104d08d68c2dbd222b84618f7cc2f5d2c2b8f64822d448960dc912e589f2c2d36238b0539836ac18e927cb8f64822d43fba1fe9063a82aac13660c2b1d254972e100208b5062a832d4118620cb04d98592c1a561f1b0fbc85de42eaa3a4b18a182f1414560bb31371836cc2f0120cb840087acc1856095b1d258226c19360a9b05d987ecc10e60b2b04a582b6c2eaa314b8fbc85de43e46165906118992e3c7217809d25c7b243fba0de9053282c7c5ec63e329a25c78e472c5244b9be988e2c3fba3f8b05ae4812e194217809fc5c246c2e3609b304398592c3eb6175b1f4548e2e3e360c9b054d826cc3f66087304ad8252c15b63e8b8bbc87c8c150a0c229345c34bc741637d304ea8230c2f5e34131f854d22e1a160b0b04d982ecc3e360d1b13724fc2e1392340b04348294c10623e0b044482b241af631030b9d8598c100e1f6706698842e19ba09189f05ca14c6d992e0b86128d82e144a0dc106784e82e2dd227d304e48d04c681608689605c26cc3d65340b8b1e837c42d920d7b047d8c40c2e7609bb04b18598c114e09bd1d818af0a47e717e90fee4f7ce180209c90b1e82a746ee60d2f19c18d04c10d20ad506f88a3b42d92095106bd87dec62060b410b9d85aec12c608a70f83826f476060bb90b7c4ddce100208b51a39831d415561eab04d5826cc3f6608730f598256c12960adb0fbc85de43e460c230f1c85e042cb20bef0faa87fc47fc53473840083154536609b30b2585f2c1a56166b0bbc85d54169a3fe31b9985b7c1b663e4105d98268418d6168c94d9c7acc12b63eb290d9c5a3418993eb384008c2cc17661e4b046d87de42ef21f230611878e42f023fe30b2c87fc417dd30b38fe582cac2eaa3fe31b99c2004180209c90f3885fc41be20e2504348c50c2df61781055d8248419760b409f19c7b2414a60de9053282c7c13120c130564835ec7afa173b0b318211c168e1f670669827141a6a08e49be9cef4c4fa708c30bd74ef4e3ff233d295e9c5d844cf933d38f64822d460a627530fee87c6c11360c9b0b4d826cc17661fb305398342c2ed6178b0b758252c1b562a210f26831d412d21655046682fbc4b261f791eb1834ba4ea708b505ce8a8841a160b0b04d982ecc2c960d2b0555859ac15d61f5b0635831d43e460b4d1e29834bc3ef23b130bbc4f14e2dbe0c4d0b4689b0c1242285397688ec0a60a7359306978f04c6f252f939dd1859326f2708b505858a8845b260c750b2a8f58c17dd2d93990982aaa6b27321314c94964e100217c105ac4a64e10021ec9045a82e2c2c960d2b055582bac3eb61f790bbc831d43e463b13151082e7412d2165505ac85f04119a1e4d1e0987daa76270801058585c2c3e160bb30fd9821cc1ab617b306758308c3c9a1e390bc085f043d82314305ce82332642709b31109c246c16b93c1385d98346c16b934138b7d82aec154e3b0317ce4c04e10020cc106ac4ff8e139216c906bd82dec2e7608bb067d82fec10d20a5105744d78e11760b7b0b644e78e116a1e4b04a582ecc3f660b2b0f558b20a4dc70a390f1c834e416de0b1f04c48304c1c6a0ce513768df0a51c708010bbc833041af13f63858f8bd8e3fe20b6319b149d8e18ca0a65069c85c2266c7098906098ca0a7ac71ff105b18c40c2d9125638b2a831d272c731430bc04a58e6246086898b1c5aac42c70bb3052d8330a5cc70b69063a4d98e10022fa304d987acc1a162a2105ce830f419361fb304b587e34149a1ff505b085e025f47166b0f8d87e3477470b4d061e4ae8e2d42178099d1c7c242c9123a3853082d027b471e47126a823226b473ea30bb082d64149a0a250f76833c27d473aa504004ba8e3fea17809b51c5b2415920bf11551c7a24168132a3844189b0a454717db05714f28e52ba0a3c9651c9a941c1534a38f2482d2413ca1f089451c35c4104930a385f1832ca414708b504f28dc8a5e47096b0fc64dc8e10021ec9045a828f415321e9905c782d3c19520bd506848219252470abb0fc34c48e1826) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x301506858222c13660a73040d87c6c3c763baf8fce8234c675f093305ee48ebe3d9208b5051e8314c665e09b30b2582aac10361f1b062d87d6c187a083d0f9187e741986093305b4878f410fa08d3063a835e414760a8505d98356c1845272f84e68ecbe42ba0a7a9597c5cec184d332f8f64822d418a60b730bf98342c3d16084b04e5830ac3d360c3b04698df3c77ee083d044d82a6c2d360bb30439829cc18360adb06d587e743e460b691d6a4df3e10021ec9045a828f418a60c3d15d68226c1936169b1daa8875c3e460bb30fd9829cc12660c3306998208c2f861fcb0595879cc12960dab0f5e831d410fa17bd1f51835e43fc216d1065c823046a9e0dc90b2a8b53e2d8a27629aa7c7b2419521755040c85e941c49214f8fce830f27c9f1ec9045a828f418a624f718bb8e83c176a267704ca87adc3f1e09531ac7826cc2f960c5b06618325410fa17bd061287dbc3fe216c916c7ca91c45c1358f840087acc3d36270f16478336c3f66094b04b5885f42ef22a8f8b268293413423c8f8be085e02591f0a3d0f918ec3c3f66165b0661821f43f7a217d1d32859324e1f2bd304004ec3e147a094b0fd5825ac40ed3d0f851e8206c18360e1b04d982ecc10e61eb30f258796c42fa087d06614e83e3d920c53061e820f4401e1fc904a98e7f43f3a16ab05d98306a401f0c5314fb826cc187609d31dfbc7b24116a0c5304698c8d412660b3305b48b7643e4529f7851e88edc18a521f7862989bdc136609d31f3b49bde18761ec90629830f4107a2ab704698badc68e924f78400828f418a608f5067a85c7c1a7a1f8d0b35879ac12d609b305d987ecc1a160a5b064d8c0547cba0c3c98bbced543dc234b69f3bc28f418b61fdb1e76499de147a30151c568342c2e1609b30fd98592c1756166b0bd98366c40ef217d043e87af41bfa09fd1471824343f1933b78be085932476f164b062d87d6c3e4609d30661824cc10fa08d31ada885f25d6f1fe90f698b2ec6d4a1712955bc314c12660a330f9189e94162534b7840087c6c76aa09b31b1b4c2de3d9a0dcd04e64fcde1802163d063d829ec2e7608bb059d8221c114e1e8705a085fe4137a0d5106ec87b0c2e093e378b9d8b8de1af616c89b1bc5d847a4926378600858f463ae173b059d8221c114e1f6705a089d5c3cde0b2f0bfc826f472b20d5106ec82c343d8617050f438261c11760abb05bd8259c1c4e28d698ebc35ec4d3521d78f8d8935c76a92ed78fce826cc103526d7862d8330a75af08ad0f2882ac265af08b506f287b942edd2cd784d98592c2ef124d784d987acc486928d78bf88258c11920b9306b6879b26eaf0a89046449d5e120e0b87053c85d1266af0a3d043e8250c3ef228bb12abc26cc2c9539578400828f418a609d3192b83264199e1f7904698f4ec2c953257851e8314c452e17790b258252c1a9609b30fd9821cc1a16095b061d8326c121608d304518328c154609d70fbb82b3c3f3e1f5f0bef824f42e7a25171d4b8ca9c44e93a97845a8a8843faa0c22914bc28f41bfa0a85144b87de456ce164a944bc28f418a6087d1e738228c19460aa304eb87ddc159e1f9f0faf85f7c722e251791a38343a722f08010f648939c6bce0ca905ce879a44fce0cc3062c8905c2d422a030b2489cb43e552417840085e043d660db304d982ecc18161ff3192349f9e18b60a5b04d982ecc2fe61f2b050588a9a6bcf0801068582c2c2e1609b305d987ecc18161ff3045585ecc5406178106e08c91a79cf0a3d160a8314a69cf1fb306cd4939e3d920dc90ff4827a44ece09ed11b38ca9c5a75276786a48b28c10792b6784d98256c184523678fce8306c17662a3a9ab3c20043d920a3d0fad8236c19b60adb04d982ecc3f6608730f5985fcc1a16084b0f9587a6c18760a8b0bc587f2c2f5609db07058252c12d61feb041d82a6c3ef217791350832643f323c4718a38c29c430e342716138343c454e1fe9041e8ca9e17da16de9153c7b2419522a030f348c91a494f16f10bc0879647a2930a78f64821244d8e16ed13e38f09c2d6e097706148abf44f760a590f2c878dc2e6e0b150faa87fc416c61ea50b238791c2e7608bb0fb382b1c7fb13c279a138b09e76ea0c529a13c20043d921fdd0ff4832a45406178106e087b042ed127c7851e8314c11460ca305518275c2eee1f77056787e7c3ebe17df049e85cf43ca62ffd15ed49b1e3d920a3d0629820f4187a1fe9157e8b51c11460ca305518275c2eee1f77056787e7c3ebe17df049e8794c468f2ffd070e8af6a5a8f0a3d1a3a89eec14fa164d043b4c51e3d920a3d0f6b828a455fa2b949323c7d9c12ce317c9523cd7f42ef532478b2487e943e113c47845a8314c1aa61653071982ccc186a08350bea87f74107a16ed1e838861c5b0e0c1705f68355a5b0f0a3d1e4387af43ffa173910fd8ea1a430f08010f64836c41762164906eb4ea1e3d920ca91c7d879a467453c87840087b24147a1e3d053e831f419720d130f80826842d420ca91f20826743cd216490ff64f41e10021ec9051e82124640e1ebd065c829f418fa17010f80826847c820d1313bd4c81e147a1e3d0ffe85ce453f61fe7048b87e5c19ae0d97070a893aa5ff70c011ba085ac418f6167b0b9d82aec19f6177b1afdc2b244d8a168905a04a7ee43f608771c7d487ee10021ec90f76837b4189a17a30be085e04121a0db10bd88230c144a0b589c7dc20043d921781065485964133a0c6314dd49dee1952099d0ff64adee10021ec9045a828f419323b550f5e87f743d36099b06cd85e6c173a09b305d987ecc14e6164b069582aac1316170b063985de418ea0ca918a185e04194216a1040c49eee10020a3d0fad8336c13661fb30f4d8252c3d7a0c990fbc4a6ee1a261fec98ddc2ab43f3921bb84e4823241af60b7b0b9d822ec19f60bfb123248aee147a09430f5e4b2ee116a0c530f558374c18e928bb851e8314c187608d31cfe87aac10fa1fb304a587de266770a3d1a248ef6a7a7709b3061d4b4ee147a3b5513508d4345277) (ReplayFast.packedGroup 6 0x99d191a826cc11e61f5b059891b843e4566e18f318d9728dc317e9049996b864bd60ca8b570c7c6c19360a9b04d987ecc10e61e9b04b582b6c76c14ce18bbe8a6f2e9c30c53061e88b54107944e18fad82b6c575a09b3043987a74133a60e1854d886d281c30ad906dc826f2bec308010f648965486c225e5061d858ec3c7609b30fd9829cc11e617b304458ca5286c308010f6487d6c2db609b3053987acc1a163594a2b0cc08414997961851e8314c3e4617c304fe8234c149a09d304b589a9418796e618b1e8888c49b9766184e987e72acc30ce11d3a5998643ee0c3ca330c28f418a61f2306a185d0cb8c217c304fe8234c7a762fa2ae30c28f418a61ebd1e7387a6c12662b2ca230c214c3f260b03134e5a1862cf27d20a430c2d8c154970618600858f413320d9905cc830dc3f1e0a4f06a787d3c86425ba0a3d0c350c2e863ee4add0c30743c9e63a12a5082944fd4163a18400828f43eb60cdb04d987ecc3d661e9b04a5825ac4e1e1779169f87af42e721ffd0bc087fd47c817ea184e487c8c1a861e430ba182f0c542a0a8f0618835146f2217870b9d822ec1af61687057d82c1410d209751e225d2867d461780aa50c272414a61f230f218350c2e860bc3150a85c14151e168706c385cec2d760cfb05c387d9c3ff60945053a82cd42e6a08690669837c4c6430a5d057450c863f061e4ebe90c3534183a4bc1044187e0c2f060d830b4197882f2430cfb0b7d827ec2e760abb04dd8799c154e16e73be057886ec424a20b710c7a6c136608f2bb10c300413921e410438831c4192a326b046452886b0426221064a89b0ac4430a3d052787af43d3609b30bf587c6c3fda21dcb210c32a417a61fe9063a56086147a7bc10fc78293c3e9e1ebd1f1a8c052ff830a3d042f8b0847c6a1ebcbbe0c58f4192a366ab3e0c5fec15760e26bde0c32544c355bc18ba28ba4411cd4bc1950f8fc7c998153c186018240c2e8943c18f9a8334afb830ad506f891702db830c5304698330c187609b3062d5170618ba0ae8bce0c7d7410d159c1852987d9c17ce2b3cb8e0c28f447be1f79176f9fb0610fa3b1eaf60cb2ecd5816ec18f64822d415b625ed0439826ac15364241063a5ab063d9208b50f558286c19360c750fee82da43f396cc18b9d8bbf299831ec9051e858f418a6508132409f1043e4676410f708d2dc4e1e1eb306d985ecc13660bb30fd9827cc2f960aab062d8346c2e16163b20a085a54132a1eb70fc787f2412a60cf106618325449360dbd0bde89a6c137a0a250ff187dbc16c63d7ca0a0c314c602a75013720c314cf48208d2bb20c793c18ee54812320c32544d357a418f64822d418a60d330499831d45bda424185b487f72f8830801060087d6c11b60cdb04d982ecc3f661eb304e587a6c18761fcb04a587fac1076270f054f8793c18ee1e512a409d6043f320cc10bc0824849b020b410bf8834341c420bbb045d829ec4ad94d81954e82ceaeb030801051e835e47d46178104609da0412861ebd059c87b14143e22fd070a9ba062dde1ff10b645da06147a0c5304699ca04b9021ebd134d82ce4f90172818ff68344c4d3608e33e40c3854143d5c818ff68368c4d360b150b7755206763a177ab240c5edc149e0c952c40c9a6c2ef60abb0b3d8a9b2a1030801051e8314c5b7e4501047a833d42e3e0d3d042f8f9042cd61e6b04b5826cc17661fb306858246c14b60c9b180a8330cea03165304e98a57c59754501851e8314c76aa31ff0f91928043c7a23df06fe826cc2ef20d0b048d8792c17660a5b06618254c602a24beb500c7b441b414a018f64822d4147a0c53176f8ec7c10fa17bd0fbc8592c3c9609b305d985fcc1a160c2b05ed87f2c18363e3f068c82c643d6a0bb5180a8b084132a0b5306f68309415c61f6f13b18325453ff2f630bf74c7fe116a1f5b066d82b6c13661fb3043987acc1a16094b04b5826ac3ef217791bbf8346416322c2118cf8b4fc4f75377f84008e7f46cfe20bf13dd8793c3cb209590b7785e04162a1e39069c8287c495a08ad17fd4d9fe10020a3d047e87ff42e720b390bc0859642f823e410f278287c2dde1e51070a87fc42d920d7b05bd85cec117608a70f438c57a5b7f0801051e87adc2f6e0c771daa882fc3c7a39df11ef826cc3d66091b125f8336c3f66094b04b58b27a497f0a3d062987c8c407e2b9e905fc28f45dbe3b1f1e878b4fc7c7e087d180a87de47a7f255706854b4fe3eb60cdb04d987ecc3d66094b04b58c27a7c7f1ec9045a828f418a61f23043e8cd5c3ef2093306998252c3fba1fb30fce87aac5cc5203f84e985f0c1bfa1fdd0bbc8252c3f662d6f165d48f7e147a164b0fad8d77e2ef20dfd0f914e77e147a30151c568342c1bfa2cd6976fc314c2ca609531d6fc22d4147a0c5304a18374c13a61ebd0f4d8266c1b36179b04d982ecc3f660a7306458592c155608ab0b85831cc3ef21779180a8d09c18e9295f96b787f7262bf0801051e858f43eb60cdb04d987ecc3d66094b04b587de42ef21f990ffe85ce42f0216590be08f9042dde1f5504de87b0c11092b9f86298c58c763e0cc31cfe85f0c18b6399f9e9d8234a533f0bb30f254c67e10020a3d0fad8336c13661fb30f598342c1296096b16108b27e42fa17790ffe85ce4791e3e40984fc85f47a3e17789f8fc35dc3e9e0c95148f49c7e15aa08689d8fc28f43d7a1e9b04d989b5a7a3f0801051e8256414fa32650bc04a47e5b1e269a988fc2aec2cf622e09f0fc27243fa21735043482b542ee92a1f8f648314c503e0d1d058e8797c17ba3177066f4a07e7c9e085f1ff74807e42c6089a9ff7c2004116a0a3d06298c9bc2ca609531ab78f5bc187a2bad0f8d8326c2d361f2304d987ecc14e60dd304a182f0c3d661e9b04a5836ac3d7a0c75047e837f43f8609d5147185e0412421e4f063b892b4115a0c9517fd898da7adf09d306294b5be6dca1ec89ab7c22d418a60d1914b7cc0541a160b0b04d982ecc13a61f1b068d8a9be16ba0bdc9937c22d418a60a9f11d782c64715a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173b04d358f2610021ec9045a8314c196a0bd3046987e741aba6cc90f7491b242c9169c98f3a96f0472b171c98f9682cc2a3930979151a82092839308b5068482f542c920c750be285dc4644a0864a364d2b243f8a17711025825e2959308c30baa5cb262f8a0864a964c7b2413ba2c74a164c5e4c15da36dd0f335b326100208b50629831d410320bd304848342411a6178104f18c50c2e660979150a832e2be9309d3191a5bd26168e17470b9d822ec3cce08e713c25ed26169e72f0ada4d8a24d71242490f8d8226c19360a9b04d982ecc3f6608730f59821ac3d360df30705825ac2de60b310b989a924fc920b8f1e515f92610021ec9045a832a4a3e21ee913b38792417ca16c10b785a92610021ec90fe49762411026750a124c20043d92083d061e911243f925d8904409f3c288931ec9062990124171e0e2905a98f28c7826099aa024c7b24195217e90598823cc19e60af304d982ecc3f6617f33f445ae261a1609b304798206c3e36173126f0830f2bb131ec906e497a24107a0c3d06b485cc411e60cf30579826cc17661fb30bf98342cfd13086b220457a263d9208b50f8d8326c153609b30fd9821cc2fe60e0b0b7985cc414d234a2b144c20043d9208b5051e970241532169905c783404110241090f8d8226c19360a9b04d982ecc3f6608730bf98342c1856086b05ed830ec12760d730705825ac2de60b310b98974241b920b711a51574263d920c5306548828c2fd20be904f185a34109a17f50bc887d0c11a617230b99504263d920c53041e8ce544b6a09b3047982cc42fd20ca90585897ac17660933059985dcc3d961e8504e8570263d920c533e78838a416a638851e51510261be617ab0705825ac87e14809844a8ce0ae0133ca30f4d8266c1b364f3104d982ecc3f6609f3060582eac2cd61f1b0ff9831ac2e16163b061e96bc487e308010f64822d4a3e20dc905ce879a444ea1e4904f287c2414021ea1048682132a3e308010f64822d419520de906a48792417ca16f1050082f042d1a084cad78c7b2418a6339518ea5cbc63cbe0cdf13508fa9479457cf18f648cdd479461e9b04cd8366c4b2a09b305d987ecc11e6081b0f8d8316c1a36170b0b9899dc42fd2083d0fee87bb49bc167718f648314c19520d690b4887f7416ba53718b298330ac6e30c2f0fe78f28afae30d830b4187e0c2dbe0d570b27821dcff8145718f4e96742f2e30c311d6b565c63eaa17590652525c61a92227506f4832a2c2e308b506628fad490215e718600858f494e26fb11cac85acc3ece365d0b9d8341c81614a718600858f43cce4ab105b3509c618620cb0be38d9ec472b259b121d8858f41af61e6726d88214c2df609fb06b18798c157609bb0553881aaff630cbb1812966c2df630853337095ec2ef631ebb05a055ec6dd62163cb3d8c7d9c19ce16e70b9d82aec13760d7b065d827ec9b6143b18b9d833ec114e5f3126d8c300413920ac90b6482fc413e23034acd8c58f416761ebb0b9d826ec3cce1ea73a488214abd6356b106f75bac63f2608530ff188baaad630c010b1e9f2c485620d7b0fbd92ac62e7616bb045387c1c816142b19b5183002f963163d059d87aec2e7609bb06bd8341c3cce1ea70b6487be415b21f2504de87f8c2f2540b18f7c8b1142df15f31847d826ecd9214f318f4d8366c13661fb30f8d85c2c58d95b318f9b8b1f41af608fb0b9d826ec114e6c90be98c28f419fa2b74b698c305418e94d318400828f41932169906808ce22f26308010f64828f413020d8106d882ec43d7a0949139687a6adc63173b0b5d82cec3e0e3a54b318c31ec2cf6173b055d82cec114e17071711548c670ba22e0b118c7a6c136631dcbe18cf32476055c3199de88372d8630a53068385c1c2e760abb0fb385b1c72b23ceab418c28f418a61f2304e98250c2da60c3d0f5e8326c3dfa1fb326e855f4678260a3ab3e8c3074142d47d1851e8314c3d360c3b3a708979411a60c9b100f830cc3f6617bd26e8c20ec122575d18fad82b6c13660873054d896d2b3a30a3d06299ab84107a41d112da587461c3a0c0ea0e8c26cc2cd61f5b0b26829343e46080d04fe824cc79cd7ad1850e8303ab5a30c3d15d687c6c11360c9b0f91826cc17661fb30f7587a6c187617ab05f5825ac195a0801051e8314c66c279510f5e85f0c11a617430b69826b4175a0bc1070659d4610021ec90448829a42f0208a10f245cd463d920c53049985fa416b97d5184d9859ac3eb60a4d0b2687c8c13fa080d2e305e546147a1fbd0bde826b292a30c5304e9820043d9252510fad8336c13661fb30bf98c8d41c16096b06e4879a4149a1e490f5087c22a4a31ec9062987c8c8cc209330469830ec147609b305d98206c1a361f9d06e482d7290a30a5305a387d9c624a08e4a028c300413921e4104a0821c418e20a710b38826a41b5208413c88830f4153a081d21c858e463f7a164ca1c8c22d49d220be50bf287cdc2c6e49911d818229c2e760c2705b1859b293235e9105b19ba44154a395913ae8591abd230d753748c2d8c49f94e9185eb9424411920d7b05bd823ec2e7608bb04dd8229c1c0e1e473248994443e6e6c918b1e8dff4e9231e6306b1881aac92308b51d81858dc70420de50f9b9c24616c616a4a848c23241af60b7b047d85cec117609bb04538791ca62208b51d81858dc1bca1f370faa92182a623163d328887cdc3eaa0aa5045282764137a1e6315e159446116a16e53df05e446147a1f1b064d82a6c13661fb3043987a6c1876096b056d87c8cf42209430f5e9e58418ed7a11851e8314c11a617c32e3087ef42c9a0c76a108c30ec77ed7c11851e89bdc13661f5b0fed87c8c2e260b130bde87bf4b8c1681184fe8293290233b55041e89bdcccc22ab704d988f7c5a756fe1845a8314c1876288d041a8234a8fc3175904525ef8660360cb6adf0c309c144e173b045d87d9c12ce39590fc98214c12c66e60a6f0c7b2418a60d690fa69d9828bc316c10bc05e7863d9238d5166a5a7863d920c53061e820f43d3a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b0fe58276c15b6169b06929d4143e460bbd0b6985e8aea0b08233a148d1d43fb94505862985fb4dc0a1f1b31cc826cc68ea2ced0f4d830ec7fea6198b702c314c2fda4e393f4c558162c9e5ce92434884d476aa4cb90f278317c15be0b57063b85a7c441a22233c0295012e80b09b311ef550163fbe51f90b9f82cfaf00b08010600828f42c7a088d0f4682634137a0b4106de85d042f02322505849f7e4734a1ebd2f9c87c8c3f8623df04d9859cc16e66a00befcc7a6c13360d9b04d982ecc3f660c0b05c58592c155608ab0b1d910a42c9151f9860087b24116a0c5322bc82e74e9721fdd1cd28360c12ba1e9b04cd8366c173609b305d987ecc10e60c0b05c58592c15d6793905158346c11d60bcb065a825a42cd2165504aa82d743c9a16490b6285bbc3d5e71290519823341c120b630ba08790c18ca361b05fa90b2416820a3912569b98414c209d90fdd94f243ef9457984008300411be08ad0f1f96ae4734a0d830b4187a6c13360d9b05cd826cc17661fb304398302c1716164b0be582aac17561edb0bb9822ac18d6163b05e5827ac141a0a8d2214832b42c7e1649058485e0415a21741245c82d049d5217d10b77820fc16c61f3f069f822fc3ffe0abf0bff87afc17fe0dbf06ff85efc13fe087f0f7f829fc2dfe097f057f82dfc11fe1f7f0bbf833fc1afe093f0f3f859fc18fe0a3f0fdf821b4177e0c3f04df85afc197d5ab9af9c87c8c17862a9d295cc272419f61fc7043487d7410620e2ca65cc5fb4933174b985ce87f7418a65f390f9185d0c12665c18a45cc22d42f46086305aa85964a3920c74af9cc200419b61fb304a585de478fa0b39069c89eec12b21780a59cc22d4147a0b9d0fee9e4e413661e9b11098e6942faa20c506a182ce43d797939845a8314c15560c750599944e62e865c18b09cc2d8c19494139840e978e2fc7339193a14578e615be169f3b1c538e62ca64f98bb1cc22d418a67a9906a98594c80b2164f311c85f9498715239849d9f4c2c47358390f8d826cc3d662edd261cc287c185e1e4f062f82d5c18ee4838ac1ccce54f7b24038a41cc304c441a323d1dee9aa6280730a1f06178793c18be0b57063b8f70c60862223258c5ef663d924869109a9b5643fba0a9d0f3482da4173a45d904d9957629bb30c51050483882abb30b57063b90b628bb3084b0f4d8e6947d6a61d9376082754adb161d9862987c8ccdb20823069985f0c197220c4ab6ccd59cdd8166d9851e8314c3e460d3315cf9ab0410fa1fb304a58fa8a85b30c01045a8302c2f960aab0fad87b6cf4821649063a87c8c734a0d8304cd8366c17360bb30fd9821cc3fe6163b05e587c24bc5209212e549eba4441a5be105a085bbc11be0b6305048343412d96d59840087b24116a0c530599824cce4b209b3060582e2c2c960aab0fad831d43e4616690b2a82554734a0d830b248266ce2520bb3050087fcc3e117259840087b24116a17f30f4d8e6943e460cdb056d87ecc10e60e0b04a5826ac2ef20c750b34859242d421f08a02cc22d42fda08150b2793e663d9208b5062998e64107a0c3d3e0882ccc16d23e6119d2831d2c7330c530f8d8326c153609b30fd9821cc3d36083b056d8f98416260c330f91526662f065ce93434985c2c333683104695066612367428bf4cc22d418a617ed040a8b3b4187a42290bce8d052f5330e130b6f9d262d5330c010b1e9ca663df216f906dc826e465e97c998f339b8c416cd6c99867d82d1c52c574998600822d42c7a22233b8c822641b321799058b830dc1b1e0c13367487a3c17ca4f292f0c5dc66a2320c5f11068c10c16ae0c77050f92c662c7a0c131211934642f26096304de836e42df14d1984e48799c2e760cfb042382d1c10d217890472929c413895119845a8593cbc3217e5061757866c9d27ae90556972a418ee0c2f2434884d476aa220d111196f8484320c13050f50866143e0b57240c5706618a608d3061d858ec13661fb306cd8e69447be33571e7352066484616ef0600827242c7a0a5305b185e4c3cce09670b9d822ec19f60807048382d1c3ece0da704f3821a472b2178918919fba485920c610b8182d04137a0c790b868282417b2096d0fbe85f4cb2524ba8bf74c294c12ba08dd0fee8334c153a0cd50f2187f4af5d30c010b1e836642f320b17061b87a3c1b1e0c133674573a67dba3394b674c908c16c61f65114185e4ac9d30c01045a858f4178a0d710b2a9e9a4ced20d990bcc82c5c186e0d8f06098908cde921f64b3b4c2724143e0c2f062f82d5c18ee0c133ed4921a4444624230bce884d476aa1fdd04ae931a41392163d0bc987e4c12c60d751cac826f4637a36ed0473821a411761789189182c9c2e060aecbd34c314c672a1f1b044d826cc176609cb061d87f2c3d8a36fd0469531a63cce173b067d8211c168e086904e28fcb2d0d321352434c7acc1b6617b30639826cc17661fb3053982aac3e361f5b068d85c2c2c76179b1cd2918a2975317930f3385cec3ece39592ce05f6a6116a0c530469830ec2c7609b30fd98592c2f960aab0f6d85ecc1b960c75109a87b14a3920a250f2c85e8a9d5308b506b885954144a46a98b2482e9418e95aa986098ec0c114e0b630b9d8ac0c2d667ca98f3382e4ab9530c0104e4858f43dea0df504ab87edc15de0c1f05b18304c2f261e670b9d833ec1a4e08690bc4833b29e530c010b1e826641b320d8f11be82be2b65309c9067d8201c12320868a994c272419f60b470434824d419c96d29868387c1c2e7616bb0fb382d9c72b20d92ac94c591412316929990987d6a925317f905825c4a61002178105ac85a8412f17e298f2682332bc5308b506298234c2f4617d50f62828928c531f2320a09d0a4173a1fdca514c314c187a083d0bce8f352845317ed1f309a0c4f8216c2985b48eb5468e974298629824cc16b96429a3e4822d2885308010f64822d418a61e6906b8859a412e21fdd063a85e0416662a030469825e43e860b58a3e4c279417ca176eade4c20041a920b49045091782a793) (ReplayFast.packedGroup 6 0x1fdcb2dad06d41a1e213504f082f842f661fb30b85918d4544141b58f6482724116a0849064a85b7c4e1e1eed0bb087acc1b6617b304d982ecc3f660ccb040d87c6c18b61ff305158346c2e161f4b134d9fd542e122a2106bd823ec18d2173b04dd833ec108e0b470fb385d9c10d2395925a282d74163e1fdd0532859949bc20b6905ce837543cf225a50661534d6153a1f9d046185ebc15aa3fe2bc9ac7b24f46a0dc9251a87acc1b6609b305d98206c3e360c6b061e961542dbe2fa318dd518d618d278a4bd1ad28d43d66308506d9528d64e1e16deb91ac21a4191208c8b11add0d41a1d423584a5825acb86b1f790bbc8aa3c1001743597fe838744c35643585f085b7a886b08010f64822d4a0ca79d504d987acc12b67dd50fd985cac3d560c9b066d831d4107a1f2306f48308c1a92090b04398352c3ef2344b0bbc5f75610020e0b04a582d241a921f790bbc83704574579d58f648302c3e363654a4eac2004adaa1fb30bd98382c12960b4906a485de412e22ba2ab6ac7b24116a1eab064d8336c187a1f2305b48e55c18e962d584989635285ab32a706875f35613920c6905ce821a43fba0a89059a87f4412ba0918ac6ac31a4a48968d58685826cc2c961f791af385de281ab2bdb06875fd56116a0de50f728fd8c17dd7755869794a541a1e1f1535aa5ed56f7825b55924d8ec0ad6ab7d952a2a52d561af62cc929aac58f41af61f7b047d8dff42e7616bb04dd87d9c3e0e17671cac87be42df24ce10fc95c556116a22e139129545418f6385d331887be42df2173b0bd782dbc14720b3b354c82c7c1baa4c5505f7829542dca0c7511228319298ab0c011622858f2a8ab0a1d3de059156664a22e1045689cbab0ab08010f9085a3290ab0801056082432a0ab09c91170822b418f6167b1ba085cec15760cfb0fe385dec10d20ac91f6a830641c597395843482b242d9208891b625f65676060a4306218229c154e1ea70b9d82aec13760c7b06bd8281c1a0e16fb0f5d97a52832b35fb06005fa56acc20800af4ac300413920a1d26d885b24159233f111018308411120ba113ee830e2a52b08b53af282b9413ca0be5058f82fbc654e63150b748304cb1297895869a8334ab12b60953e4c82d8c103a1792a84ad74542c79609584e48ec0c114e0ca7055385cec11760abb063d8331c3cce17e70b7d8339c10d23959213258c563d925a15328a96b82ba2b72252a8a87be481c216f8aa8acc47c2e0d651584e48294c18d20b63200a8e9541a0e1707369485cec157617e3067d87d9c2d8e0cd304348e56419aa2074ad0acec0c114e0ca7055385a9c2e7608bb055d85aec3cce17470b7d8339c148e39590f6496b8413920c6904348207496896015846e832ca802b09c9052982cec19761ebb0b9d82aec13760cc70f3385bec19ce1ea704348e5647606093506c9977962eea17e3066a8334aebcb5fa530f2557962e625bc938e4517963e360c9b04d987ecc3d660d0b07059e782c3cb32a70f6495994faca50650b6f90b941bd20909041e87c6c193609b30fd9821ac12d662e58b468293285cb08010f64822d44ece0d490bf48302c14160e0b0485826cc17661fb3043985b2c10d6095b052d87aac19360cdb06b5831d4187a1f230526859341846168d05a68268419860c050b425f5963d9216df3fd282d843d660db304d982ecc1816166b040d87c6c18d60c3d041e85a341bd22fa30fc6825243d5a1f9cab32c7b2419520d0b05859699613660bb30f8d87d6c1a366545041e5099613920a53040e8304c17261663066985d741a6a17750659823a43d62082d0458541963d921fe904f489d9aff4b2b79040057e963d920dc90634824c4f14a080105f6966941bbe0b9d061e87c6c1936366304d987ecc3d660e0b04b58ade4ab4b080106a4859343d422ea2acd2c22548d4969a58b1e9c89476063301063d859ec2e760abb0fb385c1c1ace3959223085be28d4b081d19c192894116a5e7118218888c96322e2305f782c7c16de0d710b2a828941baa3ba50fe55e296a48a08830b6f9229613921e4f062f82b7c16ae0c770b4f8593cb44a08df3092830bc11863b03062187abc114e0ca7055387a9c2e7608bb055d826ec18f608270b3385bec178e1ebb04348253410621f5d3f12822c2c24b08b50bf296512fc4b0c0105918214416823cbd04c699896166a1f350691824b2b44b4225061792896760672258453948962e760c7b117050896116a17e52e74921a4426a3eb5040e8ed543d5e1e5104569f312d04b163d059185a1c2f4e1e672be282e4c1aea36ed18918240c8e8957c58b1e8294c16461e7d0b318590c12060e03189185d1c118e08bb04dd8239c2e4e0cd3046e82bb2cb8b163d052982c8c19f60afb0b7d827ec2e7608bb055d826ec2f4e1e670ba38311c2dce395905c982d8c3cfa166304e28590c19a60903069a87d92f98b4cc50b9d9b31618f61eb0a662c272416760cfb042382d1c114e1f6704348e56410620ab10b3d82aec1ace4b45050f97ce4f00a1f2305e194ae28e8b164306be859f411096b458bae8334a968b091527225cd16116a17e506bc58d162c96094b04d987ecc12360c9b066d87f74ca8b74290f91515163d623cc1372256516b9d24869109a8ed54cc895145860087ac42d62085106e882d02dc8b0c5105a053916126a1789101d55916d93209c8b322c2e74e9721fdd36ac82d745a767405048d54916e30a0ae50b3a82724116a16df0f278317c15be0b57063b85a7c2c9e08950b8a82454185e16ef050f973a490d20d710b2a884d476aa4b39046f88b8418f6173b067d821a43eba08312d94838242c920c0b0485826cc10e61e9b06a58e69478395985844a82c3ad30b0895049752616122a0d1eb8c2c22d4827209e50b6f99a12fd0b0c010b1e87be42df208d90fac89112cd0b081d2b028593c8a0a0c5f0b4f82b7c3c9e0aad05ab831dc116a0a3d0629830bc441a22231821979c45c461ef90b77859bc3f320d710b2a8375418ea0aab0b55826ac1b5609b305d9821cc14e6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b536148314aa4bb08010f64822d4147a0c99054c87a642f1e0b4f0ba78340411020b3d045e82de42c961e4b04a582d2c13660bb30fd9829cc16e60d0b0f45821ac18760df30fe585eac183609db05798326c19b60b6b0f9196c74f53a08f70bf2827b417da499d06e493dd2933b1ec90629832a4a93a409d3e8e831243fba09d30469834cc104616d1040c5ea763d9208b5042483254de3a0ca92b8e833c4a93a0de50f7285a3c5ec6098eaa4ec314c813a1fdd04e987e7411a617a30461834cc1c4a39e2a04ec7b24646a1fe9165d5bc763d920dc9338e95c763dda164eb38ec593c863a090d10d956c761bda164eb58ec22d418a61f4304aa8eb5411a5431d85ce98d12fa3b1ec90b989c7249bc223f2ba8ec2004147a661d064c82a64171e0b4f05bc9c476a11a6c6ca88ec2d44fb81611d8f8d87d6cb5597e1d868585c2c13661fb30fad8366cf559661da2e69c87415ca0c9526e698874b259721db1b682074a839621d845a8314c12a60b5305fb85f94a559741d856187f4aa83b71ed240e824743e9e0b9f06af9a5b2903b601d054a8367cd159601d84e4822d414a6592d06f287b94a7da1f1d044e837bc1a3e0c1304c4823b4d3da0d26a9f6c3004fbda0d4135765f7b613920a532eb685e543f2a08ef0ff791a3413120b4734f6c5cec1af62c54b8f6d3734cdda4eed2eb6822d43f1e5aed067b53bb6116a0a952d7685fdacddb08b506cf8243cb5db17e52c965abb6139208b505299e3b4123a1f1d044e8367cb25a1ee5068f953b61826098921d6823b2f1db08b53fb687e3c109e1f4f2c96837943dca560cbfb6c2724116a0a5334b682a542f2a1f9505cf964b43dca6b6d8ff7826248d1a3b8505a358db63d6e0d772028964b2badb08b534b687c7c1abe592d0bf2837943dca460d04075a5b68e5a4a6d135087c6c19360a9b04d987ecc10e61e9b04a5825ac15b61f23066f85934eb5a0a4ca536c22d4d15a592d06f287b94d0d97c6d85c9879d419c96c6d86298592c129609b30fd98326c187a5f49041e5a1b6935a0cdb056d8aeb43f660873054e825ac1536083d04ae968342c9a0a4d05fa82234fb5a32d706098262415da43ad9dc28349afb5b0b630ff8825b49b5b35e305135d6b610020a3d1ef0827f413421ebd053e82de2935b0c530f9199ab43d360d9b2798826cc3f6609330f8d858ec4ee966ad855694834f55b4aad2d56c30f4e85a083ca556c7c6c7a76662ca956c28f473fa0aab0f55826ac13661fb3043987a6c5176094b056d8d77c3d7968ad854f9bcb473fa0aab0f55826cc3f661eb3211a5bcb6116a0de50f728a7fc3edd672dbf1c8cd828e5b08b526e69b4b417ee17e51cfe82aac3d5609b30fd987accfba96d2d845a964b42fca0de5050b827dc16c6712cac96ced54187a43cd041e5c4b6155a7a2d0f8d82a6c136608730f4d830ec15b60c0f3316c28f4d01a748cbd16c22d4187a083d054e90f341bca1ee504fb837dc181e0c1332169d0b618a609d32928590b63d921f5b066d826cc3f660d0b191a825ac195217430b2685ba4141e0bf535e6823541812165104b699f0415d16bcd84e4821a4cb8a6d4d2df0825b2879b0c531eb797064f3ea3234a6e6c22d41c1e26a10bf28ed528b9b1ec9045a837243f9208290634977d415ca17e506f287b9480a2081d28469ee341bee09f7067b85fdc101e090f050b830041392163d060982d8cda9a774d0b9d833ec100e0907069395914a09a08690fc0824d42f121f5d0576824642e060e31063c5dd36139216470f3382e4c2f261e7506ba997146dda1ea5043487e6462460a3905bc5b536180209c90b1e82824a09a173b0b438799c172617930f3a835d42d66395932e28dbb4560608e7067382b9c10d208bb055d85aec2f1231230603832ec150e08e5048182d042e4a09bd0bdc85e842cfa17f9048c82c1412ba16f71aaa820f2a09b0c0104e482cec19f608072b2282d0410d20b890bd0824d44a297b8d84e48294cf31a171d0f8e822741a3e0def06098262411da0b630ff88349c565e166ca2c6c2674b5a1798d84e48294c155a5a8d38c6c2e542f2a1f9520c6c7fbcfd1b08ef05b187fc4154a16470b9d82d1c8d1b0c1304c482392b51b0a3d2906952343e360a9b3406826cc10e61e9b061d82b6ce91b79610f5e55236147a0c3d041e85e74a4a22ced2286878f4c819508d8b258252c13661fb3061d8326c19b64a290f9155c36180209c90b1e826642f320b1704278363c3d1e0b630ff885a942c8e1e472686c5cec11760cfb05bd9c8d28a1b73f50be187c8c11b60cdb15d682ecc3f660b9d04ce85eac1296096b210696832ac1b0d8f17b187a3a8c1b0c1f17b182bbab41b0adf0b4f94832941b0b9717b18265aa41b16ef17b18287a841b0801051e85934149a090d0ffe85f0416f1640db406830f4107a099d30065a036147a0c9b0fd9825acc721600d8400828f4a4a21f5b066d826cc3f66086b04a5825ac2c9a0a4d053e88fb42d1973f5851e971843d7a1f231c6287a6abbeb0c531daa830f4107a179d210897064f3eb09b304998ad82d3eb0a3d0629832f4157a08a3065182a8c2ea61f5304eb85ddc3eee0acf0fcf87d7c2fbe093d0b9e8794c1aa677553c3a903d42dda44f5327a8287493aa0d0eb27ad63d4116944f5845a9a3d4b1eb17e5307a5a3d6a1ea0a1d31ba8343aa1eb4435307ac28741a1d40f5bd3a95dd415ca5b7517fe53dd618d209313c5255dd6116a6275333a8343cb6eb637506349275412620bed3c5258dd610021ec9045a832a41a16170b346a826cc3f663bdb06058592c1a560aab0bd98230c3ef21779063a8c50c2eaa17810fe285a842c9166758424903528ceb0c1332e25e9d63d920dc93a3a822d4d8ea5c75313ac5f94feaa0d0ebe3ac317412d95c75a21a90352d8eb0ae5221a8bff2e8eb42d5042483254feaa40d4bc3ac7b24139279350b76996d42dd20dc9321a8343c5ffa16df138787bb43d660db304d982ecc10361f1b051589a6cfeaa0d7b0b9d833ec10d20df1269a8e92c3fd2) (ReplayFast.packedGroup 6 0x1f790bbc859243f660dc10bd982fcc1b3624a6a071c22d4147a16dd1eb7970644bda0c350f919218c573e087d0fbc5ad8e3fba1743191a5cd8e147a1f5b066d89eec13661fb30be1824ec129617330bfe85de28ac70dd907105e58e1802310104e45a58e19f661630b9d82144d98961638600833ec2df6173b055d831ec19766fa30b585998e186a0d5d06a187af456f62ce50f4d5c98e11fa09bca931c5de43cb2165919125f18e18a67d831a4a87de413660a590fad88f7c3e4608c30fa19fe8a90c7164b04a5826cc3f66409d2f605fe8e79ce0d33199d5be8e2fa20b40a7d1c5dbc14b20c59191259e8e1802163d06a0826642f320b17061b8213c85460ae532d18223c7d6a58a3067b82c543d1d65a38ffc98a8cae4579a3845a8302c14160e0b0485826cc17661fb3043987acc3d36178b059587aac19b62cbb06a5831d43e461f7918a18e9f44a4162a384249128a854708b5279187a3c1bca572304249628c111e44a385569a184e0c158a3842c9f60c3ef148a386858222c13660a730fad878ec92ba1f22b791c30c415614f2385e29ec8cae470cf705f68793a8e470a5106825ec8e1092412305449148a96471ec9176f87a74167223df0fee85de41366094b068587ecc813a0ca8a291c27243fe22e370b9d833ec10d208d51efe8229282474e23046a827c47b4608a4a711d988c3fe20b6319415988e3d9209c9045a8294c3ec60c1305f18363c3dca3cc50b9d833ec3ece0869066985ba415a60ca92e0c82c2c2e1617d505d987ecc3fe60a2b06e58b53abf871ec9045a8372418d27edd057285f941bca1ee53ee15af0e2c7a0a53045387d9c137a176306695f70e13920a533cc19f60ce386171d044e8243c1bde0b630ff8936b42cd971c3b0e1830dce2f961c384e49db0c13521f37065b8bd8c17ad76c3b5619eb0cbf065ac304775eb0e13ee5ac385b19cb0ad5870c9f2fc18203ae58709c905299530c172a1f950bfb823bc3fe23dfd05525530ebf060a1704fb837dcb1875643050482004180209c906099150c2e761e6705c985e4c3cea0d751cac919d46dda0ce704348c48c15760a39065d82de416820c59049085ee42f021ef710ea87aca8a870801060082cecac8a0b41051c824842f720b790f7b83164422a1781160587d6aac8709c905298304cee9a173b067d8349c3ece0be72b22821a472b20a39049a85e2417260b7904b387e6411761e470f528335419a608dd065996ca4185a0aecafc1d160c8c1a6ddd2dfe85dbc3fe25b833dc1c5cec63ad5b83852982cec3ece7fbd215883354547a3d7cbec1c592c129609b30fd987a6c18760cdb12f25160ef7fa7e7cbcc1d2ff4bd06717d2541837dc3fde0b970bb782d8cb8f95e8386008272410e20c71053887cdc17ae09370faa82d8ccf794a8384e48294ce2fa4c8305ca85e543f2a7e8d0bfb5320e180209c90b1e9fc0c2dea095705778203c16c61ff12dde8309c9a1a0a26bf81ddff4142e16f704fb82d8c3eaa0c133d8151c0e1386563cbd81d50f4e07a0c0104e4858f48c06173b0b238799c172617930f3a85acc72b265c51b768ac0c19ce0869189182aec12060cbb04de827642cfa1ea50582828242ff217b905a05180e180209c9059d833ec114e1f672b22821a472b209350bc49c00c17260967045d8791c3d4a0a0905a085e843eba5b28b801c30042c7a09d90f6c826f416820d89043c94ca2effb5bfd3dfe82d8c2cc6767cbdfec2d8c132d5bfd860982624a2f94bfd8600827242c7a0a530b8e822742dae0b77046782d7c121e0def068f82ebc16c61f550ff8859b4184e0a27049385cec117609bb059d82d1c114e096706a387a9413b21ed904de82d0410261689043c9f1b2f9fb09c90529913f499fb0b950bca87e54831a17f6a27ec30041392777d24be8244416220b9704cb8325c16c61f5506099c0f43e09777d86008272410e20a710f9b832dc2cee093705b187d54154a16470f238251c2e7608bb055d87d9c12ce0de71cac958f42fc60b92a4bed85f4e2fb570d067b545f67afa0ac8b0bedb2f484fa7e7d85b18598c65ae0aef3b3ec272418260989313e821a4126a3cc5253ec5cec108e09c52428589f6cb8a7920a13ed1ef4b8f97c7d97b187bbab8fb09c90f9785dbc3eaa1ff13fde85cec1af61647055283714188e0abb0b7d8dd5c10d17fbd84e4833ec108e086906e282a24cf7b3da3055251ef6c77a2f630b9756ef61802163d06fa82bbc3fe21e6cb1dec304c13923d7d375e8799c1ace173b055d833ec108e0b470fb385b1c10d23959049a832242eea08e50faa82712dd7b09c90bc982e4ccb8a1e7506ba8e56410d236ed067383224157608c904728311c3fe209c4b65ec30041392163d040785bdc13ee0df7050787d5416c60c13381e950f48a7a173b0f3385e4c172646750f3a85acc72b208691b768ac0c19ce31230bc49a0941576090306a8832ec137a0b4104ec85ee49251453d84e4833ec108e0b470fb382f9c10d23959049a92d1412ce08bb04f398054ac7b0a531cac8e47419a57a3d8600858f41826703d044287c1413b21ed92a1e85fe4ffba483d0bdc8af22a87b0887054385cec2d761e6705738c5f2907b1fb93fee5c0f62d0e1e870b9d822ec4c8d7fdd84e4959142e761e6705c985e4cd392467513305ef763d0e08bb053d8eb5a97bb0b910bb45cf762e767ca8a9eec237c2cde0c5f0456830c45ff56ddd84e482ea4941975dd84e48294c3f2a0c9f047787fbc16c60c1304c487fc4794a08c8a0eec844418f57edd9daa935743f6617b304058382c3f160a4b04a5820ac3f56096b0ff58366c1bb6083b0fbc85de410021ec9051e8314c10fa1ebd0bfe88f7c1bfa09390b9c82ce413661f230bc08342c2ed63495046d87b042f820dc105d982a2c2dd60a5b21ae8274c16d22d86a1aec22d42ed20b553f148330a9abb1eab058d8336c2c761f23358e9257413667a5ca4aec28f418a6164b11ef87de410fa665d0b29834cc12662b7b15cf5997618a63adf04695e976d4ba74290fee5a9763d92)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x612b9d8182a7c114e0ca7055387a9c2e5a0bed0b9d822ec157609bb06838591c198e1ee70ba385bec19ce1ebb1cac9e0ac3ede2985045a82b148895782b86008272414a66dcb067c833642eb20b4104578790c11861e9f39e5829d41a6a09350669821a43cc6165d0fe95cf2e14a61775066a8334c2fc61f8906725b72e180208b5051c826e411f20ab905a087ebc2e821f451788828f4530a0de1336587d54115e0b431aa49622c3d7966cb852985dd41a6a0d6506698798c194972cb845a858f4dd160a9f0b969552c147209b906dc82ae43f5e1f4525a590d2c17ee17193ec58341c3e0e173b0b5d8229c16ce09bd06de92a2c13660aab1cfe82f94da961f6ea5a5c30042c7a1f671f7a8339a86973959070e8ff14c5156d4b9cac8358c18260d92aaa5c22d42c7a0a530b7c8341c160e17070f8385cec11760abb0b5d82cec168e08a70fb38791c2d8e1f7b14c287c64158a4c4b1cac96e2c2fc608130669826f4d786578aa625c7dbc88960bf7070e90652889708b505f68378417ca39fd055587aac135609b30fd9821cc3d660e0b0b7995792af170cd5056c8329416ca1774adc5c294cda521e630669834d42eea0b250fb25f62e116a1ef911de85be485161faf051c826e41b721f6f0fa28bf2417ca39fd045782aac13660b4325455ba2e1802163d067d85bec2e760abb0683832ec154e7298a545c28f43d3623851f8858a2e60364194a145c58f43df216f91d2a82b641b7233c8aa45dfa545309648b86839b4a42e766bc2ac45cf04413660cd104799c722a1170d0711de5822e116a5d0b04f292542be170c53341891f4411a60d430be19cfd28e171f1b054d826cc10e60adb23e887c8aa6170a3d3570820f4faa23234ae85d25c43d916d0b8b3c9342e3d920c533a8e85bb4bc1608a9054a82e3c1b3e095305a998874a55a0ae537965782e116a525d310582474173e26a126e68ed54192a0de50f72827bc5ec6091eb105c272414a65fc33c7985c74113a7cf30487832543d9208b526f9837bc1bca58a31daa9228c195279e327f987bb415bd4ff3840087b2481c61fdd0ff48357490c65c190fbc85de45dbe2cbb0b2c85ce43f6617b30bc0537ce178a51f3068f8262416c61ff10b368289c11760b7b0664547ce3d9208b50f728ed54f8c648a3065482f54f3c64af3176f92c8c167248630bbc52bce147a39e30fbc85de416727ec0be79c7b24116a17e51f5a8ed5491460ca93cf19ab8af1e708b533d19084c15ca17e506f287b94bc660d4d3a5982f5c101e17f7050b837dc13ee0c1305b187b24139251b329399f9cc2e760b3b067d8229c3ece08691cac85ba417260ca904b38df94117616f70f2387d54e0061ea4bf39c300415ba1647061387c9c3cce0b9306ba85acc3d4a41b30f2e8288412d952738600858f411aa47b30b9d8591c3cce1ea505c985e4c3cea16b31cac835f4118636ed15818339c137a16f7055d8240c3db20cbb067287e24168147b386008294c16760d270fb38e56417260967045d8791c138e0a270f528230c2dee1ed904ec82d043e1a098d0fc4952cc12d951b385048302483670c0104e4941342e761e6705c985e4c3cea3959233a8239c19ce0869045d82aec2f121f5d0603832ec12320a3105a05d2ce826644b2aa59c2974d68a0aeca259d9ccc65ae0cb705cb8307c3fe20b633059c5b241af60b7b0b9d822ec108e5b830f238b3f2ce676ddd3899918341312533306f89f9f4b7f9533385298cd8c1192166306bd823ec6036173b04dd82a4c108e0b470fb385d9cf12a203ab899cbd8c3e6d513384c48304c19d9413384e49c63414a55e338f648272414a657530ffc9f60c6fca0ca90b749c74cc46617950fca9adb2c4676ddd060082724ffa609410438831c414e20841065b87cdc11920b7b180d822ec1c0e1e471c109c242ffa709c923069b74c2ede1eef04c48304cc4fa08690b28837c418ba33630464886ec2cc60d7b053a929f2dba775d317b18387aeba72f630ff882d8cb3a63e372dc15674e2ca208d5062e8a3b2e3a70bd7040785fdc142e0a0f06fb827dc18260b63236983174b18546d384e49d34c2f260b93233a835d472b208690fb3859441812173b06fd82ba2e9a709c90f338259c2e7608bb067d82fec10d216513d495434e18f6167b0b9d82aec3ece0d6718be53d4e4bda361516f655d4e3d920c5339c9832a41a160b0b0b858222c13660bb30fd9829cc2c961f1b062d87d6c1a360d9b0f1d87c8c17861e433e299b94c181e1eed3a1487f7413a62decb729c3004139254532f419b14c1a220b11064b87d5c172e1697071a9894ef2e241dd05a25f14e147a2e3506295b14e13927cfd05549f84aa8a709c906298294c2f2a1f95042a87fbc80a61fdd04998d22a80a70a3d06298274c11a60cc30411821f410de0b792346828e43e8e292304a25ce4e13920a530b7496a4c99fa5e833ac99b774fc25759384078285c141e0df704fb85bdc3eaa0c0f0f768304c16c6703d2a1e87944ce261f5b12f6826cc15a61e9b30495ea4e18122ea4ad49db44c17ae080f0bfb8285c141e0df704fb85bdc3ca20c130faa82d8ce07a543d338987d6c13661e9b191a82b4cc1272b03051e858f43c860943044287af413b27262b389c7c8c17861e433d1e87c1418120c5d0bfc82ba4f2e20bfb045d829eada275e8336ee8272414a67e130bca87e54133e1fef2346822b4168e75dd2089c5cec51817e13a3069d84c2e5e2f630f975d84ecc267c7d070f5984e115a696311708dd042cf629eb055d85dbcc427177b20ca5084e10021ec9051e8ed54f8c648a306549e78cd5c675e31eb787f743fd22cbb0fd985ecc1296096b06cd87de42ef222bb0ffe85ce412720b390bc085f042cb23e410b778303c16ae0c770b4f8287c162a53dcbaf1d70641aba1fdd05569038af3c708b5051e8314cc3c62d3b0b299998ac3c70a3d0f1e88f7c13666b63045a85b747ade5c19061a9cd8cb5c717c30f915ab8e10021ec9051e827b481c61fdd06ae837a43fd25c1924319e68c5976) (ReplayFast.packedGroup 6 0x5087845a87d1410461f22bf83cd04cbe0f3ffd068385c1cd862173b055d879d43ece16c7257d5ac1e11064d0725128253aa60f08b506298594c18661f2304628330a9a0f550723035d41e53d20cf8aa83c314ccc0e165304118323cb30a3b03045382a9c2e760abb066385bec19ce3959257d8230c3e1d6607953a8314a8c0f08b50f9187d14118a089506218290cf7f562078f64828f418a61eb306d985ecc13660bb30fd9859ac3e360c5b063585c2c2c760c3d041e8274c11a60d5d065482e7419861e3d0fde91feeb0aa1f8cbdfdc58f411320d17041b85e3c189e174f064787c3c137a50ab1a098229c194e0aa70f5385cec11760abb04dd8331c104e166705e38339c3d7639593fbd8253c129a1743257d826cc3e3648fb041e52bee13920c5305298342c18560c3b0469820cc19a616d50bba82cd41c6a086904c7831a4414548fb84e482574186270ab37cd822c2fef71e511ba457dee116a163d0f9187d6c19b60adb15d6826cc3f6608730f59825ac1536083d29dd971ec2fca627b273d8310c1486417b3fd2822641a2e08370bc78313c2e9e527b04a7505ee10020a3d047a833d43f194e7b856f858f418860a43063b8317c3c9e169f05ab8237ca4f7722504de589ee161e1fcf3fd2830bab8f73d6f21085b1ee116a7adb057285ed4156a09b50bf28205417ca09e52b1d830f4107a4ebb044187c8c3eb60cdb04d987ecc10d6096b38dd82b7c103a0c2f3c5d98eeaa7770d9d1a5658eee2c7a0c430521974ec2dde1e4f0b4f82d5c137a0b6339128ac0c11be0ad31a565c6ee10020a3d052696dac99760881045e85a329d7746bb058787f3c99760c2ea35dd2aec11320a4f265d8793a957742bb068b8795c99760b56a15ddd2ec2f1e089f0b4f932eeb27640baba5dc24c4ba7678bb385d9fceaf17708370bdb90144c4d60c76b85dc5d3c12be0adf205dd5cecee757f3b840e97cee441a48392f38990a2ee77626b24a855ceeeba225b517e18ce543e4609b304b98332c2cd631dd2db5934c4c4d55d3b8fba8313cca760c5eba9dc7b241b9262d4b29dd89ac3e4675d124a8564ee10020a3d271d9a784d7124951044082cf4117a5d892024538ee150609833fb5558ee147a1f1b064d82a6c13661fb3043985b2c3d36096b042d82b6c3e46088305de910ec3e7a5b6b0421510ee10020a3d3aed8226415321699068b820dc2f1e0c4f0ba782c3c131e168f0f428323c8fb70e35055c96f6e14a6428b068385c1c2e760abb05a387d9c2d8e39592ef296e2aebb70a3d313587af411fa0c5f0f2785a7c18ee0adf05ab98dc42dde0a1f060994254851608df3245820cc69e946dbb16a832a2f5b741ab22cd8217c18be1e4f0b2785a7c18ee0adf05ab92d6c185e089504e4822d4103a7e5b24049e96c11063b032d2d8237c3e4608a7055387d7411861f450b9d82aec3d5e24ad063d85bec4fb94b5bbbcd9956c9e61535b862987c6c193609b30fd9830ec107608d3051982c4acab708b506629de6c76aa1e9b06cd826cc3f660c0b0b859742afcb708952f2dcce0c444630433f4287abc1186465b846f9e96e115a69a4ad2dc2724116a088306218ec0c3e4608a7065382a9c3e8a08c50b9d822ec1576166f125687abc18f608270b3385bec178e70ab045882534df377e25043453e6e7cc20b12bbcdc22d42cf20cc51cd29342af7377d9b04278327c2f9e0caf04378225487370c311dae5f66e3c9e0c5f3acd82254185d759b86178237ca4621eaea2cdc2004ee360d0b058585c2c13660bb30fd98302c1756166b0f8d9e7543fe60a2b063585ecc16920d492db5830f4107a4c9b313590a6e2c9a0a4d05e087a842f014c9b8400828f418a60a990f4c8340411020b3d045e85a34109a1ead04868c3d416660a33063287c22ee370801051e99eacb6d66f6b044c82a642d320d17041b85e3c189e174f068082204167a08bd29f59a06cb236491b05875646e116a0cc530d55246e112a7e1b208d9a9acba15411ba5358302afc370a4d04268220c84365d0b05a4835243e360d710704826cc2d1e16cb061598baca5d5421b86058282c1c1609b305d987ecc2f560c9b061e896d4173a090cb40dc7b24195279d506f4826cc1a92086b191a8282c1c16168d05d987ecc109a17ab064d830f44b6a0d9d048654fae107a27670f8d8326c1c1209b30fd985b2c1856086b070582d24c5ca08830fc182c3cb30a1ec9317592bac195220a32a75941943dd2098f05a385e142e76508b064752bae1ae2168f2975c2074bce162eb8f9d822ec2e8e54eb06b885a3c103a7fb0aa75c7b24195220a3283287ba4131e178506478304c1c6a0ab906725fdae116a0ac52da45bdae147a536b3135820f42c9a0a4d0fde9c5aab6d70801051e823d419ea084ca9b5c22d4147a0c53313585934149a1f23046287ef4e2d60c3d2e8582d3413a6216305055c5ae10021f1b044d8326c8bca09b305d987ecc3d6617ab070582d24ab4a0bc104865a9ae3e364a6b84d9821ac2d19526bbe35989ae13060a8338045f1ae147a0c530b268293413fa706b04998308c12b609b3060587c6cba15706b8400828f4107a4f3113b387c6c3d7a1ea104d9830347a4967ab84b5835ac3f660873064d8242cf55573ab8600998c47ffa0d070b9d82cec5e920b4105e885ae4116225dd16e4824146f2169ab9387946aa93570a390b7c5c6ae2d8a0864a8d5c5cb4c3571f833685506ae3eb60cdb056d826cc3f66087306858382c15367aabae85820f2b5577fa52e855aaae3f06270f211a5caae2df24c550f7c58aaea44a0b3aa155c7c6c8bca09b30f59884d299570ccb0565826cc17661eb306858282cd15721353cf0522ae1b924634b855c30c44bb950ab863d8e1748157173b04538ec0abe57080106ac8c04c676d772b840087b24147a1e810608828443d7a6e2106985ccae147a1e5f135090cae7d4a1ebcbe95c592c2cd65c34b695c84d4fba94d2b863989c3aea5708b50f8c8e7f49a1624d70555564ae73fa4d0b05559c4ae5816270ea895c5cb4153d))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c7b070582b94896e090f251382b7a896f45372513930dc141d68b7862987c8c13a64436a85bc28f43e360c9b054d826cc3f6608730f5987a6c12d60adb0f5e87c8c13fa1fc33a9b8277c1ade69853e9bc7944115a0c312855832c2ea6f5937044a9e4dc8a6f4c37046f5e4deff4a0a4cac9bc283c3dee4937844a9535ae26f0801051e832641532178f0ba7823dc129e7345058796614986d46378400828f4109266d7064c82a642f1e174f04a793b5cd6aa5036b61bcd04ce06d4c37a85588b82e86f44e10f4e87c8c886f6dc13c1bc314c2ca60933100f820f2e06f0a1d2d73540de116a0b0f06bc837943dca168f04c787d5414a61e513ceb88b8418f60a7b0f3d85cec117616bb044387d9c3d0e1ec70bfc8e5643e0a177504e19e252f3af0e35050e99ec472b21775066385b1c2e760abb059d833ecc4254ed7857287c541af20b0eb36bc30749aad46d78600858f413320b9906a78223c151e1e5106189ef742e095cd78400834842da14cd784ef835bca9af50ab3cb85935e13920a53053a82b542daa0869066983374196560d7860082cec170e0b410b5c85d129eaf16870f4385cec117608a705838ec0c3df16b5786008272410e20c710b3b824dc166e7971152385d229aaf0c0104e49a95cf0ae0a410b2082ea42f5241570f8b9d4749ace0b56a0abcd804fcaf0c7b0b3d825ec2e760abb04dd8229c3ece0d671d819df02d4af0c0104e487904128208710638826a41b520c9506649cf9c2c6e751d26b3831daf0af77973acb8233c16be0baf04ef832543ca26397049782b7c9ace751cbbcbc213c193e099f065783254a72e17cf3a8e9359c2d3d53978f2898e5ea15608ad0f585f65e11de1ff10b648b7f4ae4d75978600858f4dd2e16f504fa8597c2d5e1e5104569465e3d620a7b045d85f1c3c860accb74bc30042c7a6f1704cc8366417320d4f04478325413921e51204b833e41a0e0b070b8387c1c2e7608bb055d85aec19f61e870b3d87dec533a0d050564830644e3d40978b879d4749ace1e4eb78bc2ab4e62e67170f8a9585ace2f7b17064a9945af62f751d064a9359ca9026e80b98bc3254116a55170b3c83794ea2e1eaf268bd2f0411bd751798bb8e83aaa2f5617328bc3004139216cf0517822b4660269631ba0829ec2cf608bb055d82fec2ef6511d39ca5585e180209c919c19cf9cf782340b056485b24760617f1055382d041576088912415305e147a087d0bde82492c82f0801069885cc41a4209d0b40bc5b144bf948178b7287b12e02f1f5b056d826cc10e660e0bff3c28f41bd60c5b066185ef43f7a17acb3f3c5a74f3ce0c3cbdf3cdf54ff4a63e6b5f3c28f48f420c52b9f3c35ec81564b54b1f3c7bb4d9ce6ae12a735779e76062e22b6f3c294c1a0a08850bba85fe41386209cbcf3c28f418a61f1b054d826cc10e61e9b061d82b6c8f421f22b773c30f4575a1f1b0f91826cc3d360c3b2f8556b9eb6aa4b55056485b24180209c9054487a24441a351ab673c5a74575a4660ba73c59e4bacd54e7851e820f4187a1e9d04ce94c2c646a09b30b358316c3eb61f2306619d3843c7a1fbd051d87e3417660c6b2c2a56d9e180209c90f588dd0418f60b410b9d87bc47f855d67a68587bb49acf620734d55d59ef8a61f22aab3c308410716567845a87ed4602a0d0b0b858222c13661fb305398592c3e361f5b0bd98366c3c767bc1044187c8c4bca0bc33e299099c145e67a713878237a84cf09c9055693e9c2d9e1ecf045687944d2c66f23053d859ec11760abb05fd85deca23a0869064a9415414320ac8a7d3d6e9c97821eaeabd3dd0a417b967a7851e87de473be2b94add3c9c3ce3816ba79a738e692974f0a893cb15ce9e3d9208b50629832a417aa0c750f2a8234ce48e2decaad3c5ecc1b3659a6a2d3c7acc3d3659a79cd29cc9ad34f1ec9045a85f94734a0d830b4187a6c13360d9b0bcd826cc17661fb305398302c2c960d2b05558206c13160c4b0bed834ec2e16163b0639831d41952213531e45129e17da4a46bc53d2c9c3d5e0adf063b8317c3c9e169f05ab9fc9e112a5f27840e88834608622233f4255c9e13920a5305ca87e54195e47e1047752c9e185e7327909a9342aa64f1ec906299849ce44e0883108a87d6ceba209b3061d8234c104651270b6e8230c915625eca893d7decd8f5612785f69291cfc8e37e5108a820f43eb60cdb3ae8826cc3f661eb307059289eff4a608ab913d3d1c984d5227b61387e74107a0c1b05d98226ad84f2ed7191a5309e3d9208b5062982d0c542a6c7b3fe387f54106a08d30f1d829cc111646dabfe3c28f48d8e6bc7041e93cc43e3635550f5e826cca47249c6b5e3d8f1c6fca1f2339238b3b2c78f0801051e9271ce48e0b0b0b8582ecc3f6617730f658366c3d7a16fd2b635271e10020a3d06298234c79ce0a3b0b7e82ecc2ee61ecb2b63c2e14cd8f0d21056851b1e3d920a3d062983724b18e09b30f8d87d6c107a21150bf48357411a63ce7051d85bf417661ecb05c25631e147a0c530f4d830ec127632350f5e8234c107a7d311aaa53d1e147a0c5304f685b74ea764d4705a18230c5bda4f5304d987a6c1876093b0f5e9f4c411a54d47845a87f54106a30f51a3a826cc5bd9594786298342c111609b3053987d6c3c764646bf23c314c3e360a9b04d9821cc18760adb2323d421c11a57a47860082cec3f7623a2a523d891cc4d572478f64835748db562479e518e094ff497c478f64822d418a6179d32105d11e10020a3d064c82a642d321e99068b9ac1caf0e08b50572828541a2a098f0b478828c2caa28a2abc3c314ce70e16530fa187c3c69ea523104a75ce1e18a608d3041990a1c116a65870fa282314191e7f070f875961ef50e1f0f3f4394a1c11860c8f04a79c894aa2a62ab17115fa1e116a0c530619834cc10460c65063a9e21c191d7a879a0992a1c10467286a543d4a1ce50f5f07064754a1e116a08350f4250a1e116a17b5055a82f9413ca168f04c791f6c4e1a0c8ebc43c263c14aa0e35055c96f6c2d1d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167b23469987c3fde086f06ea957baa73f76ef2e77963ba873f66d70f76822d4e53e099f2b0b828bcd3561eb306d985ecc18e609b305d987ecc14e60aab0f8d87d6c1a36170b0b1d85e6c3e467c5320a0879bc3dca3b9b070f5ca7e13920a5304569627c172a08550657879443d620a7b045d87a1c3c861f04ac4fccc04548e269aa44fc272414a6171d0f8e82274193a090f056f9187c13be0c952a768347c923e0baf0f28822b4a63d731fb60f83002a63f0c010f58831ec14f6167b0b9d822ec15760b3b0be385dec199a0ac906868aa8a923f2fb539879a6ac125e08b53bf798fbc76060dd506b7998c4cc3f08ad18625187e18020c95046182ebca3de092f3bf78ec0cc83e173b059d9b07efd0a1f070b5d87dec97dd641f8b1e835ec1a0e30830b649fa1412c617f10f9d826f4d19e08bb0ff182c9c2ed977ef86008229c3d4e173b04dd835ec3d764bef8b6482b242fe22aa2b1f7d53b41a3e55ef06f797ac43fe231911d81557be7c8608b4b2f7c7b24116a0c530ff4830d43fba0d9d0469547bed35650ef20f7c5ecc18e663a10fd9829cc891d76ef84e485aa4b1de17f6a377d9b1c10017aef8f2783254b9dd6aef8f58859ec1576177b0b6482b243d125b66ae77c317c1be216c90bbd82aec2cf6256d2cb799cbab1df0b57063b923be15be5f6eb877cfba43f8d50ef845a837943dca4bfcbfb7cccc43e455f6f8b4f8317ceedd4f6f854487db2eedf7bc12cb78237c115a08df064a94dbceade0c510f5854dbe13920c7b0b3d85cec15760cfb0bbd8fed2eadf0c01306782b241af62b350bbd565be1a9a416eb4b7c28f418a61ebd1e739e7d43d35416f86078317c3c9e0c77385793ebc1802163d2837832544936269b06bd85cec16761fbb0fb382d043d1217d105308240c137a732f06de879f41be2712f1fcd982cc65ad506f86008263416820b3b0b9d835ec8c814faf84e4858f42fe245af0f46832544936269b04de835ec16f6177b0b9d822ec15760cfb05dd859ec895e78af19c2516be192a09c9124d89a6c1af60b7b0bbd85cec11760abb067d8349c3ece0be705dd82fec2cf678af043487e443d6272af8b1e87e4411621fcd2257826f43fc67ccf1ebe85db43f5a0ae8a257d7cbc2c7978af84188230c116208510f575c2be9e5e08bb057d830bc3e2a5ae6af97c35f412fa0e20a797c2dec4d361f15061759cbe18ee0c5f0f2782d5c2d3e7bc106075ccbe180209c9059182cec19f6080706e387f1c14ce0b41043482534131a17d10fae998944a35712f86008272415520df129e79d0bc168209210f44826342fa21f4906bd85dec2e760abb3d23859ec14725c2f12ee87abab85f08013ec18bed46989742f859d832ec2e760abb063d835ec2d0e0c87134d825d4162a0e150b778287cef9e0a5120a75df3e2c7a08b10618892b42ff216392fa787abcfe9e4722a9e7c30043f0217410b8687e44a39e0dbb05dd85cec1176088705bd89a6c1c2a76cf19128287aa39f08012067838843d5e1f993ec18bed4e94176cf84ba82c542dde5f4f0f5783764819e333d05dd85fe411760a7b38555f33e14a60d75053a87b5411621eb1066987f34105a0a1306595a33e1802163d04c687a34579160cf8f4492e9a819f085122b15fd3e16fa1f04afa7df60c10b20d78a7a7c7be41a0e17070f8385cec157616bb067d859ec3ef62d40a9a7d8c3c2dda0bed04f69ca3c12627f77056f9e63c1a9a1e4f044a82d5c2d3e7e4f063b8317cbe4e414f846187abafc9f09c90b1e8290c18860c77062f826f4670608a7065382a9c2e7608bb055d831ec2d0e0c6704138599c2df60c8705e38253411861eaf33c7826cc3eb61f230ba18350c542a166f12569c2ac1162778f843487d74fc49678f8f64827241a16174b0b65830ec195209f90b74821a414a225dd056a9c2ac3ea2291caac7c27243d62514519965e63e3c9e0b570b4f8237c112a0c5f063b9e96a831f1e5504695fa3e3d660db30bd9826cc17661fb3055587d6c1a36170b0b1d905043e45728fb447830baa51f0a5306698598c8e057c8f8f5985ecc18e609b30fd9829cc3eb6448f8b1d85e6cb11f6be70f915a23e116a45a70bf29569ce64e09b30fd9831cc15561f1b0fad85c2c1636163b053987c8c2f366be720a05cc3e1556395504d558c3e18a6711d36079e79c2e860c3d041e82e74e02e1f230461919841a860933150a8234c61ea163b0b7487ecc2f660d9b259382b7c18ee0b5704e48317c3d5e1e4f0b4f859bc663a34130434942ace1556c0fa1fb8d554187a083d17da92fdcd7ee5bf7063b82d5c18be1e4f056f85a7c11be089539128ec0cc55655151711859bc7ade5326adfbdd3dc185d6bf7901a97d8297ef7fa522b89d0b494ee49b6a1fbd87dc3d5e1e4f063b957da9bef23dd21385d7decdae16f6aafbda7dc189e59f7336b8203ab3ef61f7062f5a7dec9ee0d17267b82d5cc3ef7be7353b929dccf6e49b704d987a6cf55956f78b1e832c418f6167b0b9d82aec3f8e08a70b838ec0c2df2229d068185c0c14594cf7b36b8285ae9ef73271d9a9c5dac9ef4637389b911dcd8ee0aad2d3b85a7c92ee1679056f9dddafeef1ec906e4831a4914a753abbbbd9ddcfaee1f22b3bbc7d6c15b62bad04d9821cc15364e7b041e9d66c15ca5c7abebbc250ceaee7e47273d9ee6aeaef0c3d2913928a42c761fb30bd9939ecf14d497786179c5de116a45a70bf29569c13661fb3055587c6c3eb6163b061e87c8c7ade6e40ad3bd29dcd4ef62073fd2529ded01a7e1d061e820f4e85a608b1eaa8336ad8ef17f704878283cff6e0895261b511de147a7bb733db826cc3d661e9b061d87af49f6e7fb7857b9d4749ace0c0ea7dbd2c9c936e7fa53cb059ede3e361f5b31db5eede2cf266b70bfb8267c112a1e5121db58eded16e0c3ca1dbc22b4147a50ab0658830c410de256d24db87c8cd16e1fc32195830f2936f08010fad8336c725a09b30fd9828042dc21e9b04b58f784d8f566b7a85b830f4107a7437345b87d6c19b609b30fd987acc1a16) (ReplayFast.packedGroup 6 0x8ac184e48294c3ca20c0f5a60829d42daa0ad50669821a410620cdd128da33047e6e092313ab6330614460de3326b6d306116a0c53052985dd4dbce09d50fccb03042ff2166f0f82858e413860d791c328334c2c960c750419826cc3caa3c6ce060c300413920a53059a85cd410d20cd30b2e8270c3fa60ae905319559bae830b750b3a825d42e2a0915064ab4d0516820c0f4da0c5cb4c8fe69ab18bb9fa3b16830b2d0607acd0683de69aae9a0d4d3ce87e0d2d0596bf905e50183418f64822d419520d710b2aa6505dd0216590f2c8c8942ef220c50b258792c2faa09b305d98d1d41ae60a8b25ee66506116a0c53109a82b843d6617b304d987ecc12e60c8b0555858ec1722cc40ff20c7b24116a0c53046f85bbc143e0c5f4780baa043ff21e514220884d415c233010f59836cc2f660c7b04d982ecc3f66173b04b98322c1556177304c5858ec110e0b910bfc83214b9aeb4410654835c42caacc418bb4831d42f3a61deda20c22d418a60bd56c00831d41aba418ec220c7b24116a8d810634832a417aa0d09482082ac43ea224ad77009a7fb208308b5063d829ec2e7608bb04438229c3ece1e870bfc8321517021f790b258252c1a96ee0104d987ecc10e60b73061587aac121616d1063a859241a7272c8c5c0c22d42c7a0a530fcc859643cb20885191287b0c138620c504de8334c3caa08fd04198f39b1b031ec904e4822d42c7a0a533fbfbea0418f6173b067d8221c114e1f67043485fe42dd20ca906b885955dd021f99044287b0c138609bd06698388c19ba0de32ce07ba06116a1f790f258252c1a960bb30fd9821cc3f961eab048591aa41049fa8184e482ac4f2e2083114e87aa0617f208870b9d831ec6601f281c6808237c2dde0a1f062fa62043d5e08592b9fb54042cde0d716240884d466021eb3063d826cc2e76164b333f828e4e689c481840087de4e67e164b61808352b31031ff90f289fdfc3e0a09c304e48294c66026963063d821a42e7616e9041882e1c3ece87010669859bc12460b44c780c342c2e1609b30fd98592c2f663c7d109a9498b0e031ec9045a858e4f07e16550f2a832a4dfc2170b04d987ecc2c9617b3109a85de34603ad010f2270c06136608730f4887acc121617810584859235a030b450711829e31a0309c90554b9005f401d5018400822d414aa08592b9fb44048bfe733f0b258792ddc0209b305d982dcc1ae62d490b6874406426a0ae10f5985ecc13661fb304b98332c3e960d9112d27b8063d92164b06a5826cc10e60d0b0f458242c1952d801068487b741a91fa01846f85bbc143e0c5f0b28bc804ae7e55ff0f577c8062c7a0a530b37892b4de460c7b053d85cec11760b87045387d9c13ce0b4507118248c137a0cd3053185974e839e4018600ae00411be6fff0f577e00617aa55eedc00c29455001d801845a82f541a120818d400c58f411be0c5d0f58829ec11760bfb070387a1c15d232a5040482df410716fff8b778287c2ca2573f0b37892b4de460c7b053d85cec1176090705c38381c967e0b450bec8388c3f020a78aaffc294478521eb0a2ffc5de43ef2085927d15a7fe2c721778a4ffc30042c7a0d4104cc85e643fae1f8f052787d3c159e507f070e822d4a1fe0cf6ad7fc2004116a0c530bbc87de41a920c0b04d987acc3d160c3b0469830d418ea081918a18812ab1ff08ad14625a3fe165a6be71c565c3fe140a0c74a87fc5c64b67d60ff84f6905fcaefd7f7f84e485a1cf7ba173b04188ff0aaeff457f04009cdfc426a3c7d0bbc831644c95737f845a8314c3d6617b304d987ecc1556163b063a820d4caff1f430469515fe147a0a0506bc8f1f412720c73053985e6c7c91417f8b258352c136608730f598342c121668aab33fc272419f63558bd3fc272c185671aab53fc2aac2d561eab04d982ecc3f661eb30ba58272c15961fcb04a5936fac8ff172d279f9d39af0ff09c90529833ec3ece43c10434541fe116a41bf0b8c82ed43f6a3015067b8342c2e161f0b064a826cc3f6608730b258332c2f9617b306e58232cce7e56bf26dfc200410b20d791f5187de42f0208c10fa09077c1c0a1ec50b1c837e2837f08b52d9f833dc192a46bf06f295afe3d1e0b632d5f51afece7e4f3f0f2756afe3fe216c916fe85a92e57f0801045a8314c10b20a55063a82aac2d561eab04d982ecc3f661eb30fe58276c12961f791f5185e0411820d250b6982d0c2f454f3f8b968bed4d355573fac9f822d2ce7f088f22519ecfe2e5a1e4ead9fdd0fc3c9d6b3f842e829b2967f0c310f225ccfe116a0859052a87de42c9623a50f255b4fe13921e513cb8831ec7852173b05548de42b27f0dd50b1c88992927f08ad27a75c4fe3d920c530b4a87a54132a0d950fe4838a416a62984ab1fc22d4734a17e525ad85e6cd47f2825109a528fee1de0a2cb91fc31ec5992503eb11fc5cb43f060bcf069782c3c1c5e44a6ba1fc5cb417c2591ab21fc5b7c2e5a69f4bc1fc22d42c720dd51062520fee44a3301281fc58f418f6167b04bd85cec157609bb0fb38359c6cd567df844a9e96a8fbf1f830fe782254fbbe5f2705575cf7e103a3042a9efc2fb43fee43df870e9ef02fbbf081d3d2d8230c14bd4ddf860094d54b5ce16c90564833ec3d12173b05a08341c18421ef8b0efc5f5411a541df842c82092fdbf09c9045688b84a6de0aa90b289abbacdbf0aad3bf79d37c523e1f970b5b85e3c113e30150b858df943f660d9b266fcf28c2d3d74dfb26f8227cb10164dfac6f85e3c523d78dfa2a283002b1bf09c9045a8294cfcbe0883136185e543f2a16b70b4f87e0c7946098305c185f3c3d360d9b05cd826cc3f6608732b5885f2c15561edb0b1d82f2c11de0a552fcf822d42d920ac90f38826243fde16e52af787d0cbc517e5f97da9cc3cecbe1f97148f5d97e180209c9045a8294c115a589f0bca87e542d6e76ef34d585f3c760656b1047797e7c2d920ac90bf887a2413120b410ff782cecabde173b06ea831eccc3e086eafcfc22d41af6177b0b9d82aec168e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fdd6fc8a4644646a2ead04d9878f42f961edb68c877e462d161fb304158376c1a86d190c7c8c226c17660d4378c875e46155aaa917dc8adf858f230d7b0b9db2a43f7230a53067d82bec13f6173b045d826ec1af60d0706638309c3cce0827059385b9c159216c91cac879c43fe20aef0618a004419a60ad30b6a8598c2eea0b93053682db4153a092d061e8291411360d43067c82ecc3f32f1918fe58276da32317a3069264646173a1768f0c8c20042d3a17f5061e87c6c11360c9b04d982ecc3f661eb30f7582fac12d60cad06d687e342c9a08c10f9085e03f5230df10b6485dec1576167b38556aa471522165ee548c33edd9218a918f288294ccc3e08ad4c88831ec14f6536f049185cec11761f670be3b5243d92309c93ce0bac4399230c95050eb92456923172d062f7524619a6165d0666792475e2208837f888294c18be3ca30f4d826cc3e36e811067d82bec13f6173b045d826ec3cce0b270b73a004456f9ff11980a85c2c3f660d9b1e518317b5e23c9110b2fa6c44602a38ad0b858222c6fca0bc30fd9829cc2d5e0d9b0f1dae4433623cd1179887ac4613920cfb069393dbc10d1f3118529ba04419f60afb04fd85cec117609bb061382c9c2dce801106698598cd67dcd118f8d82a6c6aaa09b3043985abc3d360c3b056d87c8c1786b911be29b644614de99118618822b4947e58fee488de79d474208b506298294dd0220cfb057d827ec2e7608bb04dd835ec184e0b270b7382b242d925133070487fc4183e0aef0b7285d0d042208330bea8334c2cc60a6d054e87f7412661f230fad82b6c13660873191a826ac4ac58211845a828f418a608d3149d830ec147609b305d987d6c14560d1b0f918350c3d7a0dfd0f7e879945ade0bd5187a87f73d0230a535bf0835ec16f6173b045d8349c3ece0a275ff08334d0023175d05f185db37fc309c90b31829b4153a0a5d0fee821a412ba4f6edbf0c8c841391d7e18600858f41682098d0be887a24f48e25dd04819ccbb37c30c95124d8230c2e8656170b1e85b3cf782269b06bd82dec2ef6173b045d82aec19f60b870fb387a1c13ce167b1cac8790c1a8689e104d987d6c3e460bc3150a87b3c186270ab1da4822c41206d6e0c4f0c2724147a163d06298294c3d360c3b0f5e8234c11fa083304de8334c12c60d7d0b6a87f4c110a0ce96b70c2144e65d96e1840782bdd75c208c30b7b61b861826b761241c6eb86112a480928558d04cbe4e558f06218ec0c114e0ca7055385cec11760abb04138599c190e0bc704a6a53842fa20831061887cc45f9217f9104c65386139208b112ee9de3b89c308010f64822d413620db105d885ec4102e1fd70b5b82edc12ee1f010614a9d841bae0bed0f248252417c20ae505f282794146e1737045b96aa4be75b7619d818ac0c114e16b339ee69d8611861e370ba1822d414a60b23070983254f782ffa12b0b89a6c2e6e0a3706bd82dec2ef61f7b047d837942e7608bb055d85aec13760cfb05c387d9c3d0e167b0b638219c2ece39595230b7984b8320833066985b542cc6177505c9827543ec61fe306098350c2c8608b70b61829944b229a60ef30c314c171a1e4306a1a698413660b730ba585b2c18769c610568827e411a608b713b68ee6c1a6d9a618be587d6c3db61f230bd182f0c542a0e250512834dc3f320c5506188ed242eea1f85058267186147a0c530f4d87e6c18761ebd04699af9c16720ce304016918618a6083d233087d6c13660b730ba585b2c1856091b0568827e416ba276d0599828cd40c30d3705328ee6c116dffa18ff882d8c5ec660b2cfd0c7bb4cfcdefa186058382c13661fb30f4d830ec19b6588ecbd0c3724e851e7a186618ec7cdb820a5b0be19fdbb77431fb30f51820ec2e25eba18f648314c132a0d95055b87f241c520b53396582f3b4743ada1180a70e86116a08c5066285b3b7b431e9d04ce8234c186a0ca8d6d0c5c2c11161fb305398366c3c7668fecad0c38745ec5e5a1845a8235c3cee26a10f8d8326c2d3609b30fd9829cc3d66092b06d59a6acda61d1a1851e8342c2e1609b30fd9b7a841b3609391f2477a86116a164b05559c3fc1af1cea18b768bd8b1d4362ab39129545445c20c7b0b3d85cec15760cfb0bbd9eb44180208b526d890654159216c90b778287c2dca82a106178ec0c74221ef8c150c59e5c241fca1859698744a73ddca1845a87fe5fc420c2f4f90837942dde94a16f108237b294362ab0f289c89445c208ad063d829ec2cf61e7b34b185cec11760abb0b5d8221c108e0ba70fb387a1c3c8e177b0f638e565fa424db0cf90f50841a5a0b2d34b18237c4ada62ab0f289c89418f60a7b0b3d879ec2e7608bb055d85aec110e084705d387d9c3d0e1e470bbd87b1c72b2e1217e90bb8842dddfd218600858f414a61f550bba9b79c3db209d905a0826f41b1a89216e10827c41b8a0aa50ba48798c3d2608930fd08334c11661f02c490c272410d2787f059a8270c7875e121a0ca936c4143e88210b777f886a156256d6f10c2cb4c3a2e820f710c27242cf2a421050fb50841a5a0b2d34b18237c4ada1e51063d829ec3cf6173b045d85aec110e08470fb387a1c3d8e09c51cacb708410d20935064485dd42daa4850ee10c294c15aa1775071a834d42ff20cd304e18ca93a84361d10556ba0849a2da42184d2aa084165ab34129a798744181ee821acb78986b50439b41046fa2086115a08b572e094d3d1e02bbc10f57baa0410b20a552b9fb5404495a166f0634835c46602ee81063d884d42e761eb31bc8826cc1472164b06bc6ef063ff21e5141a085ba4139222e134b1831ec14f61e7b043485cec117616bb056a8221c3ece0bfb070387a1c13ce1ec71cacad303eb8308b50629957bc2faa657ef2e0c8b8418f60a7b0b3d879ec2e7608bb055d85aec19f6080704838221c170e1f6705f382fec1c0e1e8704f385dec3d8e3959456082fe5cd82177504ea87abc116a0a55353f957bbcd830a7506008303c3d5e573f0b37892b546021e450fd0838741591) (ReplayFast.packedGroup 6 0x9909b9128ec0ca129a909c884824bc1ade090f068f926146c859109860082725bc1208ad322a824442e225196ef04c387c3cde0a2f0507832546c858e098ba482874e7cdb609845a85c64602a0bd70b858222c192a1fb305398366c3c767c5335ab6a8261802163d0f7a827d42cbed9110b5764826e23a534f5b1868826143a7edee104c28f418a6166b04b5826cc3f661e9b061d8336c3d7a5ae304696d02610021ec90629a2dc42ca6b9f104d8836c42f6208170feb85adc176e09770480830a57fe2c008e804c22d418a60bb505e9830f3801309430ba1adfc414edbff18629859ac12d609b30fd98326c19b6c8f143786dfc618a6cbf165b8b9fc63e36089b054d826cc176608730f4d85eac15b689d10f9172fc6116a0c530b8c82ed41bae0c95070ebd7c5b5e20c53046d82b6c176608730fe582a6c17ba1ed371587d7c6d252b5f1862985b4c3e861e376478826cc2f960a2571986e7c6116a0c534478834642e321eb514b7820043d920c530408838443fce09170fcb8595c19ae0e010b808305c192a0e1d0ba185d5da9e209437d78825ac3f660c9b4378c274c17b9faf18629a4bc5b5e31f2304e982f743e36089b04d982ecc3d3617ab44e864bc6147a1f5b046d826cc176617f3061587a6c2f561ebd04868d9243f1a0a970ffeb2ec3a9e3095d04e49a4a43e461f4305e18225ca0aa0aa9056a837c418ba3fe2e478c246cca8988f1d8789e79c5029b0f1c07894d3c7ade711d5b188d554187980f1840087b241c020a294db8820f43e36089b064d82a6c13660bb30fd9821cc3d3617ab04b582b6c3e46094344e866dc756e232130f8d6adc618a6cb7184e9830f316e31ec90629a86c43eb608db066d82b6c2db609b305d987ecc10e60a7305b985fcc1a16174b0b658272c18561e9b061d837cc2f161fcb060d8276c1c16096b054d87bcc11a6c2714b38b05c4107a0c3d0fce85f248421c171845a85c64602a08110ff38245c3f2e1657066b85d5c182e0c95070e9fb7b2ce308010f64822d4147a09b106d885ec4102e1fd70b5b82edc12ee0bc90fce830f4176ac9b10bd18f20c3f45c27186a6bf1c304e33b9b06cb7f1c610021ec9045a828f41a8608c30f5e85e8d27620a810408828441c221fe7048b87e5c2cae0cd7070085c042f920a29044b89db4152eb7b10b8c87ad4176a0c170678832541c3a17097fd087a5c144a0d250f6297cac16721e64dbd8c28f418a6083d061e82ccc169a1f8d0b26820743ffacbb105f0aeb842e2dcbb1860b85c24192a3b9b0f328365b276309f97ed88c054575a4211041e7f6c610021ec90629826c41b6217b1040b87f5c2d6e0bb704bb830a593629ed1041e830f41c3a0b3326f082d3589c23649320b726c6116a171905da8375c144a0c95070ea8ac3436308010f64822d43e46c6315698834641632171905dabd2c5474279e706a1826c41b6217b1040b87f5c2d6e0bb704bb8375c192a0e1d615887a6c136617cb0f6da4ac62f46e2b18512a8ac7ff421736e158c28f4d7ce1ebd061d828ec13fa09b305d9859ac1a36b030fa58c28f418a6a33168588c0541a160b0b1bf29651c13660bb373d08206c3e360d5b0f1e87e74675e0c22e858c20043d9209b106d885ec4102e1fd70b5b82edc12ee0901053b8375c192a87315b98f9e844bca0c3b04d982eac2cd689d0c398c314c16861e376998826cc187608d33e29820cc1a6efdd13cb874cc62f964c177198e52842e6da331862987a6c1b3609b30fd98206c3e36163b1dd76b4c68cc2c5310f4d8366c13661fb3055587c6c2c766e40e298c28f418a6c1310469897941a6609330be19e0dcd582083d0fde87ecc955a0a6b5098c25ac8ff5c1318f64830ec147609b305d98206c3e360d1b041e830f52f421f9cdb18d9b5cebee080f067b82f5cd3edc631840087b2418a60a81040887f9c122e1f970b2b8335c1c0217010be4828a5dfa208d3061d828ec2c7609b305d987ecc13e617cb05d5859ac10361f1b068d8366d8862466110a7710c6116a0a3d0b8c82ed4182e0cf1064aa40c479ce89d104feac0c63f1a0b4d2bd3640c6147a17bd06a1821f41686175706928225d29421e96f7e8c314c106609330be18208c152ecbd10f4d8266c13660bb30b358206c3e360c6b05ee87e74169a82d0e5e8c28f43d7a0d4305a185d5c112efdd10618822b43ca20cb0fee8c294c18f60a7b0b9d822ec3ece09e7066985b54a51db5d1861987bf479cd95d18b3c87c545309a5d1b5ab82f5b8ba3429b04006174618626d3efce8c595c176e1f1f05af8317cb556c9d1e6a88203b13a30a3d0f5e8243413fa1f8cc8e8c314c187a083d0f69828cc11a5fed1b3d5949acd8f5ded1a9b88314b3da308010f64836c41762094906eb7db4619f2b6d1868382c1c2e7608bb333f87a1c15aa4722fd68c5fd43f19bad18f4d85e6c13660a7306399f4ab95a30801066087d041c09b2d18fad87c8ce9c20a3b5168c2ecc1a367428c168c5a343f19fcd18600858f413320d990bcc8363c151e0989071a85d945cba0cf8ca68c22d4147ae191706885ed43e46470b377391f44a9ce09b305a1859ac3fb65c610f7e827f54ea1e0d1c3a8820f49e621f1b044d8326c13660bb30fd9830ec14b6083b7ea87dd463d960d1b06ad9cd442d0a0c22d3a8c7e342d5a0912c3a8e6d44187a0c9b5dd094d6b36a30a3d062987a74133a323504d9859ac3fb6171305898268c2d5a0a3360a87f54618a64f9b0b8987a8c13465307046973546180208b50b1e87dd42dea1ef504fa837d42cae0bb70627ad24599221f4504628331410ea0db50bda829bc2d5e082f0f8a830751ca1c1519e7382ff43f19fe51851e820f49e620c9b0f5e87ecc17fa2f22c728c384df522536f062fb5e443ddaaa911ba487c458f22b7e1056485b2419f60afb04fd879c43fe2173b045d826ec15de0d0706638309c3cce0827059385b9c72b28c50d628c206523220ca8c628c28f414a60c3140088334c15a616d50b3185dd417260a6d05b682a74125a0a45067c87e651f22)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb369067b7bda61a86089553b4adda4142efb68dbb4f9da566d208117db479da6102efb68d3b4c335c12eeb36904877eda613928b690f7b85bdc141e34132855b35a316d3c5697eb4acda74f5209b30f8d830f47ade346d353b9b1ebfad31e371a09942ac13920d37053bb35a6533a8d69dab487f444e3db56986008272417a21fd148b4821a38ad30c0104e482a5c112e17570f288d04ca15608b105e887f4410d20ad548b4f05a43eb2372968d4705a69eae9e6923917f9a76b520ad30ba1b89a33cd30c450422833e42e0e6c31055d82acc2d8e3e1ecb34c30041392ab296d34829042f5267d120ab769a61802163d7934826641b3208cf5a547c9a6103a561705d7a1ca41adde2698529be1a4125e17cf0517b0e843d9e08ad0f28830c419620c7b0b9d87d9c17ce3959066985cd41246175d18517e1a618029ba960348790412821677049b82cdc112a08ad0f28830c49bee7c310658701a73f52084f064f8267d2f920caecfd4e0ea5775208957bd49335c175df7a9f3d4879bc135e97a99a09bd6a3cf53fba9117069ea63d660d0b3fd2bfb43f75350ab46d46eea61802e3a90b1e66ea6180209c905208590412220d110b8887d5da3920c96f1d4c26641b320b9967e460ea614a60b5f0b2f829bd5412661f04919b30418f58da9c68482cbbeb530c3162d46d6a75f920d4d6614b0aa53d52cea8e2d4c2724a15670ab0458821a410a20b3568d48341cd862173b04919835ba3530c011ffe8ec0c18860a430f539d41c137616b93bd867aa63f2e16b7601485fdb9d53a6a904088245c2cae0cd7044bb2aa42e2da6a9fd54828dd80520af6fd54e2aa4102e1fd705db825dc3c6ecaa9840eaeb831553c02904878203c142e16f7040e833dd75c1c2a98600858f410920c956f94826641b320b1704278233c2e1eb4a9867c8207529530d070f8385cec2d760cfb0fbdadf8371530c0104bb834dc3c6e73ab28558ec0c18860a43045387a9c2e7609bb068387aec5e9237753a8377ca76e520c57064f832bc2f9e086f7b94c28750e51b729d594827256652c7290b8ba2ca38e539b29459461ca6efde3b035d94dcc7c49623ffccd94c335cd86e0896d594c255c16becd50c594c27254652b3298bd487c5c6c020a1d3f2b68ca77a5209770f1b9b0dc146dbd29f0c8a44a412ba081d4a94824bd87421ecf1361ba4a44d35952984e48294cac2e089d05d79dfbc7606641f10b09cc7bd2530d7b0bbd85cec15760b3b0b3d8bd25afc19129840087b24147a0c53041e93cc43e36089b064d87af413660bb30fd982dcc1a161e8b04e5830ec12760df3054585e2c3f9609db0f39825ac11a65f2b0bd185f0c2e660ce305febf9442e9a1ec5052687fd4184a17e12e6b82bc41642ac50e614c300413921e4104a0826c410e20c710ff3824dc166e1637044aa80a42e920d7b0fbd85cec2d7608a70f838ec0c3df208d9183e680a617aec029b53b828f4d8f6fed12e30827f48ac20d0ad7e4f1325af91cfc984678223c1a9e85d1054775f278f926dc0cbe4c21bc112a7d36d3e4ff3442e1dc7c9dde4826cc18b6ded0dde4c28f43d660d0b0f4d824ec3d7a17c30b99b7b441aba1e43052d8596c17661fb30505879ac11361f8b04158376c187a5f2b7664b87250b9209b10b1b96aac112aa5d0c2e4c3004139246d77b648590412220d110b8887d5c192e1f1768e4c2254115a56f6f0e4c7b242d6e17cf065496aac112a099d0f3485fdc2f46081d06929f65bed9309c90529be74555920c9d05d78277c1ade092f34c2822b43ca20c312b7b6ab27a5920a77069b878dc926e0a36e964d6aac103ac2c9064a9545b85930a0f33ef82bdbf99308010bc082434191a1f8cf664c20443fce09170fcb8595c19ae0a970b8b85d5c112a8d08e264c314c19866dc1052d828cc1766089b041e6a32610021ec9045a828f418a6f3090fb1aa92414220e110ff38245c3f2e0cd7070085c042f920a2948a4a0d25b7121f230fad82b6c136608730b6587a6c18760a9b0f5e8234c1466276d0671820f4152e0d970b8c82454182e0a1d1dcd60d26147a0c530b2985d0dea921f230f7e87af55c92099afaa4c28f43eb608db066d82b6c13660bb30fd9821cc12361e9b0bd5825ac15361ebd05fe87e34121a1e9d153764526147a1e3d06a18250c18a6ce490f91830cc11a60a3b5724c2ecc4545ce49862987d6c11b60adb04d982ecc10e60c3b060d82a6c11a60a3305ee87e74101ab308d524c20043d9208b56844826c41b620bb10bd887ec4102e1fd70b5b82edc12ee090105e4830a58d1217190f5a82ed41bae0c957ec4a7e241a86c849062987c8c16860c337a588e67cffcdc849862987d6c11b60adb04d982ecc10e60c3b060d82a6c11a60a3318dd82f733f130a3d6104b6e243e461f5b046dbae2413660bb30f4d85eac3d7a0bfd0fc682ab41219db89851ead74418a5eb89851e87d6c11b609b305d987a6c3f9609db0f5e82ff5f5a2081d49587f62618a616535ff8afa243eb608db066d826cc17661fb3061587a6c17b61fcb04a5828f543121e3d0b71821941c3a5617051bb46243cf222fd444474626147a164d053e87de343130a3d0f5e85ff410ca1ee2df44c28f418a61f230ba18274c12861efd053b87af43d3609b30f8dad7c417b9c689851e8314d79121f232330830cc3dfad28904a187d0c3d7a244933db74a2618a608d31e73830ec168609b33ff3b04c379130c530fad8236c19b60adb04d982ecc3f660873061d87f2c1c160a9b48e8a7b44107a0c9505198234da0120a25070ea22262e6e1ff105b18d20ba113e7094f8487d6c15b62bad04d9821cc7ade4211115267c26147a1f23233087bf52412355505a187d0cd2de083cf384c28f418a630151c5685c2c11160c330f7e87ecc14e60d9b0f1d898d3e6130aad5a046cc263eb60cdb04d987ecc10d6096b416860c26542a1f230fad826cc2d96091b13b682d739a133555100f63426e44a551531559779baa1336430ff7654261802163d0f7a827d41bea095705afb3244101d) (ReplayFast.packedGroup 6 0x8ad31f794c7c3ca20baef4dcfc6e5a372c9b9ad989944458f9f1b98f8b9055c142dd1b9bde0b0b2323731ec905ce8367479ce0d5d0461a5ae4195209b1040b87f5c2d6e0bb704bb878dcfe4e0a36cb5cc20443fce09170fcb8595c19ae17173f938225b357308010f64822d581320ae50bda87ed4156a09b5691c82a0410220a11070885ca43e521fe7048b87e5c2cae0cd7070085c042f920a297c5c792e618a61f9d04698f4ec1035f8b9851eaece43c7a0d434f9ca22e43f7a9738c45cc314c187a083d7f1cbfce3217308b50bf283794182effa10f4b7fce63e460943176b906633e730c530406a5ce4107ab3090f919d384126657d0cb9cc7c6c1936680d04d987ecc10d6a130dd9cc22d418a6ae390babb64e43e36089b064d82a6d9a12355504d982ecc3f6608730f7587a6c18760df305f5825ac15b60cad3316b9fc43e4668b73e2985b4c175aecc905248379411e1d939845a830f4107aa1390f4ea0c24152e8d090b8b85f9544120c16d09ce04e5d4721f22c09cc314dfc7308db05d98306c3f3a165334946b8e6116a0d4d3cf385d0c1186083d044b8207506120a975d7085c5c2fca1ee541388305bd4730c535fec8274c187a0c9b1624b9fc3a47308010f64822d577b209b106d882ec41a520b29040b87f5c2d6e0bb704bbb40e41bae17e504f282f94146e08b70b9ba60e56071b83985b1820750dc19839f7d0a7e84f3ce1e4906f08207589c1b039cc84829dba07308b57fec87b941bca08b74ad085cdbffb3dfd9051b6ff674662b730efecc22d487be0e1d1d818ce0c114e0aa70b9d82aec1af616fb1eb1906542e6e16e5045b6ef66147a97994aec8247415ae0d770fa782e7c1abe26a1399587c6c19360a9b04d987ecc10e61eb304b582b6cd3561f230717827f4f26eace90707657663d920c534aacbdb64152a099506ca8215c3d6e1f8f0f8f8367c3f920e2904a982d4d43b2ced934d568766116a0bcf4f6c827942fde612b75d067b6617ee95d13f4ab3b663d665a6506d97db66100208b5051e8314ca69eed59279f8bed46aaa7e95061e820f4153a095d5bac87c8c8cc29f09108a8790c13a609332e30827f41bfac209046987e3418760a3b0b1d82fd4158209b305d987ecc2f020e2b05d5828ac1b96092105909215565a294d10b749a05c2dca9f59606ca0364193ea0d9d5948203b81b3a7c9067b60367521217cf0bfbb542410dd9f598600827242ce20bd7050e953b4196db7598f64828f43eb608db066d9138413660bb30fd982dcc2e9616cb0f4d94eec159617ab04b587af490aafcc90fc687ff595a209fd06fc82e142fd246eef6ace48248cc279e70fad8aeb4107a09b350cc65567fcb2b95949049e79c187ae399041e6e5663d920a3d062987f241c52095305a9bd9643e46da59692c906641366166b0f8d8be4bfcb31ec90629af1643f920e2904a982d4d8cb2f6598fad82b6c13660873048d82a6c6e09c659851e87c8c1186d2596d2cc20f43e360c9b04d987ecc3d36096b340887af3a4b3221304d9859ac10361f1b061e99cb43f39bc5986298bed4bec23555061e820f528b2742d04e991634a61594598400828f418a61f5b046d8336c89c209b305d987ecc16e6174b0b6587a6ca7760acb0bd5825ac3d7afcc905268593413fa1ffd064685f0413820e0504e9837e48d8e0ad105c265e66147a1e3d41cc9a0344d420c3d041e82d0c3d920a3d0629b8e641c520b530fde859346426166af1ccd8f9d433209b3308e60e67db320a9505cf82d0c735a9208f6ccc2d0c1802163d52cc85bd43f6e1f1f06af94d3d2a11a599e74c87d6c15b609b3043987acc153669ab1350830f4107aa199042b87adc3f1e0d9f60cc68666a7769208e0ccc7b2418a6099506ca87f241c520b532a4582f3b9d3308b5051e87c8c1a861fbd5e4cb2a652412091d06bb87d3d39321fe53a1fbaa663dca0de572d072a66116a1eb70fc78367c3d3e08af4e4c9d0fc1bca0bf74a5087dbb79330857056ba482339331ec90629ba2652412099506ca87f241c520b5305e79522c3d660db304d982ecc2cd60c6b23fd7a2663d920829049489a841c5e1f1b04d987acc1a161e9b4a8c702663d9208b506298384d9232091d068e82c7411ae0ad70f3b835dc3e9e0b9f06af820a412520bdd0f8d8326c153609b30fd9821cc3d660d0b0f4d825ac15b69d190fa282314198a096f1100838bdba3308954bd467466147a31770f91838bc112a951905269a0346ac19519bfd28383d0a326c37110061466147a08c305a187b7c3d7a1fc34684825bb92331ec9045a8314d23d20a950b4a87a54132a0d950bcb8215c156e1eb70fc787c7c1b3e1fc9071482d4d3fd21ff90462a8fa417eed21905e7bc86418ea0aab06d5826cc14e6169b1109820f3e43308b50f8ca5743a4330a3d0b3ca17a4ea5608c30f4fbd0647c920a3d58f487c8c13fa0dfd6cf482933e8330a3d0f7085d844e1e3ae506d9879e414b20bb314548a5143d7a0a2b0fd787c8c3dfa0c65061882f0c2fde0e351170831ec2e76088705c382fe416899fe9851e822bdabd2a3e905fb83254d86e0bcf18bba17a527d20d4331d087af43e4609fd06feb67a43f1a0a4d05a689c3c17baa2d106d964fa63d3e0aad3e9068fa6116a1719063a82aac3d5609b30fd987acc1c16096b3fd282d258ba20d48eaf4c22d4198a0ac505e782254e27d85e98bcdaeb4414e64d2aecf4c59ac16d609b3053987acc1696270f0bbc6c7a63eb6712b18cf647a6116a0a3d546487d14118a0cc50562821d42d6a0db57f34878f5d5d21f97062b85adc136e084f064f832bc2f9e086f044abdca566d217f6f574ef3a42e2e0a37041787c5c125e16370b87b0ba566d20af6e174c3254735aa20905176f3a711d20849064ab33a5f1d1ace9870e9585b99d30c010b1e826641b320b99058b830dc119ec4e98447bdb44151df8e98600827252cd209410438831c41b528e08c474efda501d2a0e959b48203c17aeef68d074c7f9c2caeef68c074c26c4176eef68dfb4c245c3fae)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8833d688986bd78b7ad16b7c6af162cf2b5c5044a8314d280a085f49e2fd71482f6166b04b5826cc3f660c3b064d8336c107a0c3d0f91824cc76e9f5c5844191f7b6b8b08b50fa2823142f6a089560e2aa71581320a8304419129c735a89c4d4e2c7abd2f52166ec4e2fc9a42dee1ef70507942ac633afec514ce70716155e97a906377fb171ad209c8df62c2004116a0a3d05c08226419320a990b4c87a641a2e17d7041b85e3c189e174f068082cf4117af2c5066282c3dae8a16ed77a27cb17ee8a16ed77a282c3c1c26fcc5047b82fb42c9dfcc58424832542c9e1ec9045a8314c3dda1f837fd085a3c1bca0d790b258792c129609b305d987ecc1a160c3b06f987f2c183609db064d8336c3e46bf4506e485954863a0c250b69bcc137e8b1ec90654833c4a939ef45844a8593c17da7b55047b7dd17f70a0b0f6ba2c22550e8aeb45047bb1d16143af404c3a2c22d43e8a08c50647a5ea43e1deb45845a824c5268a0be504f285a3d7072098ec9a2e5114103a338358a2b7514a5d6e5450b4777516110651274a828314c107a0c3d04998f5bdc972ca05750279516116a5f27241c8c10c44461f0f04c78b88d6a0a0c8f04d983754155655eed8a2c7b24116a0c5306e4831a54c8a168f06b885954104a17cb0fe5826cc176616ab044d831d4107a0c3d05998d1d34c8b09c9297582d8c760686e1045382a9c2d4e2b030b9d82aec2d7616b3066a821ec18f61647066385bec148e17750434837141c320aa52cb885ac411620a09045685d43288b44e17d7ca3e141106a8450f8d826cc2d960c2b061d95e1b508b08b512da8ce545f8609b304a7825cc199622e10456b47e4c556722528559caac3e1e168f052a934c31f0b0c53388e87c8db40ae1053a70820f41266f60575027ee16116a0cc575c2a6e162e5a164ef5c2c22d5070a08f751c282b943dca0de504c7a56842d1da385e4c287e0c2c9d8385ba1f8593bfb0b08b5052a82165e30a0e04f6c2c7a6c1b3609b30fd982aac2c76f5c0eac2c272414a60851045887f447c3e0869066982b5410126320f4c2c7c6d4d0a79e6e4c2dc4741af18985ab1f94d3be30b0ccb0565826cc17661e9b061d8236c5a2981858b859ae9c6fc9be85845a827b48556c3050fd985c2c19560b1b0b1dbac15710aa705638269a16489239a4e342c2d0c116a0c53055a87f54106a08d31e73830ec1476093904d982ecc2c9617730f65835e42ef208052377b8c13b90b09ed0bcd9a8fd7df1ac85845a8314c14aa08597ae0831d43e860e055c428234c9bc20b330bee6e2163d920c53758285f7416661fe9051a622163d9208b53c1f837542c72095568d0b7a84195209b306849e9fbbe0b1ec9045a8314c1aaa09550469832a41aba0d096c009735cb5fda7058bea8b5bb8e0b08b50b8cb0c144d4a17dced82ceeb410019b05be90822bbd60b1ec9045aaf68418a58b05b43082abbe60b0c530469834cc12666ac0f182c7f0c12720984e182c5eccda55830584e4833ec7f7209c9067d8201c10d21f5d041882463ea0b53c10b1e6d4161a160c2b1051654163e36089b054d85a6c13660bb30439829cc1a1616cb0615830ec3f960adb47026c4163f920e2905a9a5743c20b1f1b044d85a6c13660bb305398342c2d960c2b061d87f2d1c0b0dab3a237d81618760a3b04d982ecc3e361ecb068d820f45adef7510f42768162e861f4355027a8167f5a0c52d502da7dc3e1dca05845a8314c10467e470469830f4107a0a3b187a82ecc3faaf750de02c294c19a6787f10857b0162c7a0903070182983180b7b83059d7d01649363b0311069377b280b08b5440285c64103ad805059685cb48cb5d805e402821dca69e08832f2d7201617da8004c402e6fe41a9a0b2d50029cf9c4d3696e0d002c5bb4f5a28005cd5c8220c150609831e5187a6c13360d9b04d982ecc3f660c0b05558206c3e3617730f658346c2e16163b707c66fe787f293f969fc85cb5357216ed2daab0b23a7f34a25046f64fe7e3f2172d44fca6ae387f308836efc60fe6150609830fa18f39bbbf3f1f90b9682a0c13063ca30f4d8266c1b3609b305d987ecc18160aab040d87c6c2ee61ecb068d85c2c2c76e0f944fcc5bb5a371f1f98607a882411bdd1f9868385c1c2e760abb059d833ec2cf678dedf7cc7a6c1b36179b04d987ecc14e60c0b0b85831ccf3c1d6f986079ebbc91dde6f9fc00822d34df308b504929205c1a49faf98555836ac13660a730b4d896d355f30a95042b82adc171e1f8f0b8f85e7ca2560895567c8220c153e9ab90b7682fb445420bf6d67cc2a7d71f2d4f905f690f7c17edd4f9cd5c82a0c13063ca30bcd829cc18e698f8dc7cc37b417069ab8cc7cc22d4e27e1f193f4a96d2417ee0a1d11068926c9bbde0f98f64822d5b6f20d19058c85c6576f297790654826c4102e1fd70b5b825dc87be0dd6cbbcc20443fce09170fcb8335c87be0c16ddbce75e43d91db798f648314c187a083d054e8257564f2099d0b4e87a74e9c262311e7382ccc1ababe7956bca75e62cae0bb706546b5e63d92c5790654820443fce09170fcb8335cee56ee78e2bcc20043d9209b106d882ec4102e1fd70b5b825dddcf2089548bcb85e41bad917986f087923c2f30a1d3e3885cdc55d655ef045b6f9e63d921717051b832a3dcf308010f64a99e414220e110bab83614112a8d09054b699e610021ec9065487c0414ee0ad1044aa3424aa2a0d370b7c828e41709b2798f648314d2372c2790be49d98384f31ec904e4822d418a6a87905e482da42f3a44a71e738c774103a0b33063a82b9597721fa9062b826dc109e0c9f04cf99b7c2feda879862987e742ca61ec904e4822d414a60b5d061487fa4894e7c47057282075977217950fca8315c136e084f064f85f3c133e17f7045695ac411de16e50ff7826248d1a2021208982d1b97730c0104e4ab6e5c7721e4106d4b26e3c7730c010b1eb36e413320b17046785c3c19ee493f06a76b6e63f6ea0d8e6dcc272414a6e9b9044e832742dae0b7704ef824bc121e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b5056f8593c1aae0cdf054f8217d9c29d855eecaa90553b2a7b5505d7aeca41addf0558f8b824bcf7820af6c82ac2254192a0af6d02ac27257f2aef957fcac5ea5e371bf9584e4836a591ca1636f7cac3005fb2ac3a10f67824bc15ee269b4602835ec16f6177b0b9d822ec15761fbb067d87d9c17f6167b0b638e565ab0a0b410f4482f45d80a25dd14ce9ccbbfb2b3b034ecab765615bea9c4cecaddfbd4829ed9584e4822d414a61fa905ca85e543f2a0c5704db8327c2fee0c954d0a85bb5032a088344ca83315832a17cec4cae4654133e169f0f76a8253232bc1950be7a5c94edddc195bbf78ec0b032bb895564a85a7d2e4a17cf3bf78230c116a163d06579cc7c16761f3b0b9d822ec1af60d0706638c20c2e8e0b270b648fff47bda16f90bba87c4c18da468d0437826f4147217030bb687fbc1baa08fd04ae8fa33592b08b50fa282314198a086f065785f3c7ffa0d070b9d82cec114e731edc4ac22d4133e169f684a87d14118a0cc5043790e6c195dd095ed9287bb5012aa095bbf79d37c873d80958fc185f3cefde74df665267c56116a0849748a859e4198a17e5738a8227ce87e169ef38ac7b25482a085f44c29569c8b4e534f1cd285bb413da1fb304d98220c2f36170b0f558326c2c76753b0539832a418e621357c8a8793d5e4a0adf05ab831dc11bee515391f88b83ca2b1715048a85bbce74e0a1efc8ad97bcd34e1fdd06ae944e3d22bb615508a87dd43cae17b705278227c12beda150fe7684562d3e0c2f044a8793c116a0b57063b82b7c18bece15e45287d14118aea14db0ae905417da089f4d0a798563eea1e570bdb8293c113e095f6d0af1d95f8299a15c992b6c93d42b0c010b1e8317d242a099906cc82e6589d19215863b82d5c15be089554e2608561c2ebec4fe0ac795c1b6e17b704afa8093d82b08b50b8c821d4182e080f047b82fdc1c1e0cf755b26905753cab3e5700abc055d3ca0af70fe782c3c146e171705e7b8493e02b0899048b87e3c149eeae4f00ac22d4198aafe5044c8245c3fae1f8f0527a261419edafe5cbf287dd43cae17b70b8f8257d3f8997e58400828f5c04a0c99054c85a643d320e17068b85f5c106e0b8f0627bcf962e9eef64d9f2c22d42dda0bed060b8375c11ee1ff705fb8243c19eee9e5057b833152e4a1f834da093cfc141e0ae506f287b942dee09f706fb82d8c182650d32c7f7a7962cf2b1e4d4f2c2d3c3cbe72f144728383b63cbe2e56f7285e5c10ae1eb70f8f8367d55f208951ccc77b96100208b55d7285a043d0208110ff38595c19ae8005044a87d14118a0a974bd48225b75cbbec5757287dd5f1c9eae5845aa6ae5000a0a8304c185ed5264a793106eb78b96116a0bed060b8285c101e08f70ffb82fdc17ae090f044aa50143e8a08c50f7b85bdc682650ab7f628a6759551f8e58f2b836dc2f6e095f5ae2b5d9351cb743f640272396e7ce2c7cc472c2fb53571f0e58f76b809361cb0a370f8aa501321cb09c9045a8273c2dca0dcf04c4919d410d20df129997bd961a020b3d045ebcb131ecb0c2f044ab22936ecb0c093e3a75d978ecaa76555b2a80934ecb172d042f71d962ddadb650ffb82fb410bddb658f8a8217cb6aa53ded5b2c2004116a0a3d068c82c642e321f190f5a82ed43f6ada65047a833d415ea1e5706db85edc113e095f0580832041a7a1ff7180a8d0042e1609b30fd9825cc13e617cb0b3582bac3db60dcb064aa45958e8a1fcec8b2fb99410be0a5f7ae287e347c8208c306eeb6c141199ee6587098325410bef5c50fc685bb43dda0cf17fd0a2c1419de1f43042c85e8d4df1da6584e48294dad4a16794232b5e942f2a08550b5b8c0541a16170b0445a061413661fb30539832bc3eb60d9b0f1d8e695474238ad3ab38267c1786086f06189894b08cb09c9052985c74193a0977180a8342c2e16088b40c2826cc3f660a7305d787d6c1b361e3b1cd2a8e84eace09df0f21835bc115a1e510b668ecbcf2e1d7a5d1d28c0541a16170b40c2826cc3f66164b0bd98366c734aa3a11c5699e9c4e1e0b575b048303cf5a26566d1d2c20043d9209b106d882ec42f62081706eb8384c192a08773eb8b80943dda16ed7fd085cdc4d360d7b0bbd85cec15761f670b3dada95034a0bb305158236c3e460d430ba18a855b712a060c0d2c294c3f9609db0412828943cb216a30bd18f5f415a62a3cdb52c8b8414edd6a5ed52826c4102e16b704bb828dc1bae1f15440276a96602a0d0b0b858222c13661fb3053987d6c1b361e3b46528315c136e17cf0bfb87c5499bea3a11bf28267d994b5397065763297714a16d705bb8243c125e1f15056f8f28ceace37e579346e297114a0c0f064a831dc16aec8a5ca02830bb114b80051e5185bb547421f231bf2bfc94142e0bd761647fc96192ab609779287c5ccacdef25cdd4a50135e4b08b50fba82edc193ea7250b8cab6e32e4b1f833e479a6ab4e4b87250424ab6e30e4b080f29a79129c18bddb25d59285f3dc04a169ed592c59e5000a169ec592c31dc18beb024d992c5c3c864249fec992c3004116a163d0fa282314198ac52504cc8366417320b17061b8213dea4b08cf054785c3c111eb6d1044a833e38a4b81256c928203dc24a0c5eec92f4495924a17f7709285a7b924bfc255092b849418eeb024e892c285c16aee125a253a6ae3424b0bd70487aaf13024b08494212a6ae415060883064a8e6b5a84ab625064fab6e36c4b0c0104e48294d044a0b95042a826dc3d5217cf0657821bc76ba099f136e8c674b862336d05e88341c6c7a173b0fac8e80b044bdc257e12c58dc125eefc4ee12c30041392f2690438831c41b520a1d25aa85d23a84b0c010b2087c5c2d2e33dd064b6109616aec8257412ac09416bed024f412c27241b52d024e412c26dc193e169f5812c2b7d4049d025d6dc831dd4049e0258fc1a6ae3404b08b555e2bbf143f9e0cc5042fa7f17278a0c52f7e2f5f1535720883225387e0ca8aa0af6ebe2c22d54f8a0cc5061769f16185e8985060783255d78a) (ReplayFast.packedGroup 6 0xd30d8f64822d53e2a172d042fa3d942cf2bab50b8a82455ae8216ef050f8360c734a1e9b04cd8366c1736179b6e42bb61413660bb30fd9821cc14e6097306058322c2c9617cb055587b6c1456170b05e5831cc426a41c90654835c49d5216552964922e497b9f60d851e8314c197a0ca3055187b5c2eee0d0f0b6f990fcc47e0883044a9c553541b0a3d062982124192adc0d065182a8c3daea20db21f85b7c11061f8338aa834bbb81b08010f64a90342d021e810b9487ca41aae172d5d5ab9037400aeaf4d206e2fd43d92c00d0b3ca0035a01a0ab70b8f87f241c520a9f3eb885cb4b255d00ddd5a8217c2e5ae5f557f270037ffea800dcdc2a7d53ffeb8ff54dfabafd55fea0db76bb26bfd7914a172d500263fd63d920c530b4a87a54132a0d95055b85c7c3f920e2905a9a5744179d9bf5d7aabafd6185e1fcf051ba9ed317eb1ec9062983474163a1e7705a78797c19be172d0fee9cbc462ee9ab90717ab7d62ddaaf54e6fac22d41a320b190b8c82ed54be995f5e3a2838bbcbeb16ed2c4f697d6147a0c53437a85bb5cdea0cbd055e8228c15461ed70bbb8a8841a16170b04d987ecc2f9617b317fe85b7c2e5a6aab06979c894760662ab68fc87be4e5561f99061282fbbcdeb0a1d760a85cb4c3a186f5c57aa6bd5d82a172d060766bd6192aa208f57ac5c5ce44a3b03687a62bd6147a0c53065e82af411460aa30f6b85ddc2e7a0d5306878a8841a160b0b0b85826cc17661fb30be58356c2f660c950b6f85cb5d1ea7d7113878e0edff420beef47ac34bce44a73e71d8185b24f8e234eae87adef04182d90f5d3b2aad93c1eb08b50b2b8313c3e3e0d5f0fafbbdd42e32c9d0f7baecdd58669af758600858f41132099906cc8245c162e0c370fc78293c119eb3250b3c8793c2e5a8005520a85bb4112a94a9067c6cdd6180208b50b1e87d14118a0cc5056285ad41b6af57504cc8366417320b17061bbd493eaeb0c0178ba8250413621fe7041b87adc2f6e1637063b85cb5482a9325042487c542ddabf94f8bac7b2418a6967504ca836542f2e0857055b82e3c2e3e1f1f06cf87f241c520b5305e782a7c2e5a95d1520a659d74cea9b85410a699d774ea0a570fe7a9d95cc29ba7586008272584ea1641040885ea4102e0b570b96a9055264a08490b76bc6e384ebec750b2b8335c2e2e0a976e8c8225bd8eb0e13723a82254192a9055051bba4542e5a0c2ef23aee1d4105e0c5f0b96aaca5d3c9b875f83a825dc125edb554a2a85bb42e5a9324f83ae81d4146e08775c5485cb5d3c9a075f7da830bc2e5ad4554f8a85bb540aaf054f7daf6d55538a16ed0b96b5153ef6bc335635aa9ed416ae0adf645269ed61392172d5472b515567ca16ed7fcab2ed546aa092ee5dac7b24116a89b568daa8d54f782269b7fd09dfbc11060d7b04e78bed46fca3555398785cec14aa0cfb04038211c168e0c7504e2827548d1a0dcf737c8375419521ecf3e6a9d97c145d89b5845a82ad5036ad1b5d1aa9ef04ca2e088306a6a6f83036b09c951aa9ef05ff42269b487282a24110609cf06bd82aa4e61e55ef0b9da0c141b9dc6b58b4fa5b542e5aa8e4dd5ac22d42cf20cc5040eacad3556bafe505ab8355c10ee8b24d95ac20043d92ef350408830441c221f970b2b8335c1aae172d520aab2d64c368c0504e4bfe844d3677ef0f4b835ec16f6177b7ec285cec11760abb044b833ec1a4e1f6705f382eec17f6167b2ac7963fd416bd7e1042885fc4116217cd04189cabc10d1ef35840087b25866afd3506d882ec42f6208170b5b825dc3e020bc90614821dcfae2172d7872a90541262269b0bbd82aec2cf622e1053bba6154ec1c335862f85cb55e49fd35845aabb54e87e17e505ab82b7c2d3e0e134f8a824c41a5a0b2d046fa58d43d5e7225531a920fdfc6a16ef0b1e88b8548420c7b7ee88287c2e76b0350bf1834d412c627db1be17f8d614a60b630faa88b843cf650d37ee885aec19261f330f6385dd32c6b1ff9631aa98d61106483ee31ac22d418a60a536c1a827b482fe4cab2155983fd7d0ac3050fd987dcc2e160d8b0fa585cac19561eab050d858ec1bf20c75564283555be0a16ef04698287c10660c131980831eca1a6173b0f318bbf3b06bddd50b7782d8c907ed035050f88b85606b0c132869740d6180209c90b1e82c8c134a88851256859bcc556661f063d829ec2cf650d30b9d822ec15760a03067d8201c110e08470fb382eec3c8e0a270fd38590c17f20dc506be825f4c2724dd95bb28335416823791043487e857809ddd585e2b8b54e57e24ad0b3782754907e163d052982c8ccc3ea421063d829ec2cf60a1f0b9d822ec15763081044382e1c3ece17c70fd38343418a20bf97a8282d142c8609230b3e8334c10ba30b6d76ae5b554daa16d7056f85cb43f06489ecb6ac5a7c2e5aed94d36ac24c585aaead50b96946ad5fca178d279f7ab5616ae0c0f596abf28411067bc0d96ac237c4c360883475078b56e57e1f43634270b56116a09314a6a85cb4a356afe50bc6a5c953682a41506f287b94dbba439eca6ac2d5c3d5e0c0f3de08220db941f8d58b96bc39371ab08b504d887f9c106e1eb70bdb858dc18ee0cc50b96946ad51caafe50bc693cfd2e4a5e8306f2a6d033eab0e1705c7afb135eab09c90b3cb6d54136209a90ff3820dc3d6e0d770709aed553e2abf94ddaac5cb418eddb55d1aa82a543f2e16b70bc78227c173e0e1371aaa7c55db29e3558b9685a7b46abdd551d81af5542e5a9454deaae765528a9dd558498a51542e5aa4150424ad554123a261adaaac7b2418a6a9550b4a87a54132a0d950bcb82adc171e171f06cfac41352ab821568aa8295c12bedb657e0a74556139208b50529b1d143e3a089d066b825dcbd6277ef2a768347c2dcad6550fa282315b0a9d655845a9227c794609830f4d8266c1b3609b305d987ecc15561ecb0fa5858ed24aa63ef0beaa0fe324ab08b50629b6154175e09f906ea9cc7c18ea0b3b0f2a85cec11a62a150683926aca50dd455c992a001328ab))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x6d290b9d82aec2d260d6305a38229c3ece16c704de836e4b715bbcd845a87d14118a0cc505b785ebdba320d2ef9e6c22d5239ac3cd043ab0b35661a0cdee1e6f37341a5a0b2d0b9687cb418ee0adf44c68237b9b9bec155986a173419be0d57070982a7c10ee9f1547866173610020a3d05c083264153216990f4c8385c2fae083705c782d3de7c991cd8424b9b343fce08370f5b85edc1aeec2cd5daaaad94192a0c774b66859e5556a16ed5c6a65b370b1a1636f366c384c192a09317e668247419ae09770ba78367c12bec2cd4966b4b342e5a0adee966ead95756992cd856f85cb556caf7b4e166c22d410eab374fe66c22d5899aad8d0b96a333410ea95f559ba63337699ac74505876d3378e8a171705e7838bd56caed8ce266c22d4147a16790662a89341a320b190f5a82ed43f6a7d71606685af414ae171f0f2fa43d3819b0801051eb79356e9a0c99054c8385c2fae0b8f06bc8f4fc6029b74d840087b25369a0c11070885ca41aae172d604c85bb559699b4df9a682cb42e5a08df737aa1bd3e69b1ec90629b6994132a0ab704a982a7d8132f8d50b769ef05ff421f6f52a6a6c1410b23ae50f7082d0c3ef2299f7f26695363d3e08c30457a3014efde269b06bd82dec2ef6173b045d82aec19f60d270fb382f9c17760bfb0b3db0e33fc9b09db0bd18b0ebbc9b0b4f066f85cb5813216ed3de0a3014efde269b06bd82dec2ef6173b045d82aec19f60d270fb382f9c17760bfb0b3db89343dbec38d0461836bbc49b08ad44c668936116a8c4d046b82d3c3cbe0cdf45fa85cb4156a09b5754c63136116a800d582687b941bcad84d042f833bc103e172d6750abf93b09be84d6546aead3d09b0d5706cb87a5c2e5acea170126c13610021ec9602687a042e52bab4e026efe34153e085f5d5a6fe362e5a1f8357f285bb43ddadd8d06db85c7cf7828c053bf789a6c1af60b7b0bbd85cec11760abb067d8349c3ece0be705dd82fec2cf6fd8d052fb0e3411860aaee1c6c2725416a558efec6c3534e9be8b04eec6eead4156e592af6c6f36355b1b945506177363610021ec90b96be6342d021e810b9487ca42e2e858dd6faa0013f31b95f54006a3fd5931a0db76bb287f3b931bb0e553da62636116a0d4d7b8682b943f6a0ab504daa1a3411ae1e7705a78797c17be0cdf0b9689a84f6921f1b691c826cc2dda1eb334d599f7c1c5d868dd14685e5c171e171f0bcfb2a35661a0a9ee546c22d51fea0a9f06f285cb52fcaa48d0fb768a36116a0a3d624685af414ae0db70bafb5d943f9e17e506f287fdc19de085f0b96a7f15491b16ed7fd0712361002d08d0b4087b5dd11ab30d06ab7a23610920d570b96b9035556a16ed485c74237c11a800d7f8678236147a0c53065182a8d4419ff0d845aabc34109217e55986b22935e1bbab557faa6fd31e1bb30d06077dc379bea0e135506aec332e1b0bef05b7828e41baa0c651122957bb761bf60d59868337c181e0d57054f8593c10eed30cd986c5cb54829) (ReplayFast.packedGroup 3 0x39a540c2a8e84eacebba8f196c3005f25a0c410b2082044102e0d17042b8795c15ae09d761668384d0a5aab654f8a8285c192abab57bda614b62e5a0b56fc96e64b43f6e0b5f707a664b6147a0c5379e6832f4157a08a3065182a8c2ea61f530f6b85ddc3eee17df5de6824c4116aac2d058c85c64176a1fb5180a8343c1a16170b04d987ecc13e6164b0be585ecc10020c950b6f85cb5b85a16ed0f76bb0b411065b557fd0834bc17de270f1b0587de3b85b6aab63a2834bbd85b16ed130d6b0b7c49a0ddf05969a7d4110662355216988fc2dbda42d844aa40b4116a5f27040e8888ce7be17af2404920e4bce216f91711a5c34163d902d845a858f413ca0be52f9d82c7c17de0c1321458341c2e0e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb9f0fcfbb2b410ea96d4f656e22b4152a1f970b5b85e3c109e089f05cf87e7d8d6a88ad054a87e5c2f1e084f064f82e7c3f3ee35555b2622b6116ae32d044c8245c162e1fd7061b87e3c149e1f4f0567b0b355eea1719180a833dc1a16170b0445826cc3f660a730fad8366c3c760c953d9fbccb42e1ecb2d1e518793b965b37e53ab3b33a3e65b) (ReplayFast.packedGroup 1 0x8b5445682a543f2e16b70bc78213c113e0b9f0fcfbb2b43e8a08c50662821d5e55a8aad629282fb542298aadf1aaa22b3e55b08b5445682a543f2e16b70bc78213c113e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 36, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 2 (by decide)), (sz.holeEC 3 (by decide))⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 13 (by decide)), (sz.holeEC 20 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 3 1 (by decide)), (sz.scIncC 3 2 (by decide))⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 4 2 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 2 (by decide)), (sz.scPropC 6 1 (by decide))⟩, ⟨(sz.scPropC 6 2 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 8 2 (by decide))⟩, ⟨(sz.scPropC 9 1 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 2 (by decide)), (sz.scIncC 10 3 (by decide))⟩, ⟨(sz.scPropC 11 2 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scIncC 12 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 4 (by decide)), (sz.scIncC 13 4 (by decide))⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 20 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b80 : f 80 = false) (b88 : f 88 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b121 : f 121 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 109, 113, 128, 136, 145, 160, 176, 193, 200, 207, 213, 215, 234, 242, 249] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 78 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 160 ||| 2 ^ 176 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 242 ||| 2 ^ 249).testBit k = false
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h160 : (2 ^ 160 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h242 : (2 ^ 242 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h78, h86, h97, h106, h109, h113, h128, h136, h145, h160, h176, h193, h200, h207, h213, h215, h234, h242, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b54 b56 b64 b68 b72 b80 b88 b96 b100 b103 b106 b107 b117 b121 b124
