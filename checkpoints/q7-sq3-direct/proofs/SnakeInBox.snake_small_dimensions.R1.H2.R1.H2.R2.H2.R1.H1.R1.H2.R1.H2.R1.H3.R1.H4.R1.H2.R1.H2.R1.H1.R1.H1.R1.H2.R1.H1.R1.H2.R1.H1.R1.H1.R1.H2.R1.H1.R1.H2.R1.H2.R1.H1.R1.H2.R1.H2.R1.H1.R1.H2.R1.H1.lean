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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 24740957888517)))) (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188135269071143044) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113810124955783) (leaf 113811198828687))) (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 31337759285257) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 12550660251)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623549545180858433668))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 1384489) (leaf 22542605918217)))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 95119232770189) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 105015105904807)))))) (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 105015105904783)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 33538661720085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 99517816152213) (leaf 134702322458773))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 34638307581975)))))) (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)) (.fork (leaf 135802505322675) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 17248559293)) (.fork (leaf 17248559289) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 42336097181701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 1630279) (leaf 56629748359175)) (.fork (leaf 98531217821735768226848834) (.fork (leaf 98531217821735768159698950) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (leaf 127007486173319)) (.fork (leaf 48933166964745) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 59929625468941))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 131405666967755)) (.fork (leaf 131405666967751) (.fork (leaf 114912858267791) (leaf 122609573945487))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405666967695) (leaf 131405532684431)) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366))) (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 102158438020456222074355730)) (.fork (leaf 1744981) (.fork (leaf 64327672045637) (leaf 51132995510293)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 134705007206611)))))) (.fork (.fork (.fork (.fork (leaf 117112149942421) (leaf 134704470319253)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 135804116164759)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287332425)))) (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026649))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 1826911) (leaf 69825498701855)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 140202699514015)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690018385)))) (.fork (.fork (leaf 53332555800657) (leaf 53332555800609)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328745918563) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915945)) (.fork (leaf 136904835899561) (.fork (leaf 147497805479605312215908520) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 2007157) (leaf 68727597867093)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582258228)))))) (.fork (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 69826975162423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 113038991888536552793096246) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956300021))))) (.fork (.fork (.fork (leaf 136905775554777) (leaf 141303956300009)) (.fork (leaf 141303956283625) (.fork (leaf 141303956283609) (leaf 136905641238745)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4276489)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))) (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))))) (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (leaf 4227385))) (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4260159) (leaf 4292927)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549)))))) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4243787))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211027)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4276569)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (leaf 4325725))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4292959) (.fork (leaf 4325727) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4211047)))))) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4309357)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4309359) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (leaf 4440485))) (.fork (.fork (leaf 4407719) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4555191) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4440517) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4440525) (leaf 4407759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4424149)) (.fork (leaf 4440533) (leaf 4473301))) (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 286731))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))))) (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 942091)))) (.fork (.fork (leaf 1138803) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 942099) (leaf 1204339))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (leaf 10201292824))) (.fork (.fork (leaf 14698086424) (leaf 10201489432)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))))) (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 942115)) (.fork (leaf 1335411) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (leaf 11275034664))) (.fork (.fork (leaf 14698217512) (leaf 11275231272)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 11543666732) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12550848566)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 12214755382) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 942139) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 745539)))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 942147) (leaf 1597555))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 13422714952) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 13691150412)) (.fork (leaf 942171) (.fork (leaf 1794163) (leaf 37716295688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37984780302) (leaf 38119047188)) (.fork (leaf 38924746820) (.fork (leaf 39058980934) (leaf 39327498320)))) (.fork (.fork (leaf 39461732434) (leaf 40401535092)) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 42149421623))))) (.fork (.fork (.fork (leaf 5227125) (leaf 42954826297)) (.fork (leaf 5309055) (.fork (leaf 5325441) (leaf 5390985)))) (.fork (.fork (leaf 5407371) (leaf 5472915)) (.fork (leaf 5489301) (.fork (leaf 5554845) (leaf 5571231)))))) (.fork (.fork (.fork (.fork (leaf 5636775) (leaf 5653161)) (.fork (leaf 5718705) (.fork (leaf 46981849669) (leaf 5735091)))) (.fork (.fork (leaf 47653020231) (leaf 47787254343)) (.fork (leaf 5898951) (.fork (leaf 5915337) (leaf 49129595467))))) (.fork (.fork (.fork (leaf 49263829579) (leaf 49935000141)) (.fork (leaf 6095583) (.fork (leaf 6177513) (leaf 6259443)))) (.fork (.fork (leaf 6341373) (leaf 6423303)) (.fork (leaf 6505233) (.fork (leaf 6587163) (leaf 6595163))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x5686d44215281d3e0ed6078f01e400f9007ce07cf96a6d145e0518028c815c0b54edaa82928a16faa215558ed44415a1b510854a074f83b581e3c079003e401f381f3e5a9b42b855b4ad44215281d3e0ed6078f01e400f9007ce07cf95ac5b510854a074f83c780f2007c903e703e7caac74daa0ad0da63426401d100e8c0ebf03b083c7c0f240f2f03cd16684aef4898e0a80a1de50d0a8d0e4344219b019be067206d781b341b8e05491f9b9699c1e1cda694c538f278a7e8e6ae5ccc52cca18042e21cd5caee8200b693d08220826022001d000e8a0750075381d680eb859a1032196940a6d4547c03a121524ad5d5bde169c1d5ab4988edf03eb578382f121945b3ce85e902f5018a00c52062a0657032bc1d6e0eee077783ef8b3dc046402b436869098c098e02b702b7c2a0287854342a34390cd80cdf033e034981a7c0cde0200215241f6c8b4e2d0ea2dd816ee5a1b43040aad885fe07a543df27870341a27be6aaa51710f4b0b763619592303eea169857ca86081588b68487e223eda0a905a0402b42e4f80b8018881f7983d794808270411cf027d9311c58740f8d056845e3214f00a7c373e43e321ef90c8234504382a38394a5a8dce0375032580c6a07160394039bc1c6c05ec4276b47682b4228bc0a30051903db23d7998ba1e960ad0d9c42cf0a15c0b342d8660fb359d942d281698169c0b4f03b881f68b1901f62a83658662ce801f640eaa064303e501dc0a8f961e2080085e24207013240994099604cb81d0c1d7c076003c701e5a9f3c1240b3668e7f03b003b5c1dbc07752cd0955b8a6d4054903b8b66d113cc56aa45bb558eac680ec683218152408c8599f42e201d640ee80f2e03e681f50b34259a46cd2a2d383ed54daab5741f69169c536aadef056842b8576682b436644b1b48b4e2ccc215c0afa95d9ab32cd1710f0d5171074701e780f46536ab1b7056842f1227980a32592242628131815ae056e056f88ebcb3028bd603a903e381f4f5e12080085e26c9e965d9099204ca03a183af80f1c04f54fcb95018200224ddb2d884410221825380eaa8b4e2640a2ddab4d5659d0b4c0b4e03ec35ecebd8424dd0ca2d32d42a601da80ca807ca6640b563c16ec20f7617f83dbdb2a4d06c4268053ad10ee061604f7a7ccac9fc3e5d0c3007a8680c0f7ec365886f5437b237b91b9c06e8037501be40e4a0e6f039f01bb80dfc0de6b1c306dc062f1b8683cb01f65169c4c8145bb083dda0303dfb0d9621bd50dec8dee46e701ba00dd406f90392839bc0e7c06ee037f03798b2460fb76c70818603d6c16a2c64415a1b230875803cb03e9c0fb2d7e845a7015a80ad932ae0ad0d8002c83229dc0a7a590d43e821ee50f808b4e215cd3faac85962a6b5741d550e9a8e9745a710ae6901c1001126ed901440b8253ab57563f80f9407d0ad5d0b4e060f94fe916ec0b772c6ea1db41f1c20f7680c0f7ec365886f5437b237b91b9c06e8037501be40e4a0e6f039f01bb80dfc0de62c6f81f49b1c206180f55049c6b413c6a82ca8fb2e83455ab90ed4d49ab1b255140f430400449ba2d38b19e8816040b82538129e0e8e6bed5000abea16000aff058c943b694dd479fd4e1ab79415a10b2a5877429d02b7c0ad4056c2c5821d601dce079607d381f780fb28b4e0856292dc1b1ece25433602dd819ae35651f7c87a3ac5123a780f1c0f8e07cf162a4b0cc1f2a0ad0d7f843e5214f4169c53f46c490f6f82b421789b1228bd603a901db41f5c5375079fa29f80a7a0eff43dca1f41169c51fc45bb42ff820036215102c0eb72c45961983aac12400eaa8b4e2c09b5aa916ed3a12b1065800b0ff05e24328a18a40c55608a0ad0d87a4248029f8b0cd4a26ad5c57faafd958660f0357d90321960aac3741ef90f6c84e202ae814c52890f7aab06e586603ec81e050eaa07ca079301dc2c32c2d3aa09424dd0ad0d47c45a701f40a6f089e62b5722a380a88417547bb21f090c1a14b346cba1b310d9a86ce46cf34274a1b6066c03370337c0ce00672033a01a040d120d26069f01aa81b6e06a2068701a780ce215901270012a508ea255c4553093484e88bbd20bc4865142f4818a40c540eb7077701e151f6cbf095f88a18200a90aa8e0bc48651424801524b03a8629031503adc7e128fb643040307c55461e96080089376c0922058102e094e04a781d55169c56ae280157ababf4024ddb00289e62c00160150ed40f8e049f8128c0f94a3af05a73526ab5721f41169c57d3a7f557ff6876557cabfc15fb1afd6d7fa43b6d375a944a2d3a801424dd0ca28a96054b815300a9a076a07c7024fc0946065622ea079eaabd01e851e7e0762ade509374328a17140b8c0ee703cb03e9c0fb28b4e05dfa8f4c3ba24eac43d1a2ddaabd415a1098a04c604c7015babe9545c43d1c2dd9f23417890ca2d7b045bb15ecd0bd205ea0314018a81d6e0eee084521a151a1c866c066f834f819bc17fe07db22d386aaa07a554898606c6aa24fc504fbad54c133e05210f7d05c22a0da2d39170d5ea0af58541b45a7078182a4c82287472a44c30375e160bc4865142f4817a80c50062a075b83bb8179c065503c2a42290d0a86864687219b00cdc0cdf069f01b5419bc054907db22d38af16a3af0f0e06e0c85fe1efa0f4aa9131cf98606c126ca38f35cb20f70e835372a6d50568475301e441f1e07d507d795ded131d1726aecd598608028bc6426401330099a074403a301d841e3e079203cc1499913cc0f2745a714001a8248b7602a412a5027cc10050ad08bc64517814600a32051a056b015b4aeae84cc0266813380e8c0761a4af04016ba3a105008d80e7f03b003b5c1dbc0ec643b8a2d38a824d264424802a3c16ed53fa126e86516b9a215300a9a0e9e03a801da80f1c0f8e07c781f34127e04a3032b01e790f948b4e22ea5412ab99343b2a1055cb90ea40f3f69b954338200a1271ae4288260220025780e80075645a715049a4c8849005bb4ec7ab8da3a980eb20e8e43a5331743a44190cae26854802a4954110ec4544b45a707a1ab8721e810fa28b4e253553cbab83a1dd00f48d56d6a8a22dd8169d4992ae04876243b832a38169d4f2eadf607a145a715455a8f80b762a815507aab6b472916ec0b4eaa2b56612b5895bc80eac07daa513049c45a714e28aa2ad3e645bb153fcadd2d5620f49093742b435b20ad8ad562107ba6cb185fe3dfb030401bd50f3895be0a7e8555478660dce02a901be40e000710038b015c50a38055c162c01e759f66055d0254a3cdd559e3e9b0f45056842b515b00aac420f75d14a18200b2b0fb20938d562107bb0bfc3658d3844245018200f3886f542550f0cc7bd40dce2830079d87cb356d1169d4e2a0ad089e6028c81702b5354fe80eac075503b852688200224ddacf6844002208110c1d3e0ea603ac81d55169c54124d86340600938c2ff0d962f7ec1d2e86f5437b237b9a1be0dce037401ba80e9086f90392839bc0e7c06ee037f0379878d4bfc621faa114011fc0468459f011807aa612c2080089376b309597d08da046e046f01d001dac07740407812780942077051d782d38a70e5412423206cb11bdc86ea06f3043a00ee4d0cb86e507d145a7527a82b4356e97e160a7e03ab01f681f2c06432a3e211900b4a05a603ec358d01eaea9132b190fc11ac7e0f7645e3243a1842406f162efa1f091b9c5606463f015940c681b7c30fb0652431b02abc21d08de759613177d1bac06490667838dc577427fcac6286087e0905684328a1949ac1a85bc1fd00d5306aa03fc1285f1418519be0cef068701a341a5e0d4e03548355c0d840dc6027e815c5a1340555283e83dd90cb087c2433001904203286f159612373818ce5fbaabba0f76431b0fc11ac0a07c24874219059614100509388bc64313014b0a11016a407b32d5447c3286f143792379965848dce037401ba80c0406f9038001c200e200e6f03770389c0e440e5f0613213f80a3a05f502fa09c854dd8537602ac81059227a84b0442fd01e828f1568c7ea696a407b3215707e088bc64329218987c32c2120378a1bc91bcc87c246e701ba00dd41021438401c381cde0e3e072f8161408a204fe282b81459184c862405f3019650ba07686ab6855b2475b01f69169c0c1f7c890f9645a754db823215685ab568b4e1ab134fe9163cfcf20eac07816ad330a7d0c1083de0fb09b0c430442b89fa9a30be858c15a108c8559445a70d589a7f48b1e293a105b1a824853d053b8bbb5f3841d581eae8781507ba182214ec2d3a9c3c15a108d80e7f03b003b5c1dbc0ec643b8a1464169c356269c514fe9163c3f3c293a0c1790a7b05b20e86078ea37d049c44f3155b508d804ac073f81d801dae07750321955b8a8f953fa169c1dc6aac4854a074f83b581e3c07c803e70190caac6547ca9b70b4e1f2d555d4c0db5579169d5452a9b9545208c8551445a7150490920555642e21b0c849ba1945aa948a96054b815300a9a0e9e03b501e381f1c07cda08d54202aa2a1d480fa8536da83f049c42b421949a2e28b8f02e401d640ee8235e5efd8b7280f8a8a762a9aa28bc0a3154360ad0be444c53a18301b2e86cc4366a19b00cdc0cdf0355034dc1a5e0dc62a922f7c5157d3f820ad086516a86a1eb909f8055d1f19a15c50dcc8aa706e7019612a1407051ab23852a932500082b421f681e4c075503ec81f280fa150e6a9bad4126a6e0aadd0f5cca6e0f6b0e8f03d2083dc3bd415200a921dea0938d4fe2a7da257a763c1271095a53891d8d04016a6f90b851e6e87a403bd26cb1a03006f5437b237b91b9c06e803750377c0df20e6f037f037981c6c1353286a81059122e045e280d85dd02e64f4ce3036d4dc03ed51ca9efdd412824e215a10ca4895f02a702a78153e075103b601f241dfc85492a1622dd8a98086082a6421464a9823cfaa98807cc47cb22ddea41553041e7cd2747bb73dfb3037548e6a4d03e59a4e80f3e5efd818600ad08bc643d4af8cd0dcc8dcf46e701ba00dea0705038c860851c5c0726049b25ffc2dee09f645772323c0b622c5803d8217b109c40c0e05b723dfd0aba05f802ea162f82b4228bc0a30051903d821ea51e7c97ff4382a37380dcc07287c67056843e623e59a90a8a2f028c014640f60b6700f53526d45bb952007bf63ecb7ce10c1f079f2f7ec7d974a660ad084902a25a27980a320a7e2a39a1f207e163e5a126ed41203e81432172d4b9685e59252cd16ec05bc066f819b00c100d9e46870355c0d920dc61b95819c8095286710ac81513c1e4e527a03ed01d580ee207d86a298fc4c87442a380a880f765cb987c29ef48e594177e85d54e4554362a2122bbc1d4e0ede03c901f200fa8542d1e7f0f9603d0a15201e4e056843ab01dc40fb407d12944a28bc0a3150aea82485be03e4542c857783a9c1dbc079203e401f50a6e3507ea4c949b608028bc643e895091099804cd02674b9183b881d580fb40548a3950743a37d0ea703b683b780fa9480a0ad0898e02b801d040f00077803bf01e0c0ef34daaa79453e62a019501ca796077a479f81e180ec40e8e03cf5243826401d101e3e0792a7570568428c94fe909900744075f83c7c0f2450c80ef353f4457783a9c1dbc0f8e03ea51fc820021789a40684c9026502658132e074303a283af80ec0078e03c883cba9bdc15a116ec05be03a081d740ef00eff03bf01e100ef253cb03bd21464a4e80c1f20b62fcf00f04853a029e829dc1dec877c43bea18d80c8232c27f8d09e6a78d079607d388f4ca7101e0ea74653bd474f01d401dae0f8f03e693ea90a904cce0800856869d722058102e0440073f83a980eb2500042a4028bc0a30074a657a0748a8df14ead15df4e3e0ad0ceac6800218280c180ade293228c9c3aec15a10b7c074103a101e000ef00eff03bf01d780f080548280a228bc0a300ef7477b264146a8451bf0b994aa9875381db41dbc07d428eb53759f85d0099cf997c682df4eac85bbd20383b122a3e80a412710ad0879c453b01e7509182b980258211f5999410140bcc05e8a34f07a142a452898240ab8fa9b894dc8a6d5480a169c1f4216ec536d077fa16f83e842a3c0fa0aab67de5040042b421789098a04c604c70263c15ae056e056f94cb50af0057902bd03a9c0eda0ede03e401f50080c040902f283bfd2a0290054687219b019be0674033e034f81acc06ba06db81a740a92534428b88f3fa99d81f410fa4d1d7058fa413d0c3005dd283685988321815240fa0d1d7058fa2dd816ee0479217f941a10f728c2f02680317a7d9412710ca4d2b544f314c40a5ea8a9e02a803b582a028685468721a21a180066c066f819c80f528daf03668371c296642e20b51ae6ac0f98861e03d821185948c12710ca48b8e02e481dd02a028685468721a21a180066c066f819c80f5c8daf03668371c296642e21cd581f71184e07b542d40229c166c9e9b474f52e20a80a1a151a1cd0c003360337c1a4c0cde0366852cc85c416a35cbca78700eac483603c0a8b5dcd4c1001126e846c0236811b811bc074003aea190c0a92077051d79480d16ee0b76217f83b39365886f546f7237380dd40e6f06f314ad9a580866e035101b60189e861506170542891db0c0a0ca48d3f036e014810a4489a7062b031792fae865a2f1510e80ee552ad423601d001dac077403b121d75151f40222a028685468721a210cd80cdf0339036bc0d9a0dc7294c21d440ed80f3e477f22a3c7d9842e20a7e81f3174e41ea6a51c8eb603bb01e110f488a8f03ed2629c735614fd964f528803c0a15240ee20756280a07a1a8002629c16ec42e20627a53f4a4fe074203af49a182a4920d8a4f60e8f73534aeca0290568457781db80f92527244c74eda860f8f13dab2d49c109213b6a0f00bcb25ca407d1a93503cf9a4063e5a13cc50001f2d077103e8d2068787284c1ff2410050ad08bc64517814600a325251426601334099c074603b081e400f30078a478721e218b6c054809f352402926a1e01a4861f46a48a5249477f3490c7cb5487da484d24303b8d20683a121d5972913ab20ebc0784a3d50490290833ab10c14060802a485acca42a523643e4ceda8200a12710ca4d22042a7015400ed80957079f21ea50f60975b43e625db02e62230e4b6c811780e0a978d46e7026bcc05d48741d8c07a4a3f70401424e32c9d08e00471025681708556824ba080288260747a3a592ef21d260eac52092905948190fad4816093884ada40b076c03e483e580fb5480a9db40771a4050c1f9d59056868f5147ed1e7e851903e834790328d47d59d5886081ca40307c55141dea0ad0d1f2428c87a183d0b43200f02854928f5a182045ae6c3245af3ed613cc51d602a401945a02887d068eb8de811acc86b443360337c0dc206c9036c817810bc28c4f433215db83043ef882b4228bc0a300ade02a414704a394cc81430501820729016b3a3910f57657a0f66a59383bd91dee87825aa105cc4a37e5cca0f54caf40f634b580939040042b421789081c04c8026481328132c099703a283af80ec00f1e03c883cb8080a05e602f41469d0a32078668baa2dda8bdd45dd16ec517b03c32190ca33e077842df0f268248015241e4c893742b42194516ee0c1f217f83c590a7a04f546932349d0d28866c03370337c0d0a06e1033e834fc0d8206dc036481b64189ed17e424e82a985c600521465b5067849ba12a508f2b92a0a900f2642df0aadc3bc543bc0f0c854828b8145ac0ef085c2a02f05684517814600f12caf41e1f05684232145910a7c053c078b338383c6544500b80183928a3145746ba451531e2d06081c91341500ca285e042f0a19903dae4e936814d02b82b42e4f84e0818410c4403c3d0f18988e282b21e250cd8055d03553dea849ba15a10ca2849d0258944c81e2c84750553014811a7c8d3f4336019b81aac06c802b8a17810bc286662b8b049c5ae9218d83036c3b0039421ca91cac981a46e701ba81bac0cd602ac81bc00de20e26038c837d80e240aee4258214740986052a51d30235908d0848202d408ae90e413ebca1f0860828852363d0cd80d36035081b85c3d415a12b6895390c3f019b00f288674034c843a10b504fc51aa88a44c6a8435530787a3c590aa48cb20ca2ae230627b40b4a08621cb42f021990a06f40ae0ad085192875a2d38793415a1a1c007786871214e814ee053d03c630b5078b54325183e3c9a7e163c9a0ad0855202681431c281c365d0d9a866c066f81aa81b8d075e093886524228011a1117e1f0f0258219650ab4048042630d8f685939e7971184f59f8d3cb2834ca1a690cd8066e06cb81b840db0545a1a1cb97529fb056842de0d540a0c28cdf068701aa40d8c0dc6283594239a0e541c6248852ce0c2c05684328a15a8157e0560032c2739d0dc286e24272019b00cdc0d260677034dc09ea89ee42800f762831c16f01b3cbf159f7d05684328a154809a041d702b8a30bc0a06d08e032c287b00ccc2efa126e8651683582ef90ccc097f0ac5093742b42fc1d0aba09c602aa10b14857a84a9433601215fcbc24dd0ad0865142aa815500cb084a942ea81214801abace7fad0abe3dad056844c71418529582efa2d761002425e1ea2126e8568616f065190c287aa8328a19610cca066441ab0c3f0272050c866f352d824e21be4277e049c437c81c0009608baf023004c490790bc6834281a84c504363d0d9086ca46cb219b00cdc0670033901a141a6c06a10370834fc0db540e2127e04a3032b45d486c7a1b211b2c866c0337019c80d0a0d36035081b841a7e06ad711706e14371219b00cdc0d8f069b81b140bc09ed622bb8a178617030be81545afc328cef94787c15a10ca286201c4f819610bc285e04371257850cdc0abf8aef0652432cafe1cd0842f190c080603086530770dcd1b240c0d85821f76415a1a010898e02e0140350b4c0b4e6d31500903b80f2c90c10da7a0b7d40029fd8859502d31400873e61b2c87690b76116bb3ab10c10060a03060629d1b2e86cc4366a19b00cdc0cdf034081aa80d800d8f0677034dc0d8a0d0e06e34f83a7f093f919fca8b4e275622dd8556d268652281f629f8e8b4e27e44eac83044fdd830501830185e739e9f8e8b4e030501830314e8d97436621b350cd8066e066f81a040d5406c006c7833b81a6e06c50687037189f068b769d8b0781641107d88382a38391b9c06ea037301be41bccfb1e1b2e86cd46cf219b019be06720340834380ce2879e0f02bdd77b89400f0ad1056842922e810292c1aa90d5a866c033903658ada415280ea0076a03c703c7c1f1c0f9e1a91015209f34860803e533ab116ec05be0854077e83e533e389f2a85be1f78077ea756218280c1818a746cf219c80ce33e320b7a060e9d5905685f91a263c54be24b603bf217082c101b247dd9093742b433db5098a04c604c713db89ee804a9423601d001d7e0ed603ba0fbc03aec11001cfe0744074f81d647de01d069eb824de126e865142f0a17810b9405d4279321730172c0b9710e588c4539ce866602ea93cf99eb48ea603b704a9849bb3d4409528440073f81d101d3e07591a9dcf3b8200224dd08d8046d023701d001d7e0ed603ba13ced0a904f4427a1875d821e892782e108e3c1d9c9aea1ef50768849ba3a380ec412a60800893767992110808860eae42868152090b01d2a080089374254a203c0ee4845a02a4121605454076544fb21388287424dd0ca2cec42790a24f90cdc24dd093885684328b3c29093c04b605cf0e52039ce977142e0019980ae2853a2774a257c0ea2076c03c801f240f98bed91dfd065145cfa3298126e849c42b4219490bac84a104bf8e520711e853a02e013ba5153c0a9f03a881db00f2007c9079f21f311dfc85a811ad01ee114ec0f7f42460b1612100b2200e2d0401424e33b689dc688270256cec98200a2f199db284cc03a301e601e1c87795f920795876fcd82824e219499d9685c802e483ad80eec07dc43d221e110b503df11f192229c3d753b1c9d8aa336511497c68747aea803a1483de4d0c24dd0b9c05cd0e73a17540c304eb40254a11b00e800ebf076b01db80ee80ec75c9f87628220039fc0e880e9f075301d641d1cb93f0e910400449ba15a19902853a056f02b7c0ad4056c2712a102808800442022182538129e0e7f03a203a7c1d4c0759020182038127c04a29d1f065145cfa1961372e1b020bc4ce6e45e3818549cf84e8845efce748328a17850bc0ce3f9cff0568453f014f40e82c2ff1d2f0c4f430a075b9330419450b004e7402f032198189ea1cb433222fa86c7a1b25580a866c066f81ac2321415a10ca2ce3a0757339351b1e86c84364a1b2990b295550336019b819be067006bb8365c0dc2067d035f01ad00db405a9168cb1fcd189ebb451947832d80b5cc99b4249014f423c415a10bc285e0672122e5c90c0074a642c03a3914fc48220e834e4027158c4f8328a1b610cdc06c105cfa3299292c15a10b2a39e70617018600bc0874842e0121800e94c3ae0747229f814ee47200e83065166ff219700bc286c9492347f38200224dd0ad0cdee4236011b408dc04a5025301d001d7e0ed603b701dd09c0a075d453f014f00a7c076243b423b399c19381a0c6c05c0876142fb217e0e79c124e843d02e04391a426077282b4337fd14ee053d03b430b50767537f43b15198a33b415a17de085c30c0da60e40e50872a46e701ba80dea0df60c6b8a9801d9c8a760ed105e2667a137510b88075a03ba83cbc0f9c07d508562d4cd1b1e86c94365219b019be0670066b81ad00db435650627a1e8d0bf83b2725cd0783849ba19459aa8cdb742a5015300a9a0750076b83c7c1f1e07cd049f8128c0ca8065626e1336e5ab2c15a10f3ccdbc429e03df96a430bae0efcc5d4552fa335d532c19b60800856842f12194579644d5b5f9e056f82aaa2a5f02f0a17810b9405d426bb0313d4330487c0a880309c0cb8066410c7217f00bfa4821032c22c7d0dc286e246e3215f80834066c03370337c103c86a3035701a880d3a042402130aa118b4cc59404bb0e81514ec4d7c26c0936010f924a6a0f0149f20ef3484a479f23bf990aa1ec20802849c447301d790b842dca0ed3093742f1236bd0db086d950e4019b00cdc0cdf033b034b81a6c0d971bb901a681abc06b405ebaaa10933e8b1f45ff916a50bf804fd4287225f9eec520914330b9e706d7a5ae90bc0866c99854d3f26a71209173ce05e1667185e0849ba17890ca2893f0251819500cac4d370627b34b59a4aa6604336035981b1e64fa126e8651668f224fc09460654032b134c51b5e86da4336019c00d8806ca283b05e24627a18609a4a05e046c7a1b250cd80cdf06cb81ad0440a2f5e3210866c06b301b001b1e05e1569c8b9f8328a56f8437c155502f0a17819a282d0b432e0b1a1a19410010bc4865146d7a1b610db2a1c80336019b819be06760697034d81b2e3772034d035780d680bd764cfa1649164c85fc05ff81624107c041c0281a197009fab8d8022d050e82f122f1c99c02c050856017850bc08616049ba17890ca2cce342518195817be0b264c848d669cf8933090cd8b88699b6854a03e7018582d6720920c2c040145e33334915ec0edf07c781f547965215299728daf436d219b00ce00cd703650d594215805e142f0333090ea00ed7078f81f36660cddca412424dd0ca2854c02a6824fc094606561a25079e82b421789189e861505ef932789952482442e201dd41e5e4c9c453f8fc2c14ee053d85a70568476b83c7c0f9a0f9743d4332717e16053d03bf30a507b7c1d400eb52092126e86516645920910a98054d049f8128c0cac079e5a252335d0cda866c0337035980d62dfe2126e84a00252042b10f468d8f43360335c0d0a0d9798a9093742b4219450c864c4942e2017140b8c075803ad03b9c0eea0f2f03e701f54094004a402ef2363d0d9286ca43360337c0ce00cd703428365c0d6806da262e228bc0a30051903da240210f46854895e905e24ee88313d0f468548262a01649580a435652fe078366280ec34804417890c30061607dba2f5d187e48580f69093742b4219459788854a054b02a5c0a98054d074f01d400ed40ed7078f83e3c0f9a093f02518195897f889ff028c12f880efccc2503cf3309c0ae286aa4356a19b00ce40d960c8405e082b42263e2ea4178913cc4bd01a95818601f2ecc170927a1789978c0c4f42fe017f4979a164a0bc4887704370787129d6866d44f3813480cdc12a20a2902f5d0d440f5f4627a2fdc0a620461030f03df90ac610e84378a37380e10070e027f051682f121ea197aa4be203bf21524761a079e4ee892f4097c8861510b882f5d189e85fc02fe92f34163e859242cb078710bbcc5a20cdb0f9742d5212f82b4226380ae286aa46aba19b019be0cd7034181ad052fe049662e8849582b4214640a34079e42a43f2386cf316b90ce4d4b21acc86b64336019c819ae06960f0e09ee86d7ad48cf98c15a10bc4c98a4517814600a32051a02b802b580ada4b3f45e392ead1d3e0751076b01db00f2007c903d4a3cf90f608548253b92d9877f52e781d1c076203d003a3c0f480ec6078712e8496cc1dea0a9216b3241107a2a5c4212400a924b99971f05c37435040145e321330099a04ce03a301d840f30078862db878a8200a1271966884140238011c4095b20e296fc4b8025c112d980f00075e96f70e7f07534b7b823601dba5bdc1d101d7e4b660ef3061502a412dc896ec074296df4b7325b3211025b7c1d025b7c1d640ee84b660f09049c65b403bdd1dec87824c828d50a5acd2d4496be4af243360363c0bc29ed70b628ee55bc6c3b1d320a3542024e21d950ee4973265ab222fcf8e410050938845e045f92d10258410050938874a43a423ab9114e19051aa1011a108bc08bf025821568968289af094ecac59d5e12cf189c52b590cb40c2e964705110288013e51c1ca30d4375019a81c6c7c3e0802849c653512cb50824095e117cbaa08200a2f19964e84cc026681e6254b41700743487ae653807b5832932c3c0f480f3e03d130b851e6e85a804538118408d286f146e7039bc0e7c1353032ca2b380c480bae31430401657612c05104e0414077321d910ecc854802d40229c08c23bec51878469a57e21e400f9207cc64fa07a9a57012bb80a904af75d6607aea57983d9d0f58990595af4aef21d10cd703428a5fe2dfcd50a56c4100595c62f1a0802849c42090209808880445044703abd938a1d26099804cd026749f9832921f581f4c87b264152f8650c4820cd0de348580f4d046195a349fa42ca9286495424abc9573049c5aa10d50c08d084b0422801598958a87055186a37380c48eb06080297ff4c0da18440c240e575c15a1bb013ac8dee1d3e0ed625008efea559211000e880ea603ac81d2195523a3a955e07622500877aa55421d001d7e076e03ba03b1d0b810eba9402078403c001d081dec85c003bcc3ae8200a2f1909200549253ea1330099a074603c801e601e1c84f942e001c151c1e8dce06eb01be41bdf0fda0802877403b2a3b1d6ae6b5420c0da18440c240728472ba37380dd8070506eb849782bbae0ae94ec875103e481ea51e7c87b042e14a70a5350127194cc4a7107474a68a5364a689efd8606c7c6691a42fff07591d86874883aa01f5a2acc127194c4895e0747a40350b84ea7e94bc87740763aec343b15130c948885d402e0129500f4842e1479ba61b194966cb2093886525d0d217200f5cbdfb0c0d8f82521a0f8ce0dea8dee46e701ba80dcc0de6092f43f58200224dd0bc4865142f028cf01b1e86c84364a2f5d0cd8066e066f819d80d0a0d17034e01b840dc8067d0345034781a7e06dc067381ad00cb0b53e062f030f8199c863902ff114fd165c0a3702c922bfc0a42087e5d67011e8084d146a0802849c44138105008d804700238839fc0ec887664763215209404892e437aa37bd1b9c0dd603940383c303609f7426c17c183af2ee540bc4b78d62dfa86390bf821a80d0b499193eb079803c421e558ba01e2a93e283b60f608548765f459f1e1d49ee433601b462dec178919ae068506cb81b9017ae8c3e0667316f50baa0c270369236990cdc0cdf03410359c0d900d1f035001b740bc2b53e24cd9270c93a0846c07632d5580a91174a0802849c5d6c126dd104c04440222822381d5e87494747a15200b50ef6a126e8ed6079f212a56aac054802e60259c1dfc8c5e02e001495d37c12710ca4c5cf24d5217240f5c87dc43daa1e9150ca05a8045381185ded526950ee487654763aec903b14d5580b8049a142a4ba2a83c12fbe43bd41001103c858402c48b1f8220039fc0e880e9f075301d640e948e8e47572152242c419450c32a0ed4369219880cdc06c80bc10400449ba15a10bc486516433a31bc925484420221839fc0e880e9f03ac8100c101c093e02511251092c048ed0627a36bd0db4866c0338034d81b2e06e1036502f5d0cb086620b6e018e40bc0874a43a6a26380a88074142e11b3b82f121945194c0c2e24ab8313d17ee0bd7649d06cc82f1236bd0db086d9436d219b00cdc0cdf033801b101b2e0d5e035a01b2817ae85fe058fa1611172e7b2a0bc48bc7030a818500ca2c9390627a19840cb086e2433718a88328a36bd0db086da4336019b80ce006e1036081b280cb0866202ef22e7d0b01219a0800893742b43221508d8046d02370237811be0740075f83b580edc0774020201278094248b144c702b5c0adc075d42a49237c91f88615248481945189e8616033091a5d3e66e7fe0ca28daf436c21b690cd8066e033801b840d8206ca032c219883762177a0bc4c82124768313d1b5e86d86475819b00cdc0d9706af02f5d0bfc0b1f42d5058482f131758328c17891b5e86d84336019b81b2e0d3f036e02f5d0bfc45af02e046a48328a32988ffc48be46d7a1b610db2866c03370337c0d420d97036f034fc0d2805e2646122f1c18ec853042e18e8680ec4c8c544f385fa244441789164c85f213df05e245eba2ff80a6031de0bc486514627a30b80cb8061405fb81dc917ae8d9743360363c8fac177a0bc48651644f0313d4330066105fb922950c280c2f05eba4911dbcc19450cb09ce74370a18580cd839ff8c83065146d7a1b610db286da4336019b819be06700370834fc0d0606ca22e2116f10bc08549033101961900a052202e183b3911fe0636304b4873243e236bd0db496ba4336019c03dae2210295105e24627a866017ee48244aaa81858185e3da50bc105e24328a54052d468d0e43442198417ee0cdf033901b341b8e56320b55205a1b5e86d943360337c0d6006b48b41150a0627a36bd0cd80d36036205b702eb45554f804a44c5454355173dd184d1eff040145e322bdc0af8057d03aa01f5889321e025226181b5485484443d221ed50f0887c55432184d8200a1271907a85a81544a1110111ce98a0f868f6743d121e090a926136125c85c273e7056844c7054050ebc8d0e43442152419be067203668371c651eead608028bc6457b815f01f4cc44d1ead2e231e59463682e13edf82f1219451acc86b443360337c1b2e06e1036c82f5d63ac1962080089374328b1da1194c47ce4236011b411bc0740075f83b580edc07740202012848ffd20060ad0865142b7019782f0c1850185c47f60ee5065146b321ad10cd80cdf036481b648f131ec20ca2c7e923b4a363d0d9086ca4336019b80ce00d9706af01b688b90313e0ad0865144c7015b80eba854902e191f5c8f5a8651436c21b690cdc0670069f81b280bbc8cb78d4725250328a32d8185e0ec763c4a19b01a7c05228cc705684328b1e21098a098e056b87b49080089374328a110008860e7f03a203a7c1d4c07590201820380e82854902e1830b81d5cc795030a11ebd0d688cdf0364819702ef419458f480c4f432e017791b1e86c84336019b81b2e0d5e8b9105e246d7a1b610cd8066e067f01a841b2e0d5e05eba1610249a0b1f43a522ffe374c17500938a5250627a30bc0c3c07485541212a80ab4047d02e898ff836228a9a3c32e79ca8151e0079641ed71711918d92aaa1786080089374201812888ed805e046c7a1b210d9286ca4336019b819be067006cb835780d6806da0627a18522e451da93212363e0ca2865c0bc309374328b1b091b5e86d8436ca1b691b6c866c03370337c0ce00672033b033f80d0a0d2e069b01a700d420d970370819f41a3c0d3f036081b700d0606b40365033dc0cb0c721239a11d040bc085e145cfa24f9108415a1131c15014220039fc0e880e9f075301d641d5c874142a48170df6fc1001126e856842f1211b008da08de03a003afc1dac076e03ba01278173e05e142b711b2518bc982718bf05958e3f1b3b0e9b0400449ba15a10bc48615030c02f5d18bc46e442050110008840443073f81d101d3e0ea603ac8100c101c093e025101d212db8074a637b2263815ae056e03a0a11e40a9205c3048710bfc1d2e85224292a28dd6a7c84e614cf05e24328a17810bc2866602cb02c7d164c85c005ff91ba5087c43ae1d1d074144870152436760a670e9b04fc236f854042d74a2100bc10400449ba194508d8046d046f01d001d7e0ed603b701dd0094246c922de217810bc285c30333087b00b2c43914926ba0982b4226380adc075d4291015240b871a8a0800893742b42313d8c62465a426281318131c056e234bb0b8973ce06150236011b411bc0740075f83b580edc077403aea15240b8646a146cba19b01a7c0db7062f0148885fe3b3a0bc4b9f545eba1b850dc485fc0336019b81acc06c58c0d05e24328b19888d0a15014342a1a1929fa38a60336019b885e686c006c781b54178e0b9f0f5c86218200224dd08d8046d046f01d001d7e0ed603b701dd00808077243aea15248ce042f34a7a21b850cd806ae06b345c88328a18581d8ec665433601b840cb0b28f033001d958bbe8e9e1a7c3a0c214a0ece8328a365d0d9a866c066f81b001b1e0dc63d7721982328a365d0d9a866c066f81aa81b1e0dc6413b05e24328b19040cb094f4033281990187c3b07506aa178117be0cdf16aa21ac80d68dfe2126e86e14371219b00cdc06c006c781b140bc085e1617a0b9f9d6c8efad0f00077903af3be58200224dd0ca2840a0220039fc0e880e9f075301d640806080e049f012888bf606584370a1b891b8c866c03370337c0cf80d3e0357035980d800d8f036281b348c2221983ca1056842f1226380adc0741423c815248c081ce762e4217f0163e859672f505e245ef018540be006160757214940e90c2941d2f0651433001990187c062003a5317a51b2e86cc4336019b81acc06c006c781ac40bbc8b9f42cb45a082f122f5d0c2a0616075721d218bbe046102d40229c234c19490de286f246e701ba01cde073c032ca2ad9e294198417ee739e13cc0a8f28653ab50ebd3650080104617e5b0ea603b703e3c0fac07d15aab115643c04178917ae858402fe0b1f8328a17850bc08cb7033106589abc8d649bc6c8ec8328c1001126e846d0237012503aec13e50e0a870646e701ba07f328e1702ad3138857f0b1f86cba36790cd806720338b52f820021064105e140e1b5e0c4f50e5a1b890cdc06c54a170b16163f040145e321330099a099e03c6a1e2909180563053725d3827cc15a10bc4c4c322c1a2b78189eb4381ceea8be17394866c030b035981b7e218e45fb817f22b9515c00bc0a33c06c7a1b210d92866c03370337c0dc206d20370455f869b81b140daa22b3050b0621858fa2d58322515b00bc286c9617736b282f121945172e05cc0ac4a19b01acc0dbf0647219190c580b56033145418328ad9f1191c8c5703160e0c832c410050ad08bc6457782bd815ee057c02be83a980edc0791224b11265145e0518028c815c00ada0ade03d923d590f408a8f02e0c5388e73a17f858fc17890bc0a33c0364a2f5d19be05fe313d064322578f6c80fa2c4f545bb912a924ba888f227890fd909348936437ca1be90df888e7047f837380dd006ec03dd21c140e320721073381c800e4c0e7609a9c518826011310254c17890ca484612200019650cb40ab6063302bb90c9c85b242db017280b488512027ca267c89f00bbf627e913102b1296ae433602f1c1a7c0db7898b0d16466f81a800dba0615898b06c8433701856263c16a88954c4ef21fb21bd51b9d12a60ca486f9437d21bf11b9c06e8037601bd40e0a071903908399c0e400726073b01269126c93530473823fc0f7484612200019650cb40ab6063302bb90c9c85b242db017280b4885e1428901b210c2a04f943370267c1a7e06dc062f052582e7096e820022e5815fc05e146c7a1b210d92866c03370337c19ae0d77035f01ad00b5205ad458fa2c990830084f103d047d049b237b90dd40de66a8744a81f4d06f9893708a703292f8650b50444c4378a1bc97b64862406e701ba01cde0e3e892b049c5073c46b82a48170889268b4e0fa3065945d30599a23d2182088fe065243e8a629d1b2e866c06c79102d0df286fa437e237380dd006ec073381c981cec44002fb5150146872337c0d9a18a70fa3444907d3311b12a0296a3468721a2129fa061e066f819c81eac86cd06e3c44ea22cc467824e21be40e4a3dbc096106526205a1be50df486fc46e701ba00dd807210393039d88800065946333f3586c7a1b292aaa066c033803d591b2e06e1036d0313d0c3c328f03d9211840b503f147f8d39e72171015a10ca286526205a1be50df486fc46e701ba00dd806f5039081c981cec049a449b2cc88090608ff03e0a1ee914ec0c2e221021980157c06594633016c90b940bbf43320313d1b5e86da4336019c02b1286ac31a9056842f1219450cb09b920370a1b890cd8066e06d781a880d8a0c4f430a82f5d0bfa0bf70533a7b580abc15e1177f065261fb21bd50dec8dce037401c941cde072221ff01965175c063e16dd049c4633016c90b9405d205dfa12c10ba8f6f22130127208028bc6420b21630117c09171c4ba5dd00c08f4ce0a921b24030c030b874340bc6479b283dd365886f5437b237b91b9c06e8037501be40e1c0e6f070b81cf01bcc13530613818548790866c06d78313d0c3c150a079ba11846a86125b4234218121dac12710bc48bc64328a19491b2e06e105eba19610bf0066002f6219650c6805f5055b032fd0a1084b902283d3383c001de9875c06181ded064121bb270482a4090106a8419051c9f2f1a90c22181b439421ca50e548dce037401ba80e400e66038481c780b284394445f0118008c208cf093f027f89904127108d0977478f70400449ba15a108d8046d0237023780e800ebf076b01db80ee8080f025090dc80eba85be0493a1251087c053a029f014f00ec48ece43b429559b9f4606d30348728466b2ef3830c03b1d185c05684329218980c860549107bb0bfc74341b2c476721d890dea86f646f7237bd0df0853d06e701ba00dd40dd6037601be40e1c0e6f070b837981c6c0730073704d4c8624c33d1307219800cb28ab6063302bb90c9c855c0637831fc0c820615061321da1186c0532489a432c8328a1638184e06152196219b00cec0d2e069b01b848638045a027e019610ed096dc0d9d8765869f036bc1b6e0c4f462f018782a140523429121d95133e055102308496d15dc8a1f0a0d05e24328a365c1b3e06e105eba196173ea04e6031c86008328a178143308daf4336019d81a5c0d36035081b1008b404fc02eb25b700ccc066203b2a14c836761da211fe06360c6f334185bbb9f98340a1a0d0cd80cdf06cb81b840db2f11a093a942e0c329f1b5076a1b49187cf6fe19be0c5703700c8e849ba19450a98054d03b5024fc094606561a69879ea16d150182b4214600a323cda172e05cc032c21584254c34390d108cdf033901b341b8eff160b86637a0ad087580773842b11b1e86c946cb219b019be0672066b81a900d5a3565465b05e24342a34390cd80cdf215ea1b3409c8493e0ad08d2603550ff0c27ac2dd8c6f4d54452262a2a087421bc51bcc8dce037501be41bdc22d70200a15a146d82a60024d224d91eec87c2453b10a800f42981b088589f784f3424382d308b85f39415a113fe423f03d0b09f10a7a0f76614a108f43ec4d544114e29130874216a00de286f246f32379d634a0dce037401ba81bac0708038801cb81cde0e170713837b81c6e1353212fa36ca10aa16940b4c31a503ec25b516aa208a7148981bc50de48de646f3a37380dd006ea06eb01c200e20072e07378385c1c4e0dee071b84d4c8486c25f211d8f768200a2f190ca48aaf05772e7b5136e04dc020b217b10b1a4248610e811f00a3a052a44972319c192e0648042f819650cd0303e093884b05fc3a15980c386e1e54c0236c03e1308207bb4d5082da885a61170c20b824e22798842407c2610aa16940b4c31a503ec25b51114e06f143792379d1b9c06e806eb01c200e200e6f070b838dc0a381353210e812c10ac80489057722ad9142419490ab40aee42b18159413fc0659430e14a99170816a88416e8b20a58420a42d310598796422e103c0af698d86505b00fb085a802b43074d7964c07820f703d5d815604d002a90fce880aa96a407b3212c408ea1019605da1bc52b208dce066ba44f50cd804e2069304f584ff8229c82c08976024e243a1634a06f143792379d09608dce0374037580ab40708073781bf80e060e17039e038dc26a7065a0ad086515ef522af9fd4c43a10de286f246f32379d1b9c06e80375037580df20700038201c200e1c0e6f039f01bf80e060e17039e037b81c6e135320d4013f883660aee42ae03d5d0ad085521fcabdea82b9010050f028f575f9d03d992d4840624513a217c0b86126a09388652445381e05832c8572055b015680cb284b0423001764362841980ecfa1890eae418880c7aeb260ad08651432922bb973da855c04cf9060413fc0f664507a27180c3804f54a61819651a4c85714330019b0154e5b1e0802849c432921598159c04b0432ca2e980c380cbf425d218c9cd5415d815cc05740547015100a92416520b401e05169c3f891ab2a7745e2fc16980f02bde06acb3cb25f85816940b4c413f814f093742b4212a508ea0aa620a6102ed134c09a70a44827b928c08d264693a2af80cd8066e0ae2819d40d14bbd20ad086514ac8210e819ae8cde43360337c0ce80689035503718089d0466126e85684328a1f611eec87c243e8901e0815689ff0453904412b20843a080ca335d0cda8cde4378a19b00cdc0cdf06e7019d00d1206aa067701a301b8c07080227027f90a123ace208b012a508ea0aa604b7215c5173cfb860ad0865142af100350ae285d578c1093742b430361096204a942af012148208046a445785a918076ff960ad086f14379237380dd007080394039bc1c2e09fe4284903a013de8d26434a21a558076866c066f819c00cec06a106ab81a10116c8571449321395269c15a1178c865244cf82698134e05084a44830dc0c38146042f621965154e05f803301ce7849ba12710ad08bc643292fefc815e86f146e701be40e1007280737812c113fc89760254a11d4154c40bb44cf81421186e061c02f6219650c4605d9031ea0e682b4227bd1a4e8694434aa19b819be0670069f8355c0d0825580a41049c423528e9c08c045ca09fc870846e701bc480cd01600fb08f7643e121f4481180f5742680fce880aa8f66423a902452b209019466ba1bc50cd80dce06930fe6509c4a2ce080089ef5f99a349980c21a5613fe08a71fdf8283d0c38049c432924065634a06f142582373812ec04600387039bc80e0065947b32189028b41a151a1c866c066f8349819bc17c74ac83192849ba15a1138c3f07455302a9c0952a1fd4687219b019be0d26066f056404f750168513c19b00ce00897066b81a10103c8486124d0516431184f2824e212a8802700be0800856842a9013407e7440451ff42fccd1a4c8d27601da19b00cdc0676033a8495845b4564108740cd7466f219b019be0674034c834bc089a52d2126e8d26434aa19b00ce00685068b81a100952c00d424282edc24ac1f611eec87c243e882298804ebf3a1ff50f5785e3219491ecc96a4189ea1bc50de48dce037401c380e500e6f039e014590c46062402f6219650c640ba65c170401600701f617ffa3d5e0abcf7aa08a5002a0ad0855e024284c085e321f610ba208d7437921ba00dfc0703070b812e92952848002fb04e087bb21f09114c3f3a07b325a90627a86f14379237380dd00704038701c0c7e68851644df2188c103e13ca08a4128711af09ee44f7a13418be427184f741005178c84150266026781d7e0f1f03c903cbc0f343f8242e1815a17f841de6080085684328a27b913de84954340a19b019ae0d170370819610ac20571426026144d20416a0a314169873ea5a8e0a0415c6131cfcda0b783fa07f75049c470b2bbdd1b9c046030ff3fa802002fecc2b2017c744f721344d26415a10ca28cd7466f219b019be06aa06e3015c50ac00c2f0cb105e24281013d52f8e84e40338a19c81b3c493e1a4c86954336019c019ae068503423545824e21be49aac1a700d42d58e0d548d5646aba19b00cdc0cdf066b834b80d38069a069f81a51fb642d387e78e72e09388652437c839bc41e012c20ad0bf6044c7015b815be150143bca1a151a1c8d0f42a4819b019be0670069301a641a7c0cde034e81a607e72bf5a42002134009ea98af04f7a20790830082f1f702140d146e89c609fb05685f9b01de50a923f58429e83c5d0c6cfd5a7e72bf3c1e4f08ff049b25fd852b410010ad086514268015480ae286aa46ab2355d0cd8066e066f8335c1a7e06dc034a027bd315e081e420c01495196c061618bd0b4e0adf35659f93056883c42c521169c3c9e7e163c9e0ba016ca08c2289e0ad084d002a9027bd1a4c94b81a4f049c445388e9d0de2928746e7012a889ec1574138c53220b50f2f2126e8651454b02a5c0a98054d049f8128c0cac50ca0ad094b3453f0dad11b3c94822b213dc30b4506f149333f0285a70307c0f3c07a503c301e8dca442d38087cd89a1f6c8b4e57cb056844e301574a304a44c20328bc64378a37990de88dce037501bb01cde0735359b05486d2f0c1f079fa15207dde393e0f5505c0308305be077fa170d07bc17006d2e06180fa5040155590e759126c849a437ca245c1b9c04164382810844fbc2af832c41340290412710b5010e85ed9212a8114cf7560b543dfb1f65a7c491d3e0ed6078f01f202a028d0e4a7ea337c0d9a18a71f2d3ec943e420469f6323c78f894a2a0200c12710ad086525f4fa182030d88a9e054f83b581f2c8c1f0c53a18300c1c0f3e46cba1b350d9c866c066f819c046b40d3e0355036dc1b8c069e03dc215487cfc0568449b2126911ce048c07bfa29d87bd48c2f4a3d15be1e198fa6d1d3e7c4a0802849c42b4219490b503e46454f02a7c1dac3ddb5ab283cf93036235a03dc2f9f8126c849a447f0245c0918041647bfa1b997bd48dce02ae81bc47c321ec20ad086f546f7237380dd4071606f30b1607c320f7f43d821575ef54f76c7b9cf71a75b28b7702b42f94c0f983a1a03d12d59519ae866d466f219c50cd8066e066f819c80d540d8f06d781b141a1c0dc606cf0313d651e20a047b3a29dc36761f0e0938865242d40f9190a9c055003d4a229c11ae86f243740385c184e283e20329c4a3659049c432922e38171e05c802e481e110fb4be1803ee215245b9407c55f1201eb9114e05a87c653e0d08030401446ba1bc50de48de646e701ba00dd406e6071f037b80b32849a42c298aa8adf0f0cc6aca07a442b42f7ec7be2981b02ae81ed5463205a828c3040142a4818600f5cbde203d22f7ec30363e0946e701b9850be8e0f46eb037bdefa42f190dea07050c10a24d950be8634047f0373d0bd8bcc50374031fc0e4c2dba08028728472ba37380dd806f506eb824d9093488fe31552dca03e2af7a80f7aa35e447f844c4c0dc613c2b4424dd0ad0865144bf81584177e85cd0cb135655ee1033790ce2a171066f819c9e244127112ac3dc61dfd38d908010f2702a4bdce846ba37990dd40dee049b21269122ee6da0fa2047d049b237b90dd40de60b6a2f699e9cc1d580ee207da7b7d12ef1c7f0568429e829dd7fa44664627c3e580fa2f6ee09142dbe41eebda603ec216a00fb085491ed90f6ad08a2235e093886f146f3237380dd406f906f715bf8200af304093486f54acd0dee82cabda082f12194517ae9ce755f38d9783c0a1f441e4e07711ea1af5f008028bc65ec10152436481b2c437aa37380dcc0ddf073781059122e08be0219218100bd8bd3342f682f9c08fa3d234d9f8cd04eb4c10050b1804164373237380dea826209388bc6447f0f5a1162e05490d9206cb10bd886f5437b237b91b9c06e8037501be40ddc0de61ea42f51ca1cc152409389b240d9621bd50dec8dee46e701ba00dd406f90392839bc0e7c06ee037f037987a8e04b0444f8235d178c889f023422cfc7a9005ec463f8f33c2fae8b6e45af84ba9e9f0bc682300186008d084501eaf3d3c437401be80f428a8f73ad05f502fa0423837b06cb1151e1e860ee207d1079381d581f2c20f70f030401424e218980dcc06f9038001c741c7e0732020b212c10b28058c045f02ebc52326c520802849c4255011f479e43d0b020b21090122e058c045f024bd0dea8dee46e701ba8712e8de602710f4382ee83d5e0800b06f0adf1465837321ba51b9c06ea037881bd41c2c07090d96215d00a8c054307bb21f0979f6845279410bc64234211842d4889fe04e30f2f81eaebcbf62710401440f820b8161c089f1e7121bb50ddc8dce037401c200dec1b2c42a18f36d29121f0a0800bcc00211a3d5d133e306f0adf214b82ba015181eecbcbe07aba1374798097994377227f90dd006f26a87065242ba815c8156e0468446ba1965167e05a0032106698200a2f190b180b1724f5091772e90450635105f6141f306f026804f584fba1c151c1c8e0f46e701ba81bac06f906f3037bc82b4f0c516ec05be02de0f14d08c83bbf03ed0f19d0b2a0f2702a401d581f2c3c9f03b881f44727c06181eaf049c45e3218480c22077103e8817b1307207284394a1ca91b9c06e8037501bc41c2c07310390039981bec0709038f016500c300f575e3ca19b01b5e0c4f4617018542a140f664b520d50c08d084b045d7a91f849ba12710d0a0d2e069b01b84095284fc04bb012c108a4177442ad0d50c115e5c4a093888d754511699879381d581f2c07d842a401f440ee2da5e154e196219ae866d466f219b00cdc0cdf0355036bc0d8a0d0e06e308280627cf1143d0c19490cb28c6660710cd7466f219c50cd80cdf0339036bc1b8c0d9e1cfa8c4f82b42e5a114fc396a5c99a19b019be067143550363c1b5e0d0e0363037180ce40c4f46cf0e7d505041aa92aa61ab20ca2ae231e06ae79c185c05e142f02173874060c4f430c086600c2a06640a85019612bc28dc644bb0337c19bc06cd1c9a21f680ee20756024e21f441eae8f2707cb03d992e32190502582d509aa1cefc12aaa05e142f0256f877e83bf51dfb21dc40eac07d1079381f681f2c07d842a40a44c303635511515062381ecc9ed772653bcb0f431580437d297f11d40b42d7728ed9277c20f57479381dc5df545de11c84eb6477b4ef950f223be61d6c87809df087d19de4a1d14779887565cfb8ee5477283b795db2019b01b2eb55e178c84694378a37991b9c06ea071f81ca01c1c181b04fb25ca10c0a0c0e0b453ad90e8539334acdbba39d8c0ec8c7710bb8d42d50ee581f2c3ba444f301f69dddc24dd093a04b114a2372b9ddc8eebc627c36bd0db496ba4336019c00d94379c02f02d9ad0a74de3a0c283bab5c4f8de71b3bc17857224a51446e32337c19bc379c728f07a142b42e5a114fc396a43360337c0d540d8f06d7837180bc28c4f4f6ba09d9dca2e0454bfcb0145c3e05e142f02b42d688295570db30efe03c201e0976fe8548761905e25dbb8ede50cd80cd706cb81b8417aebb7c03bd2b8ad73581e067268bb6414bfa1a786c7836bddb8c279876b28efe43e621520114eedc2768a17860b5005e25aa1011a508c207b04b6a2ed90189ebb45061f8d4c02f0c10011b5e86d94b49a19b019be0402043b0365c0d6810f76f1b3b4202f0a178176163b4546d7a1b650cd80cdf066b81a146f1c8683029d0ed210f08b9140fb53b285c8a0ec303c141945189e865c761105e246c7a1b250d94866c066f819c019ae0d97035a01b6817ae8c4f42fe030fc765687dc43daaa194114e05a802308d508234cec990a903b271d8607d894bf859283c123bdd0a90eb2a080085e24264813281e3c0f2e03bc21e515166078654333b0c82002178909203ad94264813281e3c0f2e03ca2eb70556aec0a320aec0e6a8443a243900b970627a83b50ca28ca6033207c002f041709ceb415a10f0c84f5429e829dc1e2c878c455781949114e3ae7087421bc50de48de746e701ba01bac070807378385c1c6e09fe09a98283d15dc861c548f056302e108de426a60aee438ca38d91b9c06ea037301be5908c14e8151e04f50f0d05c17559040145e321330099c079543c421e29114e0461177b8a0e82002109445b41f710f6ab542474f049c4329215c80ab40ab60258219650bb219a6080286e603870105913ac28ba1c2c8e1746e701ba00e5007060c0d89f78200a127108e00471077321d910ecca3a74e25092e8200a1271752a3a87420902098095c095e1d5003a3d5c56b9ac0ead100d4378a37990de88dce037501bb00e500e6f039a8606d07dc100509388827020a011c008e204ac0256815240932b9f307632b8ad73581dc674f63a6b43cc01f580f5c87dc42a48229c74e207a443ed2e6b1715c1e400f9207cc43d4a152474e40f3e5715ae6b07cb4229c6a8405a811af07b8447f824d92fece4ea08028bc65d2ea2bd80af80fa647ab2229c0b5008d7437921ba01c7c0c270b35040145e32e8f5099804cd026701e550f108549024e2229c748084f94382a1c191c1c8e0f46e701ba00dd40dd6037c8385c1bcc0def0b9921415093484c13e390f0e5715ae6b0793c16a874663a394547ba1a9d1b81525d14cb8ad0a9239ac1025205d82a4815a1745489e6029e8e8ac1eaea0f40fb11dd13c173a1a0200a12711e6c87a242d404065634a105d0379237990dd006ea037f037b85c44a9ce0802849c4c1c8e7cc41ee9a05024d224d9303688fe0395210590dd40488304905e242f802f782924100108ca88ce4212845c851b17f4853b0a3786d7a1b690cd80670438305e2435e81b440c328bde05ef8b5e85cb0e79c2f0c55f452fee7c60bc4a1780ca306f55aa02ab485bb8e73443aae72a3036623a0ca48505428422bb913fc861c2e4105e24328a363d0d94866c03380365c0dc206da10bc0c4f82f0a5ae81b1e8c4f43360365c0dc2d0fa556c2ab4024d224d90802849c42450245c2c106c56172c16ba433109e6735d05e242f021785172e05cc1a19256250cd80d660368836bc189e861950e5a2f1c17be06e2458fa19b80d62aa1a0802849c446ba41740de2841646e7023dcc3fcd0b116ee38116acb328f189f042109c10568456f854050d0a8d0e4344219b019be067206930363c1b5e0cde03668371c41ee86080627a53d00c3c328f1cc801e8972f29e1c0fb1049c42d50e5f01e6c8f3742d40229c634a313d4379237990dd006ea037f037b85c4404b042a48aa090984126a72ec20f41eaf250b0bbd05e244f7a7dcca9d47871071c7394a59c12298d3c24dd0ad086514254a15780ae28aa7032c2e24cb7b433780d9ae59a19ae0d970a59b933849ba15a114fc14b34306830581b2e86cc4366a36790cd8066e066f819c80d020d26035281aa80d80068c0348836f80dca0d0e06e3019c40ae284a94ac824f182df38949c9a23d5d0fb4077103e883c9c1f2c075602a4017002c1018410c44285f824e219490a9c0a9f03d4a87e03dc41e852b20d0b2126e86515c908e44d0c10151046d7a8bac0cd806e1032c2188072448bb6030c0d510b7a4def9bc6c16f87128389f0a7e854410bc08daf436ca8bac0cd80cdf066b81a0c52fed1067178e432721a0b9f42f021b050cdc1b223adc5626126e85684328a18582a14378d5c7fa2afc0ac0065846e3a19c80d10db620bc4b8d81c7a8178146780d8f4aaaa2f5d0cd8271271c938f10a7e8313d71265b9a080085e25c722e24d0d0c8d0e43370337c19dc0d37036682f5d17ece36a080085e24328a196139ce86e245fb019b819dc0d3702872109422d424dd0bc48651424e8e3190cd80d8f06d7817812a20897e02ea8196139ce86e245fb019b81a6e143a0bc4865146cb81b840dc8158905eba19610bc0a32f2aab05e24328a16f0176c372b1c56018580c3016f6595e219b01b2e06e1037202f5d465e19620ad08abf02b0057842b8a866c2ded06514342a1a210cd8067206d78371dc4c419451b1e86ca4336019c00dc206da1c2106588200a1b981bbe62e27122d646126e85d56db118a74a41a97f849ba15a10ca28b9e4213040042f1213240994099604cb81d14706a387a42b4214e80a84054503c623c5931408aa6314506515c39a3298185e0f0f4af288c483ca419450cb086601c28015a170d28a2f028c01e25707e3c3e70ae0f0f5c2f8e1480c30078943ca2a44c54543551311d05684328a19840cca06200298815c5708e1e26320a3854431038539c290e0f83c4c15a10ac0285e0ad08ade02b5014f80a780f1643c62dbe02c381e260f18855202b1813a86dec3c5a0ad08a2f03100c4f8c8285ffd0e0a8e0e5186a37380dd40ae70737838d9bea41820705829140f2905684328a32980cc20c4f428c06199c153818897904f98328ae065194c062003c4aa198303687284395237380dd4071906fb01ce426a637d4030c0f0f8ae5065182b42313d145e051802a4018440c24dfde126e85e24328a335d0cda8cde4336019b819be0d6606c781b440d620d0e06e3017850bc0865c032c21754095285ce030ca2f1c17be2a86163f0bc6426401d140ec00f1e03c883cb80f128f0f42f62d508320a07284394a1ca91cae8dce037401ba80dd807190390039980e3c073906eb84d4c6f7e079442ca030b86fa8866c06c78df102f0412710ca28652434281a840dc20658433001965156c0aee42b30158c0960878c425898a0824e2175008c235431b3e84688453925d82b422f19189e8daf436ca1b692d74866c066f819c019ae06b40365017816ee4378e453f0de456f38861103090de8052fe84c803a281d801e3c079107970de483ca410010bc4857802bc8b1f83ed02f190c22061203b881f441e4e0f9603ab01f61522617b20f0c0f3f14bf87a18f6ba21082b42db5d0a740ade02b5015b014fc0540029f014f06e3405e142f02dd710c100c4f46d7a1b650cd80cdf035801ad06ec607da02e001e856e8eddc60b9a5a96178c861103090dcb81eec8f2707cb01d580bd886361489860690fb0865a2d4b040042f1216496b6c374c4204017a058b4dd600f0c0f3f1ba607a19baa213200f24374c1e4f375043a283a9c6e981d5a6e968f1e03e403e596e4cdd0208c8372e1ba38dd0db9fc1d801dbc22805ac88771879701f500fb4b73a6e7705c00b0409c10473c94266b228a9245d615b44c3f054e4189e866c033a01a641acc17715adb08cb1ac8c2bbc0f2237290fa30937424eaad19ac88313d45d68a92080085e25b8e0879448ea22a44204017980bd0246e4901060a030635bf82f12363d0d9286ca43360337c0ce00d3606cb81ad00da006da0627a18200bdc370845e78d6d8308410010bc4b6eb426401328132c074503b003c780f220f2e03c321e311e2c8a1703c4a158c09d406525a2821c151c1c8dce037501c581cde0e3609a98a7b9a3b417896b220bd742fc01f441e4e0f9603b881f680eac23b147bb21f090c822a421a2821f61689286602bcb2ad1095335601b3401f400fa20f27079303e580ee207da03ab0dad00f428548024e215a10b80369f52020da5c0c10181b5b4b21f61189e8728439522ebc0c300a2f06e701ba81eae96a40378837d8bbe4d9ed6d528cf20ca28d8f4364a19b019be06e10370019610cc4191a0ad085191b3da556c1b2e86cd43360337c0d020d0e685d05480c1c862203082285f07aba18600fb085a852cb049c42b4218200c22181b4627a1ca10e52872a4517814601b9c06e8037503d992d480f57437881c801ccc0df6038f0d50c08d08594148f84b08867864682b4227980a3214b36859366f43c801f241e7c87a943d82152008c25d6e1e4e07d11b35a15203d0c1e850fb0a3121eaf04005b1da1a150d0c8d0e4336019b819be06810357035981b1e2ae7067f81a880d620cde024b212556b6c05e142f02d9306b220b2642c92107810ae207a080085e24328a1328132e04050204017980bd00b1602c822d5c0b0895e14333019880a62243e080085e25abc8d6d86b7a84c80265026580e8a0760078f01e441e5c04050204017980bd035f25b02ad8986c481e1a0ad085196ac305481b0fad8806b2ad0ba6b281a060b24859043040d840685c8496424aa363d08ea0483033603c591a6c06a11ae8b5d28340a1a090d06866c03370337c1abc06c902f0a56d00b9c1612126e84a95573a12f40cd804954358056250d048683458b019b819be059046af01b240bc295b402e6858482f0273711b1e86c94241819b019be0d36035081ac00d06049654e8a1820183e07865433024dd6ba235d40254a62806b94a98204bb81e310e2c8a1e06e70d1083c4c11d41e2c85c0473d0dcf4374038b86b948475078b217011bfc24dd095298a014c1025dc0f188a1e03c4a19040ac604ea0a730568428d24b682f12d6c86b2205e045932164917bed68e080085e242bc015e42c8415a10bc486515ac882c990b248c4f428c02f7c6b4605e15a17216580cb818d00d05040046c7a1b210d92a9e80336019b819be0cd706af01a0c092ca96a020f058486c7a19b00d602c5a6b1e860c0305240382f121945164c859242fe0d60d0cc80621436a219b00d020d8f685d040042f12178146781cdc46c7a2f5d10ae066c02c09497835a21ad519be0670036481a11aabc1005463217ff4382a37380dcc125e020b2117813ac04684bba049d90a0844f63c38d58a09c427da146c14c2169c0c1f685b0daf436ca1b690cd80cdf033801a140d0606ca1a1705e094bfb42e860f87871588427d9551827de52241b9a1b1ea9e843360335cac841a650d34866c03370335c0d0a06820ac821e7824eab18823097748378a5d0d1b9c072830370400426aa6404edcc1001126e85e2440b8110408840bd7508e846582f123e9c215894af17af0d2606b32b0e8ac82aef83389e1c82b42263c2fe6b42c4eb206aa8bf9ad0b10d549a063c390b4e0f95181b43e521ca10e52872a472ba2d380b7c0dce037401ba80dd80705071301c641cee0e2e06fb01ce41bae13531a8383dbd28648568428d34888200a12710ca4b4ed027ca1364135c041643d42309c0c300f975a79a15c80aca0564032ca12c118ce0ba6197f06524577215640cb28c7e048f85398200a15a109c404ec027c013a8082c8f5f4417028bc223c05e24a19210f469b28aaf03d42185824aab44617af06524577215940a6a06594633852982b422f1968ba07ca45a70d2a909c404ec0276813a81ebe8a2f1a5a0d2c00efc898e1a37a1c151c1e8dce06eb01ca00e6c05ec42f68d1510cd806aa0bf9a14f8695a3dbe08028bc64737a57bc39cc4d4c0b86147f68a31353031a81904326c15a1178c865244fb21c150e0c8e0e4707a37380dd006ea06eb01b980e2c072807378389c1c6c0def0a192263c0a34348c49a98d1d918fc0640032ca17b161ead1ea1edeb48803bf2170d530415a10b7c043d029f05fcd0d548d574356219b019be0670066b81a0c19eca7aa0ab204da0294a14d8577419494a5a8c67032ca159415dc852614df056844fba5ee013ecb45007afa138809d804ed07b7a28bc24fc053e0bf9a1ea10d54866c030b34548200a2f190df28df646e701ba80e0a06e90395265382f12365c2870447e3602a982178c89f744fb2552d09b404ed24f32a5f286507055296a373987ac441d0cd80459033c24e3838297b882b42d0b90a788a920ca2a305117c219610c2a0c3e57e70d8f4365219b00ce006da117c0c4f82f1287540bc0a2af2b1323a4126f09e6049ba19455c568b761a0f212a00a94078e03e6819500cac2e1156a9214e969ec15a15d24341142e201f382158acec4aada15240a7a0a7703de263783e2412710ca4b0fe19e3a2e380b9033cf03c221524126e856859f601ef50a7a31460aad8c5100952b1e719fe22ddc3ed41001126eb1c005dfa25fc0baa31841307227bd13dc9f6e4dd322698139c0cdf066f081e828f0cf880f8a848c031b023fc16cc8722437401bd824cc24dd0ad08a770aad8c63c628804a942af0c79c67a89f6e589a01398630827ba0bc498f304f7a27b909cc837e126e8568453f056bc2ab631440254ac79d8eac15a162f23210429d029f80a7a0a77198f216546696075e03c003bf80e84077d43be219040c6c0937424e2cd886724339f46e701b980df207280737812c126a609760327212a50e6894fd037403bd91c4e0aaf18018a578200a17681c4c072107278399c0c9c8575066b0295d66c08ba7021105b48200a2f190ab0337846e7038981cce0a5743272327915ce0cd609a9a17d40c3016ed0c0d01ce50bd88ef6437501810136e06e9029ca247c20b410050ca486e60392839bc26a6064e439a21ba01c4e071c03910295d0c300ef644db81370082c8b0f02c60247c669416d2090404810200a127159048dce073381939193c8ae709a9aae600e708739425821ba00dd4091e05d781c040dd204c4423104169990334882e90a2d42dd4cce43ad2876903a701f0411fe0636049b21bd50dec8dce037401c4060ec8e272fcd2eed19918b06009183332423e8be7d7fb4194931b28498463301bd50df09b0146e701bb00c940710038b039bc1cdc2a47370118de1d9f048c032085b9824e2b18c329424dd09388652595d227fc60de14fd0254a25d865c6b311454f02a7d6dacbbb40802849c597fa105008e004710239010400ed28ecf424c21bd9360286e803818389c2106890e0938ac18197683db91eee848c03208be44096088a6023e8174431b284984dd8231980dea85725f2932eb0c6f07c38c6f023fc0c6c32e60ec7b0768453015600ba25b8a0ebc0780077f01d080f04877d43be219040c6c32d842e8b0c6824e2cb2c193c864e55cc015d426a684b04737a229809020dce037e84ba824e2399d0e688dce037401be40dfc04b0445332578378a37991b9c06ea073781cd4be8c5bd02a1a5bda126e86515939812a50d0a8686468721a210cd8066e066f819c81a4c0d8f0368836bc0d8a06cd06e38313d0c3c0c2719478ca740f028b77128582efd0cb85bda0802849c59450c178651a8445022301d251d5e874e474b2158c474eaee00a2d05e24ac70651824e2bf3d0954c87e09388651432922a78153e055007bfaca00177e8664344b05e24328a19700cb086194310017c00f6084f6562c213881c5e98920a29049c4329225d864ac2fcc182f0c9ad5ddac87e0f00074203c121df50ef88ef6455781e0516ee0641031b0bc0c5e1408a7191ca36bd2de8866c032d0365d920c1204a574c8b40ebc0780077f01d080f04877d43be23bd9114e06410557818d85e062f0a191ca36bd0cd80d970ac4a1968303405e245e32309c0c28050845eba13718c9c313d0c3c0c27178ba283d090205d104ff212e9474e86fe437406f2982f0bbb409388652590fa2a78153e07cc47bfab1610b5007165775a37388314b06064360f4e4c6f0f4f990c8be3c3e1c16a0634a10e8482e8379935e406ea07b7237b953041001126e85e24aad8c63c628804a958f38c75463d69ed705dfa25fc374c8cdf066f01a500d6806cd04f7a27b937508bff04e70139009cc081e441f02698209e0f7643c0a1d580ee20f9603e121519779498390baa0bbf42d531c082b4217890ca2b1e10dcb232998ccc1789178e1f7843360c6d50ad08bb60f6b898390ac231b3061f0c4f8200224dd0bc485bc18e002efd0baa04bd04bf89839630831670dd3227bd13dc8926466f8107419bc067e03669ca482b421789176c1ed7130725bd00ac20c4f58c207ce90be027be177e8c2e2b1305e246d7a1b653778866c066f830f80dc80694066722ff84f741374211c1005202212720df2b1a146e701141466c10050df28df646e701ba80de206e918be88d682b0817540c2a0bd74ded053986cbc17e02f6427b9134e09a62913065158378549513de866c0269036bc3ef00c4f430c030bd8bfc34990d28866c066f8b90106f4739d0cca6e66117c105a1edc84d2026894898200a2f19082a04cc04cf01d180ec2079018a8214e862d207884ad78c5180ef285461e2f09ff18a8b13a82b421a050d0486834342219b00cdc0cdf03380335c1b2e0d1e03530355c0db21ba6034a815c5189e89ef4c2885f2c84a412418a4415a162780f17429e8c4e90920314603c4216a8430a860e09a0306f13df06854344219b00ce40daf06e38ba90627c118423541478626e077942df0f278229050582480c4810914c4a2126e9f6e45cb813983ef08bbf44f7219b00d288685066f8b900254c127111fe1d8e46e701be4096085580bfb8528988e2156008f818b70a513119047f818d8c14c24dd093885684329231bc0c82063e03c6a29dc28ce8dce037c839bc0960865944bb019680952a60e434323439157c066e066f833fc0d44069d3cad093742b42127409622edf429d029f80a7a0a7761df0bc6432921ca01cde05ec46370659824e2194960ceb06f1871a2e380b90078443dea18d811fe2d6c16cd30e143b0afa3824e2c36d09580ecf43b4a63783af4c35461aeb07e586b07b883be218d9869c1f2460fc1e0209388652586521538153e0efe43dc223fc2fee14aa60fc074203be21df561348482020021005093886411854237381cce064e464f22b9c0aea135355cc05bb40e7284b04c48a1ba809c406e9027b2105909a2042404ef020791dee957019af04004200a1b985134841642710109013bc04f6477ba13442a20881e4d030daf824e219490c822cbb46e701be40e4a0e6f039f0a26909609353027101590123c064e427b21cd1133e06e807138295d0ab2065942ec019a54a6c85a10b753068160c0bbb45fec0f6e447f8c1d91b9c75c60ca486e607378bdfd46a085590bc517d7869321a510cd80cdf06cb81b840db253d25feebe7e5fe8305e17d18c1500efa8f7f03a703db90c6cbe3a0802849c4238011c408e40ecf43af21d91155e06365ef3049c43292be8c6098854e054f02a7c58be3bfa0802849c45e32c0fd15ec075403dd21e010c6c08ff17bb21c8558581c8a5ff60742077b21df10c6c0aaf0320b037830e2f1a97850bc0c0802849c45e32c0611b9c0e26073381939193c8ae7066b04d4d51d216ed0c0d01ce5096098914375018100dd205ec426e02f9814ae85064241027f913bc105a0802849c437301be40e500e6f144d212c126a60564048f0c00c0c9c873443740389c14ae8482020b22178175e94da08028bc6426e026dc0bd884164246813c12994bfd95fee063606332f9b831b074c8320812317d14100509388bc6432922e380b900eb603bb01e600fac078443dea1f150f5c86360557823fc16cc8721439121c911b9c06e8037601b980e2c0728039a01c5414ae84dc04db817b1082c8640048b013c16c7c12710ca4afc842a702a78153e2c601dfd0401424e2beec5f488444022301d390e988749431b02abc0c822f03141f0401424e211c008e40ecf43b4a3b990ec886360557814a91c4c8e27438a237380dd006ea073781cd00e7a1353178d231f83274be8558741de62fae126a5e9aaf90431b031983ad287ba024e2190409182f9102582159028ce8dce0388014711424a3a5093cbde17c7463787bbc12711e9e8f6e4557823fc5efe8dce037a838980a54851d4388a1ba81bec1d5d0961049c437c81c400960851d0245062dc2954bdc431bc3d3a08028bc642be81ee911fe2d9e0c82049c4beb8bd751cce873546e701ba80df20710038b039bc1c6c04b049a98159009120aee429c22abc28e41271193c864e547482b9c0aea1353425825bb40e7284890375012610a708711047f851c8200a1271178c8780077b21df10efa87824557818d80c822f0317850bca11b9c0e67064f2193957300ae7066b04d4d096096ed0c0d01ce53122891e1482a1ba80c0804550374817b1082c84dc04ef2524824e21be40e200716073781cf80960935302b20a2d10e6886e8039e0a8040ca493530b8986598200a2f190c822f0302842283d09b809b71785027f95dfeaf0404ef127a838421c291b9c0dd6073381ce8be8c277d77fc38591c2e8dce03741c4c824e2a2691b9c0e6703272327949caab9821990e17437401bc8eb5c11384b7437392a7c1f611ecc87d102d401184dff41271095cb05209388652454f81f240f708f7f431b01904091808ff0a538498888806f18aad8bab119be0cde034001a0c1a3e0692034a01a801abe06b406bf81b340dba06e004f7a27b90800893742f1219450be00bd745ff07de10bfa04e404e7013980cd80c4f440f21a141adc1525036c220dc107c041d033701a281aec06d2175821970096c70da0ad0896e42ab0947c30cc355c0d8c06d906e30313d5c6a2ea443362e9782f1219451a4c1f7804f7a17c05d328ca603328199037b47cea0ca29f6b0cb12e9512858bbf849ba15a14a1a19460800893742b421789099204ca04cb83c780f2c0f2e0202810200bcc05e8027b234991a4e8694434b219b00cdc0cdf0339019d80d0a0d17035801b840cfa0d3f06af01b040db8067a036481b640d6c0c4f571b0b95c0ef08a7e02de016f85cc8849d577909374328a12a55c94ae40171781244177e865c032c219940c4008b60981093742b4212400a922e3d0254ab8e808f22e4a429e829dc1e2c98de0f190651572002efd0cb80b9f432c231780c300665029198f3849ba562512fe6e9a126e849d171ca2ddc79343c995c600584336105bd1e4d05684328a30bc0aa8156b0cb105ce5163093744672938d43d867e2080085e2570ca13240994078e03cb013d95884b63608ac83be1b1e0daf5aad06854687219b019be0daf0366ad5796740b84d0a74054916760b8456934b6c40b80b82a0ad08651432a019580efc8a7e5aa5061a197f2de35702217101e5e07ce03eaada59700a15280f9ab5160938856843292b4990a7a0a7716f922e3c0b9007bd43e2a1904091805b856f287258200ab7bd082ab7560938865256d722a78153e07b847bfab1610918071646e701bd4aa34b3b05bb22ddc16d7215a11e3e2dd60ef3056842a50b75877f415a10f9a0784453f2d26824e215a10ca4adc742e202e3c0b9007cd1693229dc0f8a864102460b5c02dc415a15b7e8f1f03c803cbc5a4c853d053bac1a824e215a10ca4ada542a502a78153e07ce1693229dc1efe848c162c250ec38b43b5c0eea22805a4d056856d2a3e3c0faa2d26453f014f414ee2c180f012d3856ca242b11b1e86c94365219b019be067006cb81a500d6806da0627a1f65164cad6b0b25056856a28b4990a7a0a775b0b064e457385398328a34990d28866c066f81b240bc2a4be0bc12d64436ca1b692d748cdf0338017280d6806ca02f021750582c8b2642c9215f80b102d6f0eb4a1904091805ba4a1d8725831b023fc0b6898f50e45040042f1243dd0bf8042c05eba17c827b41945189ead5946cba1b354678866c066f819901b1e0dc62bb905aa16092b5500bc2ad0b0bc10d8f4dcbad1982f125fcd0d548d574356219b019be067006cb86e880d2806da0fba8bd783e52b4f42fe686aa46aba19b019be0cd756210568429e829dc3fe43dbe4e3e43660ad0acec1696a1df914fc17f343552355d0cd80cdf066baaef82b42b49914fc053d03a101df10c6cb48e2ab605e1567805e082d50b45d1b1e86ca4336019c01b2e06e1036d01e050bc4ac055897056842f0a17810b942cf0429e829dc0ef8877d43c0a19045a120651432e2292849ba36bd0db2866c066f81a142b1286b40254a30b8164c897603c1215f859ea85580240822980b68a0f90975049c42582a3a4595a21f60b6906514f6b8983957ce56260ad087834856229f8aadc24dd0ad0849d049f8128009622bee429d029f80a7a0a7711400170058842c7703bea1df10ef20efe03c001e100e840401424e22f190c82063616568b2ed1b9c06f9038001c100e4a289a5641212c1103e0564048f02ebc0b7484c446070118c278c12711c4c0e6703272327915ce0575147485bb414ae84b044cf8624509c413da0802849c45e32120859048dce070b0399c0c9c8c9e4573815d419ac1353547485bb430340738439ca1ce9096086e8037503758123c1891438081ba40e140538430201059149c05ec44ef0217817cc09fe0262214180ba80ef64aaa85e08200a12710dcc06f903800a269082c84b04247021780ac85452093886525633a2e38171e05c803e2a1ef50c82048c02dc218d811fe07254f4d0b6682e622d6824e219490b542c5642a702a78153e0f7f43dc218d811fe052a4713237380e2c06410246053882f12b04958948d8f43652b0140cd8067006cb81b840db421a717af05e242f0a1781173c22924b732b0a1178eb0261a4c869443360337c0dc206c9036c89450627c100509388bc64266026780e8c079003c6a3c5d0c6c08ff052b238991c4e8dce037401be40decac4e57e68c3e0627a1b610db296ba43370337c0b9c05cc06af01a500d682c10582d078d4c6f0f1783e0a63783dd41f681f2cb04a0e9c98de0e990f764c6f07c2820021789164c859242c222ffc107c13da580a05e142f021731600c17890d928cdf035a227182002178945248daf436ca19b019be06b0034a01ad0164c859242f905be058b41789431c0bd74627a518c6cbc19452ab605e142f022e784420a60e43360199086d417890ca285e902f5018a00c52062a0657032bc0eb80eee077781e681f3e0faf07df01790179c0ca7032a8aaed570e2bc045bb0af21579205c21572078595e3056882b42af1514fcaf06578405c215d887859584017083c2cae5c5774853a15db17fe8258811914a3c15a157222b9903c2aaec509622ae44232016f94a3c1001126e85684254a1a151a1caac503360337c36f68681069301a940d540cde030c027bd13dc85714c2882ab9103c8a3f042b092682482ac08320a8e9849ba12745716056855c68ae3914fc2abf0f0b05d10b692b085581053a158417fe9568212400a922abf55810937424e2ac9d16ec2b6944bb01274561207854bff03ed93c388b77066ba19b50cd8066e03600363c0d441b2c555f81bd51b9c06f90258211f456581a4b44bf8bbf95b001e152b20843c021f0337919be0d0e158c108a849ba12710ad0849002a483ed93c388b7704370335d0cda8cde4336019b819be069903600363c0da20cff035101b141a1c0d2f0d962aafc121c108a437aa1be109620dce037601be40e2007160737839b809609353145a017580f8c8bbf42992299943d804b602e70157413ce14b40c3305ca05cfa18601ebc855a31ff0937558ba127456288cd74336a19b00cdc06c006c781ac40bc2aa8607db262f8dd8c12c54a3cac5119ae94210cdb1e1c1f6d04b04244849895858785834a01ad013de89ee4f1504008bff0170cd86410f87db41001126e856854c10ab9d0cd80cd7036a0abbd19be0d4e06ab81b240db2057142f02313d097a0621424aa1a110ce0069504f7a69144f7410010d060694024b2125513de89ee420e98ba849ba1a041b1e55360800aada466f833780d060694024b2125513dc84743175093742b42355c0d9206d902f0a313d096c1d530ae30464558d1ca90f0b049c42588173809608bbf424501598117e05d4098904b15125068543360349813de9cf513dd1b7a0f0b0568429e829dc31be1efa0f4aaa5203c2a2a3d55ac83dd3648606e54deaa2a0dea926605e321bd51bde86f84bfea37381bac06ec07378383c1cdc135304fba27d94398327e0ad090e854898a8a80de29743118c827dd13ec8dce07af21ed909c406e6132a81f190aba2a8c03df2154814ec05714a2405318200a51185e34170907bc526421d085a83d39040044278b168200210682c24127121d085a80378a379920ba0dce037501be41c7e0dee0258212692ade04c10b4704b0424d224d9091051b630368612030881ca10e548e5746e701ba80dd806f1037a81c080e0a0df606ebaa5e8dfa840190cd04008200a12710b84236c049b2126923f29808421081220085c177c09c3056854f5a14e80a78053e03e321ef939522a3144bb019055234159432cca9044c9e063602e00c9e95170bc6824e2606d0e5087294395237380dd006ea037881c641cce0e7e06fb01ce40960935353210937550b0a8a50eb4a44c545409f750e009f68f888e0e824e219490962063615000552d0e0a8e0e5296a37380dd40c7e037c839bc1c6c0659425824d4c0ab25702303687284394a1ca91cac8dce037401ba81bac0e670717037d80e72071209a9824dd43ac849c4258812c10b80a2d20bb019a609388652437321ba51bae8dce037501bb00e320e6706fb01ce41cae04b049a98606c0ac8064d4577231f80ab2196652fca786119ca4f649c70d8f4364a19b019be0cd7034281a0d0f3c72a4126ea99a54d78a6081f6ca9d0425e812100bc08d8f4364a19b019be06b0035a02c582c941001126e85684e6e2125512fc0681434121a0d0d08866c03370337c0ce00d36035801b500da40d57036481b640d6a057142f0a313d0b248b264310a2c590b2c042c030ca140450b424dd1f6ca97f421b0335d0cda866c033701a041acc06c006c781ac40bc285e0458b012f4317c0b1f424a22d5c5cfc24dd095286854343219b00cdc0d8f06d781b14515217820938865242e0019040c9c8c66032ca2eb80aca0aee4334a12e011ae85a008d1093744bf812f0e6e44f68200424dd093a04b102320a51d080085be14b301f750b9c05e146c7a1b25319a866c066f8335c0d0606b409ed01001092a8b26442b98ae82a4295885e32a44c303610194378a37991b9c06ea0737838380e6a135310c409f682e0060e45228056851cf06104311026340c4701ef90f8c87b6423a82a980a44855d0a5d8d3f9449218201f6c049c479381f440fb4075603b883e581e4c291603ec2a4840f4286180c0da18441eae87284394a1ca91cae8dce037401ba80dd806f10390039981bec071e06eb812c10b28046005d78a47c234415a114fca29a080286260228010592f4e858c02b302b3c0c4a1692522007a14c0da1ca11b9c06f121d10568453f097384b0815900ad7817002ab60f574453816a1467c2f190c4c0e16072f0399c51f4064e42ba85bb43122860451710bc643292189817ce0c660613218100c061891471721c610dd006ec039c039380cb285d80b750bc64329218980df286fa46fb21bf11b9c06e8037501bb01cbc0e67071701c441cec13530327218d817ce0c66028e030990cb2860402b28a6f9466237380de2235e093886e6037c81c400e2c07280737812c126a604600235237990dd40735145a01f094e7c28070627a18793a9430990bea0be60a110bae0cb3054451390568453f04f5869321a510cd80cdf036201b240db20bbf52858c4f846ba419d44ec97384b0815900aada8998200a235d11ac8450022e84168228841682b202478dc04993424e417384e960bbf535681759372ca80b0d892863429d02b980938856847db03c9c0fa207da03ab01dc41f2c0f2602a402a380a8807a147bb21f094b9c2584023a82a982b20155b139a01f6121d086f146e701be409608baf0230094d9090609264340a1a110cd8067006cb81a5429665c1e0a901e1a0a901e920a881f160ad0a720429e03ed942cc1005178c89f744fb21360135e51120b80281a07930a0a00fa20f9603ed03c9c0b54075603b8815a10bc4865143d0a58203110184111cf0623813ee8f7647b32267c08ea0aa602ae815c50d548d56435621ab50cd8066e0338019c80d880d3f036e01b681b2c052554158313d0bdc0cb618bd06201285857145dfc194516fc281d46c7a99c40cd815c50b730365c0dc215ff4cc3065145bf09c7132fc3c984b9c25840ac80556c4e980f2703e881f680eac077107cb05820311028075015066c3ef10fbf53f103f383f341001080285e245e321620162e058c02f6210590bda082e040f25224090c27ef0a5982f5d4e7c0c4f461f87de10cd80ce6033b201586cba1b310d9a866c03370337c0d02068e069301aa80d500dc6128409268200a24dd0ad0865153d4217384e968bbf4a59a18340ba80d97436621b350d9c866c03370337c0ce006810347034980d742727435101b140d70069e02b4812d012cc0aa602aa01759164e0926451b03dd91eaea5234331016610906063604170309c0a629b0d02bf09341082c84e20b5208675086484dc06efa93c85f7c1001080287d842d403f1d4eac94b34306830581b2e86cc4366a1b390cd8066e066f819c00d02068e0693034f80d5406ae06db833b80d5006b106e301a780d78058202c5094200b520fc6449321218103c845a041709d10082ca55c045f03dd90fc0863607e7a1f950fd08fff03f523ff81fae87fe03f6a1ff41fbc87fc03f823fdc0fe48ff603fa21fe80fec87f807f7a3fb80ff207f503f223f9c1fcc07f103f123f7c0b6007ee03f0a1fb01fac1fa64e7c0c4f430f05ca8093886f9071f812c1175e04600b470b7e4cc905ce05dfa19454e7c0c4f461701991307415a118bc863042ab0269849c415c6080086d9466f81a5013dc97c7427301394377884d4103d056842f121738177ea72743360365c321094b3055f051810c2a04e617af05684328a1aa80ae286660617260e831b052982e0271e8989a50b83ed03e5938dc329933e415a10ca2a657432a832984d000f261388a29f938641b91197c9c191b1e866c066b85db80f8487a1479381f440eac07714e091539137ba7008320858202f12177b4cab07c243d0a3c9c0fa2075603b8861dc308218884c69093752c2056404d5a0bbf42e50259c096c05ce1374219b1375411440904108e0eac07714da1069006cb852cc2b5e26e1506ea157136d41945189ea6d9031001994187c04e928c11cd541bb05e24328a313d0cca1f3a506aa17c019be0694315f040142b421a041a7c06aa06d7836dc412e092642b8a313d2966860d036621b350d9c866e066f819c019fe0dc6034f0243d4a3c042412a70975c2c1021f6020b23dd90fb086360241016142da41001126e85684328a19980cc82693433601a040d1c0d260355036bc0ae28c4f44b302a980aa814b34306824990d98a52343370100819fe243e0800893742b4233f81b2e14b30627a1b650db48cdf033801a0c0d2806ac04f7215c512cc0926442b090f82b422df80a800f26049ba15a10ca2a67102f021785441e8666025b0433d297215c60ca28d8f4364a1b290cd80cdf03380365c0dc006da0867819190cc2313e183c25ce12c2a3a1918286588362250b82b42194516fc05400b73017854a208b9e2a0b064307db264b8200a2f1913ee89f64276813b0af4c399d463a1cda0df2071631a5040142b422f193110263b426401334133c074603b081e350c8225cd078ba14f84a78987a4c4487d10b04061040eac077103e122f190c8218841316032790c6805ec427689f6824e2399d1b9c06f9038801c580960891e029c28e5028e415a11e4c261e453f07a192e48975c0b54254e03b881e854b0815900aad85820311021f61308219043e141f090eac98120ca286584370a37190cd80cdf0366852cc3ef01d5939cf188407bb2100509388bc64329218d8193c8e67439a237380dd006f9038001c100e2c0e6f039681cf009609353048f062454bbe24d0421883038082c85ec4278a2c38090404de02da22fbd197c25264ae9065242ea01760177e865942e501564184e32fe08028bc64266826780e8c0761078ba1e350c8297362ede54e6310806360537a60a064f410050ad08bc6428f011d4154c259712dca1334133c074603b081e350c821884125e8a6f824e21f090f4287d103ab01dc40c82256f52c20622031080b9e0ac80556c177e85d412c601271178c8c9e464fa18d00aea135342f625ec42dda0738425821ba0123c18914393030382dd419452a728d8f4364219b00cdc069c0370834fc146e17ed0cb10e6746e701be40e200716025821470b4fc564119ae866d466f219c50cd8066e066f819c80d540d8f06d781b141a1c0dc606cf052cd28c432791cce8dce073784d4d073415a10ca286584370a37190cd80cdf0693034f80d540db7066f01a740ae29590051b893890a4489a718bd0568423a82a980a4489264297057183208606d0e50863606e70606919ac0e670c9d0401424e22f1915ee057d03aa03b7c0f7487c1431b01904193c8e6746e701be40e4a04b0448f05b98200a2f19099804cd03c6a5f6027d412710df20700026204b0824e21be40e2c04b042b205398382a383d1b9c0dd6073781cd826a61936144c1312321236be13fc141a0800881e426b0215827a42c9c2cc415a10ca28658462f02af8146e148a189ea0a05285817385dfc19450bc285e045cf156785bf0433c460a883e096c156b2b8b0651433205d6927c05688200224dd0ad0865144b3811d412cc047405dfa15c5103c86660c050196109e88c2f09ad053c029f0f6e820021255092c842843d10dce0e590400449ba15a10ca28569032f01961173e85d51266a25dc49b0249a15ce20f626a70b4f08cd04f44ac5052082b4212140abc092642b8a28f811dc14890a6124d4451f823b8348013d20c302aba147c14c2126e85dc2b8d0c9e42dd25db4733c10010ad0865142b8a13010cbc0484024281961103c863c0c288333909e8950a09d3065c2b1307164717237380dd00e67039c143c83cb23d39228891d449208d8f436421b250d94866c03370337c0ce00cd703580365c0cfa0683035a033d808cc88ce524a8927d0f1c629e0800893742b4212a547c409770e6e2249d0a7c083611ed0400449ba24fc48dc840845730400449ba17810bc2a488449f891b908108f3e126e8651524021e38094606560c53a641c366424dd0952897e0233219e10cf2867a4336019b819be0cfe48bf06854336019e00d800d8f0467287b02f0c24dd093a245e02f021785096a08ce433c219e50cf4866c03370337c19fc068503582408849ba15a11b1e86c94365219b019be0670067f01a0c19ec08ce425918a58200224dd0ad085e2520721328132c078e02028102048408d8f436421b250d94866c03370337c0ce00cfe034281a840d6006de037081b900cea0683035a033d808cc88ce52172127408ec6296126e86514254a628012fc04be031e02c580b208afe044f230bc0cb08c4e199d09374328a17812a7215b44336019e008cc897e0254a1a1935e8866e03320199819dc0d37050b845c849ba1945479e84a3032b0508cc53c19f41abc0683035a23f082a418398c53a365d0d9886cd519e219b00cdc0cdf033e01a040d5c0d6606c7833fc0d620d0e06e30178547ac0400449ba15a147c4849d02e70259c2b908927429e0243d0804085702c205908200224dd0ad084a9425e81255124e853e047b21008083c0b160b2109374328a54e4ab8c3e9c0fb290ac4a5798a7849ba5765314e8d97436621b352a68066c03370337c0cf006c006c781b440d8a0d0e046728ee512fc05e045dfa2ddd0f6424dd0ca284a9425a82258177e85d64653061983d0a3cfcc53c1834182c0c1f07db01d541e4c077041ff0b9745cd04613ad70aaf04d70529824aa5720097a12a60ad085190ad7a2048200a2f194728237d49a9a33581cde974d06e701c151a041005178c8e6751aa07368230846991bc84d4c46cc237005e321bd41cce236c4328237d90df88635063381ba80dd8072a358106e94a40a3668328287651bd4375c20b48d745e3439bd0e728e7646e701ba80dd806f5037481bf11b6437380df20728119f010050938849a449b211f808f85606178c86e646eba37380dd80e67072b8892c32848d683dec327d0ca08c7f35d1040145e328d3c46a086f546f7a37381bac07280707a3408c56840185e321b991bae8dce037601bd40e0a0e67072b824d913ee84da0527817b118fe327a13ee944613ed06f84376224d86cba1b350cd80cdf06c783438b6343b3d2f8c86f5437c237380dd80728449b05e242fc95da82a0857182002178909920996020292398200224dd0bc4840c0206811b408dc0bd7424a25a706cbc37381bac06e60707954b8378a37991b9c06ea037301ca01c1c623a2e8643a21b2e866c2ee31267303717b92ec106524382a38391b9c06ea0737838d826a66b9e0bc486514627a19700c280cb602f0a2f5d0d928bf7066fa2ec8c8386e282e0874282f1219451b2e06e110e5a53d00cb086c94f802198419be0bde0370064486d7a1b690cd80670036515b482f12194543aa05e0517015b482e187818336035981b5e0b2642c92313d0b0005fc03321ce782e1078182f0a5ae81b1e86c84364a313d0cd8066e066f835dc1b2e06e106af01af80d6805a90200217890ca290d9115382f5d187c06584617032d80b5885ae420f05838200224dd089004b2040f210a0493c24dd0ca2866404bf05d68336035981b5e059245932313d0bf80580431d05e245ef82f782d6419450cb80400449ba8a491b5e86d943360337c19fc1589434181ad0093a096702c92249d10ae243e126e86514627a86600cc806584370a1b890cd8066e036001b14173e849d0bad0652438b039bc292214e20802849c44138105008e00471023902398095804ad02080889c0bc285ca02e0227085ef8b2682b4289710a7c0a7e0767a3b1944c8981b4394237380e42063616cd225e031b089750a5493534bae0e2682ba818d8bf241d7944840498437aa1bd90df08dce037401bb00e50070307138892444520ecf45e325ff518ce0635358105684c0d83b192106053d0767a18d852b412610dea86f6437c237380dd006ec03940389c446485684c0d83b190a7a0ecf4557a18485e3288a41d9e8aaf0295214a109b805ec4633987a82b4229d90fbc17891b1e86c94365219b019be067006cb81b840d6806da0627a885d0c280bd750d3877182f1219450cb08c3e10c722f7c164c1dc60dc277ee0bc49dec4336036bc1b7e0c4f46472191917bc0bf7431d05fc0b25155b02f0277b143329daa033607de0dcb415a10ca286e10b112158032c426b829446c043b4c1c850e448dce0374039bc0e681353064fa19410c688676126e8651425a82cbd0cdc20d840f424dd2ac6559a126e865142f0a1781172e05cc0ac4a19b00cf00daf023328760627c319cba6c25f80cc81af409530d8f4364a1b290cd80cdf03380365c0d6806da21b70bee2f65065142f0a55a02f0436bd0db496ba4336019c0172e05cc036515b0826d013b42f641001126e953410d8053d10dc28dc646e3a19b019be0672033c033780d1054a60800893746d7a36d90cd80672066b81a14a9ac42042c9417890ca28c4f461f017f00cb08592432e01ad129581786178c98882ec9065c173f04392b971df00bc305e24328a313d0c2a0c2e10c7230f80bf806584dcb98be82f12194517ae9ce746cba1990b4d41941193e86062e5909e6425f06360a55040145e321330099a04ce03b083c7c0f2407954797884c10bb41854185c53be0b820f2750b88852908a4857e080085e246d7a1b650cd80cdf066b8365c0d2806b40f0e027b93f2c0bd744e702ffc103c8aff209f049c4627a1854184e0c2e030f054280f148461028aa44f51c3c8dce037401bd41c2c06fa0283212c10ae8511e315e207a093886524627a309c0c2a0c2e030f05428141c878a470b21c351b9c0dd6037c81c381cde0dff028a215c80acc0ace02582196508fa05d209750c1f1e4f059502e0883d10c100c1f060f01834182c847a0df28df6437e237380dd406ec073381ca81cec83ee423684521b2e866c0cf10401424e2209c08e0047102a486b2424c484184222054930d905e243c902f5d1b2e866c06bf0363c16fe5dc20952865e04bf857182f1283dd1e3e0792079782f5d2b1e54060bc487d008432563c5ebc2f190a926b361bfc86ea0e47054936190a2e489707388f8527c7d066418040c0828ba159e19660ab4047d41d10651432c218650dc2866c0da305d109750baf09610652473781cf8bcd417893ef009ef4fb7017c0f8dc6e9906ac24dd0ad086da4b7a219c00d5806ca10480571849ba15a11aae06c20364815c5177e84b6173f0dce2fdd093742f122f190ca2a04250248823c189ea09b443b876943c388cd74336a33790cd8066e066f819f01a7c06aa036881b141a1c0dc6105022a580a980ed7078f824fc0ca80479030ca1524364805ed05ef06cb10bd88522063f83dbd0c6c5f5e0ca29501101581945412e19621e4e0771102501524d96424dd0ad086514332819900ae296f6425b0bbf8200210051b5e86d8436ca19b00cdc0cdf066b81a701b2e06e1069f81a501afe06e00f0e01f281e4e077104538812840d6899f020c820790848206c020b223f80b0a0423437721ba00de45b522e541b9a080085e2427aa62bc103c8418102da185017ae84e6051b81f092fd0054307bb223fc49b417890ca286585029a813817ae9b2c4273204f85bfa19153658863802a187c285bfa18b4365885461eed171b1bdd0ede03c90152436588dee437503798b65410010bc486514fdb080a10af0057907c7017940fa0904f46b32359d0d68866c03370337c0d0a06c4036901b242a0206194653019703ea46e9a0bc486514aad87fc4189ea01445e387de10bfa066c04f721a140d880d27433701b480c3286540a809fa4845b842d849ba15a10bc486514fb707c6d0be00bde04f7a34991a4e866c0337033f80d0a06a1036f034fc0d821f8f42628131815ae056e0a80a42190a98065602de814840c740f6f4c6e0152431bc3dfa0ad08daf436ca1b690cd80cdf03380335c0d0a0694035a01ab013de89ee4feea1314098c10864f9887e58dde410012fe61fcd0fd006ef11e4e09a7026a03dd9103c854604e3813940f8496a402d41bfe8200217890bf00bff04e701398103c89a6041f0413c1e4e07c247bb2229c0a8608ff049b21bd50dec8dce037401ca01c2e7d46080085e2476b83b780ee2955b0fd022f1c3ee61f7843360335c0d881fa4436ca337c0d2806b43e4d05e24328a313d3f007cea0bc49f6e0f8da785c3f2c1f8f42f80540513de9d540d0b0daf436ca19b019be0cd7034a01ad0f90c24dd0ad085e24328a313d0be01d5944f7a19900cca069445dfa337c173e8d57319d065c061f017f4177e89ee434a2337c3dac6e9a0bc48d2606d7827b90bfa313e0bc495014b51a1a150bfa759a0ca28ca6032a015a10bc48651430a019740cb80bd746cba1b310d9a8d9e4336019b819be06720344834980d5406a80687019c413de89ee4a80872142b8c7b585dfc10010bc48bc646d7a1b650cd80cdf066b81a500d6809ef44f72267c17fe09ce040f22698107c104f07bb22abc0bd88c370a1106514c6887c6d0c3297f3061f01b45372e19620cdc349e080085e246d7a1b650cd80cdf066b81a140d2806b4084325f4113dc8bff04e70789c827c5f413e2e27ba0eea0f2f02a49f1282ad04b082f122f5d1b2e866c3ad9040042f1213500be414c9103d1e36365906ea06f310e8824e222fc159c04b042ad0aee849ba19453e0485c502e303e9c0bbc9dd10fb31e4f03e81eff8c6806c88200215a10bc486514f64a32980ca81ed50f6b817852d740d8f4364a3659189e866c066f819c80cba0614030f0335c1b2e0694035682f5d0ae285f802fe830fc0ab818e2040f210901e4e07710b52016a00a921bfe3b19065c0ca314ed126f05684328a13142a0286854343219b00cdc065c06c781b140bac177a0ad0865143e507ae1098c16a34a80a1a150d10866c033901b001b1e0dc705cf819610cc8177a126e856842f1219453d32866c069301aa80d800d8f0368836bc0bc285e04627a2e7d0c328664025b02f1c0be0065842b8a13d50dc4850a033701b54310c16712ea01bca1b9c1c86126e85684328a19d819fc0685068b81a400d3806a106cb81b840cb09e7d4efd817810d9086ca46cb219b80ce00672036081b680d5a0b9f4627a12d8ab5c1001126e856842f1219450bc296ba036421b251b2c955b4eb80313d0cdc0cdf0339019900cc206650310030f81a7e06a6067381a500d5a0bd742b8a17c017bc18af027aa21fd116c04e9420c07955093a0aa6051b18dc849ba12a5155c84c0452f052385cf85e1849ba15a10bc486514ef2077443c16856e0ee6215301dae0f1f032a078d50cd80d3e0368818650a9205f005ef014841ede88ff049b271288744100119ae0d970f0e078990db28cdf034a01ad02fa089ee4593216490858083e103d05e24627a786d19be0da6030ca17c017be17d04a658b268cbd040082f121a501abe06b43b8105e2436021b050d86866c0337019c019ae0d2706d385f410be01866126e865142f0a17813c00893f032a05fcd173e8d56433706c18328a77c90cd806e1032e024dd0ad08651432c256250cc80666025b04dd8627c17893b7019460ca29dec433601970ee7c1b84126e865142f0a17813b5406584ed715c58200217890ca2857802bc83e380bca0b1f46b32359d0d68866c03370337c0d0a06d20364854042e9e17862ab688773b4b05e24368836fcb73c17892a0296a34342a34390cd80cdf069301ab81acc0cde036685f410be00bd742fe817f031c40584163f083e164d0d260368836bc189e865c030ca19900be006584ada97d084bf832dc374c94ad191d0651433201988189e94bc0c8d040046c7a556d0cd87636166e859d0b39040145e321bc50de48dce037401b980e100728070b8105913fc05ec422a81374186e283a1b9c06f5126d086e292f040145e3275c51b9c06e6038401ca01cde04164eae03d9d0f4c89fe02f624d4c08aa04dd02c3030dc141c8e17438621ba00dd406f6039a01c8ceb141bd4d964363d3ac8556e173e866c0d8106d10c3305a80453846a82b4214f414ee3dba0cd80d2613dd066c066b9584847f018d00930864e42da8b6782450498838201c3809e428ba0bc485f0030a027bd3744866c1a4d040042f1219450cb81d49426481e6413de86584dcb8d2682f1219453a5009ee469321a510d2a866c066f819c00d0a06d4037081b240d0806584314018a40c54075c077781e681f3e0faf07df01790179c1d144e95a72a4ae4415a121148abf0c4305e242fe814283a4409ef4e6d0d2682f1219450be01ce74314018a40c54075c077781e681f3e0faf07df0744c38b01e16080089374e72073d4095285ce04b3873f00c3284d10e8222158301489264b4e0d4f82002207919ae866d4336019b80d020cff389306d14369219b00cdc0cfe06a781a08e54410010d0a86864687219b00cdc0cdf0340833fc0d500cde0c0502079083a71260bc495060ca30cdf0d9b0937424e825fc09781cdc42de0736139526e5a092a98a60bc1066c036a062185cfa1b050cdc6e2a0800893742f1236bd0db086d9436d219b00cdc0cdf03380335c19fc068503480353c1b2e06e10345034781a7e0d5e036e01a0c0d2806b406bf81b800d9409ef44f7242b00992099f0e238714439421c300e42a72190f0a9ca844bf817810b7c3eda126e84a94c050259ce24c23d9103c89a72a2f09374248071b116ec1c7c0e43a3b580ee804a10bf506ef109a409a70763a3b390a8c0aaf047f818d814ae8e264713a37380dd00e6f038d137f8e42a576c328c1001126e8bbf44bf812a53014081e420e820dc4b7417890ca286280314818a80eb80eee077781e681f3e0faf07df01790179c0ca70bff1b7a849ba17890ca285e042f0a25fc2fd41c564314018a40c54075c077703bbc0f340f9f07d783ef80bc80ca70bff0170cdbd417892b8a9bbc42f902c983b8424dd0bc48eb7025105fa8a9d439bc0e685f462fea37ba124c8a5f121f05684328a1954194c06630333015840ac00abe05dfa178116ec1c170e18070d90e8285be0eab05e24e1382f5d17fe09ce0df81c2b8200224dd08da046e0493075d849ba12a537c6896731730400449ba1789178e05f202f8813a50c8a080f0216021580952904f02e60259c124c2dfe0800893742f12124038120bd74274a17c80be2080e0407810b0209e064537b905e245e382ffc139c1bf2473f81d101d3e075903a6a150cd724100520ba08d64378a37991b9c06ea037c837b80934946c048b04168df801dc0df1c1001126e8b7702de8164518bc083e040f2161108da08de030c0148826b41001126e881e4254a26980b980631376504a942e60b7f8200224dd0ad085e242648556c17ae8bbf46cba1b310d9a8d9e42e7019b00cdc0cdf0339034980d4a06aa0346034380ce209ee42b8a12a530a2081e421482158260410010bc48daf436ca19b019be0d97034a02f5d099227be0c8a2dfe0b542e7e09388498437aa1bd91b9c06e8037c81bf8a62417890c282f5e0ad0865146ab819742b8c17890ca286e1032c25fcd1aae85f0066f81a504f7c1789248a6dee0cd81b860bc4955b0856058550ca28d974366a19b019be06aa06e305fccae541b541a4e06d8345f09fe141f0400433e834fcd07410011a4e06d834a30641029c219390c6c14720c0817b236e615a235b0186c430406c90303607a542d51b6d869301aa80da209ef42b8a140830cc12710ad09b2c437aa1bd91b9c06e8037c81c000e200e6f071386ce10cd80cfe034281a840da81b4e0845212c40960848a0d8902ebc35c804c443e32118c31b8855d0f6d0937424e215a112ec049d0258211f4367e07c642af06ce9361a04bd031085bd0627c194935c898d942b2973382b19ae482b421578299434981a7c06d104f7a267c0c3284d0028101ef935b618de031b12a38200a1271126c849a447f011f40914091720230401424e21ca10e548e5746e701ba80dd806f506fb0375c126c849a42450245c35ea12c2091004620989055c02b3015900f6c87c644e305318200a1271178c98770d64824d9093488fe023e8105909106b5e178c86f5437c237380dd807280737839b826a60c9f4a4b019002f6423dc20b41a1528421a1a093886f146f3237380dd406f906f705538258412300c8252420c6a17b215dc8ab60cb308e735b3048c032086378093486f546e701c400e2c051c0a7108e7047f814883df462a4d5fc12c10df28df6437e237380dd406ec073381ca81cec13530328218d018cc6b02178c86f5437c25ff51b9c06ec031a031980e50187a0bd91a2c4d43217383564197d484521a150d0c866c0337034981b5e06d5345f056844bb06a210ad20abf02af0186008009a9b4336034981acc0daf04f72313d0b2c0621436b23ed919be104f4359010b058b410010d2006d403108313d0db086d943370337c0cfa0d1e069f81a500d6809ee4274a1008085818b51f6d06180cfb8f5e849ba15a13488849d0d3a069f11b2c9a38033901ab42b8c24dd0ad08bbf44bf815c50d54866c03509a4b8200215a10aa20569030c069810cd80d2603528363c13de89ee45572692d30a2051e0351219b831d8066d103d0400466b81a840da81a4b436421b250d94866e066f819c00d4c0694036d02ab913de89ee4627a26980c4289c7103d093745dfa12f40a6407c64c6f198f84e398d38cbea68e0177e9a3f0bad0429103d06c446c7219b00ce00d2606d7836b8d17c363d0d9286ca43360337c0ce006d4034a01b6813dc8c4f4285062183d2a682c32fa855c030c03d79320a687e0d0a86864336019b81b1e06c529d9049c4d02812c10ca484600d07a1220093486f54c08a373818cc07000737819650bb21312328459b60a428522420e847984bb065f1093899050d0284b083360cd785e3211f4126c86f5437c260451b9c06ec031a031980e5005ec4c0d987a84bf0bbf8200a1271178c85ca0cee81e953072190502582156808fa16e2449b211500dea8def4c08a10591b9c0dd6031a01ca01c1e05ec4c0d813b84fb410010ad099c502b8a1aa91aae86ac43360337c0ce00cd7036a01a500db409ef44f72313d0c4289c7040f226980f7c8aaf047f98ff8200215443364866c0693034f80d4a0d6604f722ab90b2c18ff4ccea3ed90cda904f4337010b00d622c5a19ae06d4335f0b160b2304004cd0a19b81a4e06d804f7a27b9189e862144e38207931fe89a6047f87be869f81a98155c98ff420021005093888e7047f011f40a4684b04c28837d9103c86ea021201ba420b424dd0ca484bd029901f1909180641024d21bd52fae8dce063301c400e2c0e6f032ca14700aca14e232f606181ebd09ff32f3086e2f99093742b42650432b80bbf46c7a1b210d928d964336019b819be06720342835b81a3c0d76034a01ab421148b2702b8a12d0154c059843df264d013de18d70f4b056842e7042290d0a86864336019b81a4c06a50355035980d740daf0358815c5189e85960ca381e9513de991b13dd0fb642c8a2c5930d8842408b7181b8c9a81e95320e64f631762c9a0ad086860845264d80ae28aa60c6b87be8c8486aa8c8499328200220f826b41001126e85684347034980d4a06aa035d036bc13de89ee42b8a313d3236108a42e7012d0154c04d6441f01661164e99071adf04004343234391a1e866e066f819c00daa0cde035c81885164e09c7040f220f8106e185142e70598833601b102eb419b80d8a175a1bec86ea03950606cb9f410010832135609388936437aa1bd91b9c06e8037c81bf809608452097506e8037b093682b42349d0d28866e066f81a981aae609a09c409c7027281ed90f8c848c03208158c0a7296ec30fb040044f72106427ac1f1911fe063631b30531429921394487412300c8260a611fe06360c088936855305718c28881e8c4884b086ab219b80da41866096c15c6080098be43360335c0d0a108a42e7017850d928cdf035a02c7d0b248aff021b081e86b30363c163e85960bc30856103d090f124d0432082d0e274ab204988c57a21b809ac8592429122ddc23cc52ac20042bfc40f424d90934847e048b84168304186c86df063a8ba905e28a5606838493a12590a78243e08ea14820c7c19a60ad0853c313b06b4163f0400449ba15a10bc484ca04cb81e380f2c04a942af0121429841ba870fc19040ac8091e0a73040145e3227dd13ec89d704eb15e9839425d351b9c0cd62f1f049c4573815940ac81784096106f909610b962a2b0710038b01470537c19491cdc0e762ec70bc643732375d2fc2944246e701bb00cd4063d07338395cb96c2f1930ba848a0c11a12690c680c66037aa1be12e9a0dce0376017b11cde0e6e2ee5049c45e32608d0c680c660bd885d34096085ec423e831fc291e24da09a209a6155d0a7602a905718246019040ac604ea029ca1c591c5c8dce037401c140e52181b2f7107054707a5edd1b9c0dd6031a039bc0e6c50ea178c86e64374a375d1b9c06ea03760399c0e720e5709a98606c193e97e14328218f4b9645f5c24c45b8c733c17c429042ab82b8c5f5c49b437d825845ff4226a600a178c87050733827dd193c84d82ec91043178d0652439421ca91b9c06ea073381ce426a618030cb30bc6437aa5ff51b9c0612030895e78373041682728271c2b141005178c904d44fba207c8fd418f8327410052c1017fd28dd10d32c2505490f0b06f5437c237380dd80e6f0737143a849b25590713c1ba86f3414d02a0c24dd0ad08651454b02a5c2b8c39bc32cc15a10c5c0aa70a4504e60272056282b422a9c290415600a3a14aa16cc86504af30722832921b990dd28dce03750399c0e72065949a9978b8320977b837aa1be11b9c06ec0737839b826a6193a080089ef427aa213810ee207a2b2009ef4ad78269c557456404f7c1005093884700238812643af42f190dea8def46e7037580e500e0f02f62275c4fb413a84fb42f190e0a977b46e7031fcaf3c18182f642f190df28df6437e237380dd406ec073381ca81cec5dce093887284394a1ca91b9c06e8037501bc40e020df60bba012c1091c13120cd219660802849c437301be4082c84b04228012000a0a928908470c660733865084fba5574282c3198328418f832cc1ca12e9a8dce066b0399c64fc19490df286fc46e701bb01cce0e760b99864c8bba04b08382a5c7c707c40351bcc972843750275caab41148234417b126a65cae1b1e17680bc3159b0ac8155b86e70725861b8136013ee955d0a0d05e24328a1b440bdc5d3e18fe17b20cb29353031e8c9f85e3217b12ce4972f0e510dce1cdf049c432922a780aa00f3e4b4f2275813ec95c9144f060c03050bd783740e3e832e06198b718705832921ca10e548dce03750399c0e721353032ca18f864fc37992e5096794375013b8aab42f190df28df64b68a37380dd407050395027dd13ec84d822110c660cb308a708d106f94b68a373813ac46ae0ca086340bd90c7f193f0dce037896d485e321bc51bcc8dce037501ca01c1c16f70bd90ace0cb30dce06eb039bc0e6c50f20dd40de62da906e146e3219b019be0d26066f170782e80cbf85e3219450c4c0f6644ff05b700a0a8a0f432c217d80cb418760bc4853a02a4815200a880a8e03c0a1e850f848f764ac8027b913de84e604d38bd7821604f6826c09f783600363cb7741b610db4866e033801b040d940b9f177f07164717237380dd00719039c137f88c2861986d7a5ae90cd857161b9c1c5a0a92047d049b212e90dec86e80dfd0568431001580286c1271114e045203ee01f3025841f610fb40f9621d10401437ca37d91b9c06ea038281ba4af841f200fa810e80fa506e10cb115010bc105684328a28bc0ae005e04332018850cb086d5433706e28417844c86d7a1b690cd80670034281b282a0217862c3205e042f0a17380b9a093742f1219450c2a0bd74366a337c1a1c0dc62b0b05ce2b1304611ecd056842b8054052d36313e123c14e22d3005c02cdb066c0d0314630d0b14490bc104520961049c432922e3c0b92160f2d0b040042f1236bd0db2866c066f8335c1b2e06b4040f22f5d086c060a02c485928200a2f1913ee89f6493f226bc0c0a0c0e020b2373d0dd007200b4904014378a37991b9c06ea037303838af842f1924fc05ec44fba468c394410050ad08bc64b0a010590dcc8dcf4374a37380dd006ea037881bd40e0a0e67039001c7813ee89f64b090267c24fc89ae0271013b40bf0060603028303828848c9e42a503a7c1dac0f1e03e401f381f3e07b043dc23dfd18ac0a2f02ae829d808d088d64453816940f9885940b0d058bd131c056e0a80a3bf90d0a893643360239c1a7c14960bc4961b42e68185417ae950a036621b350cdc0cdf069b834bc09f8285e0ca28d2e069b01b8409f8065843100a178b0c8bbf82ea05a482f12363d0cd80d97030a8bd784d78583c4fbc27dd13ec89d724fd04014382a38391b9c06ea037303798af941b990dd28dd746e701ba80dd80e67039c8395cafdc433d16fc0d974a2485e185e32194928849353063f818f80ca085ec43190659820b211402344544820b437380dd40705037481ca813ee841644db05ec839405ec837407348328a363d0cd806e12b9509374328a17340b9c565213ac105a0bc2865c0cb105fa199d040042f1218280c180bd746cba36790cd80672033c019c408ca84664417810d040f430b832c4468c387424dd0bc28967092d09374328a1a140dc215130953056415dd146609350cd7466f219c50cd80cdf0339036bc1b8c0d9e29e9150319bd05bc0a9c81785172e15890bc1056842f12194514fc15254336034980d540daf04f7a27b9189e85f002fe830bc0a040bd742b8a1b350cca55aa0b7855f61b9c06ea037301be41bcc1067082d04a9432c21a210ce4371e28aa100220121b36187e062005eba185032c414b451bc24dd0ca286850370854d8254c100110ce0438103d110c082d040044378219840f424dd0ca28cd7466f219b019be0d8f0687037182a7205e142f0254dc254c19b0a88c1005093489364218146d83328571866f8371832c42e5c0cc8196209528476092d06e80ded040042de01259092a88ef0242081e870ba1ba03834363d0cd80d970a599545866f8683870709f686c7a1b290cd8067006cb81b840db453d208f824da092a84bd0bc1040144fba27d909b204ec082d08ff093105e24364a1b2919be0670034a01b6813dc89ef4627a17f40be02f5e0b7805cc0bc30b9702ea8658867b95298200224dd1b2e86cd46cf219b019be0672033c034380ce20466446721124089452c6080085e2466b8365c0dc214f4436ca337c0d2809ef44f72134409a4081e44e70bd78a5994f482de05e185d784c485cf065884d789f786d78313d0c2c0c2f2a15066c06cb81b84a7a417890ca28c3f031002f5d0cb086cd466f8dc682e685e1849ba15a1098a04c609530685468721a210cd80cdf0339036bc0d9a0dc702f121945189e8616061782f5d187c196212fe175a0bac2efe29d0866c030b14e482002534c2f1419b01a4c27be080085e2466b8365c103c8bd74437027380b1209ee4693a1a590cdc067206af01ad80c3042361a4c0daf04f7a13d5189e886e02fe81858a42c1a590ce41ada0858413e0ad0855202680530c2b8c12e825841aa91aae866c066f8365c0d2814b309eb14ad0db3057143370d56892206aa8336019b81a5c069a027e850382f123058a37c12a508b0207a2892365e0ab012ea19be1b8219be1b2609ea884e13df055a141f06ca0bc10401437aa1bd90df08dce037401bb00dcc0e270737010590c9c847e02ba852a8200a404c24e4335c40f4194926a60650464fa18c818fc1966093486f5437c237380dd80e6f0737143c82002178909cc04e505eba20791b3c86720ce306ea039c935385e32375d28f406ec072b85ec832921b990dd2944246e701ba818fc0e67039c819650c6419420c1a2f5e126c88fe082d049c424d224d9091208f7096106f50935048a096109ee4a2984f583360daf845388d7823088d68200215a1131c057143552355d0cd80cdf066b81a5013dc8435021d081e820c881e8200236bd0db2866c066f8335c0d28081e420c89ee83360d8f889a06aa8245049a826d013640bd884ee082d06e64374a37380dd40e67039c84d4c64fc44bc24d44d4c3284227c258417891a6c0d9705eba17e417ec285e0ad085e243e522d382548077e44c7016f8266613be07afa50710c14060c05eba365d0d98866c03370363c0d8a05d60bc1040142b422f1927d60571429e014f81efc8f6f4a0281ea127b089ae0271013b009da102a0950210590bda045002f62499c94a410010bc48616092184fcd0cd80d6606d78313d187e0bd7495021b310cdc06910274210d80858164a080085e246cb8495517ae924d441f01070281c10010bc486aa46aba1ab10cd80cdf03380335c1b2e06b4036d0313d187e0bd745ef82c99086c0876103d049c42b4214f00a7c0f7e47b7a26b8155e04f94382a1c191c1c8dce037401ba80df2070807378385c1c6c09fe09a98141515dc845202b204b089a804dcc2624040042b421789178c87a849c2813e513ec899f02fa818580c30139902b8a1aa91aac8d574356219b00cdc0cdf03380365c0cea069a035a01b6817ae85034627a17f0089a882f020e05908200a15a1178c853e07b7a13640c2205ec4394a1ca91cae86e8037501bb01c3c070906eb813f8082c845e26fd070546e701c200e1c04fe0230937e89a98aee82b42289d0a2a8563030f03df9189e853c036d215c50ce01ab20938856842f1218200c14060c04fb22f5d0e0a8e0e46cba37380dd4066c037c81c201cde0e360355015c50a78053e07bf23dbd0ac61353057722abc0ab004fe0258222fc89ec194919ac066a0cb3040042b42138809d40f7e429e015c50d548d5646aba19b00cdc0cdf066b81a840d340683035a014c1090c081e443b01259083a0836020f0140c164c92e00f51056845e3228bc0a300f5f43d424c4913ac09d7093f04c5108a0125d4378a37991b9c06ea039403838811c1271178c8705070b027dd141c850545f3015680bd884b04807072a88158401895086c5897c04c3009f289f6426c0184497941005093887054707237380dd406e606ef81be40e1c0de6020b2117808d088d6492da11480960859e0247043284d78114009f28e0e43750379892ec2f190bd8926725dd0dce0de3049c45e3217b124fc87294395211780dd006ea0234238781bec04520282113a8200210050bc486080305018300c1c0bd746cba1b311b3c866c0337019c80d020d8f0351036f80ce205e142e504aa013ec87054383238391b9c06e8037501b981bbe06f9038701bf81bcc12b3020b2109008bc081e446b2496d10ec04954241925f820021271105c0450040f211a1086c08bf024b212c111ce497209c404ea07bf218e8298c170491bc147452b41858950419b836641789223c129c17af11a4082d040046cba1b310cd8066e06b3033b81a6e45da08d088d74457828591a6c8d374336019b81b5e06cc08778c4f838621ba86ef412710de286f246e701ba00df20e17025821568282c1005178c89af026c010590bd88dd743760e578200a127109f287054707237380dd406e606ef81be40e1c0de6092f0105908bc49960de28dce0e510468446b2496d08a404b04244016782194114008c211a20ab412ea093884684517211480acc12c208041136080085e2466b8365c103c924e030b0bd784e7911e82f124479187e0bff0627a2c7d0db28cdf0d690bd743360d9782f121a650d34866c03370365c0db00bd74627a17f488f4140d0c3011360bc492054304018280c180bd746cba1b310cd8066e033a01a641a7c0cee069b8489413ec910f23db056842710487d084809d6022d10d28200215a1178c91ed08fc827dd133e120807afa275c09d405ec47bf2136009b407a847b7a14600a068a76030c01481106c11360ad08a2f06270a1782b422f1922bc119803d42146023ba11ed04fba13e50c0810224200a12710e50872a472ba37380dd406ec037881bd41bec0dd723c30401424e21c151c1c8e0f46e701ba81bac06e6037c837981bde0416424d224d9107e458a08028bc644cf818580c300f9748d1046f509c411cf02f6226d8082c85a820bb040042f1217e013ae0bd747afa365d0d98866c0337019d00d320cee069b8140d142c844d4201045a8200a1789178c91aa02f6217e017ae8d974336019d00d3205034226a20b8082c86e646e7042a00e0a27da08028bc644db017d4082c89f6437323738382c10050e508e5746e701bb00dea0dd7049b2108420b419b836c41005178c90cb08b7045ed135e04d804d7010590bd88f6f4373237380dea049a449b2120c11ce118422bf0bde191d05684271013b41efc8a760298242bd0d42866c1a7d0bc644fba13e50c0811610bd90a16422d210a8084a164a096089fe46fba3758385410050938872843952395d1b9c06ea037601bc40dea0df606eb90be847b90b985e3217d085bc18444fb412710ad08bc642120443c227011334517814601ebe87a844eb0117809f289f642342136008a40504089ea37380dea049a4244012c10df48df6437401ba81c3c072a028aa18042f6412710df2070e025821598513c37990dd40dee048b849a833606a1888c844b4888c24d90e508dce0deb06e81c3d040142f122f1909c4085f04eb013b809348f5f437aa37380e5005ec42f682f5d187e0c4f450ba36bd0cd834da0d98866e0677034dc08b4111142710275886a442a04fb4373838741c1520828dce0df30488096109f642108217c20b413b82f6410011b2e8d9e4336019c80d320d660368819c4164c881e441f02bfc0b02041c02818619820021789164c85924873817f0103c858117af05e242d4011841f2e8f5f430a830fc5ebc16a080cc178919ae86714336019c81acc0daf06cf01649189e85fc05ef8bd7886c8c4f86d78c4f82f122c990b24858002fe0bd7850b0f5f84eb09f687afa28bc50b43738373417890c120c1717af08bf09610401424e21c151c1c8e0f46e701ba81bac06e6037c837981bde1041024d224d9082c88f70228012c1098211a2215009f74826a1c1908a008fe037401bb8211c267c135c05201edf09374328a17140b8c2efe09388bc642a503b5c1e3e0f8f03e6818440c2405ec439421ca91b9c06ea037a837d8093489364245011f4258415a10bc48bd742fe813d913dc853d09ad104f42c922ddc2c2424dd0ca28cae065784a9849ba1f640f9412a6178c85f5137f066c1acd040145e3212690dea8dee46f7a37380dd40dd6037301c940e500de607078105913ee89f64210026d811ae846842f621818181c0b3f0b75049c446ba2359114c045d09610401437881bd411ac842e093506e64374a37380dd406f1037a837d809348936424e2235d11ac896f026084b085a70307c2c8c1005178c903346e701b980df20728020b2410413ee8612030885ec8200a12711c1c8e0f4375037581bcc0def024d224d9085c04880234225bc258410050dea0705024d227dd09f28611042f81059178c86e646eba37380dd80705072b827dd0c2417b2080286e6038401c38082c84fe04ef01178513c1005093888d6446ba22f808c00451045301059096086e943750df68200a12710888044508d10cdf1a1d093743d401eb4254c1001126e8cd70342820791f4e12a6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19132 23227 == pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19132 23227 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b54 b56 b64 b68 b72 b80 b88 b96 b100 b103 b106 b107 b117 b121 b124
