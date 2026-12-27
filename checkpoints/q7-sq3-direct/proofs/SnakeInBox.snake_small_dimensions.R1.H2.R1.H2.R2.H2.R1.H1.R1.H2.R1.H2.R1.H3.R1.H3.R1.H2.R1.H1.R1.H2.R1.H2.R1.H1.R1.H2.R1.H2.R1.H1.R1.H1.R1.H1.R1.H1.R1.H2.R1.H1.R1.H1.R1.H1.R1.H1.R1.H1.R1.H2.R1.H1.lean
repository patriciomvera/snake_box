import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))))) (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893))) (.fork (leaf 112711552966797) (.fork (leaf 119691183188135269071143044) (leaf 1171471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 79724190736521) (leaf 114908697059469)) (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256)))))) (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 29139004465157))) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))))) (.fork (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619751945)))) (.fork (.fork (leaf 48929945329673) (leaf 48930482233353)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 1946378259) (leaf 1946378251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550660251) (leaf 10403078283))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))))) (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (leaf 101716168319113)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 105015105872015)) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))))) (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 1499191) (leaf 34638307680279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 135802505322663)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 106115288604825)))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964805))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 57730333745223)) (.fork (leaf 48933166964745) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 57729259970569) (leaf 48933703852041)) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))))) (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 59929625469003)))) (.fork (.fork (leaf 59928551710733) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 130306155323589) (.fork (leaf 130306155323533) (leaf 130306960629957)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 52232104534087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 100949364644900102929465414)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 140244250521373594172883144) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 134705007206611) (leaf 121510330785941)))))) (.fork (.fork (.fork (.fork (leaf 119311307415701) (leaf 134705007206549)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65427317923927))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038389123694614) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (.fork (leaf 135804116164807) (leaf 135804116164759))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106505241) (leaf 103972048137830297584173128)))) (.fork (.fork (leaf 103972048137830297584173080) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 136904298930391) (leaf 136903762043081))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862815) (leaf 140202699579551)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 145080544100153216969933008))))) (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264549) (leaf 59930162520133)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198))))) (.fork (.fork (.fork (leaf 1974385) (leaf 70926084186217)) (.fork (leaf 62129722695729) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 2023543)))) (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 151729562420147570182111414) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615675))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315755))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084829)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 141304358969537))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4342033) (.fork (leaf 4210967) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4342047) (.fork (leaf 4227365) (leaf 4243749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4325685) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4211007)))))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4309349) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4227433)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4424145))))) (.fork (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362435670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896)))))) (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083)))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196)))) (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 117659958689846) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))))) (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))))) (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x40047ff95221081404d003cd01e741e8e07a547a7d05f8200212791ffe54724204811d0128e074c03b603b9c1ddc0efb077f21e040f085097450f0287c0a2007706a0e133843bcc3ffca8d0853203ac01dd00fa007d147d381f581f5d3a4a1ffe541942e11518d0b941e9a1ffe546042e50ec687ff951750b943bfe1ffe544e43b003eec1fde87f803fc81fe8a1aa8511055381544a89e05c90fd138bf9aff0fff2a25a17287dfc17b11ffe541b2a1e217d018fe0faf07fd3425d143c0a1f028801f01a83805ce1faf0fff02e503fdc1ff6076203e903ef81ffe09df2a1882e5c3f4c3ffc15fc0530028a900100f7c8a1f280aa4a351b0e86c546c721a101a1e068a069381a600d120fff02e68e19c3c8c2bf9c93c3ffc0b941ff20bda8cb747ff94db8a7ce8bfa05fd817f80c58062d062f019a819ac0766078301f841ffc07fc69a483c99133c53f807eb22d5c112c0a5f028a8cd189c748a1f07bfa3db946844dda15fc05300225034180a2a4eb742d20f739143e0f7f47b7282591b7e0dbe03808cb19a5f94bba1ffe53da43bf01e901f760fef43fd14355a6920a1e03c82267c14bf320aa7ae879e07abd22787ff94f11082c094f025403bbc1dfe878503c314d241dac899e29e401de99c13308a0a600d06284d2287a47743ffca7400ffa07fd83b180fa40fbe07df94d240f2284ce0298811280a2a46bb29d621564156e46c11a4f2127509388dbf0bee4af78cb0a66a432640dbf024ea12710dd436592574a25fc0910380f40a3099f29ca2105008a2045203b401da4a72a851502980341a68c54d703a74277c0a2a538f47cb81f96688d4050a7088f9607e381f90a12e8a1f07bb21ec10a6038c192210cb76627814c00bda8cb769bba31fc190e0644068313a50622a535c0f295097450f82a9c0aa8055129b7a1f0171763f5e1a0d17ba08008fff0407811341d2e0e9f075783ad80ec0076243b203b3ca12e8a1e050f83a9da0283db71d750fff29a4a15841d6e0eef03cf03e581f760fbe43f081f90a0788a1e050f83dd90f60899f02980e306488c14c01ffe525f450f0287c0a200511055381544a670875103b701e700f4807a643d481eb2944c17b5196e8fff296aa2fec0c52062c0316831780cd40cd603b303c180ff88f7f47b728259133e0dbf06df01c04658c90ac030f14c281fac8b570a4084dd90dd086e946dd01b781bce070a070714c3d0ab20ab7050ba13d028054bf0290e850d453b8406887f42bf856268b86068301fd5a5f852e46977036e829020bd64a43a379c178e94f6155c0a8e14f094b6d1b7406e8038312c700a0084ac427a01bd12a9886de1c2d52e446dd0379c0e14050d450ba11b408d004f4129eba8e837401c180e2c0560696e81405964613da09b809fe41350de70385012b12a9888b7027a3a8e87ff94b410efc0fef44cfcc8287ff949a4a5840ffb076303bfc0fa40fbf03df34b1515fce2ee1ffe4c43444b87e9a95c21058129e04a803c30267ca2868afe0683120967ef432dda5188414022881148114c04aa03b4935f51d4c8754430f031d8133e4d4b45ab82d581d76928d46c3a1b151b1c8d061028b239d0d080d0f0345010d81a4e06980344913941d7e9d8d464b019281b7e450a470b81d1813ce0cd745478a16a94423e5c0fcc0d0691f90cb7468314a090a6c0a6e03ec49bc82f6a32dd133e491142fc019949d2807c143dc254d15d3c074043a0a1d0998508dba036f036fc0db8073c0707039d80dd42e5625912bf487ff81d940f0407d403f101ff81fee8f7e589b0e2ec3f543ffca44e5256292c218a40eca0782a42b5015430f525583fcd0d587ff94935082c094f025403bfd1e0c0786a2890fff2924a1ff11a0d489a196e8fff291322af81a0c0681067f83fec1d8c07d207df8335d0e88874646dd036fc1bfe0dbe039c148a915fc128d431101b110d8a86860687900101a9c06a4288a87be87ff9310d4a8c1fa60f51243e1ffe51ec42d214869082c094f0254012a41dfe8782078301e1a8a343ffca3e450d52909a1d940fa807fea19d0fff280aa1878a41884aa076321da6608c3ffca3e80ffb03e903efca2288afe0946a18880b0c0d87436221b151b1c868403430343c0d140d2706a701a600d48068908a25127a84ba169a868417b5196e8bfb033501d980b4d3ada0bda8cb747ff9465917f40bfb0314818b00c5a0c5e0335033580ecc0f0603fe33f48a02a861e28ea245110d308d0f036284a3675b537101fac928d4310030f81b0e86c44362a1b191b1c868403430343c0d10068a069381ac40d6a06cc0368036bc0d3a0d76035f036980d3006d506bd01a24228051a3428a82d580fe0c30303faa14b8a3500cb643a1236fc1edca0961edb0f7f86470f6d81efecc9f1c958f8e84cf8145441c40cb6432d232380a5c44e503faa19581f1cc93b1c9587f082f6a32dd1ffe50d528a6a2ff8190e06440322819a40ed2078603ff017e01ff6953464b8940550e8087414743218781b7406de037081b701bce072d071b0395c0e04105f28ba22bfa80b41fb1251a8c3e06c3a1b110d8a86c646c721a100d0c0d0f034401a280a2a10ac069381ad40d980d76035f036980d300d7a03448a5a15d3c04fa48a001fc95e66430307f722d990b6a85d805e7021180958b2cf16ff0fff28a121058129e04a8077fa1e08a02a861e2862933283bd43ffca2260ff7076301f481f7e5015430f1445115fc128d43110361d0d8886c546c721a100d0c0d0f03450349c1a9c0698035201a242288114007ff81454800807be4297113941fce9d8d58b7236fc0e808e8643a3036e80dc23122073701c082158c3da1fff4336a12e84140228811480954076526bea18789a848afe0946a30f81b0e86c44362a1b191b1cd0cf2608a1a100d0c0d0f034401a2891ce8b56069381ac40d6a06cc06bb01af81b4c0698036a835e80d12099f075f2451024aa1140218183afd64ce50cc0297032dd3b1ab16e4325036fc0e808746074b036e87b6c0cd7438e01d51178c185e644b0fff03b081df81fde8ff6a12f4e0f0fd948e9a0af4e921fef4cca0fd3072d4397236e80dbc0740073781d14f2b42bf8187c128d46c3a1b110d8a86c646c7234180a60068403430343c0d10068a069381ad40d980d76035f036980d3006d506bd01a2424aa509a48a0045100b9450a442d20267e84f4267ca13cb25305ab03be986063bde0a5c44e5077d294fa5e343b59133c0b9f8fd10cb76831a17440ba40ba603b003bec1e8e0fbb03ef01fe00ff45015667aa4a351b0e86c546c7234180a600684068781a281a4e06980344941c80f20899e05cf817a51ccc873446dd036fc0db80e6e8ced114008a201728a0c88e664733a1cd11b7406de06df81cb41cdc0e572777386584cf85e98200341790814079d270ace3ba82ba3ebc0fca0d0602980d81c0b9523a20800849e681e2203c113c089f075783ad81d8e0807280aa1878a0900eba42984e14857f030f8251a8622036221a180a6006a106a70267c0a2a3e2b8b69503a43ea4e92865bb3a490a6c0a6e077383e581f2e5015430f14065a034928d46c3a1b151b1c8530068301a101a1e068a069381a600d12114408a00267c6186851502e10158192ea35df0f854d920f9b0f1744cf034193eec951a6115404a809c2bfa665411aa807c209812ac07509b210fff27aaa33ec0cfc054d05530155424aa8da7436a21b550dac8dae434201a181a1e068803450349c0d6a06cc06a7035d81b0c0d0e036281a940d344fda420b012a00952076d077fa3c180f0c099f27f3217080b9c2c259b354fe42671077a857f0b0950a2a0530247722e181df49ffa46df8c94e5e353ddd15fc375f1612a17089f6e899f27e6a32dd0cd40cd603b201e064b8d3f2d4f0cbaae196ecfc527e1219a00cd2078492e30eee07cb81f7a4add3efd1dce0efb8e270cb767dd1256d0ba205d29df10cb7429b029b9861c3ffc0ff80ffb03b103bf80fa40fbf07f793e790ab00ab6055d0157853f284ce15318379d0dea879146dd036fc170c0740039c079587f3c3ffc9f3407914298ccd387ff82e1822800fe7429801279196e8fff028a816983ff4ccd806df83f790dea06f803a301d24624410ac063d2317c9ef08aae27bc8335d31660546025621f15095a045c02ee38d5832533a59a60a7dc87ff93dcc1f7e4cda0fd3099f27b721e741e8e0f4f9c774f66475783ad80ec00764076783ae90b9cb4de0bdacf6145fd81e0499c03f5a9eb84f5e42e4cd9aa66e21f9a6cdc3b9c1ddc0efb03c201de50b9c0b576259040047ff93d1908100474077383bb81df60efe43c081e109e904f140ef30afe271eac2587ff93c95082c0478023c811e8095004a903b683bfd1e0c078604cf9341515fc29ab42e1034189e620ed64298c7e885c303be99e5a853064a705ed65e3236fc0e580e5e039c01d080a60c53a0bda8cb747ff93c1d17f40bfb0316831780cd40cd603b203d3c17ec07fc44cf93c4c1fac8b579dcb0afe14d5a17080a6005152772a169016ac07f04abf841b820e932f2196e8fff275aa17440ba40f4703ef03fbd1fec099f277322bf8535685c20683017a51ccc873446dd036fc0db80e6e038081d080a60c5260bda8b8607f32763562800601464b030585b3536bc3f453b809db88ed7079b03d3e75241001080c0eaf03b24ea4a76c23bb81f2e0fc69d494e91276aa1e06748432dd1ffe4eb56704233580ff8899f068313ad90a2a0530275ba2e180feac93b03f822d3c2afe106e083a13325215886dc46df236e81b7e0e66037a82f5d245e2f5a4fc63c9a9b883f5a9d0c4e90273d832dd1ffe4ea4429b029b81e6c0f9607cb81f490fb04e0844cf834180b849f721ffe4ea007fd81d8a736c267c9d36856103ce81f9a744d3a491eac07e42704234180b842e824298137b48564172a4d64170a704410011ffe0408020483b9c1dfc87842704234180b85244208008fff02d20baac9cf8840803b603b9c1dfc8b579c854e7a42684e1c87ff939c51e6c0f9607cb81f490fb04e0842e14d17a737a267e733c3ffc1ff607a507df03efc8d46ce08457f4e168200217b116ae0b561eca139689c10856102b102b18158e07e4068347c682e11395d0fc926b21a0c4d1527271390d0bda8cb7464381910922e1e529c8687ec43f922e1820e8106e028a814c09902a6db638610aca387c9b98200210241ddc078426bf234180b851c4e99c23cfa196e8fff2719138b50cd40fa703fe22e7a676432dd1ffe0ccf07d7138a87fdd38ad0fa138660b99308a9c4a8b9e27101388c9c3b308a0f20078d9b27095603a722e7a61141d700ef007e69c370ff69c33079e921f49b445cf078d87ff81df899dc3fbe0b85332a15fcdd7e172e4c1952a3236f953db1a260bda8d0602e71367117fc4dd22a69044c1dad0fff26faa2bf89bee4e0254d58eff87ff937fd53563bfa1ffe490f14d581ff01ff607d207df83fbe351c3ffc53561d8a1ffe4dec474f83ad80ec0076243b21338475d51c30a9a43ffc9bc8847403b603b9c1ddc0efb26878efe82f6a32dd1ffe490f26cd3374117fc0c8703220333c0cd0078607fda18a00a600d0602e7019619844b33e0e810fff26e01363c9b928416077fa3c1a670c3ffc9b8a8fbf47e34db2a6d0a32dd1ffe0cd6267f07fc82f6a32dd1ffe4db645fd819a81e0c07fc42e70cb5a67643ffc9b524db147dfa173a4da4cb589b5a8fff267a0fef87ff93329999805ce0f230fff020b012a41dfe85ce26112113065ac3b5a1ffe4d9c07df83fbc172f332a0b9249b4938d0fff03f4a1f681fac07e803bd01fb26c041726611534400b9326fa0ecd35f61ffe077e03ef03fbd0ff20ff626c3ab09667a4a6ac1fac07cd03f403ae8133e05ca5ba105ca937d0b9f0f212c250ef30fff041381050089a04510229022980954074c03ac03b190eca076803b4817289a928a1e050f82a9c0aa80a97054f015440ea88ea644cf9352d0b480b5605ab83af91d76a9ab4683014c040a28436022501d39170c0ebf4ffd2950c1b7e0e1703a3122d8910248b014b6875693ac814c14b2535110b4805a6075da225e605d35009a823afa99943aee16ad30460b221074268422bf84840b92806830267c9a34914005c303afd196ecc1142980c99c3ff4c8e746df8e4c82afe0c8e032501d1819ae867505e3017a50ba8479c13a8ae3480d9a86614343018c40a7406d80cdd074e4298af3082252051865bb26964d641d700ef00f9703ef01f9a4d6417264da41e040f08077942e48341816ae099f62594d04425483c1899c21dea196eccfa4335033580ecc0fd642e70267c0a600515997b4cf744ab1338475dd33cd1fec07e842e749c682e5130f09376cc45444b87ec83c822e7a4e3530f099ca8f2644cf0225816ae0530987149bb6611222583ca4225e60cc173a6654173899b8895603b34ccaa61e130fa4b8c225c172f310e1ffe07e955d6a4500170d1c9a089405150c99065788d762b011a538560857f01740112f308a0bda8cb766263320d17f4062d062f019a819ac0bf6265e03f591a0d253215fc24204683132dd0a5d32129908914408a002e180feaa7515c990c7b80d9886cd46cf21a100d0c068806a381a980d500d57035c8359899340f7f664f91c6c7c7419580a8804e9050ba4ebc70bc12795bf20f8e595c01958094a84ad2648a323a5ac4ba0c0cb284ac43a021238178e0dba037d01c700e5a32b542e0a205c57dcf738793532051a0c83660bda8cb76622a2bf84840cc50068310bf5190e06440323054d1622a074043ca236e82288114005c30379c1c3c0fee53a8ae4c80d9886cd46cf21a100d0c068806a381a980d720d6602970b8b898b207c1608a91c6c3e4412795bf207c8595c01295095a04ac42a281238294432dd0a6c0a6e03ec30c387ff81ff01ff607d207f791a8d15fd310e938ccc220fd90fff03fe03fec1fde4c190fd307f907fb49c687ff81f490faa07d8938d0f2659a3014541edccc2a46efa1bc51b740dbf03750239d11cc9311045b94a7824ea9a1424e41d011d0c8dba037081b700e045256196e8fff260ca19a40ed2078607fda2d5c133eba0a1ffe4b272608214c80eb0077403e8b266e4ba414c24d5c3ffc9816876803c2926607fd43ffc980c876503c1126a07fbc3ffc0a2a4baf450f92fd81d8c0eff03e901ed50f7ccb3346df81ba80dea29f914d79917a5eb2114408a408a6025501d511d4c847157088267c0dd086e94375237591b7406de06df81b840e140e6e039e038380e401a19439a8b3f00b1c8b1e4557815689784cb3817ad4bbc04cf8b44d0ee28edf5708814c034328dbf039a01d180c5048f2497001d012d1ec3c6196e873403a30b3ec86cc17b5142e89e604eb014010c181806196e877504a7033380f748f5f6599a267c1b7e499243750b3f14cac4dda1ffe4b79422881148114c04aa076321030103e4b7c455d02aec0ab44b864238a17b50dd086e94375237591b7406de06df81b840e380e6e06fd038380e020720039a8b3f017ae8b1e42c732d740ada0b3702bf214080c3acd1e08e286e946eb21b780dc20e0e073b01cd417ae99211d4d04714375236fe5a0c3ffc96644b5f077f03bfc0f4a07d207df12ccd1b7e06f503a3014c04be249c84314064c83352059125b181e450b4b2b5261f0049d424e2c391873d271909512d5e0bdab2da46df81c800e70cd5a0a724fea133e0d060298017b54c0a92f606df81cd00e8c10d945eb218a02448858e458f24b800e8084f9427d236e80c3a0c1f4eab05ed438081c800e702cfc02c722c7909f28ade59fb05ed465ba18e019ee061a18dd0dbe96530fff074b83abc0ec4bda124cd89a545d56861e92e50720039c49c487ff8169096328b571dff04ea3b510cb7431c029dc96389c94466f0c67853b822dc4252826a1ffe4b1645ab8ec687ff92c4d16ae1f4a16ae0fff07fb83fe80ec40efe03d281f441f7c053007ff816a81fbccae8256a01e45099c0515235d91adc95e68559055b91b04693c849d424e236fc1b7c0dfe038081ce186fc66a432641961424ea12711b7e08ff0375020bd0910381709590cb747ff82878143e07be43daac36d71741e8e0bab018a01b7e310503a30b5d84be2065a4f19233d869a29f7294120628028a91aec53f24acc02971289a55a43ffc0aaa054c08a229dd59582a5f143a3328e01b7e36c90f7d0cb747ff866a432c28dbf251c01ef95aec065a655aa33d86ae09f721fff2a2a94f88cfb02a68154024aa995e0cd4865851b4e86d4436b236b91b7e0684034301a200d1406ea03828383c0e2a0e7706ab01b301a9c06a5034d129184e94ca90596a215180a8a04ac4e848192865b43ffc0f8aca8921b801ef9151e29c40f6b049e47ff81ed513ec4a2f44bb02a38094a87be423e0141561d404e4645334120caf066a432c28dbf037501c141c1e0715073b81d18948c274a429f129950a8c0545025627424196c865a4d26a1494ce5c3ffc0f8aca480837041d0733027514d0501b310d9a8d9e434201a180d10069c06a381a980d680d6f06d381b640d720d8f06b30b7e40aac9014029c867a9c62c3ffc94861ed60a700aae1aebb527824f23ffc945e8976054701ef9947004a5429c81559256ed67a1a5c8d2f434ca1a100d0c06880366035380d4ad55a0bda8cb7431c012b1392808b702a4a13f00cc44c521ffe0d874362a1a101a1e06b10366036bc0d3006d508a2049547b6c07be586da36fc0dd4074612f8866a45aec2d9b065b21f15191c2d9343daa14e037fc78b291d60a5e0d28127408e1692a44310830fc1b0e86c44362a1b190d080686068781a201a4e0d560358835f80d9806d0034e81af81b4c0698036a81aa81af4114407ff8ce2470cabdb605c3a1001093c85ad24eaa152893ae865c064f8c49912f410c445df82dd911f40579102d066143241408824f215596baa053909278496892aa369d0daa8684068781a880d8a12a45bab0fff19ce0fdea4df326883f44b3f092e68b1e42ae0b5750ae06b329376c9aa0f9b099f4fb949b645ab8267c1a0c05308fd3099f0683276582f6a3ffc0ac8056507cb81f781f7e899f5a610d0692210d0691e349a2029849a783ea4994989b232dd0a6c0a6e04cfb0c3865ba17440ba4099f05ab925f9932c17a21574055e16b5499387d781fea4ca439992d1eb3f2133f25d2157e9a4e930e86dc46ddac4151b7406de055d839980e600bd664c285e689bb2439e4b9c17b50db886e246dd037181c7c07394bb9089705ab8145466808e66439a236e81b7e06dc92e7052c72b708975c15495e0bdb49620bdb0cfb033f049551b4e86d4436aa1a100d0c0d0f035a81b301aec0d86068701b164adc225c20548dbf06df01c040e4007385a1705ed649922fe817f6053004cf8145492980fd64946925101e4c844a0a8f21691ee7418a016ae0897080fa36fc1b7c070103902e7c857f0450053568b8603fab24d4927607f045a7c726930422eb81b7e0bd746df042b13de4169016ac47260fe105ed465bb244117fc0c870322011a8133e491703ca214c00a2a153453aa01d010fd88dba0946845000db82c25485602e185d04ae9e02d211c983f9414c42a68874046dd01b703b4cc456257f23ce0a6123f20bda8fff026a013540ea2076e03ce01e900f4c87a903d6123ed0c3c0d060298017284c2809ee588d470d84cfc7b9a47b034180a60099f028ac5fa82e10173853563cfe133f185225904366133e051514b24614823c011e43fdc3b5a0d1292f920e9076572532d608d4305ec640922878143e0510055381550152e0a9e02a88267c902c3d94246a217d00ed0078507ebaf6dc3e0520d9104c044d045301d301d6e0765075da1d511d4c8b560298081451d7c8436022501d3990f62c2545c303afd3ff4b26706df8385c0e8c2d4403ab3220491608d07468721a101a1e06cc036a9ff88200217b191268574057f815d4102c88fa244b21a101b0e0da7036c817d93ff0863004db064350d9a86ce464781a181a1e066146ab81a55c7cc1b303ff090a565a10400424f216210ad00569040b21214910a8684069381b30092c9ff8423e481a868b8361c1b4e48243ff106b5435b21a101a1e0da703671ff8820023ffc0c3c128d461f018e8196c8d87436221b150d8c8d8e43a021d050e84868403430343c0d10068a06dd01b781b7e068e0693834d80d6a06b80360036bc0d200d76035f036980d300d7a034481c280e520744072b81cd05a8807565f120e56d1d7e8b0602c09210508020485024b211f008b0059942eb219b595fc1001093c8816447d01259120e04a54233022bc0968b8aa168f48344777c813a41823a5c1d74bdb71d4f05301929917b908e80478023c81e080ef48efa54b483b59170ce2fe080085ec42c4215a00ad205f6440b2121409cc126264350dae50fc21a28118e4e720eb0077403eb014c230a520250eb0077403cd01f240fac099f029801455f0dc10017b2848014407811341d2e0ece23880eba8200217b18fb08a5623f9a1588158c0ac7075b81dd81dde07e007e38267d8a3d1f8c8fd8899f028a881450894052e0e9d099f23f4a14ba3f441dea3e9d1c3d0a2a0478023c8a5a476b417b10c8206420643032f80ed00f0703c2817c8133e05158cff47d243b401e14133e0530028ac6a18200217b18f888562056302b1c1d6e0776077781f80133e0b5607db214c12e9d1f010eca0782238807ea84ef91c4c133e47b803bd03aec0a6005158c294741445302d580a2a0530075f28145086c044a03a731d88575ab93213ba841d02afe106e05c303afd3ff48dbf070b839ec0e8c0749074b11e510cfc125546d3a1b510d0806860366035d81b0d1c9a196eb8d213a8a1b310d9a8d9e434201a180d1006a006a381a980d720d6623b2a281c5bf232b803ab219580cb2874046dd038788eec8c5f031883a990cc29e09273d0cb763b7019850cd80cd745e3015187184a57e196e867508c52150819ae853805d7827d85bc264020ea8a96d238d8756830f04a350c400cb646c3a1b110d8a8d8e43a021a100d0c0d0f0345036e81a4e0d56035881b300da00daf034e81a600daa068903850451024aa3e5203aa2a5b40eac8c7b4318b926a387a11e008f20b56028a814c01deea9691929881451dac8efa421b02e184eee928d46c3a1b151b1c9c9843420343c0d14098e069381a600d12f89a093c85ec47ff831e90c6005f642ba0cac50b1085e2459325979c6909d4572388d9e453f0b9f90d100539273b047403a601de5133e0530028ac009882fc6148dcd06dca36429dd40b4a2751483a0e4c8273e06cc4366a36790d08068603440351c0d4c0da7035c81b601acc0515029811bcd157e1be053f30cb747ff91b140c5046bb236c81f155bf207be586da36fc0e8c25f10cd48b5d8196c865a46470325c5b2685380dff09d2909588a8f025699e787ff8daad6bbe0dbf037501d184be2469616cd81ef9657010634256812b10a8a0560429c351187ff83f790b54cf2e0b4a10741c990c5196eac377d0de28dba06df81d101c5ea9420dec9be046e303a392f8cdaad8d560dbf024ea12710dd406f503a305cfc091225f10bbb19c486efa1bc91b7406e1036e039b80e042cfc5bbd0fff1a4c07e982f6318510be805f5032081908190c0cbe076703c1c0be519fe0bda8cb7436e21b892e408dba06e301954194e0740039c818053246335e0db88dbe437125c811b740dbf06e301d000e8c07393b37252c07ebb19d40fe28b561607a69b84bda0dbf0380b8ab85a78277c0800c00403e02dce81e4eb8b416e8218783b0cc0031929865853352195e0df001fd91b7e0ae70375037dc0e0a0e0f070b838980e2a0731039a039ec0e8c04fc2323245111a5c8d2f434c21a100d0c0d0f035a81af81a1c05ba48a00121824ac2c3e8c7885841f8f013e909f2852e202903e3d14fc090e57f1049e6311a45010d0a8d0e43430343c0d7c069802dc216e90bbc0bbf0487017a5094a8f8f4256900556d180baf1f8f0158114f693e546530b0f435aa35b90d0806880683834b80d400d470353035ec0d2c05ba4fae0f93824d410010bd8c5fe22fd215840ac40ac6056381d680eec079e03e481f808c068a1f07bb28edc3d8494b06c1a07d947db22d3d2e9c13400f34079d12963d94a2352287c0a2005110553815500aa244bd22f723cdc0f72a3b71ebd45d422e922bf88bd0360d1edb8f7a82f6a135009aa04d6020701e851e5e879662db22d58581ea6d9445d024981b7e04681364a1bb022428a7751b5059122e88b501678c2bf8169e458b22da1170c1e5e077022d4b17145ba08b8622622973830f116ecec3417b58008876c0208817f08b6c892622dd458aa269c4f2a2d90b5a11b7e071e15f70f0f42253da0874f8f548753c17b58b4e45a960022135009aa04d602fe08054787c3cbc6e741e26124c45a003b81131189a60b8622792dd082f6b001189c884d4026b01db0082205fa02fe01e590c3c458a56e822bed170c071e47a3236fc8a06450a446f127b83d43e2782f6b157989a644f216e822e188988c00462722135009aa04d604d701038082205fa02fe01e591e8cc503093da11b811bc450a46df81c401c6e0742208a82b988a6ac563432502ebc0a78065944ffa2ddc20f8383a62c68bc60653108f162c819660bda8cb756b4236fc1b7c06ec038081c401c6e072a039601ce00e843149426a0135409ac09ae0207010440bf405fc0797a1e5915cc453542d73046c822a453c066ba50e0178c178084790cb743310807528e80baf05ebae4cd315514885ad08dbf06df01c040e580e5e039c01d080bda8cb758a4a135009aa09ee430f0b741170c393d1e8d05ed6269913c85ba08b8622623001189c884d4026a813580bf4079647a33140c09ec846e046f114291b7e072c072f070bc3f32c58e196e86380707839dc0a0289ff46730c6786ffa1c010e02870246dd01b781b7e06e106f381c700e5a0744071b0395c0e900734074331e9830f04a351b0e86c546c721a101a1e068a069381a600d1244e4226222e19f13417b5196ec004426a0135409ac05fc04f721c050e04af2c46df81b840bb01c2d47430f17ce1e410d822808d07468721a250d080d0f034501b300daa0d8e09468b741170c44c207978c94c7bdd001124f687964380a36fcfcbc17b50ac805650567018001d6c0eee03e501f88103c041202fc82fdc1eee87b15698311cd0b220b4f223aa249888d6c49516e822e181f74ba732216b108c1a4e869547c321a101a1e05440274819581b4e06ce09d79ff8824f232dd0c3c128d46c3a1b151b1c8684068781a281a4e0698034484500717e8b8607dd2e6347414b99602568176014ee1c2f0252a2d9d19ae88f61531a12590a8809071f0d078d42253da287dba443c16ac10e608950239d0894078d61f838bf82f6af86c85fa856402b282b380c000eb6077701f88103c041202fc82fdc88aa85a416b4236fc0e4005a6131587daa1ac8b74187d28926222503edd16ac2d6861f8036fc4c581f6a0b22106e083a0451087d88b8608a003ee92afe39981c9910fc1885a0f776210b10e488403e1a0c70065621fca36fc1b9e0e7b074b011a518de054504c3033e92b85108c1f0c865621fca36fc0dea0df7071781cd00e8ccb12147c052c74d3441261b8214b00d9886cd46cf21a100d0c068806a381a981b4e06b906b3049556fcc12791f0c865621fca36fc0dea0df7039a01d18656e04ac5f510c2c9095a05d809ae845150bbc04a54bb121b310a820465033601a118e0c1cb01cbc05c04fcc81208091c360105b3a23d8851cb5a11b7e072c072f394083ed2747c112e73ba0f1abcc361b2a41b820e8044a21ad03ddd13be157f1c9910ed914fc4370436621b350d9c868403430343c0d5a06c906d38355c1b1e0d7f092a90f081ffe05c4457386f9476e005884cf22295c0a7435ee4336c36f87ff81711877c85682e590fff02e226f94193c172c4cf224f880c60a9720800849e47c32f3141f748ae721c404515341406cc4366a1a100d0c06a006a381a980d500d57035c84f60872a8b6f05a3a119408c804a5440b214e40ad208fb02c4220d8200acaea0800c37721bc0162133c8b0080318814e8102cac43420d020d80cda147619fc05500553049551b4e86d543420343c1a7c0d56036601b400d520c7a49ec018c11e4c1508cd8c10010bd8856802b4817d9102c84e5800f2cf90bd904004ef68451533c8ad8c0366a18c4102c8686035cac4387dba2d58581ea73c06df844a80de2044a21ad012714d0c239a140ef68a0c3c434416b4236fc0e40072c072f02c5c0fb4928d46c3a1b151b1c8684068781a281a4e069803448e54d7280e19e16ac1d1f47dba30f80c40128d46c3a1b110d8a86c646c721a100d0c0d0f034401a281a4e06b1035a81b300da00daf034e835d80d7c0da6034c01b541af40689092a90c540f1a844a218c90c7d0cea74ee196eb9960e178335d0e88b07f0e8b0cb75cc68d81874f270c2196e914008a210c0c1f74b98d1ccb070bc19ae874446dd01d000cb48cb6432b032381f0c852e72570ae705c305249161e8bbe0aed8c7b82f6a32dd0c704111426a0135409ac09ae074f81db00f50040e0208817e80bf8415f42d210a081e8cc2c4430f027b91bfe87004380a1c095e588dba036f036fc0dc20bae05d7817600dda0de7037d038780e880e0e0389039d80de40e86066ba12b118ce0cb66089862cd0b620a7b4280a237808da049d0248b0aa96e822d5816ae07a1479fae4c820dc1074057382e181e1e849e465ba11288502927b46ffa1c010e02870246dd01b781b7e06e106f381ca40e880e36072b81ba80de405ae05730127577241c2f047b012b14bb09012066ba25d812fe18b342ea01e650cea04a5446fa14e008a8428442aa8e3484ea299e4436621b350c620684034301b240d723b700b3331c54d1b906685b7427f82250b97427b432dd84c00f0f6137a187884e8418c065b2192819aeb11c0e890cb7433102f18194c426d0cb50fff179b2dd083a021d091d0e8dba06df837180e5a30b24c7a2379809140b7f45afa94d849302d5c196e8f3f6116a1988178c0ca605ab108e084a842440f3306382089a15181c3c8e1f4388236e80dbc0dbf038b039980e8a0df7073d83a58658863020c700a3e211e236e81bfe0706039d0319e0dec1bb40e14071c0396c12286f3a1bd11b7406de073301d000e3a072e02f4a196516bcc6e6196ec19003cca14b0835a41bc464b9074419ae866c05d781928196c861e05ab01e85726410740abf89dd42280421246f3a36e80e340e5605734203a0f983cbd14fc41fa2101a2b3c15cc8588471ba15d065088dbf0318095c1650063e616cca01d45bb823d84ae0b99d46df812b40dd812061cae872c436f036fc1cce25705f5118f9831c107a083ba8e56472ba36e80dbc070a039e01c0018dd06fe159e0ae642c4238dd0ae8328446df818c03878b2800256990985b32807516ee0b7a05bd823d84ae0b99d46df812b41cbc201b0959074446dd0375c1bfe0706038d039580e740cb7431c02d5815cc41bd4633a18d5403a8ce61c9989ff8286211b893dd06bc93dc32dd0c70065943250335d0e888b5606dd037fc0e0c073a0633813d911bc05010f2d0cb7431c01d010e82874246dd01b781b7e0de703850389c0e7807440707039d80e900e2f12b82335d4bf48bc70637033980ac0854945ab014310c6a846d13ff065620c5218780cb48e864e0909ee865ba2d580f42907413ba8e6602280052e20b7819650c940cd743a221d151b7406de06f7037fc1c3e05294527a13d909040aae08f42176011bcc88a196e874043a0a1d091b7406de06df838780e880e36072b895c10a528cd74573016f0e17cb5a11b7e06ec06ef01c401c6e071e03960397821a08926208a03cfd196eadcb56a2a18785ba08b8607a33046c82563937066ba2f5d0c940e664733aba411b7406de032b0379c0e140e27039e038380e902e5620992285d151c050c4256211b1eb05045d094c0796429e044ac15cc0481403b0cb7433102f1882260ca605eb239991b74070a039e018e015f605c1448fa25fc0980632a0e88b13c46dd01760a05412b10a9273820cac9dc20c50b516194e0546149f40092087216913b2c94b01d74077903f510415124c044a1b9d2281ded9c1e3913be05ec53b2ad83464a60fce47e7b02c4726427751619041d020dc1f5e128008ed432c2995e06df81ba81bee0705070b839ec0e8c0e96206ba33f80aa0125546d3a1b550d080d0f069f035580d9806d003548b18918f4863002fb2192034784232588aa751436621b351b3c8684034301a201a8e06a606d381ae40db00d661631217b5196e863805038b7e41f0e854502b0214e00aac85420330a19b00c620cd756f3a329c0bc80c8e032ca33e921708bee18df05ec430f07d784a0023b50cb0a65781b7e06ea06fb81c141c2e07150398839ec0e8c074902970fc7809f284fa44df101000f78c05207c3a243814fc40671622a25d880f4c0852043831ed0c60406e5914a1b510c2206860357142e8366246a990d41279807204952037031ed0d988d9e434201a201a5c0d666ced05ec602ab00e480dc0c7b601221b31180e06841914a1ab40c2250ba196e8c5f0318018c4645287b2562b866182002154024aab15046d3a1b510daa8c9e034201a181a1e322946ab035381a1c30ea4507a23e881c501450aaa2d4624ab1777802b090e053f04af48090868406970369c22882af35b3d0400469386ad9093288fa08a22205908c8f6925aec04ea12ff020bd616484220234205186d3a1b510dac8dae434201a180d10068a069f035580d6206cc06a701a940d34114404fb01415211a054a054b3581863da1b310d9a86ce46cf21a100d0c0d0f0344034b81b4e06d8034a835982289003a196eb68c085c015810cb48cb6433892768296024385b26892f429c2d7e857f01699ff4418557b2ea7870d950a0771770cb74856222180db88dbb46df21b8958160dba036f036fc1b8c0dff038b01d000dfc071403a301ce40cb48cb655360158119ec0549466ba19c0c5bc12790bd88fff1ee708ed47f64862a062b0315c1d8e0780065d01e497f66861e0cb0af89d71720dbf03a3014b87e3c04f944df0ff1d228085840683ad8340d080fdf435c01b01c734fef4253486cc436721a101a1e0d07069701a54228881360a9a05550282a1a991a9c868403430349c0d0a0d2f409b38b95ba13e4d1f6f81da87e708400424f2277c32c2a5000caf036fc0dd406f806fb81c141c2e0e26038a81cc40e680e7b03a30b5a17c4ab2531fa50b74120e80b0702c1042046c1a0f1e48370e4c87e96bf71467f015340aa00555092aa97481b4e86d4436b21a100d0c06880366035381aec06a5063d227d80f10920c05072957542028465059381650083431c5094b040042f62e3484ea286cc4366a1a100d0c06a6035c8363c60102101441b0fd600becbf590330a19b00c622c4343c4217507b7297620a846ed2196e863003042b10d0cda05d40330a17a50cea0cd742f321e210a7862de701a1e26187c128d46c3a1b110d8ab60d034201a181a1e0f1e436601a841a9c06da035201b5424aa3db23e2f196146df81d185ad0be255f8c21878251a8d87436221b156c1a068403430343c1e3c86cc06a701a900daa12551f8f013e5137c09f6188b9f1786ffa1c091b7406e1073703a18f2c410010bd8add0483a0d8341e3c957f0573841b87264058842b4015a40bec881643080fbe524aa8da7436a21a100d0c06cc06bb01b2865628c7a45b782c980c2a88560b450400424f2682871a42751595701b31094a8684025681af00d9205ad1db801e297dca06614dda2a95d08586f26196e866c12ec2335d179c0ca745e709df0cb0a940032bc0dbf037501be01bee0705070b838980e2a0731039a039ec0e8c2d685929811a86c1a3eae421c821e87d608c3e0946a361d0d8886c546c721a100d0c0d0f034501b300d420d4e036d01a900daa0689092a845010ef88ef65ed90e0343b84b741716447067cdc2dd045c30e2c80fdaa7751c99041d02afe106e1f51014b9f4b417b10cfc0cfe092aab8381b4e86d4434201a180d980d761958a3c08200212790bd8a7514d050e3480d9886cd434201a180d400d470353034581b1e3e7f1217017d90b108569040b2caa9655c45de0800863002b4016210aea081644db023e80c1084204647822bc0cc29ce90c84ae67465747d820800849e4946a361d0d8a8d8e43420343c0d140d2706ab01ac40d9806d0034c01b540d1212551f2c211d408ec38b2356d11441f2801fb50a5c3e521c068f7b9ad621529ed2c2e180a5cf89a13ecac6a0800849e444f0227c100e2eab43a6a1888187c128d4cb0a940032bc0d874362236fc0d080686037501be01bee0705070b838980e2a0731039a039ec0e8c069103508353863d43e2842832273d14fc5072701a3a9e7b6e3dfa4d489c6264a63c7e196e8b6e05c302b9c292485ae0587a19d4159e70c2093c8a660533814d00a6a0eae077303cdc0f940fa60251032ec0cbc252c03e62f7447bfa84361f03216180b0ab7427b9c0f1648a021a253aa8868a1ee323638170cf6ea0b4c04005ee703c5913be1f5e1b0688ed40f9ca3205ee322e1815ce240d430f030f8251a852e06c3a1b110d8c8d8e434201a180d10068a035a81ab80d7c0da606bd01a24161e85ad02b482059090c05ba464b8327d0cb4852256bb8271c3dcc16a07b783dcd449335eb878b213200a5c3dc545c303e7d715ab2531f3f2dd04946a361d1b1c8684034501a441a4e06895ae1043e1af58f168946add0825307fa98594277dc93c31ed0c623da70cc33d920f1d0400463da18c413ec06614846a1508177c0428033c219384e7c15080aac85393a030d2f57f706999ed0078d82c8b36282f62f64917cc0be703d401f880ffc25c01ea907ea830aa18f923561b260800840a7b15040042350f625081404d003ce83d584b80375f1e7d3c7a1e388f5d90b482d685620048b82aba921e4a5e836fc0de2070103900f5dc24f614b00d1f856082d32d4a9eb823a7c1d6c25c004ef8e2ec75d417b57abe84d5026b017f024f687014381236fc0dc206f2024ea23f820241c3c4547bb3393e407969ea88f5511f6e8b560a2d050fc245c273c087b0239d117451ae4b802cc944efb8a982c88f304568285ed42b201594159c0eee040f010487986bb921d418f4c50aa40aa602a70f4cc20dc27514366a1a181a6e3aad45570b72109d230ee02562f2a03d8c18787a44b7227a22861e0946a361d0d8a86840687836bc0d3006d5092a8f4810a700aae1e4fa404809d213e6093c9bc51d4caead50cea09760c58062fd0cc284a5465b217500c620a760647066e824f232dd20dc3ce20de28ea651f0cbab5433102a3c12ec04680c58062fd316694bc02b0212950ba80dbf046fa1c591c5c86f10380811501b7406de024ea12710e1406e5047b016c4090408be432caa7190a720c97033c826f862a01ded13a8a4cd90a9868de0a700aae1e4fa28f8202404e9027b226bc79a2125513a8a1b310d9a8684034301aa01aaef32e1b4e86d543420343c1aac06a909ec0c3b80a3484ac447b0668c6f3c12302c1ef2d20fb49d1f5a5905ed455381550152e0a9e02a88ad050ac80565056703bb808243cb30f63048c297f3b921d5eaea0c1f748ae71e4f22ab8793e84e91877012b11bce86f5437b236e81b7e0dc6038b04ea91d1c50c678e83e1a093c8cb74de28ea651f0cbab5433102a3c12ec04680c58062fd316694bc02b02237d1b7e0716437881c041b74049d424e21c280b62048214e3232d90cb289be030f0325c0a48bbe503572f0b5b2d417b5196e8bfe05ff8321c0c88c45678de85a41e30a15840f3c97265ad098ea0aaea52b052b20dbf04732377808d004925af402f5d17ac8bc6726f3b561d99bc5e833c865a824f217b513be3bb7457f0e2ed0ac80565056703ad81ddc04121d418ee48776cbab547dd22a9c152e0976023402b9c0f62b955429e02d581f6ebbd71df28f0b4094a8d2e4697a1a690d080686034501b300d200d760365036b818ee85ec4318018c40bec8661464f1bba82f6232dd781286300318817d9193c3c1b0330a19d4177c0cd7433c21d110db28dba0342034d9d80c369d0da886d5434201a181a1e0d56035a81b400d2006ae06bb01b281a1c0648030aad7b8659cb91e780ea88a1b4f040042f6232dd18ee86cc4366a1a100d0c0d07035681b241a6e06d81d80a36e80df40744066ba19d40bc806614262217540cdc84820647817d9193c06154523a13980a32081644579a37824f232dd1b0e86c543420343c1a6c06cc034c01b54094abb0146dd01d1100f41279196e861e0946a18e81b0e86c543420343c1a6c0daf034c01b54094abb0146dd01d1019ae86750330a17540cdc8c8e065b21d091d0c8dbf037081ba80e0408df44ff04fa9d5eab4182f6ac2f90ac80565056703bb875062f6c07dd23edd757a8ae71c690ee391b0e86c55c9921a101a1e0620035881b300da00daf034c0ee4877322d93588b064882a6031ed0c620661433a82ef872c8727e11fc05d8024ea6c3c5b3c1279251a106e031f241d02afe06cc4366a36790d080686034401b240d7206d806b30eda50a981be50330a18c476e03b730252a25d875fc8a770f63049e4257025782ccc10010bd8856802b4817d92e581a14102d0400424f217b15b268556453f81500094a8661431881754191e05f64b960185509cc081642b48b10c2c4417b50aa80555092aa369d0daa8dae43420343c0d140d36036601b140d343b1c1d998ec88617c856402b282b3875062f6c07dba17b5762888fe02ec012750de09932436f01590159c0e5716cf05ed426a813580822127b46ffa1c091b7406e103768379c0e1406f2050b299b92de004680925049e4777024f8094025c018611a47824f23a7c1d6c093f02508baad4b80128d348f049e42f6aebf912ec04680252aec051b7406dc0385039b80e883b05426a8135850b4ebfc0f62105816bb1e588374056a1d5e414f1d7c412b1756a86f54208810481b7ec36e093c8cb744bb011a0094abad9046fa1ba10dd48dd646dd036fc0dc20e07038501d100de2070103a101cd419ae849d5337249ec0bc80482089c217a5137c05b11092b15082f6217b5196e8454027f0eaf11b7406fa038501cf0142ca0fb4286a1354137c09d602f2019e4352484c447dd2120862a08c9e02fb218c018f486200e8f941786ef83998093aa66e447b013044b7c12d209588de7437a236e80dbc0ddf03770124933741279196eba99433102a3c297805605a4f21c591b7e0dba03788379c093a84ac447b025d808d018bf5c6a04a59d49012b16c020de74c51a36e81cac70be196e8a8e0c5faa98ca9ac644d62828dbf070721c040dbc04f64374838b811be85090ac10cb75b030e9e4385e0cd7465302f183f32872d46dd18f0872b2395d1b7406de06f381bc0b78445011a0e9074434201550153c06cc063ba18c00c62cb3674988a8f05e307e650e5c8e5e436f036fc0e080df7070b839ec6164b7fc44bb0120864343a511c66a349d7330868402aa0369cff7c1a6920dc868a02aa036b8ff7c32dd73ca3a3d08370e66073ee360102562379d0dec8dba06e3039581d1c1d8716cd0554054b81ec5740c3a204693a1a550d2c8684068781a201a0e06ad035d01b081b0e06c90367035b873e08dba038b039581ccc3a124547015810a78202271cb3a0a4697234bd0d080686036601ab83f2eb97f46df81bb00e580e5e1d070d80409588b664325202285e3816f9195e04810b6b39fb46dd0379c73ee12b21b4e86d446d721a100d0c068a069381ab80d3439f046dd0375c1cac39f71b00a7be824f225d8151c046805e3812953764e3220c700de7038501cb40e7804ac463702a3840368bc71af513368253012b40bb039bd472b2395d0e58b99646dd01b781b7e06ed06f381cb40e880e2e073381be01cee074912b82247c0b8099f512fd215816bc4853e045b812e911ec399d42aa084b10d080d2703660e3653f2e91540d350cb7431c02d9d16cc88f6025a812d8191c064a066ba1d1154c68dba029f01c180e740c671ccea1550153c07b158a0a26bc0a3c8d5646aba1a100d0c0d2e06d381b640d28e626093c906e0252a241c092c8d274ed91ab4872b2395d0e588dba036f036fc0e88074112ff2570865307e650cb49b9a0e5b04a6053b8e3651bdc8dba03768379c0e5a0744048f9fe8865ba18e072c8065a465b2325c0c940cd743a221d151d1c8dba036f037181bae0e5606fb038581cf406f6024082d9d18dc04ac45e702a3808d0d27e0e80874246dd036fc1bce0e07038501cf03fd895c20800849e58b321265120e04853eb339521c5f8a5983c6c17085ad08dbf06ef01cb01cbc394003c6a11282aba921e4a5e8e5080924937342342d3b8fcc81228e1ac32dd170c0fba4fcc8e4dc17ae8b66473321928928c32dd175e05d8189e0cd7825a848186c3a1b150d080d0f036601b5424aa9d465b26853a724d051161b505116125053071770400424f219850c90054016c9a14e4094a890702f0b8d093a8a41d035681a0a036621b351b3c8684034301a200d3806b406b781b641a6e0d3f06ab8363c0db00d661c62812790aacad93453f81500094ab21a4330a11f00baa0a3f0647812d1623c146a080085ec465ba19d419ae8baf02f4a17780cf0864d02fb215a00b108575040b223e8136c04964290051a92b185968200217b118ee863002fb215d00b10856905930205933b8a42f4b49049e425681760116e3223094b08df42ea204e86d3a723836ac25f9118e11f9092d049e5859225d808d004a54262211f00904125a0a94053a0e1086618241321a880129b75aff4b095251a8d8e4e4b261f9c54acf0db64c1708716a8b861c5707f4989e879285c30e2b83fb4170864fa8b8603be2c94c3ff48dbf5ad10742629305de4b7d0fff02350db251b7e06ea037a81be01bee0705070b838980e2a0e2f039401cc40e680e77073d81d180e9225f11c0683fdc1ff40762077f0e0cc0f22b875421b042b10db886e246dd037180e800739082c0e1d8584a928d46c3a1b151b1c8684068781a281a4e0698034484511c32c1708ece4e16570c885c21612a4a351b0e86c546c721a101a1e068a069381a600d12114408a0014b9026c3ffc0c7019a909a7ae16c09588468046fad2803dac3ffc14ee1ed6196e8fff02b021510151e0a8e03e2a335d0958852c02568e1050b8419a909a7a72503a12064a05dd032d90ce8b5e2459b0d0ac46fcb095251a8d874362a36390d080d0f03450349c0d3006890831a451022807156196e8fff02250e0440ac0853e02a202a3c151c07c5466ba12b10cd804ad1c0ba17080b902c2547f3a4a350d8886c543430343c0db40698036a8de40831c64c86934049d424e25d3d096a650e1ffe380e0f6b0421338934a44a7b37c345570dfb06ff68b9f05c70dfc00f109ee7453b842b1110c04ac46ddadff10dbc06ee09231feb26b30cb756b42db3c19aeb7dd482c2ad040e728dc60371042b0f8bc1708171c2c25430f37cf865ba17285ad0b6cf066badf750c3c10585612a1ce5170c0dc6192981b8821587d82196eb6d1453b812e433ea09f702f4a196919ee07404286a36e808dc06dc5aef04e91b7b013e51bfe8dba036e01c303c7a276b45170233c08d0499a196e8560429f01510151e0a8e066ba12b10cd80bb602568dec90c3c2c2542e10b5a16ec617a66f1885c205cf82e38584ab7a05bc2214b00eaa07c607c781dc80f88928d4944a23d8097488b70f5d049e5bc509e301e3e878a43c903c9c251a86c44362a1a181a1e06da034c01b54094a8661492a819380bc019e26ede10ac6ecf076a53c58d268089419c00cc399c58200212796edc8476047701e001e0e040403b92ddd4575a85c205c30761964f81df2251a86c4434301a840d5c12d62be931223385376c51db075291da87a78576e07b61bb1017a533521a0b56bb31ec99299a0b82e10844539d4b096080085ec47ff8134009a409a604d383a780ea00ed703b683cd80f3a0f4703d2a3d381e9e07aa07ab02018080a05f006830d95d0c3c05301ba022878143e0f2e5b28079589470267c0b4c37215b9c8d981173ed9d66d928dbf037501bd41bee0705070b838981c5e0734073d81d186e4a852e078722e7c6cbc065a5b67867d5b68c15816cca05441b250f0e9b56adb251b7e06ea037a837dc0e0a0e170713038bc0e680e7b03a30dc486bd63c3a196e89261b70a153022888d2f434301ab8499890ac436e236e80e8036fc02b021510151e0798466ba29190c940c970cb10aae1b69a2e380f44b6f613c407988274842b1110c06dc46dda1b811b7406de0370837fc0ddc0e1f0387027b96dc604ac42340a5b553f627de094c04906cbf0cb75b6a81e610a88056042e50db3c58160cd748560b5d8194e196a6d9885ca1b6784d803ebc23b545b50cb7453d0339d796c1581151e0a8e6d8f0dbe085630db865ba1bd41c5e0731039a01d1809588cd7425682ed8276a86840693819286d6605e9465b2682d624410ac3a1305c205c701e89121c0499421b24cc879721729b54c36f82158a5ca6cea0f0e5b4301e61581635df085606f8032c28dbf0375037dc0e0a0e17038a81cc41cf607461b460da35194e065a43a023a191b7406e1073701c096ef44eb83cac15180a8a04ac4dd3a742463d8682e093c8a7e08e82141523c0068406a72353d0d6206860687834bc0da80d5e092a84bb0274a155a196e9d964225036fc3e121be00cd481c54093a849c49a90d964105e976c4244019898da42e7c3b2c8dbf1a4f21511b04c14b8787428b9027c1d011b7406dc09b6ad7683431f1a8dde224589ac4d95449e8d93e143c0a1f079721e550a60099f476d360804ef814c00b4c05ca6c93052c0f31049e5b05211a80a2a360d03d02d89c4eee8436126603cb922f8114549f8a1b35229e06840343034b80d4c1bc0436c014190a0a8631045f811940a942de75028a12950cda0454023e1a3785c301e894a001ffa4faf08ed464ce360c06df837dc0e8c24cc0797245150f2a86cc434201a980a0c8505445f814f814fc2bfc4e0b0b95c3cc42d5937941c5964ca38be619e3c3a14ae1e621574250020bf07444747236e81b8c0ddf6bd30cb745d7817608f2c1564156e0682080121d110e8a87465717836e80dbc0dbf06ff81c180e740e1606df299a82002b6304248205a172cc33e192e16fa0dec5bc21ccc873446dd036fc1bce06f12de105ed431c0182431ac1c591c5e8dba06df81b701cdc070108562dde9aa88d729aba41001093c8fff023e023e840960b874252a2059177e08c712fd040042f623ffc0f6a971607ef2d6790d080d56035881b300da035ac42a6849550da886d5436b21a181a1e068806a7034380d8a06a504fb048300a0a88164309358282f62155918f685420603018c40cc286d546d72343c0d1406a9034d019209fd412791a5c0d47035301aa01b4e12551ac22150414fc05420252a4f600cc2847c03188175418f686cd4d1ba1a18115e0d3f06ab8146961d426de0aac939a6aad08fa61ff040042f62155918f68c0603188952d0cc2847c036aa343c0d521427200b0fff03df2c36d1b7ed34e1ffe055502a6045111a5c8d2f434c21a650d080686068781a200d980d4e036281a94251a07e95aa8236fc0dd406f51aa88d5580f7cb4d10f6b05ec463da301864528612207305a46a9f0b9732c30fff1aa625c5934bc239911ceb54046f3a1bd51b740dbf06ff836f826f284f9421114b387ff8239911ce896f02d2812b11fbc88ce19cf2ce81116c339c46dd036ed171e06fc06ff838f80dbc04fa53b381c7409bc857e02b6858d87ff8d3580f7cb0d4084a845100f6a97561a8b013e909f289fe046fa10c8486a8dbf037ab51186ffa1c051b740dbf06f3812790bd88fff03daa29dc275c97160256219d41fbc897602970129508f834f0467f049551b4e86d543420343c1aac06cc036801aa40d8a0c7a4846218c00bec84e409ec0192051bcb76133c886cc4366a36790c6205d5034201a180d1031f00d1ba351c0d4c06a8069f8355c0d7206d806b30b7e4217688af09ec01469191e26de61b68dbf037501bd433e28cb7453b814f0275cb10502562afd10cf20cf7031b011a011be9c16027f020bd09d463221ffe2aa542e102e1837c0196147f3a36fc1bee07b5424f23ffc14ee13ae44fb012b112ec05e50252a11f0092c84820262222fc08d00a0e0f7d044a1552a1708f7b418e008d01bff4473222e82d644cd826241bd41c5e0746187c2a508ecb2c48d8a543ffc08d42c2542e10d0601fbc85301a41ad2384be2d2160e8887464747236e81b7e0dc606ef836f80decd0221ffe33fe680d05a607ff8d09c0f228b8607f3ad1e10abc29f946f3ad03c37acd04c0a2a312407ff8d1340f7cb0d4084a84500228819f1445d042b037c034601028a9f71117e04c2025624515095a06cc434230fe824f229dc095889760252a11f0215804005028a22fc119c082f4d5a0451508300496436622059085847663ff490ac0caf06f801b7e06f803828385c0e8c07490a01ad0c813ee343b13a52d0ac151c115040a30aae1a1b211b4116c20fe142d20514467820bd0ae4aa321174342f5356a051865ba1581151c0a8f679d08cf0234020bd679012b2099c342212f8814540894a9ea0e8887464747236e81b7e0dc606ef836f80dec1da637cd059105a784e7c0a603404455f097c50e88874646dd036fc1bfe0dbe039c03ffc2158abda1ffe3405029707918ed3339587ff8cfdc67ac0fe745c30cfe43c8c1454089419320cd486f819cac145408947bda16dc33f354fca7fec37ac14544ea29a0a036621b350d08068606a381a980d840da7035c83ffc0c701ffa46df81ba80dea072803a3016b0624410ac09a78239d11cc87be422a022fd729c3ffc0fd28fe745a78c364099c2c2545c3079182562335d0bb8763a1ffe0fde59d833c682ee01200cf2c98586782a54c46df81bd54fcc95311b7e06ea19d12ce790dc48dba06e3037fc1c7c073902f6ab3f0163c858e427ca15b567ec1570157433a4436e21b891b740dc6071f01ce459f8056c163d0bb70ce9266746df81ba80dea08e6534219f0847329de4cf84ce404be20530173603ffc0c50261566c10fff187c01271093a8a5766c7074443a3236e81b7e0e3e06df01ce13a844a91187e0d87436221b151b1c868403430343c0d140d27035101ac40d5c0698036a81a24228812550d280cdb0092c848504838668820c684f0429c814842ab41001093c88fa023e02059094a84e109762146027845dfc3e2ccd4d12aeccf2669c8e3e4390a1c891b7406e106e3039b81d0c0e0632530b1e42c7215b4cecccd450abc9a0a669e26414ce90abe4d05330c458f216391b74056e06ff89908417c13784f7c1b712c1a049c424eab9b9157cb9da0bd08abf179f0dba036e2546999a21de01f2e089718862b529157e12304d270cb75985229b814de077503ce02538199c099f134d014544e928abb12a6236fc1b9e06ea039881cd033e088e6445b0cc551b740e3e05d7015b00bd0858c539d8b9f4234c1b701cdc330c4417ab3f00e44843206e30381827cc1b701cdc97960bdab2e4426a013540edc040e02fd02eb80ad80897197da2afc1574055e0a20a6939333236fc0dd80701065ba145409ec8abb052f82f5d1ccc8e6746dd01b781c8c0725073b016405018968e49198337c0902470e65c232e004cfa674996fa267d390c97b9157e269346df836f92a3432dd0e680746171890d9826402d396fe432dd2f060dbe12a32ddd835ab2c78246882f8593058888a0221e809280d07434201b418b2c84542c4436f82158525e0a88056049ae812b108d0cade196e866c03188335d657219ba13ecb7860ba863a20a8273e2178e048e656504ac4a5382f1c8d64c2a82f4c15d033b8a3c40b11097604638c2c90bbc68c2080085ec47ff8ca5d0cfc125546d3a1b510daa868403430343c1a4e0d7606c301b14092c85f6448323b98200217b14ea29a0a036621b390d080d0f06c381b240d2a05f6424b210a80858048505a3a18550cec5c8a0bd885f6521724ba8362c49551b4e8684202b30cf0ed532671936239b91cde873846dd01b781b7e071a072b01d001d1e071d039701bd40e8cc7a620b03135028a8c9813ff61d1a1ccc873446dd036fc1cdc074403a11e569891079590e80874143a123a191b7406de06df81b841c4e0712038132368ffd236fc1b9e06ea037a837dc0e0a0e17038a838bc0e680e77073d81d180e920e9618f6a1d010e828e8646dd01b780dc206dc06fd81cb41cdc0e570381322088560c4642a5cadde188c0c8ac0bd2b0b245d78176014f662ce178e0bc6636905ec42fb231194a88361e637286363c570907025d223d824b432dd64368536053701dd53ee4c849905412790d9886ce43420343c1a5c069518fc84a5865ba11e008f2047a190622f19858495c1194c2dfe6408257045e3812b10a2a10ac396b0cb7433103298178c05e95859217600a902785467d2205d8fc411f024b417b50a2a10ac0bb1a41605bbc3119061b09de86c3a5618362cb8c9721cc5fd8ec41969632e32da0a2244c6196eb1da066ba95c10c940baf12ff297e90cb28c4e05bb82d990b68859a04238ae6865305d418d1cc66920b08c4e0312039b91cde873946dd01b781b8c071a072b01c740e5c06e205ab01454215820dc636704b44d1b834d920a446de0d7406d206d381b64346006510330a495433c43298178c05be45bfa219c57dcc3f4256432dd0c7031a3066ba98304ae08baf032ca2f1c4bf48b770256218d516cca9c4045b99ee865302f180cb285e9585922d7830c085be42468afb832d232d9194c0656065ba145441b831220f2b2335d21580e6e4338819240ce00dba02b0262dc0df80dff02a4a13e509f49e3d0284813790844237e08f00479023d012a0081a04100f2b239b91cde8dba036f01c681cac071d03970c2b462d4065a465b21950194c98320c480b56057302becfdc4c5486c7419216d242d7929ac32dd0c700cd743a22c5711b74073a18cf074443a2a36e80dbc0706070b039e8140cae560557050e83450725538c41534339449563b1ab0ad0300a195186e44db586b442b00a2a64a616ac97660d44868406d38495426a2351a0a28281a0bda8654061785be986787ea83a223a391b740dc6073301bd88f54267d619c379d0dea86f646dd036fc1b8c0740039c03a38ecf46a011b7e0dbe039001ce034be6a261b0e93910d890dbe493081b710dc48dba06e31f1d8200210744dbc36e81bfe27ba206c37fe20b0b5da5b9c17b6211a74ee0c6231ee1a0c065943a023a1d1b740dc6036e0379c1bcc60ee0bda856402b281f781f8c0fb756e487da836e21b891b740dc606ff81ce5878cc3a82fb4c3f024f41524e73c34b81a8e06a6186204a582648265c25643ffc09f2adde04df0b7643e2c17b533b413f209f504e902448b4f95cb412720bd886040603851e858f21639108e5a160e44a66546e3021181c0c13ea61b617634818a809861785c0828926d697972eac87ff83fdc1ff4c24a61a499d420b10fff07fd10988cf0867503850767a61928eaf03b2014c01a0c253f617d0cb75861214d814dc07d5618709f65b3f0d064fb930a602250b7440a621f5e1280094d91b7e07460c1da377d1bcc8dba06e3039b81d0e79620dea07345d230cd745e7019282da417b5192c19ef0b6b0baf05e7062cd155c13120bda8cb74314818b418bc078107a783e9c1ffc0bef05fb033180ccc0d0602988bdac0feaaf6c03f821129843cb951251a8d874362a36390d080d0f034501a440d3006895e732342129d8c1450c3c0515183aa1b711b768dba036f0377c1bfe0740073f0127109f2865a42930cae9836a36e81bbe0dff024e2127509f28866209d06e606f381cf84a6c8dbf0713038bc307686f246f321b841b8c07020743813e909f2865a4657213a427ca09d702928237d105e846942b021370094c29ee20e82fc742ec0bf585fc68dba03720379c0df4071c129b212b11b7e0e2607178bfa8093886f2437081c080a2a04004a8f270b4179c157f057382be81efe90951817215a4600a8816447f9338820021621602e063e4829031e920f28cfe02a802a980c600da7484621a10137c042806ab01b4009ec88164324026bc0834147a080086cc43420351c0d4c3008040b21060105e94a7021aa131113ec09be029f05058200211900850475e08008acf02b486e85102c8c8e02320bfc84ea29a0a036621b350b448684034302c981b4e06d816f399e382a6849550da886d6434301a201a9c06a520fd2e5f4260025fc0a2a08df42b02116853dc377c0e80049c424ea23fc0b62082f432ca245809100cae42562baa073f41b711b768dbe46dd01b781b7e0ddf03a0039f80dea049c424ea12b10b6204892a5b05e942ef0bf010db899c246dd06834ceec55fc15ce051511a00bde00b10afb346dd0377c0938983b4d068bcc837a41001093c86e406f381c701cbe2536457d017991b7e0976025306834317e89860e16814e011be8f7f422a04254094aaf8d42aa849551b4e86d4434201a181a6c06cc06bb031e90b42ac8e059382059083412d20800a7514d0501b310d9aac8e034201a18102c8d47035301aa01aae0418041b01068105e843544df027d8200a141608008acf02b482059084c082f447f8127516ce8ddf42d7236e8394c2eb978a42db808942e8146efa1bc10de286f246f3236e80dbc0dbf0370837181bce0dfb0396838d81cae0734038103a1c5ea22ea407ff81fc15e6c90820c3c065a465b219585e700515080fa13e509f4af33179f2176016bc0bce164c012b113bc848a021a0b7e82f4a2f1c16ee04ac447f0b678840ad5e85d70ba747b7417111afc957d1aff042415cd06de039805e6822501455028cbc88946c7fb02f4c37fd0e02870246dd036fc0dc20744039a03a184bfc17a61b0e86c546c721a101a1e068a034881a600d12121208408235933f804614c530cb7577ca1748174c0ba703b081e900fbc07f907fb0331c0bd28e67439a21b781b7e0725072b839d80de20b561753814c45d52849d464b016c94064bb81104e0414022881148114e04aa03b301da416ac0bd7486ca399d0e6a8dbf036f01b840e8405310392839d81bac059e4239214513e5432dd5d86879c07cb81f540fb0066405ab02f5d1ccc8e67439a236e80dbc0dbf072301ca40e4a0e57073b01bc40b5c2ea702988baa5093a8c9602d901641406417b55d8085fe5d492eb105ab0b03d17aea5ed06df839991cce86f10396036e80dbc0de70392839d93d0414c42a68874246df81cd0c30cb7296e3c3b1c1d9c79fe4be8435a0dbc1bd216ac1da64cd80bd782f6a32dd17f6062c031702d593dbc2d597414377d0de086f146dd01b781b7e0de706f781cd05d2411e90bd308fe5b4512000bd32e8c432ca2f1c2d3a1d0a0cb2874043a1236e81b7e0de7039a012b10bb02f5e4392379e0a2aba022dec41461a0c053052d105a53ab50af70bcd0b1e42c7213e509f484340212082f836e236f91b740dbf037401bd411ccadcf11cf06dc4850a66b82f6a1b710dc4972046dd037181c7c07390d2882c790b1c856d061b8601836e0379cd45c12710e0486e10de50ddf46dd01c3051742478417c17b50c70b7325b94b6be20fc849e47ff815040a8404a54330a17880baa063105a3a2bfc2ccc100133f60ae70dda85a282f629d450d9886ce43420343c0d400d8706a30b45009e284f2570c813a10bec857502b405889676914585eb21764912c2d58a27c9d450d9c8d0f06a3013c909e2ae190200217b1394a063e4abf81b315876068403500361c09d085f642170303c2c4410010bd8861404e3041d02afe0588441f8816855d8400924c268660cc2a5a4436a21a186c342d5c5c0a8dbf03a304008d40417b51b7c0720039c0b3f00b1c8b1e456f02b7d2eec553c20e8113d5b890400424f217b114fc055644fb04830141c8505440b2119409c804a542fb2259c09640630056b0599824f215280a8205420252a951c330c17b1241827760a0b1cb209f50701039c04de559f872ca14fc40e618fc9052031899e48278a13c908009a5d0bd90abb565f0d065a8704b5298104dc04dd1a09830b0c6e8a20ad68883a108182d4a64c852b8f8696de8553c3e3c08d6423081188268804004683834b96d8410010aaa1255483a0369d1b5c8684034501a440d3408d64230811885aaa205a20e82da542aa849551b4e8dae434201a280d22069a4a691f1e5b090d3e06ab133a822f0176814ee12ea0a82283a20282d514327066182890658532bc2d7606df89d6d0e0a07465b17049e42ab229fc0a8004a54330a1754d07468b0200413a40a88143106538195413ee1ce73879107416bfa1a100d22139f4a690d2e5aa5049e4df00b1154e948976029f04714252c14480e808e8646dd01b841cdc070253670499424d2100111ae88d6420e11d686df836f96afc38bc0e6810d945eb232dd4a78910d433e136285138f6f92a3254c8909253486df01c040e4007380ef3820bd59f8275609f1049e4252a2d3882e4553d29a412790aac9014029c81985094a85e0391305ed42b2015940b181f6a4d44369e25c027ba0a24a5b608d42c25169d23cfd16ae9cfa0912049c49070a4e8a5608e6969aa3bb80ef28b5702982c2782f6ab0b45a2a856402b28747c0fb48515044b9232844b0163124648e3e471fa1c810e42855c028a036e80dbc0dbf03708379c0e8806e5037501cd021b286f205eb2127512dc49760a60b3d637fa17b20bda971746df836f80e020720039c0b3f0163c858e568321090183e97765a0609ef421a082f82f6ab3f0163c858e44f7a15c00c3a180631ea17b617ac8baf244b0c7a4318017d909c8423258642cee450f0287c586607bc51db07b291daace7836621b390d080d0f06c383518955cb2710cfc0cfe02a6815400aaa2cdf561987cc964e819851b4e86d4436aa1b591b5c868403430343c0d10068a0693834d80d7006cc06a7035d80d8a06a5034d0b2e166341ef11f9c8a2657ed0515129601ef132bc19614cd486f801b7e06ea06fb81c141c2e0e7b03a32c6182002127958622765428a8ad0432c285a405ab01e391b7e0fce439a031e90c6007b244fb0463424180a0e48e0a1194094a91c449e2220dc164e957658661faa0a2a252c03e601fa9645c5bd820a28ddf46dd0379c0df404ac4547011a0178ea9920800884e02148b47824f29d955682195e0cb0a66a437c005a405ab01e391b7e0fce4375037dc0e0a0e17073d81d180e92275153ba841d0341406cc4366a1b390d0806860687834b81a8e06a606af8361c0d7206951622a25d8094a91c4563001ef13c7a1eca0bd88cb75629a317c0c6206300cf221ec90bec867503080335d4c187826093cac4d5621a175412ce118a33c90400440b2119008500429083f240242e2455a6095884ad3b090400441b810642ccc36f91b7e253c4886a2a3c9b441b310d9c868406878341c1b0e0d460d2812ab85abac279617a2d5c0a2a76ae5682052e0f1d07e507eba2d5c584e8aaf02ad27dc828a8225d2a7417b11ffe0afe15d6a31fc0c800c86065f032fc1d9c0768078381e141eae0faf03f281fe81ffc0bdf07fd2267c0a2ab03a16ac999a57fc8a5602972bff836e236f90dc48dba06df837180e800746039c84160196c9a4d0cb52b411e4f2bb006832bec82b024d7409588bc70989049952808a4785ab097b5346c1ba80dea0e2f0e16a12b108d00a8e0d1708df84ef814c056280f2755ef245010872087a0683a1a101a7c0d5609f8a1540d16c8ed4576e07c051902169016ac07f155e0045150a9a055002aa8af351a0e8684069f03558d16c1001576c868406970351c0d4c09f6090602839102c846502b48491882ec10010d9886ce43420343c1a0e06b6058b29b3492b47b9c7b7c10011a4e06b5024d22c594d9a4536143e07c051dd0f6f82f623ffc5626862903150315818ae0660076381d940f00078203d401f500fc407f803ff02f780be20ff744cf8ae09143c0aa702aa015440b4c2b9055c32b8f958b87928200231dd0d9886ce43420343c1a0e0695035b1da488a02341d0d0806cc4d952b66095b0ade1562e079248a02341d0d0806cc02d30c7a95ba229585682052e0f250400559801e490b4c0c7a436621b390d080d0f0683834b80d2a06b608a21da485038ad0119f6054d0553015545692053015a081e490b942b58028a88ed4eaa4169016ac0c7a47efa1b310d9a86ce434201a181a1e12b5435c81b040d2a1f3009350436159801e4922809098428a814c00b488c820a2aac52240886cc4366a1b390d08068606878341c1a5c06a0035301ae40d2a2b2848a001e490a2aac5e2004874443a323a391b740dbf06e32431824f21ed90a282b1703c92451056340499424d245d123aa84b104af82d3c2cc42a5814bc052c562d053156290505490609cf8225212287ff8a6ac0ff80ffb03b103b181dfc0eff03d301f440fa40fbf07f78a92c0a2a2a6d1552814c157fc127132a69cfe1ffe2aec54fca379d0dea8dba06df837fc0e70152e4bb1aab3c3dac1ac50d64868406878341c1a5c0695409b2ad642c88169855cc907408a027d887ff81e45551a8cfb12f8a55fc4fb09145436621a101ade0b1f0ac9a2b9c1fce85c833c30fff07ef29bbd169e107408a00ab2c3c8c17b5486a89ba0276860187ff818e02afe2aaf467d815644be2a751552b01d110e8ca4440366236e81b7e07be4342037fc1c9e073814b901a984ed885ac03e2a26f811cc8a7e27cd0fff121e02c3915ce0fe742e409f7137c0195313c51bfb87ff81568156c0ab7154903f794dde8b4f083a045000f22a43c0abf82c3915ce0fe742e406f8032647a0a551c8fff02970aa343c8ca9c10b9aa9ea0c7006ea072381c981cee08df42c8011a0095884b9053d012d8167c86344d04226ec0e0091be084b19a90df0064c832a6049c42562122012fe082f445b205187ff81e454ee29f2e086ca93e0bda8cb7432d232d90ce21a4d066baa96d2a44122826241d111d1c8dba06e301c580dec29f90ac10c8f0c1105ed45f70307813bc27ba0aeca5960dd08dd646dd01b840e88071812f8856087ff811280f22852e4f970fff050f0287c154e055402a881ef90f6a853014fba10d8089410ac53bb81e450db88dbb46df21b891fbc8dba036f036fc1b8c08ba0374037fc0e2c0e16037a81d180e7229f912f8832dd543c84680256229dc0ac08a8f02850142019ae8c66412d0cb742392169020b02a11455702a38151e04ac466ba31981776064a24db05ec42f6a158114ee04ac530f825d853f609ee44eb018050c0405f642ba016290d6a8d6e434201a201a5c069608e2106384f3827e850b41330099412b253e684cc026507a382564a72d117429eb4dffa233c486a8dbf03a325f194ef06ffd08d008cf0417a1370486a8dbf037a894f4c89c233c0a121357105f0cb7436e236f91b740dbf037401c180e2c06f503a30237d08d004ac453b81581151e0508066ba319828143ffc1fbca6ef45a7810d94e0c285913f613da0dd406f503a31e3287ff818e0458a0791452f8a6c50b588e4f4394236e81b7e06dc073701c05369c13e5421e13ea535e175626ed0dbe4981a36fc094c4d5a133e298142d202d583cfe242014b603edc0fe40ef603d083e780fe007ee03e703af81a0ca66641fa93ae0a60298614c922878143e0f7a51db8f668abf8a60d3e2829870200217b10b148b1653e2a15d0107c9c6620e845020a2a1ef802972789878f21454f7c4a5a852d8279213b903edc0fe407a107cf01fc00fdc0ebe0298014541a0c23b546410dbe038081ce02ec69a432a5d054424730e9713b90ef782c8a95885cf9fee8a9a2547c80fc1128a954193030ac209c0828045102290a510239417b50c700ca7067d214a9186c31be0862448a4d46293a148521054082c04a8025483c180f0c0d0602e5294c829889378298099a51ccc873446dd036fc1cdc07424be706e84375237591b740dbf0370839b80e880742039a947684138105008a2045204530229c0954095603a601d600ecc0769028a811c90dd086e946dd01b780e140e6e03a2038380e4a0ea642f6a32dd521c0cd75486018050c2005a6148b01d51151e09d6142d0a1f0abf842604fc49140021b01d3914be84760bb20c660b3d063204dd050182f6aa0c5143c0a1f1478a15900acc0f9703ef03ddd221e0d06147c811c90dd286de0392a8f282340a3cd1b740de702562172939e41c90175c16760bdaa8d8426a0135409ac079c03d201ea4081c0f2f43cb222e851b2844a068309b654d92846806f3a36e81bae070613e401205384c9fc0a01c17b5196ea8361462218b00c5a062e062f033581efe910107b7282591b7e0dbe08560239d0dd286de03929414865baa28d516a8536053783d7d215888ba036e236e80e0c071604ffa13d41a0c8372215886dc46df236e81b7e06e806f701c901ccc06f5072381d18514c100202981f5e83e0a1ee11a0c79560bda8cb7544b8a245190e064403e0a500d1b7e07420683014c1445c32dd0a6c0a6e05378333850fa1eea4da027bc08010a23050e41eb61174a2220b9419660d0806cc18ef27c74473a1ba10dd28dba036f0379c1c8c0def039281641421c3d7d117408e7437421ba51b7406de036e01c280e780e0e507114810a12851fc28068dbf06df01ce0272ca68d437421ba51b7406de06f3839181bde0725073b0164050880bae02f52a151116c045c0417a12b1294e04ea0547276b82f6a32dd0c70059d42cf218300c02863444eb019880ae4082f4467817144ed68a8e0bcd08ba05d7032dd0b3a85ea42cf2319819ae85e40256229dc0b6012ea41f6a0f726e907f907fb01ed10a6026ac3bdf282d4683017280a2a9bce50288532079b81f281f4e0fae1412a1729365ca089157c2813200505ca12f68999934dc0dbf0380814544ddaa7c742ed022d82254082f53b788e68683280883a223a3923f08dba06e301ba00dec9b960c70059d5377059c843309de865ba9fad086c05ca13fea14d814dc079c07cb81f540fb09f724fec8fc603f309cf022540515088788e782f6a9fcd0bfc9fb24fd887ac1333236fc0e0205150298127b828aa7bd93ec21db01dce0eee03c081e100b9405154e9f044a2a3d05ec484c056813e18133b24ab0b9f028a814c00ac093b14e9505ec53c8249551b4e86d543420343c0d6a0d0e0362816980b149f0c2b0327124f8b1090089690d6853b89ff8473a47e9376c10010bd885a60abf89da43e281ee80b15048116cf2669473321cd51b7406e106eb277b85d702f5d1ccc8e67439a21cd51b7406de06df81b840db80de7039281bc41bac1da602ce2167941d88572022e01570294e239a4f3827930ed30297d076417b50ac805660567017e40b38859d45b3222e8896c1eb134b479fd169e1d7a0b4c157f02c5215d0ad042e7c3a6c2e7c3b54152025649dc878f424382914454c92ac169875d432dd0db80de7037d01d10294e082f42562335d091a420a11cc88e7445b01170a53c1645377c309c4e7c1554228892774ea30b4f4841276e228104e94edb04324ed905a620e90544149f05302ec70e070385269882d3055fd366c17b517dc137a0a2a05300ec3241610e70873946df83718205486e2215906280298065a855f0400941d611ca0868163a1cdc1806196e8669044ba52e82d2863e8d28a5e29333297b41b7e10ac029819618298195f85d702f5d1ccc873446dd036fc0db80e6e03900697d2f3c130025649a640a604ba208b8439a4e5c86dc46df21b891b740dbf06e3038f80e480e47039c84c940b2050320c70082f49cb2233c0dd086ea46dd036fc0e14073c039001435264031ba08f0047a03c302eb80b92056c05b3a465c86cc17d91b0e86c543420343c1a4e069823510400537a2155424aa8da743420349c0d6a114709350bae02e502f5d1ccc8e67439aa36e80dbc06e1036e0379c1bde0dd602562117008e488e7425d2217c14ee0796105f26f04dc5053041b31a6e082c1d8682d31ca085a7a52b845d063485eba46951ccc873546dd01b841bce0dd604732239d119c4542080085a60d5a055fc27742c5a0e8c8dbf3eab0fee45c71534845d09b25206e11ca1b7c0701039c054b920b0210f09f307444a12836e8a04c16980aea162a4bda42b20b4c31de4d7c86e84374a36e80dbc070a0707027fd155c0a7709aa0a168239211a009588a7704ffa1c191c1c87084384a36e80dbc06e106e3039181cce06f907271e558234253d865ba17440ba407a40856234180db890a10bd51f5c093305a63cff06d546d721a101a1e068a0693834380d348136112e1f36112e3cfe13ee285a0b4a3f7a4d2817b60b4a1d7a09aa483e196e86f5039a0417d0ba205d2179f26894a0904e594cd852b2272c93d44a5e912a84bf924a91a1134b822e022d8803c32dd4cee85d102e9099e84c8285e8455da668855f82ae84cd02f3e4ce88aba1322905f82f6a990d4caa8abb03128313cd37c267814be12720bb42f5e17ac84c1263b0bae17af254d0e6907204c5b07464c8d05ed471f21c850e448dba0370837180db80e6e037903818105e849c4433063d427cc4870371498114bda100243a221d191b740dbf071f01ce12f1416311c7c872046dd036fc0e8810024baf0de7530786f592f6a632821a04f9865ba17440ba407a403fc83fd80fdc85e942d4839990e688dba06df81b701cdc98ba4c2625d74d37036fc0e4097960e7097960e400628162f10ff13ff0400424f21b151b1c8d0f034501a600d1204a5482e081686c3a1b151b1c8684068781a281a4e06980344a04d87ff8289c3dac289c3cb42af82004874443a3236e81b7e0e3e4a9305ed465ba32580c9449ca0dea07340d3a0bd783901a7182d4869b84baea5ed06df81c812f1432dd196c865a43251220865ba2f18178e0cd7425621928a02415c45b342eb839b67962196e8681067f8cd792a3236f9237a8dbf037a81d18354643660ad813252d1d05ed52a3063d40bda8b1e42c7215b40adc1a810c030b1e42c722b78cecc974c7db41bd4f4041bd40e6807460ed390d992e625cb835c21ae50d08068606d381b34854c289c3d8496f43df01e323b2c9f090df0036fc0938849d437504d482e7e671216ae1c44344b05d40bd3255603eca96590cfc125546d3a1b511b5c8684034301a280d6a06b806bb036180d34259f42e102e184a0023b50cb0a36fc0e6805a147ff817780bc485e944bb1200824f22c390c720b2f42cb22598094a85a144bd85a291da8961c4b1807dc52c5a1a100b9406b80366095a0cb0c2e392bd41ae81b4e066145df19d883188172818f686cc4366a1a100d0c06ba035c81689165e88bf022a205191da895b50d0806ba06d3867610cc285de033a86588196e873403a3133d835c01b30228a861e0ec6a36fc0e68074603a4895843d842cbd12cc175a196e8c7b462f878400b4485a1445f8177837fe85e9422a1dba857f02d5c28501a8046df836f80e401a5f4a93102a46df81c812a4c1559239c44ca3bce4de60ca418060baa19ba088a0449105f06841b2f0e66439a236e81b7e83963ebc4db61b7e763614ee12b2388c44361ccc873446dd036fc1bce06f141d910a10bd30400424f2235911ae8456045712f78a9a25af03a142d5ced5c10010bd88fff128aa15840ac40eb7077781e780f920f9607dd83ef90fc207e4058b255fd143c0a1f07bb21ec1133e8eea080085ec47ff8932d09a004d204d301d401dae076d03cd03cd80f3a0f4703d2a3d3c1eac040502f804a3927bc44b8693c379d0dea86f646dd036fc1b8c0740039c03a38f2c4267c0a6024e8433f033f80aa00aa6092aa369d0d0806d003241a0282f6a84a4463420be1a0c23b51271a287c49983cba49980f2e48a7034980d4c1bc04318818f923fe86ce468781a540b941f5e0df0064c815ce183b0282a3c39152c054c02a091a791de079587ff890800ff80ffb076303bf81dfe07a603e881f481f7e0fef125a218c00ad00b16435aa1ad90d080d0f06d381b3824aa31de1ffe2433124c092650a6004cc0265013380958879146f3a1bd51b740dbf06ff836f80e7010ac082c054b909f2a10f03df214b8143e10740abf9f2082982495833f033f80aa890b20bd88cb747ff87bf90d6a86b646b7255fd0d080d0f03440287c154e05510683834b81b0e06c906d381b380d2c07be43daa17d90ae80610063ba18c40cc286751230a42b1089406dc46df21b890f228dba06df8371841d2849a4fae01d000e8c073907f3a335d20b0064a02e301a0465b41001196e86380bab0911019ae86811224020590830245042750233c384088e646df81ca02d6418e03d26882f46df81ca0275c85ac0547130387ff81098485e243f3d27063803a2250951b740e4f0b5907c546df815109d7410010ad2081642e6810983264135233890dbe08561e9387ff814503dac377c0dec83b20c9a68520bd885742ab5040042f62198520e80da7436aa1a101a1e06b5036282c593eb0162a093c89df11da214c814cc0a67029a014d40eb00ee603ba03cdc0f9407d007d383eb809440cbb02350267c0a2a23bf11f2034180a6023b511f0a7bf90d6c8d0f0367018f9154c055511f781ee50b941f5e0caf06f8032c28dbf0375037dc0e0a0e17073d81d183c7a3d7a080086b546b721a100d100d07035301a580932849a48f811f9821b014c047c021221e2d1140421c8341d0d0a8689434201a180d140d3e06ab01ad40d9806d00348035381b1c063e455308f2147940b0e4815918d82b401920d16c1198478685680f8aa2c9863d417b1161c8574081585f6850f81ee547743d7a1a0c05303dcf0530476f042a02f11a30868307b9d3ebc42b20800849e51c5a11d008ea04760477023bc0e98076c077383bb81df6078103c2010080808093e11c722498356e099f028a88e65154e0a9e02a89b668d5d255fc086c16ec42b402c391a0c05300daea2e3815ce1df20ed4899e052f9f198faa083d5086c210e028a8267c46e48415020b011e008f204a9078301e1846f29140483a21551162c3b5914be093646efa36e80e8810023e13235842aa0495520e80da7436a21b552280068403430343c0d6a06cc06bb01b14080085ec4815817d90ae80b0e463d215a4164c210144271dbb8298017b5196ea33945ff02ffc190e0644033401da41a0c05ca032ca1d011d0e8dba06e301b701bce0de60c1d88b143ca41ba130801baa1cac8e5746dd01b780db80de70378183b9193a209c082804510229025580ecc08df437421ba91b740dbf073701d100e8410023cb109ba0d0405019190a1e900fbc07f91162884883c848aa518fc1728eaa48b140f1a0f0f07930341918ac13a8119e1c20427ca1858287410010bd8a2c7436621b350d9c868403430343c1a0e0d47035d0361c0d920da7035c8363c0d6c22d90587215a00ad205f65080a18402af2084e021402d1d0c2a866142ef0325c0cd80cb7431c017283ebc195e0df0065851b7e06ea06fb81c141c2e0e26039a039ec0e8c0e9602f4a335d0bb004ac4c59a152019f48c6f4f1e8a7b8200217b10b00042902ba084050bec8419041b018c02154860842cca16800cda22c60f8ba27d89ff418f9143e7c5e228084390683a1a151a1c8689483a21a100d0c0d0f03450287c0d6a06cc0348035d80daa0d8e108b2160018ee863102ca82c980cc29f0842d0a1784233417b5196e892605cb0892d17f605fe0316018b418bc0bf6033303418450a063e450f83dfd1edca09646df836f81bbc06f10a9901275093890510de5223fc0de890230417a1b78311e08cf070b154c8200217b11ffe06cc4366a1b390d080686068781ae80d780d7b06c381b240d7206c106c781ad80b5a209346df81bd40e68225c42c0010a415ce05741080a1fd50bec8419041b018c00c10859942ea019b40bac85e9425691e98200217b1161c856802b4817d94202884e021402d1d0c2a85de0c45a17a5143e05d80e168f7f8683017b54294856402b282b38432e8a1f054b82a780aa20f7743d8a5425438221f707dd288bc161c86b5435b21a101a1e06bc06bd8369c0d9c05ad3f6d040042f6215a00ad2210144270213c0850220f434201aa00d780d7b06c38369c2a6e85ad02fb2325c0b72a2014b06017780d9a8f8649ec01a182c920d3f06ab81965191c68b60bd886b50366087e0440205f6436221b190d0c0688035f035e80b5a1fa4207b0c77431882c980cc29dbb4326035dd0c2a8d0f1b2d21ea0bd9040042f62871c161c856802b488405109c042810f0a1a100d981fa3436a21b550d0c0d0f06bb01b140bec9dbb45930c7782f62341c0d740d8703648369c3c9685f64fd1a2c980b2415790d1821b350c2a866142ef01a18192e06d802df219b90e5a8c8e06dd01d0032cc1ad50d6c868406878369c0d9c7e8e080085ec42c0010a415ce05741080a3ee90832083610d821a100d981fa3436aa343c0d8a844e0bd88d8706d381b640bec9fa3431801b350d0c06b906c7842a90b328608459f81750191c066d05b3219851cae8678436f0325c0e821966080085ec47ff841d02afe063e436621b350d080686035d0361c0d920da7035c81b041b1e06d810b3a1600085205741080a17d9083208360318016650c1085d40647019b416cc866142eb239591cae872c433a812b41b7406de06df81ec51bce06f009d7262a8256410010bd88b0e42b4015a40beca1014ac8055e4109c042802d121985168e861542c901778192e053a0337232380cb287404b24836e81f0c872d0b96016f87dd417b5424484d4026a813580bf8127b5093837fd0e04863e46dd01b840d988de7037901a10093a849c435e035ec11fc048202d6812b1091418e747a32325c15ce16ea1a5c0da7036c9fe8826e011685034287c402a3cbe192e1966083408360a3d0d0605cf86f80335220d93e5108270228811480ecc0769068302e7d028c2c390bd8857402fb218c063bc2e381fcc7d8238ae17b6196e8536053701e701f2e07d503ec0267c0a2a0d060298015810b94657a08008440496588168275082f831c06820633c18e0142c850d44eb0c6e826e011684ffc7cf1143c0a1f055381550152e055104cf8341907542e58df344784374414c1068c1265257a0696489c9ef0873701d100e8479620e80874246dd036fc0db810ac203f0cb7429b029b82b0432dd0ba205d203b081e900fbc07f907fb20b6865ba7bf90d6a86b646b721a101a1e06880683834b80d7406bc06bd81b081b4e06ce034b082bd0ba205d203b081df80f4807de03fc83fd80b9405e9473321cd11b740dbf036e042b0cb0c17b5196ea0821036a2fec0bfc062c03168317819ac0766078302fd80ccc0f7f47b7282591b7e0dbe08560172904cc4dd046fc81340b5a20931e4d0e0f0e16a29dce50c36f80de20e7f024e2127520a20482047f86f290fea902306f3a2b9c0b728cae06dd01778c78417b5196e8bfe05ff8321c0c88066903b481e180b94065943a023a1d1b740dc6036e0379c1bcc10ac0c1d881343ca432dd40b48536053701d640eea079c07cb81ee91ebe8560438b238bd1b740dbf036e039b80e0210ac3dbb204844138105008a2045202e5081450894204d0e9d08df4873996182749ba8822a04b4824ca12690800849e423e20238200212790bdaa00844170135009aa04d603b701038082205fa02fe01e591e5e85ca100a83c3d0932849a4241023d83eb80f464ffc236fc1c6e071e03960397815cc0afb100d88074404404ac42568504c252c32dd0dec8dc6074707fbc66bc2ebc0c9416da151c046805e3813110b828ca637650cb74225049ed38860dff4380a36e81b7e0de70e1e270b50958867931cf1fdb420b011e008f20edf42e507fb81dac8499424d27d701df49ff846df81ce020b07636196e874603a487fbc19ae853c05d781928392619d20cea4d7e08941932126f04ac454715418253029dcd17c1279196e8b7e42e022f1c178c0c9702562335d095a066c0252a6240330c17b50b5a1f9442b201594159c07b147bba17283f6c8499424d2120811ec1f5c07dd27ef035008dbf0396039780e8405b545b3a2df90b808caf02ec02f1c244891e309591f9746df81cb01cbc0b6745e70b7e83c6a11282a569fa307dd22b9c3f4a8482024e2377d0de086f146dd01b781b7e074403a41f9582dca2ef89afc7e5d1b7e06f10396039780938849d4245023f8386a8ca605e305be83a301d243e7631de3f1a049902e507d7821581be00f941f17824107e180b941f5e0856064c809387c5e093488f60fae017280800849e465ba3ffc3ebc10ac0df0065851b7e06f8039a01d183ec09f670252a12b411ee04ac440b22f1c0aea042a02f4a2ebc19ae867502f10b47824f225d8097804ac4f66a29dc0bb064621ef69ee71ecf0dbe49309f26820021279090c455e22aa205a0ad205f64577881686df10ac82002144420e810810fa4855fc3e3e8b1642c5215a410ae205a0aaa125546d3a36b90d08068a034881ad40d3408d742c5222b808ac43062afe7bfa196e8c5f0318819850cea13ae4e0a2335d155c0bce03250674820023ffc0ad2041c047b82cbd165c86310bad136d0f849ef3836e21b891b740dc603a001ce4f2c47248f7847c6d273e484a0e8007393cad154f11ad0d2f094b044a05cb1b9783c4a7b9c3c447c482f6441d022807c320d0a8689434301a281aec0d8e3c910400458b256002c542e7cc99417b11a0e86854344a1a100d0c068a035c035d81b1c72a6080085ec458b216290ad005693dd3044a05cf86f80326419a90ca981271267e12b208009140058b216290ad0056908cb081682ba815d081ac7a792eac1e8e023402a3811be9edc46df81c040e701e833d270df703828385c1c5e0e7b03a3078f50ac086dc4371227f81b740dc606ff81ce4a97417283d6c84360856249380db88dbe437123d9d1b740dbf06e3039980e8006f503a301ce40958905802ec04d74196c864a2ec51be00caf0658509588dbf039a039dc0e8c074902e5066a40c7005d802f4a177824860f6749ae82f182ec49d090325066cc0c6a50122eac1e8e0256229dc116e08df446787a4d1b7e1c9442e519a986df01c040e70082f426e152e82f6a379d0dea8dba06df837fc0e7010580a97213e513744cde20b04ce632a616ed093918f409590400424f23ffc101c080f022681138113c0450025203a5c1d3e0eaf075b01d800ec487640767812843c108a1e050f815501d4e875244cf8791d215886dc46df21b891b740dbf06e301d000e8c07390801014c020b005ca3b3910583b3d08ba0239211a00b2004ac453b8176809748bd742d8059d82f621ae81b0e15810b450d06029805d583c8013764473211a0981c46c916ac1e310ebd1e3245478158114ee04ac423405504382c04c44417a2198d1d478c065bc789cf144335d275c853c05470725025642f18151e0ca619f51cb118ef0c5f0318018c40b9405ec4cb0a36fc0e8c07490f09017d90d8886c543430343c1aec06d505a3219850bbc067538290cb74ede235d90d0c06d40330a19d419ae864a05d7958282f62267c3bc61df0467d819f824aa86d4436aa14c00d0c0d0f06bb036180d8a05150ef9a2d583b78075e4eea85f687ff876b0340a3aea0b9477ba2eac4d160a6077b226881ab61a0c05150cb0a36fc3b6040aa0bda9acc46278307c58f417283ba810ac46df236fc0e8c10020298042b10dc48dc6039c841603b604b1e0c6076e60bd88cfb092aa369d0da886d5429801a100d0c0d0f035c035d80d8a10ac444b81b891d748dc6039c84160258e8b560ede0729c3af446c90ae8168a0ba82cba16ac11b243af242a90ad006b84c8da1a101b4e495616ac11b243af272c431f4173834c012f60d39101f822d082f8d518bd6822101118417c1629162c849a424ca20f8085a205a0cb49d9a196d065a4eca0cb682f6a32dd194c065434930dbe09b6996182f6a32dd192c064a0300a194866bc1928895c17b50e700742032d232d90ca841660c94335e258e10ac3aa90cb74ea2a19883aa607cc03f503cf80ef20eba07eb875d9143e07bc4ea407b28eaa216903ae2195f453b87b2865ba14f8155c0a8f067b01ef13ab4861e032d21d010e848e8646dd036fc0dc206e6037505d890e0404b8046fa11a5086413e6093c9095031f212950d98846521d5196220550b57097b069c51b7e0e2f039881cd021b28bd6425c82f18d17c6578151e0a770ac11cf642d2046c816ae07cc03f501de41fae1d25430f1d3a8ad08c7b865ba739d32bc19a90cb0a7424155c0dbf032d232d90dd40e0f038a81cc40e8c1ba7466ba179919be06560e368549865ba65851b7e0746066ba19b0e8f42d5c3ed432dd39ce995e0cd486585155c0dbf037501c141c1e07460e820335d32128c970e848196519be07b24e38022dc83041d011d0c8dba0370839b8e5b4287c0f789c940f65049e436221b150d0c0d0f06a701a600d4804a544fb01194507471191b7e0dbe038681c400e7007420e68a17b50ac80565091c07da8e4c128d854b833b8c84c32dd32bc0560453d0335d0e889bde0e8d1cda02b0232dd14f404b923db10a217af0cb7438b21c651b740dc603a201cd819ae8bb617af05ed465ba52f4287e1c52466ba2ed814f40bd747332399d0e6a8dba036f01b841bde074806eb012e9336608e6490da1805086204ee051701954294c1c0820b01c694a972690c27cc17b10d9886cd434201a180d740d87035c816890ae805f6431810aa8288021fc0c7c907438a908b70a050aa72741061e0946a19690d888c97034301b6833c436392544868a03449140845b9c73862f8c778553845111a5c869843420343c0d9806c50946863e833c27219231e1b660800849e433c21b691b6c8db743430343c0d1406850697835780d3c04a54483825f90a488496442b11f98c89a237d09b84dd2196e8659466f82d5c0f6488b70df5050283a025d500bda8cb743a023a191b7406e10713839b80e880702066ba13e509f48a7a02b02152509d409d634810907093306ce4e229bd5865ba48b8287e0cd745db029e817ae85604733250481b740e270a93136b196f120137d314bd243d0a1f0797a1e5924f68a77045b86450380c18e00dea0e17073d812b118dc0a8e142f0cb7425621bd91b8c0e8e066ba1928175e2d9a0dea0e17025622a3808d014360e808e8746dd037180db80de706f317528e0e049e82f6a1c040e7013f209ed05390252a178431209bdc43269c118bab0116846fc6e9d151c4eba0dc21c0a0800914404838155912fc88c7040b26ddd136c08fa05178125910f4083702bd018210b428630163f175611bf13a6093d04f14df4953b865ba3ffc1fce99d40cf0864c820b00cd7424e2245c37dc970303248cb682f6a675037c886540c03050811bf04004278a4808d30c6f2824ec1938cd8c6750122e10580b81865a86f3a1bd51b740dbf37b105ec46c3817d90c9a67221bfe0740039c192982f621b310d9c868406878341c1b0e0d46097d817d909c413c62a6460da19dc0cef031f240fc5bb4151034260560424e2448c717c10010bd884d204d313988c9906e6424e42ef808008578030aa2d1d10ac119a177c064c311d0cb7437d237d91b7406de038b039980e8a0560488105e982a20a4e865ba1bd40e6807460256248542f4c377d0de08dba036f01ca41cae05ae0b6b0dba0e8104890892968182f626d71143c0a1f028801444154e0a97054f015440ee08ede4db3224981a0c19530d12868a832640779477b2127136e485ee02b406dd00ee49b77434201a300d6a0440162d06a0035682738291415103422684e0bd89b5043420361c0bec861002ba01ab41af606c90b08a325cd51450990d288686069f8355c213c85ec49e42303851bc6d34dabc277c1a0c1b4d0dab22a98359a5bb2359a16ec42a8049551b4e8684069f03558136e4f220c0409df0d5986b6d35da1b0e0d70a17b13682854e0d6a814b8d8dc6c740ed49aba421f02d580a2a0ef64318015a018fc86cd436721a181a1e0d1e035c81b040d2a06b60a1322c3915ce077c4cb101cd00e8c1b2542ea1b1e865ba3ffc0bd28bc6066ba19b00bac155f0b3309260d8b86c610c60046a2b4d0b561ded05ec4607818140c0c0c7e4366a1a181aae1472213e1bc2086c063e43672343c0d2a06b60d5b01da90898136d43bca1b711b7c8b1642c5236e81b7e0acf02b40377c1cac0e66037a83bd9175c05e9457381df1178e04ac447f02d9d0b7824de0cfc0cfe02a802a9824aa9a7846d3a24980d08068c035a86b8016ae1de635ba0b164235044082f621818cfc46afc35008dbf038081ce00e846b3a181e06050303031f90d9a868606ab851d8c94a289c76f417b51b7c0701039001ce00c0293204312816390af8061d0417a109027c410d83574936d46df236fcd4041da9356c9ab445531a7884972154824c44d4434ac1690355e889702d3077982d301de50bda9aa446df836f80e4007380300a189435064c820a2a5c5e34c832de2d2a97340b9d836fc0938849d437a81cd02e4a077c42bc058300b72877242ef01224bb9c5cd02d2a973b06df81271093a86f5307304ac4244082f82f6a6944350a19db163d13204d2882b7c0b1c857c105f0cb7437a81cd00e8c10d945eb22ebc0bb0698a0aaa125546d3a463ca1342f590bb447a61b7e073803a11a598300a32dd1cdc873846dd036fc1ccc06f503a30436517ac85da02ec843702564138440b44b50110e088f105f04d8026c82059138c17da0bda9a510b8aa32d90b1c8b1e461b81838300c4abc2f6c10010870043c102d05ed465ba1954194e060143248cd7824f21f300ef20eba094b05ed42760275c2efa1806098004ac4a590de7827204f60d16c285913ee84fe11bf049e436621b350d0806860697034dc90fc15d05a3c682c2b0413f82b0468682004213c0850149216ac110d4aaea487922545dba16ae1717490f255751b7e0dbe037884d2d296006e8499911108a168a3682f6a1c040e7013794ced13f2827306158244815108c0c122409d2138c095906310cdd04c10af915328b918cb789a206ba8ccf060182f6a18240c1a13ea168c85a2457385e28200217b109a209a703cd067e451b4420493c42efc15ce1686272419860f0013ee49c91054865ba12e414f412200bd30fff0f6b05aa11cf0c16196d0b56046fa2b99102e11a63212864e064f1550866ba19b0c84c22ec25d44e4c330c31f921d41b320e88971146dd0245c1bbe12720ae8168615bc180613ac40b215ec1806080085ec456302b1c2d0c39b90e70873946dd036fc1b8c0ddf037a81b88ba94494c73741491259a1b521b4e06d9033c06618cd7999a8417a5c0ccacc1b71308e36ee08fc049d46f3237181d0e047e024ea377d0de48dba0370839b80e0464a60c9210900ce90bbe311d10a10db9109d0312066790bd286e1039905e6836e21b891b740dc606ff81d00caa4583424ec10010bd884d9026c1035837001c08105e84ed09f305ed4300a65091cdc8e6f439c21ce5176c0dba036f036fc1b8c0ddf073301cc00dea06e2024ea624424e417b517dc19700ca121924176c197f0c4f86598ca7042400ce8926d0747a1d210e928dba036f036fc1bce073e037805fe032a01276196e86620c54a33d80cf405604717a1c651b7e0dc6037881cd8093a896e0bd30dbf038081ce0ca8c15810e2c8e2f46dd036fc1cdc654a0db886e246dd037181bfe0739325308fe3267070103a11929824e25c9465741d011d0e8dba06e301b700e7c0de60417a1271122e0916195d043111bf0cb7466ba1d110e8a874646dd01b781b7e0ddf073f036f820461695424e25ae0657412751bbe86f246f3236e80dc20dc6073701c081d0e05ed482c057f80cb484f9430e060183248189865b417b5196e86380281227fd0ce44c4a18fc8b2f48d686cd845b84ba87ff8287c269e1efa1b7e06ea0707838bc11be89ff428405608304214790d9086880d59049e431f21b310d080d2e06d381b64094a98a40cc30e2f039a05d890ac085e94336014f80bbc063e4c47046dc3664313c8f5c32dd0e680746086e05e986ef839980e80049d42f4a16c432cc12d809724c42178c17a6196e98e00c58062fd0cb286700a2098b3855705ea9196e897f02608635d0ce20ce70af98659831c063211b7e06f103a1012750cb285b102f4a39991b74070a039e04f0d142c31be196e8638070b839ec0e8c0e96050b0335d18de33ea316e8dbf037881271098004c102b024ca82f4c38bc0e68056044c385e9865ba38bc0e8c4ea20e848e8746df837181c5e0de62a5904c0093916954b9d836fc093a896e2ec50a8631210cb7466ba1d11308e1d160e8087424743a36e81b7e0dc6036e0379c1cbe073406f3012750938896e0b92926e82f0867884330492831f219e124a81b320bda8cb747ff8325c14be13930bfd22fe80bfc066a03b2019980ff890740c0e83e392e30066145cf83418308418434c2b236fc0dea07340c2e812b130b8049c46efa37991b740dc6039683a1c0cb2986003faa5cb00fe08bae05ab0bd785e382dfd16bc17a614ee3dba091404c103faa17a52e580bae0fe10dbe037881d08093a849c432ca23fc096c082f4a99016c4122e04ac46f3a1bd11b7406de073301cc0937460d42b041c591c5e8dba06df81b701bce06f1024ea127111fe082f4244023f8256414f82ab685ec4613032780c7c957f0366236790d080688035d01b081acc0400429d0295c2a3c8b5707eb25d700b1488164427156482f622e7c1a0c155b4613818f90d988684069701a9830028dbf037a838bc300a0560429f015140a8804ac47bfa12b4141e846520cb0aae0bf72123009125ffe0de21352204706f5039881cd0095884b924dd17d54beb97f6824ea5f7024e43ffc2fe68d061fdf0fff0bf8234183d3417341a0c5fa609388ddf46dd01c301c3c46fe196e8681067f8335d0e88874646dd036fc1bbe0dff06df01ce02fb612722e5a408e1ffe07b54a9724160a9d43ffc1a0c3fee0bda8cb747ff85ef917fe066807fda2e7c2ab6953443a023a1d1b740dc6036e0379c1bcc049d424e25c941fdc8c9e0bbf87c882e6832dd1ffe17b142e8817480f480fef42f4a1cd11b7e155b4308169582f6a5d2909aa09ae0bcc81e652f4c049c437921b840e0449ee2ab68c9e07a32122824f68dff4381236e80dc20de70379012b111fc1276196e9785424603d192ab6864c0330a19b02f160a4f42a30335d0e888dba28310e1e4388236e81b7e0ddf0bbe049d824e24838294c36fc1c5e0746242f10a117ad0489048b172484dd882f865ba1bd41c5e07460bb90cd784dd90088423011f8224a4de6259217a6091205460256212d82b0436fc1b7c4d2e10cc04880256225b8096c176246df81c040e70105809f30cb7471781cd00e8c0560486f85e98200217b1184c157f0587220dc2c541ba1294a8dba07371058824ea5c9424e4189032d412b10924847e0377251f4417c556d0c20169546df81ba80dea17340b9d8127509389353421881220095884b511bf05ed46efa37991b740dc6073703a1cb49417b50db886e246dd037180e8007392d2504892e0905ec4b8c032780cc285f643188484c6c3c245cb8345c10417c19f02f34194126881b4a0bda86dc4371236e81b8c0740039c84abc32d41934aadc2d5c815416a89a2c1d082d2a8c470cb50a7e141f074443a323a391b740dbf06e30377c1b7c06f6024ea1271105e848a023f04ac83a023a191d0e8dba0370837180db80e6e038103798105e952e4423049d836e236f91b740dbf06ef81bd4093a849c447f0122825641001093c8fff023a811d811dc08ef04a301db01df60efe43c081e1008040404025005a100ef285c90298034180bd8863e436621b390d080d0f035681ae81af606c206c381b481b4e069502fb218402d6e16ba03b5257642d8216b90ef9052e052381dc90cac169545ab836fc80fc2d5cab8415e02dd4245c417c17b11ffe0c9706130309c2d4c8b570b4e05a800cc285e2033602d1d117e08e6490f252f487b41da92bb215f405ab85a700ca085b942ef05a5521ba2f5a196e86750b4aa36fc0e8c10d9490a910d82f6a1ce00e840601432d2182832cc36e873742eb80ad80bd747332399d1b7406de072301c948bec219c417c17b11a0c16792ab505ed438081ce00e8415fe082c018050caa196a0a6015f1063f21b310d9a86ce434201a181a1e0d1f06a381a980d5a06ba06bd81b080d9206d206d3834fc1aae06d1036c01a340d2a15ff449302e7c0ae811ff4b1e81df10b7295cd02dd258300bbc0661464b81dc90a741649032ca3238192c066e42ea042742f4c1d010e848e8746dd036fc1b8c0de7039a037980bd2849c42ec121485b7058a00880852d0b1a818552b8c04e20ee505ec47ff8309c1dbc89f60b15a14890c9a0a7e02f113d583b9219410cea56ea10fc161b4b118571814ae1dca14ae07724328219d8168e88bf04630582c3b8417b12c2416114613814880ca0865c0324026dc28e4152884f45718148e1dca0938872d46dd0ddf864f05ba82a2013a420508dbf03828385c1c5e0a1642b0227dd14ee1012227115fa0ed505ed4a9724160183c32da0ae811ff443f814b8284c89b72795052c0a450742486e85e98ad7855fc0c7c86cc4366a1a100d0c06ad06b781ae81af606c906d3834fc1aae06d10330a57340ef88b8e0ae9057683b542c982d0c15d0aebc2a580a98509a0b14887f0324026dc0a5c14722b96077242a00193414ae291e0aec064c0b7505740587257190cec107f0b43061542dd026f80ef886560246012711bbe8dba038603878145c14a60bd88c270326033b80a0a077c43b8212300a88049c489193ae8318855fc0c7c86cd43430359c15ae569e08a8237e0ae82c3a18fc91af4367211011a1e1a360c621986080085ec4abf841d00c7c8b1642c521b310aea0684040b2361c0ad417da08008b0e441b95588200215d02afe063e458721b31106e06840aac235bc83fc1a101a1e06cc09748c7e829e067482ba05f682b51237835aa1ad90d080d0f06d381b38834410010ae80b0e441b82059109c042805a3a19d830ac407d243c8dbf047f036f80de213be29db049e44fb01418150e84be168f049e47ff81559168e89770bc5049e42570458880fa448c24e417b10bec93441b0f0400431f21b310d080d07035d02059109c168a2a9019860d24868a06cf863e82f6a32dd0c5a0c5e0a1905ec46d3a1b550d080d0f036601b14889417b50c7005e404c304eb813ee4e9209c417da09f284dc0433082f835e035ec9eb42ebc66bc17b52a6032de1b7c06f126810c8703220659882c04fa865706598993049c8298017b5196e951e0a84a321c0c880794468302e7c203e865946df874282f6a2fec0bfc0f26468302e7c203e8dbf06df01bc40938849d49a5a52f40dd08dd646dd01b841bce0735099084ac865ba531029dc878d4683017282054943f090f236fc11fc06f103a104ef8093888e644bf812b11bce8dba073302f5d17ac8baf02d88335d0cf419661a0c53b2269612720b94102a46df836f80de207010a7001e21243c849c447f04ef89a5c535d14ee14ac04732239d262209fe0417a10c827b45341116e14bd0473a1ba50dbc05d826c305ca09df048b8278008e642b02130809588de74987236e827ce47a20bda84d50787a2e58868425fc25642e380cac1702096a4fa6196e86e846eb236e80dc20de703a201c60275012b2086420be1b7406e82697121e424e212d826968cb746eb243d90dc20ce7224d06dc06f3900782f6a1ba10dd48dba06df81b701cdc0701027ca13e9137404dc0300a13b4417c36f80e0204f9427d213a89b4c1001228011440587a15a40b5a08164243016e90932852c193f137302b024a610e3088cf037093ea873324058a0941cc128f886de1b770e5f4398236e80dbc06e8037a134f85eba4be05eb432dd0c700aae067382f5d1ccc8dba038501cf091b432dd19ae8a8f02b0251791cce8735436f01b840e240dd6053da25bc473c2f5d17ac84b902f2144282ec82f5d1ccc873546dd01b841bce0dd604732239d08d045420bda863802ac81a00200487454a12a1b7809aa04d602fe038581cf448da285612b21b7e070124f707444747236e81b8c06e8073301bd880e432dd151e0679033d0285d17ac90a10e150cb742a20329c9d5c2438292428dd083c26de1bce8a7b46dd071182e487d9841b09b789e7076a83a221d191d1c8dba06df837180dd00dbe037b134f820021279113c089f141d0dff24f705ed42b201594a0042eb82cf423e8928439990e6a8dba03708379c1bac4d3e0ad80bae0b390e6617af11520f5b049e42a501500150c4fd614f44eda0dd41356422e08e783ed2172491941a981b4e066142a10a0e824f245100aac8a7e02a081458094a847c146f09ba0c03068c036604514220c1001093c847504770a3786eb08e684b704d08473c39989cdc22fc507c13e909f284222011040042f62341c1a8e06a606c3817d9136c081644fb120c824f214d028b416b42dd411985a3c4e590dd2912a436f0176808b84d860800849e423a811d8497c2a7c124e146a0800849e423a823b828d44ee4200432dd0e88074a26df101f48bd137686eb243d90dc20baf224d083e093508f7025a2106424d42ed833a412791a5c06ad097604a5838b24058856436fc9d5432dd1c5e074609b70560838681c409d0c335d0a90158212ec0539094b050d450b230d8637428b8527c4511268834ba0cea335e1acc155a0d341296175e2f5e1acc86881b3d06a606d3934684732239d119e47c62688369e268e369e0d080686035881ac0150e155a0bda8de7437a21bd51b7406de06df837fc1c2c0e1f038681ce009ec8a2e04dd027e8149e8601430c8a1782f6a1c040e7047fa11cc93110467882f8547011a00ac0932811cd0cfa19af053c19af04480222082f83a30485486cc1370417c1b711b7c8dba06df81c5821b284b90ac10def09750a770f2b066143188c77865ba12e414f412250bd304680989047e105f04dc09ed06ea037a9235823404ac8417a23fc24ec343c0d9c18fa11cc88e74467811a090cc239911ce84310210882f83420d5688468661845d08e7834201b3031f4375923f62f5e0938849d4244104e866ba2ebc2f4c42942fb426dc28f413a827cc1098417c2758300c120812fe052444df050e8886a36fc0de2049c42608130017ac8560439b2371838cc1c610dc2375a098015820bda8b1e499001824300c13045eb417b50b188c2f163d06dc46df236e81b7e0ddf073301bd4093a92c917af09ff428121834633c1168473c127522464366196e8de7437a236e80dbc0716073301c500ac08bd6433e0549836e236f91b740dbf037401bd411ce88b709590400443d92cc894d92a4882c122489450816871f21c810e428dba06df81b841cdc0744039a03a1895a4241c14fe148a1a1e06d524ab0f3f4314017b509a804d5079fa13e10b9c0dff4380a1c091b740dbf037081d100e6810d9474312c882f6218484e7417b50dc492c746e301898188e07390c0306860d5d043a102d0d074342068c84b704ac89120bd6836e236f9237a8dba06df81d000e8c122421b30a26028a07ad8683a34390d080d0f069381a608bb41a10358c28987bf44ab4200417b50b9c0bd745eb24891188e06260c030d07090588168278a10010bd884e0083e817d92404205a0bd88c3f24c7049e46c3a1b150d080d0f069381a60948c1a286c7417b10c5431ee0ac08716438c236e80dc2121b06eb08e78252a451009081266144e1e560bd88620061f05f6823004a5824f2361d0d8a8d8e43420343c0d140d27034c01a24094a914408a001210497417b509a804d509ed046211ad11ab1a5d05ed465ba329c0caa0cd74300a1d191b7e1ce20bcc17a6196e86dc46df236e81b7e0e8f03a311cf870f049810cac293e0c4217da118e217a1b7e1d1a0dda0e1e02480a4e865ba12b1130c05e402382335d0bb222fa0ad2205a0cfc41d60d081b6609f28dba1bff11e119af0906102d0484094b0ae702420162922741266095886f4436f03738234c23dc162c913a093504c50242025f90d38869d434201a181a4e068508a0049982748a1682e7123282ba881686370a178256211a0473411702cec40a90b188dbf0e410bc724010716438c21c651b7406e106e30379c1bac073620390bc619af0cb7465b219690ce0067a19af04b4094b049d4891902a86e30739836e0379c105e84590959056042a30cd785db0cd7824484ac88d58c7e824f2263c098c129614be43421bbe8dba1c3d12050801040042f621a981b0e05f6462b84638507417b10c5418f209b413ca1a1e351a0bb012b2222a31fa09f49135062786018370873582ed112a847d081683a221d191b740dbf0374036f811ce88b6105f04004216010a880542f5d2144335e0c4a180617ac8bc709590cb742a28151809588cd7437b23718747436e83a2410010bd884d204d303a78228890a71a5f06840353045f8283410a840b412791a5c06a60252a15048ac41a98282c19d066bc12791b4e8dae434201a280d62069a0252a15042ab412c02ab411f024d415b0175c46da08009098102d0a2e0a5106de1b8f06dc46df236e81b7e0e6603a3105a88ba866182db246651cac903620bf0fff075d22d5c3b142c59222831fa0d0c1ae60a8a13120d081b320d080d2e2289114409350a7e04878499886ca36fc1b7c082f445b0239d0dd08dd646dd01b840e88073521af10d942db236fc396410010bd88aef0216817d909328d8743420d27842b050582f6217d90c2814160a84063c4366236790d0806880697035982288155a09588560486f0de786a389f682c8059c88a2245e4697c36fc6df41a180d9a451608f81296228812660d08369e093c85ec43150315c1d8e078005ef03df90c7886cc4366a1b390d08068606878341c1a5c06a606b381a540d6c114008a2012650934914c0252a25e80978283a102c8484047b84a583450dae834306d4845d01ba0473c11702564369d0d08451a107c205a080088f7040b22b5c085a1626107c45060d9805a60c7d049e44c701314252c169858b410010872087a102d04004437021d840b41a590d1035ba09ec8a1644fd09f782f6a13e90c3013da0a8419860990043e02d408d6834206ad865ba18e08504319833a4375921ec86e102ec81cd45ebc36fc0dea12b21b7e1bc60860239a196e8de7437b236e81b8c0716073303a380ac08bd745eb2176486fc16290d9c8d0f0d6d05f643180c7e881b04ac87dba22e83d8c32dd0dea0e2f039a01d1821b284ac45eb2261c0bc8056046738cd787b7222e83f8441ec707443ac11ce86e846eb236e80dc20de7039a90db865ba1ba11bac8dba03708379c0e88073502562335d0bc82f5a10be42ae0d080d470353107e86df86ea82f6a15900acc0fb742ed02f5d215016760cf8335e1b741c5a1b7e1cd20bc8335e0958898617ad073403a3040085ebc17b50e7007420300a1965185c32da0bda84d403a881db80f3807a40787a14540894102a427b236fc380c12790aac897a092d0400424f22059094a8857026308d6824f212c812cc19ba0bda87404743236e80dc206dc073701c080c0290580276013e5110c088e105f0568165f10520cc3107b0e4b068606a705058362a343c36ac14b824b41d111b74399a19be18d20dbc395e136e146a1ccc904d46dd01110089041ea0bd88d074849107482f6234b920dc86840315101582f6a1824182e32da0a84141620a4063e483ca15340da886d6434301a201a9c06a520730548098904004437904085930b1f84fb0a0e84df84f182f4a1b78733c1b70417c17b118f4863e4315033f8330c341d1a1c8684068781b300daa41a21a5c869a434201a280d980dae08290198519fc18fa093c8fa7094b049e47ff81f44252c13f028142658099a12b220aa127a131e045511af100217ad0c960c0305ed462701890300c32fc252c1279128e19860cfc18fa0938849d448b823fc417c17b51ccc873446dd036fc0db80e6e037881c040c02849d4312040c427cc21dc40b41b310d0835ee08008aee02dca213c2c5427d8282c119040b41ba11b74379e0bec881646c721a28344c17b509da06180417a211827d4189427cc18c063d41d182004407e0de207010811a1275108c13da1b7c06f10417a245824e41ba80dea07340473a239917ac8bd744c3012e0256436e836e41b3063d414e814ae155a1bfe870246dd01b841bce06f202562122424e4287c28241508507c275c417c12b1119c20be14fc0a96028b051a865ba1a000d04335e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17555 21650 == pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17555 21650 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124)) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b61 : f 61 = true) (b65 : f 65 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 53, 65, 79, 84, 90, 110, 113, 120, 123, 131, 145, 155, 169, 180, 193, 206, 213, 249] := by
    by_contra hno
    have : (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b26 b32 b39 b42 b45 b55 b56 b60 b61 b65 b72 b77 b84 b90 b96 b103 b106 b124
