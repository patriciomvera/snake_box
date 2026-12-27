import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 738238467)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))) (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 42333143932933) (leaf 80999653353768227677749252))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 96217938911367) (.fork (leaf 120295719893927177397289094) (leaf 1187857))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503))) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))))) (.fork (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 86321931657349) (leaf 117108525703317))) (.fork (leaf 117108257235077) (.fork (leaf 117108525670533) (leaf 122108149311589196837830788))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)))))) (.fork (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945346057))) (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236565))) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 33537051025421)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149)))) (.fork (.fork (leaf 128105521160359) (.fork (leaf 101716168319113) (leaf 128105521160357))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130303739125901)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131403384971407) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253)))) (.fork (.fork (leaf 64324987412517) (.fork (leaf 64324987412501) (leaf 64325524299813))) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 1499191)))) (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65425170161703))))) (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))))) (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469))) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425)))) (.fork (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 119311039013063) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 59928551710733) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932))) (.fork (leaf 114912724033677) (.fork (leaf 130306960662733) (leaf 130306960629957))))) (.fork (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 52232238784583) (.fork (leaf 52232238784527) (leaf 52232104534087))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 119311307415701) (leaf 134704738771093))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))))) (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 52232775720983) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 135804653068499)) (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 105181121531399715726983244)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699579551))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141302345490641) (leaf 123709890961617)) (.fork (leaf 141302345474257) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 62129722662989)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385)))) (.fork (.fork (leaf 62129722695729) (.fork (leaf 62129722499121) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 136905641205973)))) (.fork (.fork (leaf 139104664461525) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 66528440295513)) (.fork (leaf 66528440164409) (.fork (leaf 66528306077785) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833451)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332411) (leaf 8255266875))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))))) (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 68727732084829) (.fork (leaf 141304224768237) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)))) (.fork (.fork (leaf 141304358985967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4309257)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4309263) (leaf 4227345)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4342047) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4325687) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 4309327) (leaf 4211027)))) (.fork (.fork (leaf 4243795) (leaf 4325715)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))))) (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047)))))) (.fork (.fork (.fork (.fork (leaf 4276583) (leaf 4309351)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (.fork (leaf 4325759) (leaf 4358527))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4473223) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4522423) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4424145) (leaf 4456913)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4506065) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))))) (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201030680)))))) (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996)))))) (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))) (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x40047ff98a2d102e099e03d003d380f508f5627915ca0820023ffcc5008816077301df01e0c0784478713c88b6a41dfa1ffe6276479f03e681f3607d407d523eb8b5be8b06b6a50fff30c7a2df8c4e087a1293307a987ff989b10ec45a9b0ed50fff313323be80f0a8b8e27910efe87ff989811f7e0fef679102e383f543ffcc4a88f9e03f123f281f9e5ddb4289013389f288b0602254f1085e7a3ffcc3286244431d031d818ee063c05eb03fe9bbb68a27055702a9c15543a5c19750fff30ea03fdc1ff6076907d581f841ffe09df304a83f59c46e330ec42f0fff0298814e014dc0f2b43e521a08b95c8a2602ab015487d3c8c9602429888940668d97598c21a240d4a0d66a56704005b9f0729c7992a5f4424ca36b908f80d0f020621ac9e6643ffc0d0461da4513015580aa40aaa30ec81f011edc844a2ad194d6db71661a3437108ab40b1406f9070d0387c1c6e074203a203a6c0b920f2b70f90e5650a9c0ac74543012b108ca08de4457027fa47cc10011ffe055c02af158700f94d689025621194ab6e88de4382a22b81b7c082e46e78109409d256510433adcf8394e3cc9424052b787ffdd4287ff828980f80844a29aeba2c820022f3dc342876003e703f180fcc080705eb9776d0a240a26051382ab8155407bc47b321338b7d68b061955a2498195c0c3a30d593ba0c35e4edc07dd21694170e477343ef235e91a2e06d906479dad821a0d3116ad805a91f75056005370769509b28d46468781b18170f6fa2b71655a32e5305c8279118670bbb6dd800f310aae02a902e381fae0fdb2d88280cd9f33706a1ffe0fc703fe33c88171c1fb20bd0866247ff98420c2e28bf605fb8189019bc0cdf076d01e201f8e0ffe03fe385181e5c899b279101fb10b540449029c028bc90685ba3451301f090f70b14d2e530fff30b5a1da01e0e0f4f07dfde5e87ff985650eb20774079f81e840f5287ae294fb85180a240a26078d23cdd099c0538022411ed28f15854510560efa078b185189e440efe6db2d9ad87ff985141ff407e103f1185181e56e09507ff9678508923f5a124d835e099c613c420a01d881dbc613d6791169fc3b25840c3ab417a113be0a2f2f2701001179edd813091a2b28159607ce07e581f98100e0bd707dbb776d144c0aae055501ef11ecce0e6429c183943c8d84859e441f42c21a853102b00156815740538029c9843cbbb68a26055701548154e5dc3306701e581e4c8c3a98d5063a30670798b085b3c887edd776d144c4f22bc8b0eaf03b083b3c1dae5d81a2d1040045e7a3ffcc1ae8564056502b2c0ec40efa03d081f381f7e07e147e381f98100e0bd72edba1448144c0a27055702aa80f788f664267176041f6ee0e5277451e582b0014e4187405c223d6a13651a8e868906bb91dcd161c85a5021a0e9b07dd57b910a620abe055f815800ab40aba2f8a977b41ffe60c7420a025580ed48eda076fda99846783ffc13be05390537182f90fc00fef43fcde5c82f423ffcc16c8acf02b403e780fc48fcabc975e567056a3ebc0fb00fb62ed6b3c88144c53420fa105e84331382510c480c4f0314018a81f2e8682279101fb1089405aa0811b20f00dc406e1304c01f09144c530fba7f0a1f4232055f441742c1a8f453c88179eda3507eb83f6c1f1eddad4341028980aac0552055383ded0f68e077421a041ed0dc286e2037c8e9cca3cce05243f4216887b8c2033238c119385f3ce9b07662dfa505a318149968ecbcb3029a1b790dc28dbe03710376c1d3e06f91ee3080ccc0c608de422c3d588331222e808ca4432425621760176e095a0338aafa51a1e0da706d70976118fe2b9e44875fd1c09d3dcd03f4af0f99f3280ce0bd0866245b392f2cc0186030301c027bd09d404e90417222b811bc8ddb4377236f80dc0073a0386017f98b428c5b2f1b0705470737ec51b7c06e202ee01bf81bbd2e7e13cc09b63011a27ec1436870e470f236f80dc00ddb06fb81cd80df17da2179e85e8433137e4511bc8ddb4377236f80dc0070e039d01d40143685fe427f0306c0c62067156a031c6018fe0be74ed625d88200217a10c340c371019a36591b2e86cc46cdaf7191a1e0689068b034680dc40d2e069d81ac00d240d66035d01b040d38068c06e701ba01c1c0e772ff0a2798136c04da02ff220b90b0004250433a103115f60480023e14951a68c1266080085e844f7a13a809d205fe441722bb8105e08ae02122103108f409071e6da32d824cc119008ca046c0417220bc09b45fc21e1f280cd1b2eb3184344853d91acc064879993dcd6fd8827bd142c0502470ba1c311c368dbe03700371c1bde06ee0737037ec09588ba6973907054383238391b7c06e00371037bc0df80dde0737910c9177f2e72179e85e8430c813d013d63d3c5ee6b2d1d168c4bcb2f9fb7d98bf1e8c560302876cd1836471805f3adc2c6cb414412af8237a0cc4df7346df037bc0dfc070e074317dec0ce2bdf002e90144108c804650236020b909588505447f0d5ec70dc19890ccc0bb725f622e980958b58a695acb9f86ed837dc1c2e073622d0a11b0bed086f84370038781d0f7d5a0cc4ccd3973906de46dfa1b851b7c06e003710376c1c2e0740070f03a1c0df23dc62faa1168508d805104677bdf085e7a17a10cc48c6703028317d13fe1db3433302379183632ba445d0119417ce85d802562190412b42be94877a5d8af9b21b791b7e8dbe03700385c1c3c050242360a1baf93028191c2e870c470da36f80dc00dc706f781c380ddc0e6e06fd92e7114368ba62ca705e84633818143b668612028721c391c3c8dbe03700376c1bee073603a001be018be85d2973905e8433123ffc18ce09a604d3813500eb20774079f83d3c0f528f5703d603d7817dc529f45130289c0a280f3743cd33c881e8cb42e02d5040b97884483c03710286d1c1c046504f7a186478c485c103d3329b811cc84580256237bd1b7c0e17039b01d00140cd789179d05e847ff978fd0a240a26028a17b29082c09a604d3813501354075903ba03cfc1e9e07a943d603d78103c041205f7017e8a4c885aa27910f4682f4219891ffe5e6245fb01890189e062803150337819be0eda03c402fa817de07fc43e121ee15df284ce037101b841c1c0e7e2324241ec0c325e9903f6216a841fe172946eda1bb91b7c06e006f781c380e185e9e42ae015780a1c89e7140d5e891082a287d150c101e21670c6705830e935188e85c0034303fadbd125e716f3d836f841fe05e65082a37bc0bb8ca9e0ab20a9b1cbc979a11b7c0ddb070b956e8140c84ac44f381be142d286e01c3d5e7146df037bc0e1c0a1f4287211b008ca09e71953cf0f86ed8385c0e340ac76f350281dab7613da09b405005df50def0387012b142d2845804f3cf0f87ff979650ed00f0703f003fbd1fec5371279107ea87ff979480fc44f2207ff9678508943f5abbc65aa002f437921159e056807cf03f3ca7ae8b069f294f222d1a81f40195c0fdb07bda1ed1099c4ee8a319529f2f1b978e50c48076c0787ddaeaec121866f1b41fe6ef0578d1105777ae0bd0866247ff977e917ec062803150337c1db407fc434113c880a6c203343f634c3c1b2e86cc47cba1a241a2c0d5a06ab178580b545dea0225028bcbc18926e204705620563016a808945e0c436f236f80e0a04f944ddde05a920a37790dc40e0e0723813e58140402e0dbc8dbf46df01b801bb60e1e02392ce40117407c244fb050887ff977d00ed406822791014dae5241a089e440536061d971f50ec88414b46b082b025481e22ef141584a68686e20370838381c8e32a98097082b2791168d477f43ffc0ed00f0707f7a3fd8bba48ecf078303d381f7e07e003fc01fe89e4572be0800ddc8440b81dc80f400f5a279101e89b4fe5d800f190bcf6ee0217c41f9c5dc227910fda8583081f69b3c1001bb6e880f020481d849e440ec74341172e6e95c2f3dbb5a8bdf03c301f90bb5c07966791169fc7ebd3c8aec0576a5160c5166061d5d838200224fdbb1e8816023a023a80ef80402020281df9bb04dd9a03b822e58904966b60a6c09df2ecaa343c1b2c80ce0d1c0d2e2db38a0490932898f087d5d8c42b201a0ae64576141f6e548b5f4fa277c0d040536b8ef5b4f6df5da3585355d7faebf5d7d85835a3583415cb983415d1b84ab5b11834103ffcbae288e703be03c180f088f0e279101df9b4fe2820ba7f0fff2eb2220ac09520754077381e150f104f22077f369fc0ee28536ba3706626eb02337814d574febab68f4e03f013c88b97372ee1ffe5d3f6ea921e800f50cf2203d1369fc0a6c1e32ba8edd4b43b08d2301d8eda7f029b0eabaea493c8adb1c2c18b97373021ffe0ffb03f1147a1160c5cb90795a112adc843ffcba685d2a43b901e800f508f56279101e89b4fe5cb90f19040047ff8203c0ec20769476b93c88b97251686d3f8eabae9421df2e8dc3ffcba46dd1a6e8da2e383c243ffcba36877903c223c380f144f222d47dd1a86575d1886571459808008bcf47ff973b10ac80acb02b303be80f9c0fbf03f0a3f1c0fcc04ce2e78a2c18ba0485a2195e01e459280053865a95cf245bf017084f1a8791655b0684492802c910822329b8157c0b470239222e84b742cfa168e9c821f6e85aa0517811286554efe21ffe4f222e64173590f1007fc43f637388b7025bb51e5d05aa2e6c83fad0b8a490045a3041884ae2181db98305c105c70d54a48043ffcb9a20efe07eb21faae6143ffcb998078507f7972e6e5fd732909536d4ab9725cbbb97f0fff077d81f891f9407dc6e5cdb73ae5cc97a8830da46adc0db8987ff96e04b35adb89b6d90ff62dc787ea87ff824980a6c5cae476783d380fc00fef43fc03fd8b7a61faa179e8fff2e52217c01dac07e403ff03fdd1fae8b8ea7db0fff2e4fa1e800f50db520f450fff2e3f03fec0ed20fab03f103f5913be5c815019a36590d988d9b4687834581a340d2e034e01a30229a5c82421a166b516fc0a2f2e41a29b8a5901f2ab7c17056b9013b52b6cc8b7e022559e184ef971dd0ebc076103b703b1d099d4ada0bd086626e32217f018f4063e033703f6db8d0898f27c11718c1fccd9e459ae32a98267016a808945be2856904ceb8b70b7e2df4a36591b368b87068783468b770801ab8305a912a45a2df8b6ccdbe9430c81868a61e0d9646cba1b311b348d9b468781a241a2c0d17068d034b80d600d6a06d701a941ab4069c06ab0357c0d18114d2e1d828bee1cc29b8171c3e3eb8320f8f6e0db242808685c1c28c683ded747c84e8054b81b8809f28e9b0382a40201b7c0ac74388038980a8005191ab1a7f715dca86460240032e9147c12668ede1002a1ec0b870fd3044ab82b0f9e03e822e3ace9c3ffc119e5beb2db336fa50c340d9646cba1b311b348d9b468781a241a2c0d17068d034b80d600d6a0352835680d820db7034e035581abe068c08a692408a59007ca63bb21b88b7de07c044fb041b50a94e93e1ffe48fa07efa2d1aa96c3ffc40721f8640676d9a08008bcf456582b380fbcc5830f8d0fff05c70ffb833123ffc130e5bda466d96d447fdc3ffcb7a48ecf078301f501f7e0fef45c7549687ff966b516fc5bcd45c70fab87ff96f29099c1e121ffe5bc745c70faa87ff813380ed207e10795a1a08b77207ca453316d99a58e8a8e1d1634d743e0521fe3bb4349c1a5c068c90d10fff049316e9cb75c862403fc16dd47fbc3ffcb7468760077b83e680fc28fc7b7130fff03fd03ff8b6ea3fea0cc48fff2dcb96e4119bc0ed7078703eb80ff88b962db7a1a0adb2419891ffe0cda03b701e280fb25b891ff75b8c476783c180fa96dae0b9366b61bb6d34f424b5b8345cb16dccb6ee59ad47dfdb70879501e4ada8cced4b6ca5b742dbc16decb6f56da2112c1e46b6e63e9fa92d08961e5d095603ab22e5acd6c22583cc43b181df60fcfb6dd0ff6b6d74580920153de45cb079282e48f2b87ff83c1cb4b23fbe1fff490a16fd68d60a6d6d72112c1dc6168d695a1ffe0fd643ee01fb00fd40efe07eddaec834113c8822ca36052da736d541fb76c420bd0db5042fe01128171d66b6b5200b8ea9170fff07fd83eac0fc451e8451781128b3c2db3d2d9fa36a91a2c06d8032f2323df4f4fa7990d96cd21ffe0abf1d1621be50dc40e7719e20ef70747c1f0208008fff12fa236b91a1e0d360359147a5b64a8a6e03e521214192c3ca3530fa14887ff96c5d0dc40e0e073b9160877b807ca427cae8f8090a0c9604dd8f7283e043ffcb6283b9b0f810fff247d0d54c7efc3b6ad5056b940fb807ec03e801fa81e8c0ec72d7622898144e0556055702aa8099c3d3c6d70a16880b5207e86d7d8527e6aac2f3d170e07e952fa236b90db08d0f068b0361c0d8c0d9606cf836a816ae206d5eff548b6d70a16880b5207e848308418ad444e3cd0a280b4e216d42db85bf16b799e443e7eb574851205130289c0a28055605570154815545acf2d680e9e40fa00fd7b59d3a790fb93a790efd0b8f02002133874f20ec707bdb3555170e20066d5e2ee6514dc47ad47c7aef954be884850427bc499a34a10d105156a840efc07dc03e803d181fae0ec72d51a13380d04053605178d7b96c0a1008474da1b880dc2107b1e8f8d96820c25a880fd1149f03414d558467ba7987ff8209c0828076a6d49b3c88171c1d92b52c85aa27910764a79101d91089565ae9e445a350ec907dc45c753deacd6b20910b5404ce22c48f4f10b821e060d0425710c0e969f109520788077f369f40ee28b960224d9adad1cda35833136995b4e28cde066f83b680fd885ca0267166f4145f67beb4dc89562d1c0764ad3523fd80fd485caa92d0b8f2ce995225b3c8844a1fb75a5e03b201fb01fb607ea2a4b368e66aad6918b4985a5743fc83fd81e548b96a92d3e9f2ce99693d1e5c899b0224816a8b37b6736a912d9ad4224879884ab03b681dbe075645cb01126cbc5239cb4725a372ce9968f0a92c84ce0225166f4145f68c20cc48cdb0225597a85bf5a3482e55a3584ab03b68089566b60a6c065e45c38323d003417a10cc4d9e96cf6a18a00c540cde066f833589e4407ec42d5167350a6c59fd42830d54d5a3c25ba277f93c101b4e86d446d5236ad1a1e0689068b0345c0d220d2b069f81ae41af60d9f06db035fc1b3c0d4f06b7167fc1f2eb3904387238791b7c06e006ed836fd07acefa10b8367ba0f84904546d3a1b511b568d0f03448345c0d4806a90356036581afe0d6eb3cf0686a54f0548569b59ea47fb13c8aa4b53c8acf2547a1160d67869e4459d32cf159e1aa4b366b47edc233ecee43ffc0ff80ffb07f7965e07eb567650ff20ff6a92d42b42a17b6735229a05361d5859cf87ff83ead0fb00fb6af053d7a1ec7a36b8797320d0145e07b86cdfa1bd11bd68dbe03710377811cc84724aa501161093c24f9671a127a0a6259ba029c0f2eaa4f829b81f2ed30f0bfa041886834914d02e08d54d4b744eff2782544182f4219891ffe5978431d031e818f6063e063f019b80edc0edf03c503c5c1eb607d903f301ff817d605f807fdb65e90a2806822cc621688169e0fe66cbe2261c157e099b22be8798acc3a261c157e099b2cbe8798acbe03f99b2fc856002b1128480f30898f02d2456582e8c31e82d2457da7c1128503cc416a8099d0ad21ffe57712cb8229d81d7c077a07d534daa958c3ffcb2d68ede078b14d9c7fd43ffcb2cc876c078794f307fbc1a081ffe0a2f2c4422898144e055602a902a9c1554595003b501e141f560f6e43e035e0d0dc40dde037c8e8b0721a8d96b13e592f444f0227c08a004aa03ae23ad908e0bdc902670376d0ddc8dde46efa36f80dc006e206e381c380e740e8603860391c4be487381dee02c691636855a055d162c9af10179ab15804ce1dfc2239c11dc0754077383be8129c0eee4775a1e01aeda3dc903b8b64204be486e206ef0387c1c6e0e6b07378239908e485e64229022e8168c06626c7c89700177c8ac7433f027f80a1cd90002740778853701de1b19808e642392114811740b4602f4363d40f04d8f943710391c1cef4c720cc48e6f074d8ef68845c24fd090a05c1064b163810dc40e6f0845a1799173c05d82c5ca2bdc0af8241c468b01a701a7c06a104bd9490c4a3c391c1cee3bdc058da2c6915ac057810a42343c1a5c0d7e0364836b80932a5f4465d223dc0c68064018ec0b2b86eda37791bbe8dbe03710371c0e740e47039c0ef70163485e642bc0176094dc0782424281704192c214845b7a343c1b1c8dae03448365d01c417a10a1c89e60275028190c1217fa0cc48ef604a7819b01eee87b26bc1a13380dc4533046ef0ef7166a65ca6163e589b475f83bda42841338b13035179eff089e044f811400eb88eb65156a376d0ddc8dde46df01b800dc4070e039d01c301c1cdf9e1ffe5852444f0227c08a004aa03b52206c08205855455f815801574585f4238217a11bb686ee46ef2377d1b7c06e003710371c1c7e073a038081c301c1c0e47039c0ef70179c8b1b458d35f840ae20b2f02c1214100c3120da08e086ee46efa1b801b8e070c03a081ce0179ca3d61d6d047046ef21b8abd243ffcaefe57ee03c201e140f500fab03f095e0d0dc40dde037c96048910e0fff07efb60fc1e56c4fda3f905361d16011c9117458322c1aa18641ffe582f2c1507ca87ff9237c800e1fd2229a8d366a4f069c87ff9607c0fe885c12964355282f434905a76a86de437222b981b7c0dca038281c880e794eca1ffe48df6991880cd2c58524106cba1b310f8087ca434483458151d47921ffe0531055f829b80a70577443e523cadafe286191019a36591b2e86cc468781a241a2c0d6a06ad036dc0d380d5608a694b210a9005c1032c815610fe8d2d3299181f01a64a3dba1ffe48e5246f87f4abc5a239c11dc08ef025403b9c1df4040e020881294129c57dc2416078082f431f210dc40e47073bc84e858f8133814d457d705a357b48200224fd1876061a1019a36591b2e86cc468781a241a2c0d2e06b501a941ab40d6606db81a701aac57a7429c029b80ee2877848a681520a58e8558432c81504a5a60947698da12080a34b0f22fe8579903b8a18e11b4e8dab46878345c1b6c0d6e2bd3a29b891661de2af4886e2074dd79b82f4238381c8e0e771dee02c69163684f945733bdd83313334c845c24e928b486f446f5237ad1b7c06e003710375c0dd40dde022e211c9aeda233aaf04536a77f10ceb18bf05e843312319c0cfc0c2b0c6506e1aeed077903cf01f3aa4b43ffc0ea8075e03b4b3dfca6d433ea216d21866957c391c1cef52521ffe549607d5c8e987ff81688aed885aa0f0b0538a91d0fff0657155ed0a240a260513814500aac0aae02a902a9c155454992abe016a81fee076903b501e100f500fab03f081f011edc85a807efb56c91ffe563e455f8156815740a6e03e535c3d0dbc8dbf4370a1b911b7c06e00371037281bb60705070b839e81c3c06f9074d81cf077b8572c046f359b90bd089e60275017f90cc48cef0338a316c15ccf6e608ca046c025622568acee85e844db017f91836571a5019a365d0d988689068b036dc0d38549720bd0bcf432411c6017ce8d97436621a241a2c0db7034e08c7c82f55a7d1bb686ee46ef236f80dc006e206e7837bc0dfc070e071f81ce80e9806e603860397c1cce074107070391c77b856f14232811900958882e67bf21368142c27be179e85e86b6395b7013ded66242882136818360c2b04172219d084a0480238c02f9d1b2e868903528359809cd264a0bd0866244f3013a809d205fe4417215d0115c2faa421221631a4b20c5b02c1219c511fc04ac45d782eec8fa82d7e080085e85019a36591b2e8d9b468781a241a340d2e035801a941acc068c2b552279809d404e902ff220b90ae8082f0457010910818847a048381265a68c24be0bd089ef6b312144109b40c2b04172219d084a04800a83c992ab44959d91bde86f8437ca36f80dc006e203828385c1c3c0e771dee15a3411bc88ae0417213a6b374119008d8082e426d5677822c0237908c8082e426d15a0415ce08fe08490dcb4373237391b7c06e0037101ce80e0c0e1a1dee0401c4f7c12b108ca08de4457020b9084a04e92b28d66da7750a1bab2e02f3d18ce0cef238c02f9d1836566243710387c0e88fd060bd08e0e073b8ef700bfc89b613df0fff06cba1a241b6e064829f3833d90fe885d8057f0123ab20c3ffc40668d97434481a941acc0db70a8381920a7ce0cf6429621fd10bb00480057f12e7d10ce94471bff066247ff897c9ab4606e206ef01be41bfe0e1a070f838dc0e840744074d8e8b0ac3807ca6af9280cd1b2e868906db833bc0c9053e70338ab54919ec87f44673015700bb04b9f2add04ac833122a5c09d0560543331582d08ca04ac4543156e9573eaf42467b81c151b7c0710071318348331223790a20bc72433e027fa3d6417a10cc48c670338ab549150e0ce62add0bea80958882e4232956dd123605104382a18c91b7c0c2b483b093f47ff957791b2e86cc4344834581b6e069c067781920463e53e7067b2b549128e87f442ec0157012b52e820cc4d5d7025622a18ab74ab9f4673178d85e7a198918ce0a9b0232956dd11bc87054383222b81b7c06e0041721ce81cf604e91dee01441143689fe0563a19f00ce28632460d82f9d0c8232ea7b8704e959270a86022c0bea977d42a6c08ca08de44570bd8dcadc3ffc1e56853819da226680dc406f906ff95618ab1007f46ad195690ab421f2aa41350c60dc8c8cb8a130bcf464b14f9d0bb20db646dba1b711b74ca30068781a241a2c0d1706d381b101b1e06d006930361818d68c57279322d5c17ce848650ed244a1dee5539830c914248b0c093e424f223ec0958847e054d825fcac943ffeabcc3ffcaaf085aa1f550fff0467952640b540ff703b481da80f0807a807d581f840b50068207efa29a81ffe5514430c830ec40668d9646cba1b311b348d9b45178343c0d120d16068b834681a5c06b006b5035680d820db7034e035581abe068c2a9683cad133405382aa421520aa681f2a1ffe0f6e44fb154d00f94d3e703fa354e40f80906d44dd813e51c1e8dc7037b427999da316188a1206e2037cb642a3bb348240dc4093e424f21be409148c160800893f48a69546c0ab0854104a3a2ed846348648032c832bc3b564ed45d8f0103177ca04190a4505500f5e219e8196c18044fee2ec79df2c3ffc4b7410620c0e841846aa6ceff12b888dad1b4e86d446d5236ad1a1e0689068b0345c1a5606a4035481ab00d5c0d870363036d80d620d9e06a7835b8a9640a2f2a5a24534a9b4854602a401f2914dc4776437101be41c3e074405e7a3ffc18ce0cef0f5e2152857c8864103e02256817ce84e802562306c08cafd06127e866247ff815610a80054107b7227d8128ea34c425c019200cb00cef03e5276ac7acc0a6e23bb21f010dc40a97037c837e81c340e37074d8e8b0095886714563a11600bac0ce604b7b168508f409ab0a450fff291e8f2b87ff8f5517aaa3fb32a558fe657a962e1a0aa00bcf47ff819e80cf23b1e032e276a40c820b5705c32a1d85f3c30ee877c343c1a2c0da70366080cdaa9c3ffc0b543fea0c908c7ea916d3710fd53bdc295822c6d157c3c9542ba281f849f21bd1a69f161aa912d3ed0fa106822a17a16880b5409df053501338a8a6855c02af015800ac406850683840210e988e9a474da36f80dc006e203828385c0e800e1e0370839dca8d8438c1e4d54561e9e216a40fd0ceff0c0e841886aa690611ab48369d0da88dab468781a241a2e06a4035481ab01afe0d6e2842bd03830c94c3c92063e3ea8a00f26429c541daa0ea29b81f1ed30f1e9e217040b5207e8677f841889e0835534830896e86ad20da7436a236ad1a1e0689068b834fc0d5206ac035c835ec1b6c0d7f06cf035b87af53bae127ca2e9093d53eb69f68277c0a6c541c03f421338145e32f0257d041ec7b9a365a1e9e24020a61e524545370f8f8a5e51e58267028bca8188619298783e3d14dc5245480421d311d368dbe037101c140dc20e7792073d3c5ee6a684420f63de308310607420c2114d1ee6b4fc9417e0f7b5aa9b3bfc1b4e86d446d5a343c0d120d17035201aa40d580d7f06b75085a537011c91174526b276c8f7ba9b2a141a9eb54f99157e099b29b48f26832644fea95883c990a7052454224028bc90681463676705e847ff82b3c0ad00f9e03f001f89099cf07aa6ce537129e614d11687205aa298ca2c7ca73a0682a7970fafa68945844331229ec0a7c0a7e053f81298129e06691a1c813380b540a2f1956a1b881bac0dda06ef011c911cc88ba05a353af858db490520341c8a0bfc84f9430c0b1a84672206810bc085f022e34e9814b607c54547538487132389d1c548dbe03700371c9a3a8e761dee457e833122af8157e0560053714ac51f5e094f033601f15687205aa034102a38168c538229c2222e808e48ddb46ef236f80dc4073a1dee52b0a935b4649019c1b791b7e86e446df01b801b940ddb039101cd80dd80e6a039e011c90bccbbdc04673021c58d419890b980b9a0267016a8a630d3500bc90abf02b08f2869a1c1f680ff54d12a6be8f9e03f00f1d0089404ce9f11534202255358837ca1b880dc20e771dee3a3d833134d350b980b9a1f9f94d387ccad318439b289c1dee416a99b6d4ac5157e0561082d21be50dc405aa655b0cb6032ccb30826752b1856333ae83312255c129e066c07bba28a8687204ce02d501ec9a660bbdc439d21cf11b7c0dca06ed81b90b94d4c950dbc8dbf6284a36f80dc00560039b039a80bccd323177d1729484e52b082f421b790dc88dbe06e501c880e78cb6e77b8cb6e14acaa230a5548500fa5044a02d5028bc905c87364737a36f80dc406dea561093f6966a30ec4066861a061b832d80cb20d9646cba1b311a1e0689068b034b80d600d6a0352835980d38114d297114bc90904092a04a3a15040ab085250a43040069752154014ac852c428d01399109e24be0800893f42ac22a3c128e88f70497abe21e6dc2a384066865906cb2365d0d988d0f0344834581ad40d5a06db81a701aac0558449fa1504128e89f6067b225e8284c80cd0d988d16034e045340a90093f5019a36591b2e86cc468781a241a2c0d2e06b5036b81acc069c02ac215044002251e4c3c1266171d4ac60ddc90665f553ccc0a83a06e82253d90a95505e882f421128205c86e20370838381c8e0e7777e10c4602d501128204686e20370838381c8f012e0bd08fff020b02698134e04d404d501d640ee80f3f07a781ea50f580f5e040f0104817dc05fa2940a18649e440f4645c7016a8a4c88abe055f8d0b8455c907c13df5266053501a089e440f466934b49a90b545264453703ce9168c356908308d54d1b4e8dab46878345c1b6c0d6e02a42aba9ef390459e5c525c878d214e00b5549929e440b8e1e8d525f42b101a141a0e4f2279e7525b02670cc368c6520b03d241338145f477e0bd0866246338339c0c10317e0800893f4206211f0125e848002410251d118c095a0455025990b408b9e02ec47b2877f028be8f2c23dc4b342258795c239908e49dbf59ffbfb687ff82498a40285a202d403f7d2fe8044904cd0d54d1b4e8d0f290d214e8145e521e2911012b1a44c86f45204236f80e98cbd2127c849e42449486e27c437d9523a8dca074f32f48252025684b2ec8f465e93f72051794848a428c5826904a91087ff8fecc3e5424fd1ffe095a04a3b48280f948a8f28f03f99917aa1bd10dec8dbe06e381b780e740e0f1dee3d63a8f7014e0112c314d05178239908e4d1f6049f212797fbe58660de886f646df0371c0dbc073a03920ef71fdb513f50df286e2037089f624444453687b43ffc9e443f5a675c9f92195d46321ab40d5620cb0f1a42244f7c823145039e4fa1b880de20de7038a038f80e42073007330421d124c519507a32198979d6bc73430c8f4f10b8007a668cd946ac9e06067145e7232180e6c8e6e6160a36f80dc0065106f781c381c5e0e86038601d407be051b2428722a6c143c84ac446bcf4aa8cba12900f348a87087502bbc11febb760cc4866605db946500c9c05e6439b236f80e1c0e860633816040b7c891f425f025f919941d318b3c8dbe05d31f1d825622a7d5edc3119e39c3278153414ba9f220d9744fb01a241ab4142613ec41b6a1d684342878946111f340f9b2791143d07cfc10010d04517d440b81e809e4450f40f450bcf68bba17c41f9c4f22287a0fda85e7b45c517be07e42791143d07ebc11289f28516928b6345a87dd53c88a1381fa20b52d31e163f458e080084099eb70400440b13c883bf4277ca2b6876007dba11201874079142e134f6a79103b1c0efc0448083da3c990dbc8dbf4370a14d81b7c06e003710385c0e340736074f837f80df2070a074d8f27d168c046e28878f4f10b823dcd6892a28980aac0552055383ded0f68c64607c7af7187b708cef06db236dd1b74a9df468781a241a2e05d8069d8369c1b5c0688069b83619edac4188303a17f41aa9b3bfc6ad20da7436a236ad1a1e0689068b81a900d5206ac06bf835b8a2208506232313bec7c7d42147bdc80cd1b2c8d9743662343c0d120d1606b50369c1b6e069c08a6943e8a1f604fc0637a1ed118ac506a0f748504a83687b48513015481ef6cf9d0f6905c11a61093782d509f0d24dcf27e0f424f22685d4eff05a3041888b46f556a1cc87a1279103d190b54f3ae0800d0e0440b81e809e4445840f45040045e7b3e489f2850c7456502b2c1f6e8682061d143210a6c05c22866228980f788f66676e03ee90b4a9c5265788f6642d28e9a87dd511403c8c1a089e440fd7076381df81fb40f9f2821942101ef68a6a04ef942941e4cc45063b7218644066a12506cba1b310d120d1606ad036dc1aac09f602a511dac0a1287e9445d0237908b09e2aa136a03346cb21b311a1e0d1606b501a70229b3e5e0b52eb1a7a78bde308310607420c23dcd431c2ae801b4e86d446d5a343c0d120d17035201aa40d580d9606bf835b8a10a42c30fd13d7a7b1f05061d98b3e610a6c09df05a301ed1a0d286191019ae8f91b2c8d97436621b881a1e0689068b038dc1ad40db7034e04534a0d4055862f54f9c82a3264782f42f4f16aa6a19412dd0d5a4502010611ee6a17041b4e86d446d5a343c0d120d17069f81ae41af60db606cf035b8a094854602a40f5791f1e86e202740e8f97bfca8d20ab0854111a62191819de2aae0c5c8f8f82f422898144e055602a902a9c15540f7b5d98a1ed19f30cfa41e9e2f735968e8b4627e9140a48d9086de4372236f81b940705039e0b8dc27d53f80a02286e206ef01be41bfe0e1a071b839bc0e88464607c7a198919de3ccb4338a62d57be00db645438e9a11a1e2b8146d3ab9e833121b841c1c0711038a0146419de067142e90ed3c9ff40c6b46d3a1b519fec8d0f034481a900d5c06b206a381ac470c53ec2179e8c56062b896a633942f3d1b4e8daa4687834580d480d9f06db01b6070c40cf6518f819710bb045ae43208120017ceaee5060d818450af069120bd0874c474d23a6d1b7c06e003710376c0e0a0e1e0370839dc8cc215628cd90d9646cba343c0d120da70352835981b6e4f9d437101b840dd00e0e038881c50747cb862028c817a10cc48cef0635a31588cd806716339213a822168c260613813686aca082e633a8f8f8495824b89f520a3f4523276ad0cb014b2080089ab020d0f96117fc13660c3220335d1f2365d0dc4068906db833bc316a8a971e658f8f82ecca30a7b60f2682a5015610a82b0020ac84f220fb90b069f0f06a94355235591a1e0689068b0369c1ab406cc91ff4f850bd105e862c222b3c0ad02c1e2907051402d30263e2a9c2c7e42841368116cd906179ecf6c45ef83d5c0fc807fe06570a8c19e44061907ebb2405747c86e2037c914262c3c10019ec8881704cf01e801eb632c1279107a2a79913d690ac807a11d360cb041f748fb742d2b2cea7910ec782f433d25134e04d402fd052d11c1c8e0f43710371c0dec093e447d8405456a8854e9e4336410f354f4767914f109d38acb040c323a3e4371037780df20dff03850387c1c6e0e6b03a213c880f68cee642a702a6c72b2a87451470bbe82f4219890bf80bfa063d031ec0c7c0c7e03b701f9817d605f88a810bcf462b82f9d1934a42e160d3b4a0bd089a7026a01048296887054707a36f81b8e06f206f781c380dec0a1b59b0a8a2008ca124a583c7f4e46a4c5a1437101c311c1c06e0027b21bb81c6c08de450d0ac78340a810833121748174c459e0ce30d9646878369c0d02d54e6aa690621408096e81b4e86d446d5a343c0d120d17069f81ae41af60db606cf035b89dd2f33613f627be0aa0aaba2010b4e696810ac74543012b108ca4ed3446f222b80a003f9b4a4904fa82d48d33041fedd423eee046502f322f39176f32c20a68bb8e5db659de08008bcf47ff832b80d040c3a274ba2678133e04d00268813481d5c075803b903b9c1e76079e03d003d380f508f5607ad03d6c099c4ea603c6214d80b844eac4289028980aa4329e479b21e65315234bc96810a2f03ccaca790ac034bc25a01267849313a84168e49370535477482890289815540448079b21e650a70172165a002dfa22842f3d1ffe4e79431d031d818ee0cca076d83b780f120f1603d701f681f9c07fa07ff03fe99cfa0f2f44cd939fc74f28b7e27332733828a02d3a49b414d80b8435fc02673d3c87ff939910c48076c078783d5c1f5e07e403fc01ff81feece6c26ab079684930266c119e3a7945bf09cc5928044498b150fff26ab135649ab84d5f672e212a49aaa1e160cc48fff26eb2173017340b9b033803b3c0ed00f4f03f003fbd0ff20ff603340335c133608cf1d3ca2df816fe0fe745a3937841fbc8a2f02f433839144c0f7f43db211200a70445b05e5215700abc4e21436f236fd1b7c06e0037a01c141c760e5e03a281c800e640e8f024f2246809184e2342fa0442d877b1ed61956058116ef1044437a237a90dec8dbe03700371c0e1c073a074301c300e820e0f17a1122195f543df004172119200245fd00a702d1e1aa9a369d1b568d0f068b811201a5606a90356036581b3e0d6e222d8c3b11794855e0535137990de88dea437b236f80dc00dc7036f0373c0e12073a038601d041c1e2f4226f4916d9f4dc141809f844a90f6d049e448d01f250a904a707f3305a902f221cd91cde8dbe037101b781bd62c91082222af99fec3ffc9aaa07fc07fd81da40ed407a907d581f889aa63a7944cd02df816fe07f447ff8319c145e0448029c08a38629a4279522501bd11bd48deb46df01b800dc40dcf06f781bf80e1206fc039602d1c9b5a8a2611b2b35b43e0410011ffe4d6f03e0241889aee8b1f168f045451b4e8d0f0695835ec0d800d9606cf816389b2c855e02ac896c8095889169b1b4d920256223ec1756d86a080084b80252024589af84d89445d0849d538a2cfa179e85e8446f22619115e05d804172167948f2057805f3a219d17fce8fe1ffe054602a601f2914cef82e18ce104546d3a343c0d5206ac05ab123a82394319c2c588b5666b30237908ca48f84256215792d9422bc08b404590417227dc09588a9b5ed90fff0795a3caa6aac3ffc0fa84d551f550fff0783135543c24233e2c0d25e9099d354a0a2916620cc4cd17453b029ec0a7c0a7f03af03afc0ef20ef6079f83e780fb00fb602530253c0cd2066c03c821720664608cf1c79a2dfc1f4e844802f4334650ac00b472270a28981eee87b257b6134850dbc8dbf4372236f80dc00dca03828385c1c3c073c17a3226d84b58281a2088882e46f524199799c1c141c2e074017a10a06829c11369786c17a10cc4cb2d428902898144e051402a902a9c15544cfa2675217f017f40c7a063d818f818fc076e076f83c5c17d605f803cc2e3cd0f74844805bf014e229fc17a10cc48bf605fb8313c0c50062a076d01e2017d40bef07972e3cd08900b7e029c301b82f421989995a8acf02b4015a81d8c0efb02fb017e40f24ba7947bd23d9d16fc0538022410e555f84498624c2132d499a485d22f1b0662463382f29176e05dc0338a2a1c158e8a9707c72ac8809588def46df01bd00e0a0e5e039f024f916be8c47023d031fc09f489ab052321ac11a1e06b29333074c474f236f81b9406f4930f066242e902e989fc525f099444ca42653119041d56077098f1089707554c78875783b9a63c423b811de04790207010440ee28eee4775ae03171e6caae429c01bd11bd48deb45bf816a41b7c06e0037101e091c7e073103a603a980e3c0e5f03a8038dc20104c7f42ac862d5176e273c89ef06624563a15380ce285d2123d82bbc2d8417a198d489a703ac82fb80bf40f1a5e9e214e008900b7f0a5a2ac3193bc1e9a0bd0cc55444f0227c08a0075643ae23ad90a700448046f2376d0ddc8dde46df01b800dc4070e039d01c301c1cc3fa7a78cc35421a0112020f68f1f03c723c6d421cb442436f21b850b4405a90237036f80dc40f27470b83a6c20104753455d0eff513d445a15ee30315818d68da746878343a5c2516281e3e078e478da8439968c856002ad02ae877faba6c05a383c9d968ecbbe25e5930891a1ccb950d114bb3660c236591b2e8d0f03448369c1b6e4b8f03244bd685e7a17a197b08c7f032082f9d18364bda2601817f90e748e77439e236f80dc40dca06ed837dc0e6c06f903724b9c84db12fe90dbc8dbe039b02f29176e3653462d94a9863392fb1176e3653462d8890d8ca40e9f4417236f809d20464038703a19fa0c2f290e6c8e6e439c236f80dc00dc706f781bf80e180ddf25cf812b108b03641446f2401c0a192f4e0ba40cef6ca74bd659754bd592ebcb3085e7a19297bfc1cd91cdc8dbe0370037bc0e1c06fc1f0b051083a623a691d368e9e46df01b800dc40dca06ed837dc0e6c0dfe0370cba4835821ac51a1e068906db01b501b5e3db8437101b84975d2e42976086e2074dcb98837092e610e988e9a474f236f80dc00dca06ed837dc0e6c0dfe06fb12e71174c0bbf025621194130cc6bc11bd0bca42ee012b108b063b297088d9646cba343c0d120da706d7036dc4bb08c7f032c033bc19ecb6534635a17600ba40c5605e5282a9121c1001127e8bcf65ac219600c820be742bd12d9c0b0c8d7646bba343c0d120d2b069b01ac81b3e0db611c6a346c4bc62930420628c680a380a3a04a3a22a841f410010ad8040c52f1a13901b3e86d04368a343c1a2c0d1706d381b080d6836435f8b040045e7acba818d68c5705f3a19280af4065c46d721b651a1e0d1706cf835e84bc614940b0d4a6e341f4b4005a391d5c411e14761002a09b82ae015780d0a100843a623a691d36bdcb06df01b800dc40705070b81d001c3c06e1718f04005e660be2420652bdc1d56077003cc01d581e3e0f2e078d01dc40f24497c1e9e22dfc421c8b47216d92bf01e4e97f4051792c08925485311dfeab4786aa68da746d5a343c1a2e0d2b035481ab01b2c0d9f06db035b80a904a701fcca41ed0dc286e27b711008474da1b880dc2107b05353e5682d48cbc0145e107b1b2dbdd3a5561299d1054082b0473823b811de0478023c81d500ef40788078b81038168e05e842e4125ed85b64aae42d481e0120c4181d1aa9b0f1c1b4e8d0f029c0e03108900a2f035201aa40d580d9606cf836d80de88dea46f5a1bd91b7c06e003710371c1c4c074c038f0397c1c1e1008053512adc0ef0aee50777227d87ad08c7f032c016c98b90860c15df05487b710662437a237ad209e8dbe037102edc0e98851a0a7004488b2f0827020a0225c113c089f022803aa81d7c0eda076f82d1c0b90497b45bf83b39952c8562080421d311b7c0ddb022408de82f4228bc94de85a90765a5fd06aa6ad1e06d3a36ad1a1e0d17069581aa40d580d9606cf835b80a700448046f2376d0ddc8dde46df01b800dc4070e039d01c301bd60e0e19b0a24681d768a6702a40c401890a24fe08e2866246eda377d1b7c0dc703a601ce1dedd289c945a4a61251c21df01f372982168f0b6a0bd0ca3842b4015a817f60fca040f820980bec05f922cc0e9e516fc4395429c0319c145e044824c212618205c86e206f581c080e080e0e073f0ac314510849e4623837d9123404fa46e50277913748e9e17e105ec504dc2d1c92f68b7e02f4214e089ec89a703d6108786cba1a241b6e46960bd085fc05fd01720089008cf856905e843312168892564a1042fe02fe818f40c7b031f031f80f1407d905f5817e085b638f345bf011200a700a2f8a81056002b14540a4fd927cd0ac0100845e301d311d3cbd3c46df0372816fe06f406fb127f90bd08acf02b5017da3de511650f4c8448451105e845fb02fdc1e1c0fae216d8e3cd16fd13da93de8f3e07cd8172227b417a193b289a604d383b9817dc05fa216d8e3cd16fc0b7f03d3214e0145e0448027b2ac311c1e86e206e381be40dec8a220bd0c97d4567815a00ad4082602fb017e492fc8b7e21caab4780a700a2f022412610930c49a64283126e91bde86f8437ca36f80dc006e2037a0381c5618849e448d09de863388a210de88dea437b236f80dc00dc7070301cc41cbe0e0f073f8311c09f289de448d02ded0b788bbf88390f7a453503d9d93228546054b82a6c1f1cc999437a236f81bde23058f89049e5144212000df286e21586226ec0c9014b20cc48ac74543833bc316a8671437103a791bd60dca06fb2288838d3260871bc1cd91cde8dbe0371037bc1bd68a220b90f4f289ec8b7e0467b8f383bf03b1c1e4c87ec077f03d180fb80fdb03e801d901f3e099b24ad2145092be14bc24b3029a88f548b7e928705a222d0210d00a702a30453502dfa3d5440211d3686e2037085bd1e9ec28bc928e494b42b0040210e988e9b474f236f80dc40dca037a01b841bec2c9179db053823d3a2df80890cafe0b44493d45bf125000a702a30564c3c9f88042f4f559303a6e08903d20080401ed17a3cb6376ea10b7e89e9492e065ba36b90db095a74687834580873115a16fc05c2227b0f2fa27a8ec7861d1160471e68b7e05bf916bc89ec210e63b40f27d688406e21ee9841885a3c0f275aa9a5fd01b4e86d446d5a343c0d120d17069581aa40d580d9606cf835fc1b3c0d6e8bd1071a471ba36f80dc406de039d0383820f6f58e171d16128edd1dc6908c1fc6179e900c4637a183817fe2f9e0b5079965ec6286e08c8046504173221425641d311d368e9e46df01b881b9406f40370837d85922a4c61174f7921ffe48871fbf05a604c7c55187ff814e014dc0f2b43e521705a0d43ffc91920f2b4517923447ee4244a1e4b21c890e488dbe06e3837bc0decd90a0dbc8dbe037a0fdc8093cbfdf127d0dca039e3bdc87ff82d186aa690621ab485fd01b4e86d446d5a343c0d120d17035481ab01b2c0db606bf835b8145e48b2453701f290a90aaee0bd0b2ad4371037780df20472445d122790dbc86e446df037280e0a0722039e0ef7009f48b1a458da183123bc3ffc2c5807c05ebd01f299116873a46df01c8891200b17457f020b92a943dba15ce082e4463812b112b5140e77b83d6359ffb3a3855fc883a431c8828515393b85d5823f9273c15864404cc3c90fab2ad437101be5d164cab50dc40dde242b321490dc88dbe06e501c140e44073c02f42ef7016368b1a427ca15c5deec45350b820d364687a68e82e0844584f60b50c5e4514d0855f02afc90b086de4372236f81b940722039e0ef700ae02c6e66aa86e206ef01be408e4b3844ae504725abf2572a425a255e41642c6d1634857148ef484942b0b375a4238cced9b3c15899bac17a10cc48fff0627818a419bc0cdf03fe2ce3c906f20d60e1c8e1e46df01b800df0ffe20ac4d4aa137427be0ba30c2e0dbca263024f224f97f3a85627fbf05e445630bc7a411a3bec1f3c044a228a2f1e1158c1481675d08960ee1066263fca14f814fe0ef6079f8253c0cd804ce1a1c828bc6aa085601956a1b881bb40dde0735839bc4ae484724457920111b7c072202e8815c00bc88b175aa21021c46741b780e7447fb44172ef700e4a885f06e501c2027cc1b780e74cb920bd0c7d244d30269c0ee8081e05f7017440ae0044a23f522b18157e0561104eb3ae99aa21b880de20e0e0331228bc09ec8560029c02f390e6c8e6e46df01b800e4c072903a082c786ca0a26f4a420339e3e9c16e84c3423fc98851f3c8f9c04ce66cf47cd426735179978a2b18675c86e20370b2a98331239bc1d363dcf2117093e46f521b801cbe074602d8216c90ba419160d0a100842f101d311b7c0e5e03a2819145afc341c0d0accfe1794873646df037bc0dfcf2c20ac076960cc4a2ee8eed47a563c111e987d3ef4f20a701dc60bd0c7884415823b811de0479077381dc58f040efe45cb024ed0de88dea46df01b800e62073a072f91e0c0cbc8cbe43230323c18fe05b2457301e0947c617fa8f003d3c63c091e080b903c9a0b486076169cf35a160d1de208008bcf44cf8134009a204d203d011dd03c64f4f1172c81be0dc232a97ac505382e43040050860bcf844b02e595184213c4e7430e88ed28b960f690c8f02a544fea2c207b4a27a919010a240a26051382ab80aa40aaa061d0f4f10b84475a63ac31d64797c3c6d8892a8c28eaac754592b8796992b878ea38aa17a10b52107b422403c9d0dbc8dbf4370a1b911b7c06e00371037280e0a071a039b03a7c1bfc06f9074d919180e780f1e639191cc917fc0c57056b817f909d409ee44d581906377417a18e3605fe639382f3d136c09ee44dd91c650af4064a0c230d9f46878369c1b5cf66a0bd08662638c11c6c0bfc860503030b500bc6c2f3d18363dc617cf0c5703208cba8635ca8c00b520f27637522ff818ae0ad7032091bf88d909db36380a1b881c1c3e5844d5818111b3c8689036a0c6b87538e565176eb5f60dbc8dbf4370a36f80dc006e2038281c680e6c0dfe037c83a6c8c8c3e58478f226ac0c0886ce4687836d9edc42f3d0bd0c6c9436f236fd0dc286e446df01b800dc40dca038281c680e6c0dfe037c83a6c8c8c073c078f2f71817ce8c1b02bd019280bfc89b6027b226ec0c2286d0468b01b71edc51aec8c90a1250371037fc1cde395945db910c917948465046f310c1115d1a6a8d728d0f8d330bcf42f421a901b2c0d9f05f3a306c0af41db34607818148d4e86e2151a2e18809d0061143250f1e86ef01be41bfe0e1a07378e5658b4a8bb70236022b888648bca6218212384174369c18d68c562349a1b8819dee566179e86624374038380e220714028c919b08d0e0be7460d919c8bc6c17a10cc48d97434481a941acc38620677819c58ce4910b42750309c184c04da1ab2820b91e3c846403240a454433c17a13b66aa344303013a48ca420ba0e988e9a474f236f80dc00dca06ed8385c1c3c0df6232c217a1221684ea030901368105c84641993227ec46f417a13b66aa344607813a459271696150e2d4057d530b383a9433bc192e32ba42ec017702a00ae760dc2107b422b0a970563a5a2c095884658b6904488b1545b5227b116bc1d560f1f03cb03cbc0d040c3a08310f4f10b520f2744ef828bc2fe82d1e1aa9a369d0da88dab468781a241a2e0d2b035201aa40d580d9606cf836d81afe0d9e06b7117a10dc406f906ff838dc1cde0e9b2308a15440cb4231846778176195d517d41e3cc6014553118180f1cbf99454b82368158ec5b444f10cef195d21760463089f67acd093f62fb015610a800ac742a602a5c0958878e44ad116e84a3c1519eaf517a4858a078e42a4015610a800ac742a70cae90bb00648463105402caf0aa67b71093f4370838381cee107b0535117681e3cc5b945530fe657c1684a0025d450385e7a17a1148e3d6362e0a2a987f32bcbe027b226ac181e05fe460d82f9d18ae0ad70302233bdf6942f3d7cb084f645ff026ec17ceb1e20c23093f62de8251d7b1716ee8b740a967f333eff0f1d054957ef216b078f30b140a90fe66187516c60bb8091e22180bcaa16d01709e9e513d83b8424fd1b4e8daa4687834581a6c069804a3a23dc497c1415698a237a0d0216341a9f0a2e0a0b077e07cfbce683a623a791b7c0dca039b037d89fd42d3a16dc198911dc08ef077f224f92a92944d5c4ca1bd116fe0dbe03c121d31deccf4f62284133834229f0e461486f4628686f682673aa1824295668370bd62861d42c283f622d3c3f8cf4402f44198919b40cdb22bbb15148aa83f9a0f74c55407f3214580d02456645bf014d88ad0a03346cb2366d1a1e0d1a13d53c849b0284459e78515117afa86191019a36591b36b3824687834680dc40d270346039380e541116046b211480ae043d20d02454f101984188222cf2da1b2c86cc46cda343c1a2c0d1a069381a700d181116654b0b4f07edb0b6d08784455297707ba629c216888a7645391fcd05a51ff50fdb82d242cfa28b22c7c119e0c67215a216a81fb68cae061d0c78116fe0fee613ca8a380de88dea437b236f80dc00dc7039881c781cbe0e0f073f8311c09f284fa426d10ef4105c8b5f421882efc5bd43f99119f0b3e0bd08acf02b401f801f940fbb5e7387dc86df0371c0e740e0f89f706de4372236f81b940705039e44fb849fa34d80d5206ac2242094782ec8cf6826402658256417a148f01e3309f5047e488105810b7944f4461d42da83313116514ec0a7b029f029fc0ef2079e07d781f600fb404a604a7819a40cd80682061d011200a7044d6222f01f4963c08b7f07d3a52751c6ea46d4371011f92744158885b638f345bf83e9d88e88b1f0bfa0b4786aa68da746d5a343c1a2e0d2b035481ab01b2c0d9f06b7029a8893e8dbe036f0373c0e74104446f5237ad0dec86e003710371c0e18074106ef0383c5e8444aa0239222e87bc80f774b9487b283d9217a15e660a064282220b9136c046c0246017f909d88f92127e86e906ed81bd00e0a0e1703a004111093c893e57a1036fd0dc8848c048d011f80dc00dca03e2a1bb01c3c0e87039e0152088fec4835f06c2c584fb3cd587bbabd0108d805040f6505e84473211c908b888ce4503226d80bfc84ea027caf7c028741f490ba205a918762176088d286de46df0376c11cc845a0f65104446f5a1b8822a28dde06d3a11c91a1e08ba06bd81b012b6c1744883ca314439b2bcb0737d10b008903d3d88a50d0e7bb10d9643663105c6cdd1138187405380517aa30829d0bb6864840a2f1746a30a9648b110d1b7e86e14d08a2ede21bc1989592286de4370a68451b7c06e20237037dc0df20e9b21660671837001b8811b40dfe083601be41cdf0b360ba40bbf1191215644c3417a10cc486240627818a41e1c0f5607d703ff817d40bef066783358195d1046163e05d187110bca42ee016e4095888fb0b610d0f068b034681a4e069c03464372861d10eac0fe2b1e045bf83fad08900c67029c0c534451c4279437a237a91bd686f646df01b800dc40dc706f781bf81c0c0e2f039883a380df80701038b01c781cbe0746071b839bc1c1e0e7f062390f4d174c3b280256224580bb843da0517813e909f2c3dd4260015304c0243be13bd09864563a4465093c15700ac405e204c322399424e842009f543bc42ae015780ac443c9023921791098204ac50a087b882f010f0e1e3429adeeb413e9877a064516cd08fb023f08b000958a127130d08660b7d084715df0bca45178177009f484f94256223ec875e0ac744b7a51853b7e04e9153f0a8610a5826e9108e2d9a0ba2439661d110b550ac0056202d488a38671909e60b522c91436f21b851b7c06e2039401cd80df20b3742f2211649fcd0b747f5c15900ec207a007cf01f801f940fbe461d02dfde9e419897a7a8671543f8e9ba1b1a186487088c3a863d4380444f0114418750d060bd0866261bd22fdc19bc0cdf85ab05e861b7a2b3c0ad00f9e03f010dc418741f7228a70d9a169e14a2162d0c3a21b490dad66761faa866007d085f30f465e5c02259980c11a94b40045e66450662616d10d2917340768078303d381e9e07d407df81f800ff20ff607f3a2f290e6c8e6f46df01b880dbc0e4721a610cc83f542d3c4fb0ce82867c889e022883aa80eb00ebe03b103b398664076442b802d3c84d50c9914ec077903cf03cfc0f9c0f9e03ec03ed81f4ec33003e830b6c16fee9e6169e0bce439b239bd1b7c06e2036f01ce81c8e27d865cf05e8618290c2c863c43174567815a079d21f720bd08662463d018f81fb6b2f645a7c17582f430be5103c041202fd03d19797005700845a1b880e420582783505e843312313c0c5207ec45a7b55182f422c1886028bf785ab42fd44cf01e801eb70be685e2856403d081f980b523a73616c01b8869e48deb055f0f36449f50b880b523a7345e72cbc00dc407364737237ac0e600dbe0370037bc0e5207416c37063a03c501f640ffc0fee45bf8f359c79cf3a9e7343b581db6b8d20b522c91521c0bce82f42198917ec0c4f0314816a5b19416a615a4371c70dc510c5e5419890ccc05d2195d217700958854448ff0a8e1efe855882d4bdd382e13a58a15ea32fd0bb822770e950cbf43a4a1d291b7c06e206f7839bc09588ba6179d05e84331218e818f40c7b031f031f819b4076e03c503d6c0fb207e603ff02fac0bf00cce0335109d01fb6c283214b028bc204686e2061d037ac74f285c219b0879882b00158818743a7942e102dfc0f308fee424f28c05629a06f442ee011c911cc8dbe03988518508602dee145e3fd7061d0e9e50b840b7f03cc23fb984f08560114710448811a1b880dc2053820890b061ff501e6182ee848020df909590e448e4746df01b881bae0def06ef039bc84c240fc425621588ab0c129084b4885e1c1f2237d0ac404b6179d1461046fa23991456233a845c424f45178408d426c06e203984027a123a12f812fe05e6439c2371c1bbe0a2f08e504ac46f7a1be10df28dbe037001b880dd20ddb039b037980dc205e645e7308c510340432042f0e0f9162e88df451741768248220b916ec50fe0d00055c02af015800ac40536210b236f81bb60e5e023922399707c04be210b812b10df086e00376037981c4e091f5ab288ce84b3c027836f01bc81bde0e06038481c381c4c07310743107c80958895a2101820b928c208e6437721b801cbf027a18ce085e02188e0f90a5c06ee43e621b801cbe06322003058b81f0e8a8e20f98cbd87f342d19629c1001127e84b8025f025fc08e486ee46ef21b800dc4070c072f81d041c1c41d342128123812360fee43e6217042afe9ca706d72343c1a1c0d36020624534128e88f60933082e60503072c1fdc849142e08d59477363e1e16ee891e02c48cbd818ce0c5f02d92bea8084409f7027b2bd004ef418648342856002b1106d1094804be207e011c98166410869b541aa43912391d1b7c06e2036f0375c1bde0dde0b161605a05990420105c86de4a9d836f80e00070504dd04faa0c621290831a0b1a4219106591b7c0ddb039b02f39096d063a0de41461024822dd80bcc873846e38377c145e239a7f46391e83148a2f81f90b1b458d210c882fc8dbe039b0179912fe0b76025621241254a1be20dbc0def071f820b90958c086021090e38517c17482cc045c9a898e5fa0a621b791b7e86e146df01b800dc40ddb039101cd81c4e0720039901be420468472447321a000ab80560052f01f3182b884580f751655025623e1d118e04c1051302de80bc88fee42c101704162e8b1a42cc0186477d03f9a18ce40964340015700abc0560029b103c081f841150417302cc823e0fe660962376d1b7c0def037f01c381c4c0e861093812b114bc063204c3300180bb807cc47f721705df4411c9118e04300232012b11f0e86f8451301b800e640b7b19e2217047f75045808e4a2ad1093a217c1b7c07000382826e827b4cd7c3774206882088572045782c5d11cc8ddb46df037bc1c7e0731025628c542c141864163684210423a1108633901f50ddc86e0038601d0418be2faa0f75072247232391d1b7c06e003710397c1bbc047244732849d084300ba0948095a206e21c891c8e8dbe03710375c1bde0731039a037781cde162c023922399119c8430025b02dedff0424fd815a082e60599033008e488e64232011641f0e8fe645a3028982fe8094742a4ac5386eda1bb91bbe8dbe03700371c1c4c0731039a0397c0e700a5e03e63009d174c047a02f23021c16f60fee42e081214394e341a42ab0499830c82c6908600866023924a8027cc319c08ac08e646eda1bb91b7c06e0039301c301cbe0741204d8317e04e42c6d108e13ea15ce0ba616bf4098804f05d402b902c78a43c10880a0a1eea204686e20378838380e280721072381cc01ccc40450341014d8809840572021c07c857f0bbe86eda377d1b7c0dc706f781ce0095885e642ee40038aa507ba997b03f9980d204724473301d515cf00ba105ca127442f8231c08c80dbe052f813d90958954743748140022e4319c1bb68ddf46df0371c1bde070e074301ce00958863202f321770098204c207f73000c8084d54a0b820fee45bd22ded15fc05dc041722b9c0b64a136041f903e830c82c6d163484f9427d22198108e20ba0a62055a80832136804f4006105d402d46f7a36f81bb6047244732fed90c320682201a0ee6c1f0e9a0f0f7505c107f722ded15fc05890417220fc2d94ffe11b7c070e07430ffe8804c8ba642b50c670256218c880028ddf46e381ce00bcc85d802ee013041fdcc00304173001865ec0fe660042186416348578053701704406687cc46cba1214192c068906c70b6f834101705aa9428981f0e84e90a21081a02c1143f823922399424e84c104638108416f4ccb2426c3ff609590ddb039b10209ff7a1ce11b8e0ddf023922399107e849e0bcc85dc047fa2068108cccb2124c05381fd921a000ab805621fe72ff5c127cbfdf671b0bbe0bc906de4370a36f80dc40ddb037c811c97a46239a0de88deb46df01b881bbc047244732e0f8097c5186093c86f446f5a1bd91b7c06e206e381b781bde0e2606ef01c9067180a5e0b16011c911cc8fe643e623e1d168c0a261fdb21865fd9c2c6d1634842166ed3d5277d13fb00517a1999fce8fe90127cbfa1049f228bc2c32a13606efa12b11b8e097f3b050deb4371028bc811c37bd1b7c0ddb05179619836f241d19acc1b781bde9fb66aa68b460c0e886501b4e86d446d5236ad2fe82d1e12b8896e81a1e0689068b0345c0d220d2b069f81ae41af60d9606cf836d81afe0d9e034c0353c1adc0a2f1f9f22afc0ac0055a1fa022df87ee4bf70429c0f2a87ff814e0795c1001179e85e843312319c0a70078e5dfeacba919de0648063f8190419eca34c518f82f9d0bb0095a1658a306c09c832ba44dd810310dc4082f037081bc41c1c0730073b83c6d105c88ff02ff226d808c809ef460702d990ba40671474d21b801c3c0e87031905109df43bfc85150f7f87ff8fbc80ab0beb71f518fcd9133404ce1e5706625f94a2e6817360cd7079523f9d569a07c9448d08c050c8c054146990fff1f842faac0f8087f452250fc300f948a97048d012790de88dbe06f781bf81c4c3f13067b28d310bb0095a0b3b84ac85e7a17a10c8c22ff029822f9d13b6980a1ffe3be85f64a2c185c343ffc1e56878e43ca2f4f17b200f265f2b0f95c0bd08f1e454b813a07abc86e2037083838747a84f64607876cd0ca862c61ffe09871f518fb1d160c360445bf8fb207d920f2b43c7284397cac3e85078f22a5c09d00cef1f69019710c8c067812f2a315c15ae060444d5813d90e0a8dbe038803898bfc424fd179e865811a62256c095c095e147da315dd94cfaadf39cfa15f4dc3ffc7d54bec047f7a1fa97cca85aa61d50fff1f5583f590f80beb81aa901fd14894fad67d6c8c8f48730fff170d0fff1dee0fa140f9484e8048d013e5093c8e0f46e386f69e9eb2bf87ff83cad0f1c8f2a0793216a8417ece4616fc35521b020fa790b9081be1ffe0fd642e207f487ff83fbd1efe8f2a43e4a13a0152e3e9045bf017186aa43f9e7cf68b061ab322dfc1fce891a19b0af1910de88dbe03880519833123ffc77d08b7e1f2f2f9e11fde8cd71f3da2dfd5a6c1fa97cca85aa66ad3d52458302dfc7ce6be56657f0fff063381fd10f80b14d1147041110de88deb46df01b881bde072c05ab162c833123ffc0b980b9a07f7a1fa90b5417921ffe0f2b47950f6401e4c8b7f7caf110b6c190cef569b055c02af015800ac41008468381a147a7a3dda03a623a691d36874e474f236f80dc006e206e3837281bb606f406fb81c141c2e0740070f03a1c0dc20e77070b037d87bdc85e202e103c7c1e5e0796083102dfc0b522f420793ab4782fe8355346d3a36ad1a1e0d17069581aa40d580d9606cf835b87c0c8aa61f0801e397276b20d1ef8027dc143e846c0232811900958882e447f096f849faf81c1e3cbe0b425d106585e7acba90c900641528b3e030bd13df902ac2f7f5efdcf58d797c04f64607817f9184c62c6127eabf73081078e59068f1b82a80f7d8799a3c7a7ac6bdf01ef9015283c74c83409d043fa0bd08c6779e50472445d017081e3e3dd543cb045451b4e8d0f0354b09482a5106582d10f7790ac4100845a3bd1f85a3828bc168c3ac60fd13d3d02e10770834e0514de6a4b209aa9c7f9467661e3a0cc4a08f1b1b8d3c90bcc8ba728d905c202e087e982d4a0bf8547052c82b004021294097ca1b2e868906dbbdb885e7a17a118d68c56062b82f9d183605fe4573026d80c88306a19de32ba42ec1dff8200224fd179e86624635a315818ae0be743250197118fe2d400338a2edc17948b9e05d3012b109700947447b8259911540592020622cfd10ac167a0cc48cef03240a77d316a86714635a1971177e05592d1f05aa7b1509f61eb4219604698854122193d86437103a6c20109f920bd086e10723839dc77b80b1a458da2b9815cecb7242de1062088b3ce38200224fd179e8a8e02ac227d8289805094507a103108c409c604a3a2f9d096404b1062b82b6c595c19710a940bcf4a260d5a8507caeb827d438381cee17305dee2bae837c838dc1cde0e9b0563a5a2c095885dc0677b2ba93d9813c57a9a13ca1ffe257105c3232580a9090e60800a7c1179f040045e7aeaa029ae85d91d8f01031083408360d5b226f817ce8604432c107182b03a569e38a1a000ab8055e02b00158820108d07034281d311d348e9b46df01b800dc40705070b81d001c3c06e11e8ea16880b483cf81e7a3d2284b3a137883d8cc3074f2365a05a307e885e7af43918ec0c7703d703f38196e86d8468b036a84c463a791d508fda826d026d92dccf4251eae07e404678e9e5d97486e5144c05141e7c0f3f074b00f7b47a301ed120f61fe55906a16a57a142c1879f2b42e296932a979e305e84567815a074f2f07a74f2342e667f06120c6505aa661905361b028f2bc31c43d185e523c9a413af27e20c441a21f76889605a7b3498340885bc5d7c046a422f022fc2bd204004687034d8791a10321a8c06b02b2b05d11488a6adc5e741a090bd41524284c10010d28069c0235211780818a5a0791b05480ab1260a08010cef032431e48200224fd394e0937449b2241c0904040c447b0251d2d7234da080089bb04eb01429105c846153890f4645a787a488310f2c51a1e0d270bfa32a5869b3c8584c304ac86d521b591a2c0d1a034c034a8126c893742002235908d48837274d053608b28499837101b85e4bc38dc1cde108b42f321989654c90c3467f16c99954b2ad9dee33a38370838381c8e0e77167f820b977b8355409f1093f44a3a1690828c1001127e895f047b04e98234485bd952c1001127e8d2706970235908d48937449b2257c106e042904bb106a82f422b3c0ad00b170fb90a2a1ef5151113dd0a2a70ff08cf1d3c8f0f91dcc0f3e07ab81eb81e8c85aa1e32ae0fd124ccfc213bef18a093c944f14b704005a170d518145e0682115721b881c1c14b4429c029b81e348f3a4ed2ad0690aac05521a34aef95109e084e1dd48f124197c995d0cbd0dae436d2343c1a3406b2034d0eea9128c8ab508b406ee48330502849faf08d0944077c03c481df90b543c3403b8211259db41a047862853174f70a2f02250e9ed455c8539037101b841c1c0e47073b8769577b809ab1df58b1a82f42ea6078068acf02b40b0780fb88a2f02251483822482c5d2906872247232391d0e488abe0517036f80dc006e206e3837bc0e9806ea06ef039bc211686f602f3224f912d4526e77268531055f02ae877b085aa77f30a6e1e3d1f6203e4229bc793c11280bd0a2ae437101b841c1c0e47073b8ef7016368b1a5df5a211c0c18cb7277c609ef4433082e85a3060740c90856e0800841a29ed05e85dee02c6d163489ef42ba018602ff48d142f442f390bcc85d228d90f9f07eb81a08773404004331214e40a700a6e079323e3d6e7c1da544d58ee6c1ef6bb315dccad0690834055602a9010310f68842504838213c08503ba31dd48eeb4341ea08f107f8e4340ddc8bce441721b80115c070c0282a33bcab3c2f3d0b442fc35eff0a3709330d9646cba343c0d121a3206b3225186d3a36a91a1e0d16035901b600a52851c197d0a2667890434029c029b81e4c8f8f5a34a1559a0d4ea8c76688512051301558155c055205538ea841f3e0fd707bda1ed163ac3a9e45e7a1989706e20f45d98a168868d2b73e1daf21b881bbc06f906fd038681cde0e9b03a8833bc0ce2b9594c5aa2a1c1b7e8dc6454d81b801b8e04ac471381c484730ab81428c811e818ac3b5311ae8bf30635c1b841c1c0711038a039f8747abb56428cbb5385e7aed0076982f9e1b2c8d0f06d7019790c8c356503240f8f82002306c546889bb0274813a0105c8f8f44178192808188afa256f0400463382ff818ae06410623a442d135604da096ea20b9106ce18e75beb1d50340bb2d87bda1fa11456e9b275423f5e145e329f07cf83f5dd8dc3018595c8a38208886f446df037bc0dfc04ac454d811940bb8e8ee08008426021405a0849fad57974ae24291216290dc523a05a202d483c990dc407e846ef037fc0e140e1f03a203a6c0ea235535ab4841881b4e86d446d52343c0d120d16069b01ab01b2c0d7f034c0eb85097009474988aebcc1ef6ad5d0f690bcf43312eba118ac0c5703da22f9d19de0c1b0338acc156a0424fd75c8baba4259129e82002103108c2eaee0958895a58f93aa107cf83f5c0d0409df05178eb08753cbac5107a03ded758c07e85aa9a2d181b4e86d457b6860741a1e0689065f21ab01afe06ca758305d169e90434083daead5a8341688fb0c1001285ebab71d5d053d9084c084f20190400441b01060595c19c8433c4a7a0dc286e219532430d0a9c5b3e1b4e8daa4687834581a1c0d9606a789ecca6bc2f3d18ae09f605f3a26f8836cea74754085aa74f7053605178bb907934ea690b540a2f592d3a57029a0f2685e7a31d818ee063c066503f3817ac0fda42d50e9ed0a620abe1d43a289c155c0aa71d2e0cb79d3f210d00d040cb7436c234581b54336a1aa987f28341032dd686ce9b6145e044a655f0bcf45830e96118ec063c05eb3a7282d4b35485353a6f92d90e95d3d4ce9800d04469a0a703cbe0b5232f0674f05a9022d364086ef01be41c6e2af64256211941536266f11bd0a27055702a9c48ec8daf43448351c0d629882198ee936145ee93a2010874c474da3a791b7c06e206e531e68a2609ce82242f8787ff8e3cc0ff80ffb03b481da80f08078503d483ea81f5607e207f78e8e9b26c13b02ff41b841c1c0e7772770916130d0fff0289028980aac0aae055501f011edcb9631d15210d00890356c1be70f2b84cb81324256417a1741e8ab7055d8265c099204ac46f7a1be10df2ae4006df01b800dc40705070b838780dc20e771906ae4ed0c0a1db3430a01848221684fe0a1d0fff1cb022c7c08b439d442ae0157873f486de4370a36f80dc40ddb06fb81be411bc846502562e2681e568bab48ff0c671cf28237953400ddb437723779424a8dbe037001b880e1c073a0386038381cfc37e75906a96b0188e84fe22170fff023281190105c84da1ce4a1b880df20dfa070d0e185095885054597025bd713408fa1e5739761ccc0e6e108ca0464041721368739286e2037c8ca9d1a9417a11ffe0dce0707039dc09f484f64885828580bfcb89a0887230381e568e174212223e8863417a11ffe08de46eda1bb91bbc8ddf5092a36f80dc006e206e381c240e1c073a037301c301c1c071c1bf3a2b1d13f411124885813a40bfc882e4607010916e7c3857023f0f2b833123ffc0ab20a9b02a70e5650dc40e0e073b8e4ed2090373e1c2b83cad72f208de46eda1bb91b7c06e006f781d300df807500256219c547f28c5e05d7033b916b625be08c80a1a0b2b082e833121b790dc28dbe03710376c1c2e071a037c83a6c11bc8465025622a18158e854e050b819c518bc14121ffe05381c428f2b87ff83f7d69ec85a5021a3956850da27ec27b437780df20e9b5aa50fff06338c24c1e5685381c898e4e116ac8e56472ba1cb11cb48dbe037001b881b8e06de06f781c240e1c073a0373038380e38393b57d08e4e5c90c13e55efa13ea1ffee48e1ffe390d0b94a376d0ddc8dde46efa84951b7c06e003710371c1bde0709038701ce80dcc0e0e038e0be8472428a9718b887ca82f422b1d150c04ac4232844495efa04e90275020b90bfc88ae0607011f82124319c0ab8055e1c8082d58721286e14a9da1b88094859560cc4972946eda1bb91bbc8dbe037001b89c7cc19891cac8e574396236f80dc006e2036f01c380e18074107070c83519ccbd0a099c389942d1016a45c6831e01c2183eec1fcc0eff03d201f480fe20fde03e883b2c7180855c02af015800ac40685080422f180e988e9a474da3a791b7c06e00371037280de80705070b81d001c3c06e106fb0e319144c07be47b5241ec5e84c8366c088536053383c9d0f90907b65cb38a8429c8e2b071708512051301ef963ae3daa261a38a357590e2b408008bcf4587a16216c7c857a041db50d8831112a8555028bc5cf805346bfb06821c508d8110a6205360793a28bd73e41448144c055605550e21c713432571e4f38276f9d38411c218d82c6acc0fbb07f303bfc0f4807d203f883f780fa20ecb1c42214c40d04360442ab014e06bfab73e70af09df05178e1f90d0c31d5617b0a97291f06821bd70e1d80f908a6a1c228402070aae15a14ce384508040e159144c055603df23da96e7c38570793ae1850dc406e106f585ca51bb68dbe06f7af298212840c84ddb85e86ef05955216a239a0dc20e0e151a213d9183604da0ac984e6889534699a1da2428331228980f7c8f6a454b813a0420a8a87054305d0c0ce29655425621b8817740e0e3b791fe51bf507be83aa0d5983c042c7c14d4e0f60a6c3c6a10bc43766918380a1bef2239c11dc08ef706d043468d306821c0b210d0145e36044513015581dd6845a0473237790dc40deb1c0601dc510dc112a434421a290d188689068b034680d2406c1035f0366c0b1c093f45e7a2d1c5d3cde46145e36094513015586f9c0eeb43b8a116808901456029c0112024e4209c0828089e044f8114008a204aa04ab03b681dbe0a2f0238a376d0ddc8dbe037001c380e74074c038601ca41d6c85e843312dfa40ce2b7e002ff2dfa80eb8854e02750a1b8513360485d38317859bc17a16fc005fe42750286d664c855a61f5062e04db0a0782f42d8110a240a2602ab02ab86f728acf02b481df0218a37d102e89487821a011200f248400449fa2f3d168e2e9e1a672343c0d220d7b0360036580b1c0be75758291e50af4097a0587a23191af48429297b05e85bd622698134e0f3e079f83d3c17dc05fa079badeb50868d9326c9679960bd086625b4a0de61189e06280314818a819be07c2485b81ee15df286e20370841ec11cc86ee437001ca4fe84dd3c6ef2b78d453b01de4089034690f210be75758291e512f4231a20f68448036f21b851b7c06e206ed837dc0e500736037c839381d36377a08040dded5bf80f76698907b1698907d9698905e843312dd6c69983755463d031ec0f1407d905f5817e0199c066a07c3a1ee93cca86e20370838381cfc074a1bb0a1a180a72dd0618ce346906238d94d0a70211256190662453d814f814fe066c1b788f779a660d8dc201037501b730f5f822d3702821a0dce10bd0866243430dd0118f40c7b033703e1d3cca8539037101d28171e32fe69ceb4c60f650d0e43462343c1a340dae06cd9ff082f42198918ce3709433701e2817d605f80667019a81f0e87ba5a6602d1c3cca845a0371023990dc20e0e073f0376d0ddc8c4706df01b800e1c0e860386018c86e28082e4232013a45618855a0a2104da027d22ae80a702faa5b29a315822548d0e46878369c635cdab06dee0f5f47bb81168699836371b20223991bb686ee46df01b801bde0726037e01ca4163cdade0cc4b6e6453d814f814fe066c03d92116811cc8ddb4377236f80dc006de038703a180e18da5a41fe1fe5107e879950dc406e1073b85d6d674e8ddb4377236f80dc00def039301bf00e520741058f0dae00ba20bcb5b64222bc08b2082e42562849c09d20a9b6ac505e843312319c0b348b374304817f90c6084ea033302bac105c846405c38d58915362efa08b405d103312166917968b37462f019c5177404ac454302d684b7c15700abc0d071b53211686d48239a1ebe87b2417f066246eda1bb91b7c06e0036f01c381d0c074c03860402114fe0f7743d92bd015e665c9e0bd0866242e602e680b9c067003ea01fe41fec0f7f43db21168168e3667421a023991bb686ee46ef2377d1b7c06e003710371c0dbc0709038701ce80e520e0e039c02cdd1796862e02ae015800bfc91061092a442d09d4082e4309013f808c8287a6c9808e64a43a1bb915ac06e002c421ca40d788b37468b031591c1c40210e988e9e4a1ba36f81b940ddb06fb34ea833121e601e5c19c618ce059a5a7a859985a3a1b9822434c48371038381cfc0c670517852d113de8539188f04290a592c9145ab0a860a0508e64a1d34f2820022f3d168e130d1ab00bac85cd62c3e0e6c873846df0371c1bbed6020ba20bce439b239b91cde873846df01b800dc40dc7036f037bc0e520deb06ef8b2440b328b375794a2bac08b20abe109384729b0b3619822c896f9b068b2440a70bca60bd08acf02b4815a80bec059942cd22d7d08b443b21ebccfc23b6613ea5c6885a51d950b47098682c3d0af487f66c06baf2168e8686179e8d0e4687836b8197c860023b735661e4f0682123b249301b5c86da4965a343c1a340d0e069b01a68229a0936576c34c39abc83edc0efc07d003f501fb01fb60f46077f01f700d040a2f1aef01fa1170e35520fd30b8702e881fa56b2435bd1abe283fc3fca1e6545e5a1b880bb006e1073b820b92eb6846406eda36f80e1c35c007c7a12142afe8c9606d72343c1b0e06c605ab85b6854b827686a00d58a08683506443f820b90dbc8dbf4370a36f80dc006e206ed837dc0e50073603a0038781d0e06f90385039381796b5a316fe012b113ee04c16a0b0c6702520116408e2885b0417236fd0dc2b4e4437001b8815d40e6a0727084fc163c2dfc3fa908af057581110290e88e646eda36f80e4c2c7a0cc486de06f781bf80e9821270417212b10ce2848e20d704724473222bc08b2849e67883dee12de8dc71bf7356e4437021d86ae4356b02002d59020641a046ade0b870f0311894be9356b034134c1858fb4f685a3b2bb860f89ce855784535295ed54e0b4ac78209d0d58e168e418a152e14ba0e12070e68550b470986b4c98517814e459089048473ba1cf10dc40dca081721b9083dc219858d42d1831c42d193044d450fa1c1744179c87364737a36f80dc406de039d0391c4f86cb9e685c05392a333537436f21b850dc88dbe0371037280e440728072701cf02aca0b1e3e870c67041725d6d08c80ddb46ef236f80dc4070e07430391c143e95600c6505e8433122fdc189e062903c401fb13e868b8e02b8017440e50872946df01b800dbc06ee072309f0d9bcc23b808f20f176a25072948318bce82e882e380ae005b04951108b85f3a36590d988d0f068b034b80d384afa285e3dee08e28459025622ee81536bd020bd08662422d086bd0c5c0c5e02ff219c519fc06310a2105a56537045a0c6132f0083d82f3925628736439c236f81b8e0def06ef811c911cc88c72357053969b10e9b43712ed5836f21b851b7c06e2039401be41c9c04ac42ea02c78a42420b92034376e5a500f5f4f32a1b880dc20e0e073b8850920902f7d09f30d2e06bb2ea283a627f941b7c7c42168e0af6161f32f020f705395a510465654f344269810b870fed2ed8126d0b4759930a6a1a2c0d2d4692a899e07a703d581eb6078c594f2d11883dc1001127e8bcf456502b2c0ec00ef703d083efc1f8e07e603c8a2c3920f68d7646bd21b851a1e0d170371034d80d320e9b08a6824d9126e9008047b89f91128e8b87048307de86638d16c68a28a2602ab0d19d68f0348b5a34a2d1d71a43cb80f300f2a078d03c6d0f1c907b436f21b851b7c06e206ed837dc0e500736037c839381d3610085bf90ee6078303c380f141fe6483da34b90d34b2f0468783468170e0d96036d080e03c0cd0d8663065ce1e4e8eff03d203f981d940fde03f88d0d820f6a5f403f722e1cd08c2c7c0b4a2e3463c10bcf42f8817c81db60789123b2d0d8797c1001179eb44544cf0267c1e9c0f5607ad81e3120f6995758ef06e1866382d1c4e407d8616fc05c2108723cb80f300f2a078d2c8585178d0e1a16c11283e842d180894cee21b5c86da4ba42343c1a3404c4068701a68fbe411287a343ffc685284ce683709f714370fff09a50d0751d8c0efb07cf01f800fc48fca07e787f4d0b4a3eee1ffe340505a30fdf8b5ba24fd1b5c86d8436d2343c1a2c0d1a069b01ac80d6c069a08a6815200c90055842a08251d09040499428d0a569a01a2d183f8ccfbd67dc33fd19f333f78392a3728384419890b980b9a078383d3c0a70c3b2168e05c805a301e000f480fe619d407e899db85e899f6a2d18765ccfad168c1e0267d28b461d9533e619f2a2d187ef42d183e94cf8d168c3f9a3fac856019dca7695395033d7065f219793b8e8a3b0687835a8fc141001179e8dae46d7a1b610db48d0f0344834581a340d0e069b0351c1b54069a08a6818d93ef886023feb1dfe432001508197c8dae46d7a1b611a1e0689068b034d8f25c2d18793c2d1c3f44269ca28428bd9d4422583ab414e12f94158020109464424f284c83a6419890df20e6f082d2173017342f1e0a70cd5e67289f770badacd75096417a11636a7dc1635066242e601738179c8570039b239b91b7c06e0039d01ca42aca7d0e2eb69d66509b10e98515a0f4854b958f882d2cdec6f7cc534b0cc1bd11bd68dbe0371037bc1bbc08e6423921164115e402a0dc20e0e0723813e516348b1b4433236686df01ca0fa1c2c5d2af604724218082e83312cda90b980b9a19b68cced0bc8856066ad0ac6055f8cd585e3ccd9d157e334220b505e859a02cd490ac00c3f031127d384cd814e024f41b801cbecbda0ba82f3a0dbc8dbe072f32f682f3225fcaaa4cc316564cab8737c391d99243a6d9a1c51883724cbf165e0100843a623a6d1b7c06e20391039dd970c2c5d0e448e4746df01b880e98100865b10def598406f99978332b833123cfc1e9e0f5e45e9066242e602e681e9e07f907fb03f7917948b4f039b239bd1b7c06e2036f01ce9993c160858bccc3065b0a7d203710391d97242879156c14461ceecb920a2c1eca0800893f43662366d1a2c0d1a034e01a30128e905108190d9643662366d1a1e0d16068d034b80d38068c5dc70fff028b0f6e828b079a82b1040210e988e9b46df01b880e44cab20bd08662464383218a57417440ae00bce458da5204737c2d3c4fa432d8597801b881c8ecb860ba2057016bf0662434203418338ccaa50dc292e9437101be41d3627fe21170daa468b01b612ec415c02aca89be14de8c120bd0b2a911a2817a116368b1a42b8815c84fce17fa16368b1a45732477837c839bc1d362c92211732d2428b0f66995f01e45089005c8196083edd6584ac8d57468a4740dc4049e449f237782c7622d348810c3a657f05aa15ae25ff96562d19995b83edd0b840c3a4e410662473783a6cad4c2c180b54203913f221b880dc20e4713e1b2ac881721b881c8e2cff2e6105c80f230b06407308860447882e854304ac95ae90c38200224fd08d488d6445381150a93416a964b41001179e899f32af040045e7a3ffc64ac856405650159817cc0762077b83be80f420f9a03e703efc0fc28fc703f30201c101c0bd702c4235d91aee8d7a468781a241a2e0d2b03480351c1afe06ca034c81b640d02130d428902898144e051402ab02aa80f788f66426c8133864ce8560029c014e43b4a1e4663ae093f432f232f964b08936592d0323c0c9004884250022ac63b016520c580672164f0791422431dd820022f3d1ffe31e944cf0267c09a004d1026901d600ee40ee7079d81e780f400f4e03d423d581eb614bf64730def437ca37d91b7c06e206e501d241cee0e9e5c0504ce1919a14c40ac00682029c321f83410c7c86450907b422401b850f1886e2029b03a6c2010655e64183221590f03cd92bca9151425c15d8853505c8432ae1e320ab8055e0342840210e988e9a474da36f80dc006e203828385c0e800e1e03708bd080f32b1f40bd105e8451302aa81e6c87994b9081e3132ae855c02af01a142010874c474d23a6d1b7c06e0037101c141c2e0740070f01b845e842faa184e082e83430c75463da8a2618f50f3698f503cd9231ea43e63b41e661ffe31e003c22f2f837a037d9794c33d90bb0a77e179e857a432d09df033231d48a50100882e40b4650d0abca20d0c05395cd50fff0ba1068617352bb6883dc1001127eb1af4473811d011d408eb023b03aa81dcc077903be03c181e1c078a0201010146364892603408c6f10aac0aa70555283391222315c0c728da746d52343c1a2c0d96036c014d8ff841dc1133605385d692ed41797a10d05ef80a2f02670c5e51054082b0477023bc08f204a903c403c5c6338912a483122ab9849c1dc50a70049c437a237a90dec8dbe03700371c0e980e5f03a30383c20102e8d03410be840b9021b942f422a9c15540eeb58be8161515ac05b242d8217480c8a89b64b7f040042140c3dd0832bd9a0d0231644298814e014dc2fa1185e03c79179e8648032f236b90db08d0f068b034380d800d9606cf836a84370bdfe0bd08662588b217f017f40c7a063d818f819b60edf05f5817e0195c2fa1185e01e610b900a6a10d0a2898154e0f8758a587ba86eda8c3c6ef4c4f562823122472f2397d1b7c06e0036f037a82088c4ba18ce0ba602f10c494b2acc47462448ba61893a2efc625a0585456b015b00b64af66423f01094105ca28e130e8fee82bc015e41fdca28e05bba89908224319c2046a1174371039f8623c856916be847a056b0c3dc2c2c39791cbe8dbe037001b781bde0dea461505e85878a209c0828089e044f811401db408de46eda1bb91bbc8dbe037001b880e1c073a03860383814d421a1451301d711d6cb0f902ff213a8143c861209f309b612d60a07820022f3d160e042802bd0c3617b341989617c8b9a05cd8be85870c17200bc887364737a1ce11b7c06e206e381b781bd60ddf2c37309307952172014d4040045e7a8685154e2ff061a7041a17f382f9d18ae064125bb040045e7a161515ae056c17b321098109e30c405f3a36591b2e8d0f03448369d7e344add0c8c0649032503f9d46041f2660f8c2ee171eb1360a6cbd6e0bd0b09303c903c681e5c2ff742ae015780d0a100843a623a691d368dbe037001b880e0a0e1703a0038780dc22f42184b8bd99105e082e453508685144c078e478da13a408c82a34427ca184828841094105cafaa1e3709f624a7112a4437034390d10868c48312343c0d120d1a0513035d81b4e069203608366c5f048b070635a2c980b202e8c42cf22ed8463417a10cc4892602e40c05117ec0bf70627818a00c540bea05f78335860388686182b018e1144c07c243dc2bbe50dc406e106f3837ac4288093e424f241105222847e037c2409c105c86e0118c811901c3c85a608008bcf47ff8369d0da88daa468781a241a2c06c006c381b181b2c0d9f06bf81b281b3c06bc05ab8bbd90dc406f907378c0b5160e042802bc815e85ecc8feb45f3a106008340c57030222cad173c067202e822f2912b44fe608008bcf42c2a2b5c0ad80be757b321098109e05a04308a176045de8bca451302e9855ec1f0a43728a2617d421f090f70847e177ca438449f417a15fee86860342840215f3e2f2843a623a691d368e9e4283036f80dc006e206e501bd01c0e0df6049f2127911f629114256220980bec05f902450277958641001179ea242455382aa85f422fd54214015e85ecc8419020d0bf7418d68c5705f3a36591b348d0f068b81ac01b5c0d5f032f219203b5628fe179e8da746d52343c1a2c0d96036c04b3c5f3c1001179e8585456b815b05ecc8426042787b617e5c480c5f3c2f3d5f860be746cba1a240d820c6b42c80b3e864712b78683840210e988e9a474da3a791b7c06e00371037281bb606f4039903a3c56188df6024f213a0122c0cab025622ddd08b005e011cd04da04570505851301f090f70aef9437101b845ec6ac32261a8aaa5d9105e844d30269c09a80f4f03d603d7817dc05fa158621b880df20e1f074d8402044848a2615ad83cdd09588a9b02328a1b820c8106852341a18172e291d121b8bc29763c1615179e857a05f3a315c635cadac2f44198914f6053e053f83afc1dec0f3f07cf01f601f6c06690267028bc0d040a6a5ec50c57468904640274812301436849e5131870e8200221ed29e6103209d220ba43428a2607bba1ec95eb60790429c2f5988952ba7975e417a1124c05c8179e236f80de80705070b81d005e628dbf437221b801b940e1e039e0bd08140c89b602ff213a809f286120a1d0c6712d60c5f86338286d143e84ea0c6506de03870bcc51bd486e003860bccc105c84642e9304da045705028822098747d3cbb25155c0aaa5e050dbe037101b7957841721498c17a12010874c474da3a791b7c06e206e50376c0de80705072f01d141bec093e4a5a023ec522284ac4567815a80bec0f7a42328191408e485e216bf0662453d814f8563c19890b980b9a03b403d3c0fc007f907fb2f0197642e8285e521cd91cde8dbe037101b7820f690b22e4e237a1c342af645432ba18370837ac0e90049e449f241100900047e1488a3fad204e0def42bc82dad0cac0dbe02ec23438274287d82242a30849b224dd0800893f447b87de04a3c1748190c2d9a153685920dc294a05d8b0400449fa12108ef41b8483dc10010a281062083401a04261a2ebf42c422c3d0ad808560819130d5d052e78179f16f41746ae7b836f21b911b7c0dca03a481cf17014baf52fe8514e42de11aa179e8d0e43462343c1a340dae06cd865bc32f411200b90a1ba20c4112a5d210bcf574f0b5c11a1e0d2e06bb0ba8922548688434621a241a3406c106cdad6d8200224dd0b10883b25710bcf574ca343c1b4e0dae50530d0e08950ba410d788d7a468b0345c1b5406d95055040042c4286f0587c2e5d20442f3d1a1c868843462343c0d120d1a06bf01b041b36ae9608008bcf42c422c3d15ae056c5cd9044843e125b2024f25704256435d90d788d7a4687834581a2e0d9606d501b640cbc8c8e14150be7857b015e881d4b94145ba2e40023282a6c11bcae5f4371038381cee2e355c8b0dff03850387c1c6e0744074d8b575158e86de4372214001b7c0dca038281cf10a148b745c8004ac45430116011bc84641722a1b88573e8b8f486f06e10707039dc105c84da428505e846f7a1be51b7c06e20382839dc20902142427ca26d8ac744120aca41001127e8fff040781020081208970226022681136044e04a301d501d5e075e03b083b3c0ed28ed703b70b4fd0a240a26055702aa81d6e875a42670b7c90894107b422403b1d0dbc86e14755a36f80dc40ddb06fb81ca00e6c06f9072703a6c20102e0042d483b290b84b5f220900b8f591f2dfc07652b5f116fc9f9208b40471423282c7809588a8602ea025bd179c8b5a0b352d6716dea15800ab40aba029c03aad5bd212d93fd905e84331217083b4a89ab16df87f945af80eca4f32a11680dc408e64370838381cee0ddb4377236f80dc00def038701c981d4c070c0282a31780c5c067142ff213a80c6209ef42882438108ca046413ff02c7824f2882e4423148782d48b5f07654b6c55b5490084ff2a16a4178c0eca56be22dfc0b84076652530eab8763a4b644be486e206ef0595547a0239a160c2da242d483b295af88b7e02e10b464755c7f9441fe2d6c02f42b5f01d949e65422d01b8811cc8e0e073b8376d0ddca12546df01b801bde0726075301ca4163c2d86462f018b8426a85fe4280910b82f421989166e8b3645d389ff8181c067142ff2153887042f3d5a968c5716b82343c1b5c065e464702f9d1b2e86890360a21b85e7a1b001b2c21bd167d0b7e02e102f391d568ba64f450686029c88b745ac01729423921194a9dc4b650b522d511d952d5242a702b1d150c04ac42328859053c809864417210c53d2cb5403314b5296a5c19c5316a8a87054d8ae7c2564aeb4635c3158171e242c437103a6c0ea206624677819c5190c05d2437d04ce166901a085a3e2d2745bf0b4c81d8e8b9602e283aad0ecc85364c112ce3169781720755c890920108bc60ff283add0a6c181d5a0522dd2bd52d0045830b4850a700eab42e12ce396850b474755c14583ad457a4359428bc195c2d180804096c93d141d311d368e9e5253036f80dc40dca03b321bd01bec0b7f0c0e88c102afe3aea145e2d01429b01708303a2d02075bab27105fc451c8dec17091204b3f8763cb3c82f4417a159de856002b1040210e988e9b46df01b880e441730496c8a07d0c44060c163708cf051784b64455c86e20723839dc59c42ce31659224980a6c7f5a0a627d860bd0acd4429c03aad0b822cc043b322ff859562cb502ff23b292ac08ad64793281f45ff2cc0821a01a08598eaccc42e101120755c11201d56853614078b3190cbc1128763c2f3d261a06384587a36a9183c519a0bd0863850cba369d18360d0f02ff21b0015cc0b3e42bc14838959a15c015fc520e59583aae4340854812f2a14b10b68a50e4b6497b618ae075a4a9383b290b52045a04732376d1bbe8dbe06e381d300e7010080a1d0bce82d484b651d94abad0c7106e20370ac9193e2054944fac408e115c20ba4ffc179a10fc0887105d066056458661837085bd1216417a10cc48c870643017f9193619c6342241ee29cc107b589b0da746d52343c1a2c0d9606a7a59f83312b0f90ccc2c4c07cf83f5c0f44077e07638b1bd144c0f7b562087b49626a168858d4242a454307b48331215180ab2054e067d83ded58a68619033021d250e948e9646df01b881b8e0dd706ef08b8d1c1e04b6046f2233910be13e6127e9061031c2251d1b4e8462213f242d205d05aa0a9289f550dc40e370735839bc211685e644b702edd362490a40a9c0a86158f2bf542d12c398497a14b1109e541e25b205aa07cf81df8583a861903312af894852243712162b0200ab206e20330219851bbc0e1a038c839ac1d3628744338a2ef919ce065115c08a9f82d507dc83312af89485224371216215640dc40dde0385038681d362c030338a8d310c8c2c08065fa339c0f68ab84022c105b83a4a3a591b7c0dc7039d2bb2851303ded573e1ed2127e8d97436621a241a2c0d5a034e03558128e89f60231050995aea1b880dc20711038a039dc0e942bcd42f422b3c0ad0148e0fb9093f469b034fc128e848212f70552033ca34c8331290a4158e85440338a1d3152363a6e57ac0ac743312151012dc50860cc4871a471d236f81b94074c039c819c517542f3a0bd08662509b0823c56d2867145d501510179c8736473721ce11b7c06e006e381bf00ea00ddf04b7a90f008e4946142ff2217809dc051903280a5f87078412056faa14253d704f985e7a369d0da88d0f034481b001b2c0d7f059f215e817ce8c5720f304580a0905562feb0458570f0c5618d70cf655cd24a846db41001127e8cf646dba1b711b768689068b034680d100d3706b381a88128e848204bda14b1125e842a28712352446f21368b93c1989197e8ce702d501ed108b0296a0a090749516d817a10cc48749474b236f81b8e0e2f039d01d301c1e0671427ca13e90a880ac7454fa13a409d49eae0cc494761047819c51754054405e722b1d0e6c9f7706df038bc54fc5bac331484d8a32428981e6e879a4a5a22a1808b0235f1c1d0c67037c8387c0e8804ac431902a6c287417a11ffe2b094567815a81f3c07e003f123f281f9e05f602fc83de91f7cab2043430a8bc0f24ab2b4371037ac0e60049e449f2245811f606624256237d91b940e9e0338a32180ba42d7e0cc486f9074d819c51ecea9df42ee012b117540458047da5a885e7a3ffc0c90215b432e2aaec4630a31f02ec01904170c8be745830a50d13760f67558621b881d36100853bf0c670707039f8a44c24fd0bd0866255778ab490c50062a066f0337c1fd687c2551783cb90c90231f04a3a256855ec86e255e306f9070f812b115360465143f06e106f5904482f42198918f6063e066d819b81fdcaa2f03cc21001179e8648032e28c61463e05d8032082f9d451c2943427204111081886f44417836f8105c873102460b7a85e7a198918ce2a6b42ae0157855728a7f07bba19200cb8a31f155d8190417ce8c1b14a1a26ec0f64aa3443710387c0e885232229a2a250ab1066247ff8aabd0d0c068407f781fd10ce2a4a615178f2b9517aaad9515893f953721001127e8bcf42f4219891ffe0c6703240856d0cb8a318518f8a4c10bb009474320828d812b40b8645f3a15610af40c1b14a1a514c095c095e12f1826ec0818a19b041782cf90b1c856c0595a315854e685cc07bfa1ed9546886e2070d0387c1cde074402f2218c80a20846c023201415105c89b60372251882ff4a4f020108f1b474da1b8951a42f3d0bd08fff54c90bcf42f423ffc54122a2215178a9401fde0f2b43fa291280c90065c518f8190417cea28e060d8a50d208885fe44dd81bd91edc8dc704db0383c27b424fd179e866247ff8192042b6865c518c28c7c0bb00947432082568170c8be745830306c528689bb151c217300f6c8bca4847aa3493d101e391e36a9e002f4238381cee1e3309ed25b25279093f48a68a6700ab0854104a3a2ed84634a919464ba9c3849fa19214cec241c273419891ffe0a7b029f03ead1f4e8ac743240856d0e348e37471d28c611b7c06e206e5017600dbc0deb039c81799541485c202d507d08822079083312a81053f88a7b029f242a833123ffc0b980b9a07f7a2f290e6ca4271cdf299814d8aa7cd5338299643c72a5a52a5227bd1e4d29db14f101e510f1ca91d121b812b10bb80a9b148281194130c848e041723c6d45ba08ae11bd114d14ee855883710a1d1153662d6127ea91d3085093f44ad0251d176c231a464b88abd5386078e521b83c6d45ba0400422c0683d11bc85aa045d011901e4c85a0441722bd8105e10320800914d02410156112f6846002062a13109b0047c051b024bd10ec0836057d818110b3c8c570b1d093f47ff83cad229a055854cf219e0523a299f025622568128e848204bda22e81edc8458116e88de8c20893f849fa8c7cc2042f3d4f6604f154b4a1498493096c94c8c2f3d455e0be7518f813814a1ca629531c8bfe52f30bcf515782f9d463ea55e0cc48fff03fa29128494c24080824019c5093c848c14bea8a6c0c8419860bd0a44a1490a327c2ff49ea552cc864614b5890205252849e439d239d91b7c06e011a1a39a812fe2efa4894a4a6142e237a080084f14a2427c5921c8a56c1efc8f6b54a7a902045ba08ae049f2237908caa4fe0bd0a44a02ff2327d494c100118362943427201031105e241854a5090204880893e424f2122549fc17a14894245002ff2190882942f9d138c04004296218450858243e0958905845af243a851789ea52010874c474da3a791b7c06e206e501bd01bec2911127d0400449faa2010a548857025e016d0487c17a1209005fe433023a5945368dc7040d24319225012302090229b0cc10def437ca36f80dc4a452179e8d9605f3a325d220c120029641c140e920e7747ff2144460b27eb093d040045e7a134009a249920bb20400457b818450b40842a118d0662437f237f91b7c06e0038d01cd81d340ac7485c0bca945c0a3d80f18079114732344833122468494c144d424f219c50de88deb46df01b880dfc0e3707378a1d15102a8c817950bcf433121e301d56079112b8818e11b4e86d4468781a241a6c06ae06cb0367c1b6c06b10ed582f9d518a86e206ff838dc1cde0e9b143a2a2050bcc8bca4338a15300cec08db158f093f470703238463e0947451783ffc170c857a0308a26ec0a82235e147f0bcf42ec017705130078c075581e444ae21062031c2369d1b548d0f068b01a900d800d9606cf8353c17ce92034647097950a94040047ff82e194b3e057a139aa18450854272a0cc4891a122509298093c8671437a237a91bd68dbe037001b881bde0e5f03a8039bc0958a5b2455b017a145f68654143e05fe8a1e287482a40a56837101b84b7a42a5c52dc1748179485dc0256223ec4b5e91ee0bb20af70b710662437c839bc1d3604ac4a2d8bca85e7aa09d0a240a260513814500aac0aae02a902a9c1554077647752a0cd124c283b12d909ea54bfe2607120401df91dfe849e5423a17a415ae28490777aa1311a1e068e06bb021ec2c441a900d6404e60a530a9712ea25d685e7aa0951a1e0d9605f3a306c0af406b203630367c44cc86464ffb10084ff2a92980b5205aa03c0a3bfd4c3a1dfa3fcc8d2f43448351c0d62107245e7a6fa1180e1486179e8cbe43000c6b941101a05122435180d6004d937d10bfe140721b9829b077082f421b841c1c0e47073b817f92ac08c3f058d22bfc0c30082e442384f8824c22aac24d458d034c414d93f3416885014844a05a3877e85a381df90bd0a7ff437101b841c8e0e7702ff230fc4fd25582145e8aba4f90198a44eca2c8116781b88093c893e437c839bc45800781457b8898816d68eef42ec01229173412b1091220ba0dc4048a21c90ae7058d22bfc41744af443764b4a0cc486f9073783a6c211685e642e902e993e3415f815fc05fe42ba082e82210223841741b881cee074a4f7905fe433121ce91cee8dbe037101cd80df20e9b0845a17990ba80ba7084704ac84df840c8a7f01100088a20ba09ac09ae0206213845f3c16a907a417a14f6822ac4330a2c6916368c2e060b05fe8a6c85e88200210d808741032131e1116126d05e844eb8275845ce17fa0d18445a4bda27a242d1097f4861c286d13ee89fe11bd068213c509e711e760f9f53c58fa6820022f3d4f1c899f02680134409a40eae03b901e890f4a8b7f0b90a2aa8b8049dcd396c3edd16fe1f7a16fe9cb60cc4a44a125308a38208886f446f5a36f80dc40def037f01cc41d4c0e6f0861a12b1122c05dc0ad982f29130c85d213a0867193ac012b11bde86f8437ca37d91b7c06e00371037280de8071a039b01c601cd406e1074f024f92088047e081389d68158e86624bc725cc92e7833bc54fc1989428886e206ff839bc1d360ea70861a96f10ab22734522508a38122c05dc082222619179486f442e9036f80ce28731139e0231c08d8082e423f273882f42194819fe8c2b0b7d05e842ff22bb90c5c15e82d04991d397c3f6916fe1fda1fae8b7f1fd50f6b45bf87b4849fa991414d4271a451389c804e468a77053d01f5937447d850f0c22401faf040045e7a2b2815960fb749868585820022f3d4cd8a70b456502b2c0b0a8d7646bd2343c1a2e06c0036c819790cf091ce127ea6c3453b829e80fac26e84513014501eec87b1530381f454de204ac46f7a1be51b7c06e2037a01b84127c849e423f020b9204e048c4dd521444232896f10dc42261054388a0c0f88a69e1f4d07b1536b812b11bde86f946df01b880de806e1049f2127908fc082e4813812300f88a5b31f4d214452de21b880ab20dff0c5aa60741774065e52dc09599122c106c52df022e80f88864a0232846d87bb49700563c9919144c260705e7a9a810c4a0f6f43e0a31ad1b548d16036c09aa409588def437ca36f80dc406f40370824f9093c847e04172409c09189a8a4288a5bc423281b88150e2261114183e592afe3faa144c05144d3b261c2aff268d50a2296f142bc06e203850387c1c5c0e6f03a20991c0a8a8f5f42e9085905e5436b92fa412b11bde86f8437ca37d91b7c06e00371037280dd20ddb037a01c680e6c0e1e073501b841d3c093e424f211f8105c848c042f010c411bc845c53372973c143689fe158f07be530e8f7e87eb83edc3ec28a2607bda1ed14c9404ac46f7a1be10df286fa46fb236f80dc006e206e3837280de80705038d01cd81c3c0e6a0370838581d3c093e424f211f8105c848c042f013a52e8c851142bc06e2067798b592b4224285e7a17c418ec0c77031e03b6c0f120bd607ed232dd1b5c8daf436c21b651a1e0689068b0345c1a1c0d470358836a80d500d7a1315a2aa88a8c10014c448a27116c854a409e2840c442d0b0f828a0638931022a9c8a8c97cc200410a0083210324be88579020022f3d1b5c86d946878345c1b2c0d1f06bd01615161e856c056b821ed17ce884f032492b784270213c2964323cc0f416a42186a1994a32243a5172c2ff82ff4261920d896f60b5422ae4a32286650dc406e106f58586542600ddb4ab990c68647865e9027852082f4238381cee1730523c1e3382d50430d0dc406e106f58391c127ca5e1093d06384966238d832501390308c11f84288082e4256210c81bde8b1746df016b8f8ec192032e443b832e41228152e4a46091404e80ba184ac92e784448563c19890a9c25c02b5304ac46f7a1be11b7c06e0071581cd81cd4066242a2a19980ba452aa457c198a0c0c13ea194e8bee0a9832ae464885d2466115e90d8124310bfd065e4abf819180f88848a45f7181d2aff04a404ad01a092cbc12d012dc096b4b5105e843028182827d4306c5f3c24f91bd48deb437001b880df80e6f0b45896f883414b1820022f3d3cb8152905f3a13c509e484e13cb1066252b0212d012dc0a8602a2024f90de88dea46f5a1bd91bdc8dbe037001b881b8e0dca072d81ce80e9806fc038f0397c0e8c0e6f070783a5c0ce2a5704331295cd2d160bca42d6033e8457a943e1ffe3dba0b50239a2c681b221ffe256c4b458f6e82c70b3f87ff816b01edca561466b078605351f6183d281fa51f4c07f603c0a24291ffa4bf921f290784a142554517aa1bd11bd68dbe037101cd01cde22eb466705e847ff81da40f080faa03fa22dfc1fac88fb049f21bd11bd48deb46df01b800dc406de03880396c0e74074c03730397c0e8c075006ef038dc0b580ac742a3094301fbe8b461295020b915ce05b042d9212d80bac0424460b864587ff8948d144c07c047b72119008b0237a127e85e8433129449153409170338a175848f6106102ff2251d09dc05191178a19180bb48c621ffe07ca464b234c82d8216c515cc19160ae00bab0b61244a1253093410918091a127602b1d48a28662447d024f90de88dea437b236f80dc00dc7071783a380df80e0f127902a7d19f6939a0cc4854e0338a936d495405d612df0e375236a1b8811f40deb127d08b712df24db42a7091bd11f4093e437a237ad1b7c06e206eb83779259c927511f4093e46f521bd90dc00dc7037e0397c0ea00e0f4965049e437a237a91bd686f646df01b800dc40dc706eb81bf01cbe075006ef038dc1c1e24be158f08fb42a705e84331223ec496e8cfb0338a1759250c92c90a9c246f440d0115921ec17a10cc48671524ea175812dea47b0210144482100442c09ec8a5a1957074c5154a36f8091806f4093d247b02ff23098185e13e60cc4a452024f21bd11bd486f646df01b801b8e06de039881cd00e9806fc03808397c0ea00e0f0417219c50bd0a481047d8175848f605fe42c0017782df42ea848fc08fb12df0967022c085592230064416cd057a0b3d04ea206d057e0bfd0bcf463b031dc32e41001179e8acb02b3059e8331233ed235c1c69206a38de0cc4a452024f21bd11bd68dbe037101b780e620dde071b81cb01cde082e4563a33f80b7c8430057f09159174c2f2a18ce08de4239211645ab41230451c20ba0e928e9746df037280dbc0dee2063073a473ba1cf11b7c06e206e501bd00df206e445ab0db619ed082e514da424920f23f9846708de8321041c06774321918f4176518c441d036f41b790dc88dbe06e501c140e92907e1b8c0e0f0417213b027cc1b881c1c0e7748330ac7438d238dd1b7c06e2039d241a836f21b911b7c0dca038281cf11ffc23ed204c373c433c1a981ace85961c1c074a47ff06624338a1d311d348e9b46df01b800dc406f4074781b84204e2276424f28a1032b424f90de886f646f7236f81b8e0dca039d0383c1d2e05e84824089540cc084f9461785fe847d824f90de88dea46f5a36f80dc006e2038481ce80e9806fc03860397c0ea00dde071b839bc158e8546053523e282c0086782bf0b7b820022f3d1ffe23cf44cf8134009a204d2075701dc81e7617210f5105e843312319c0a0885024675954b822c075a91b408ded478c8ba604b7a11607b3418e5165492d00da923a411dca842918ac07b951df811604b7c1989175404b60338a14110a9c13f247688ccb03c308908455c3f5e174c22e350cfa2f3d0bd08c7f0320833b918ac0b66431ca44601b4e85fe46878306c884428984704a39d11cc219891f0ca39a0f73066247b7a1f050a9c04582939238811c4a12d81794a2e342ec08e351a1e0da706d707ae0635c2f3d1b2c0db609040be785d3096f83208315c197c86d8468b036a8635c8e00216a25be0cc48baa02ea019c50a9c1efa0cc48fff07fb83fe80fc21f61451301f011edc854e022c023790ce2896f450b833ac282432f90cbc864145df05a2119ea36282b9082e87ff828982c581f021ffe0f6e422c08e68371235284d584f685e7a1904197c8daf436c21a241a2c06b106d5029190c0431ae1bbc0e1a071b823790a048a17158f093f431c2369d1a1e0d3606db08c7c4a3c1888a0fc86810cbc1bd00e6c0749049f22f2916bc32fe0cc486f446f5a413d1b7c06e2067f01d30b75412d012dc5526174c8b8e346a8a1b18cd23284371037ac093c897e04bf82b1d2ad62f2a1c6e0e6f0563a13085e548c890dc485120cc48e37074d989c854b231a8331219c50e98a3131d350bb619ed043109250638467b2524c6d3c17705bd416a45e7436f80dc00736073514aa86df01b880dbc0def06f5824f9093c847e04172122411f612b2127ca2f6093d091a024f289905bd43ffc0c9207f4448d012790de88dbe038803898976c8b04813c23ec49f419c50e988dbe3faf049e4a278a5f864721978371038dc1d3651760cc486662961048a048ba2bf84db882e8a740bca837101b84b0cc19891c6e0e6f074d82b1d212e2f2a1bb6a12546df01ce88244100110ee0588420f04f2849f28b0024f42178091204ac44b388de82f421bd11bdc8dbe06e501ce81d2e89ce0bd086de4372236f81b940749039e22738245229c8246229e914e082e867f0bbe86f728ae11b94061e074b866082f421bd11bdc8dbe06e501ce81d2e05fe43100660864ba19782d5102e82d415ea83a5089d90c3c19820e988e9b474f236f80dc40dca037a01b841bec093e424f220b9122c08fa09590749474b23a5d1b7c0dc706e501b780e740e0f06f7020b942848422127d06de4370a36f80dc406f4037c824f9093c88fb048b04ac8246082e833121be41bfe0e37073783a6c0ce2854e05db841b0158e968b0959108f0bcd05e8473b81d280bfc866043030cbf86df073a82e8815c0179c87364737236f80dc007260394928a912802958777c1cc51b7c1bd219342dba152e04e8081621b880e140e1f071b8286d158e89f7454304054889417a142849048060b8661853305298308a2db813760781432882468093c86f446df01c401c4c051914bf2232432f05d219dd224047d7a1b98200224fd43fe844c044d011380ec20ed6076b81db8080204040341088c514d48682179ea22b10cb286ec25a48a6a257b221a0a5b818e51b4e8daa4687834580d800d1e036c08871155605360535811a443dc19790cf02cfe18ac0bcf50cba180418ae0600076521d690b52045a04732376d0ddc8dbe037001c980e52181d0b1b82c78197c8766459ba14d80ba80eab42e310e990f821f910dcc1001179e930d0831018e10b108b0f46d3a2bd81a1e040c46cb02b685f3c1001179ea1b94312018940c4c0f5703ff031b90d040da7436a236a91a1e0689068b034381afe06bc0535087340b108b0f457b015e408188fea42b602e1c0fe085a91047886a0409a126c0f2d04004895087050f2c8b070214017200818a1a8420c016a416541fc208008585441b219385438cee82bd0be7856d148d85e7a1804987429a90d0c10010af40585441b01031084c084f02d0219e0308c23991bb686ee46df01b800e4c07292ae910234a3221b8811f606e106f58683509e41a08fb0c480c31c4607465f424fd1ffe04b20ba1093f425d08c68811a438424f42f3d17ce95e91b2d15e91a1d0400431c2369d1a1e0d0e036001031084c2cfa0bd0893e437a237a91bd68dbe037001b880dbc073a037301c581c6e082e42ff22b1d221e109242d884390af42343c1a6c145310b9058d42c441001083808d64695234680dac18e22b4018e20a6c0a671e3d05e84331218a00c54287a09cc14b20bd08c6705dd01304316a09f7302104c20ad9a2a6c3e14299c32f417a10cc48c7a031f05b182f4217f91374442e0bd085b142d8230584296096f421081658577c198919d4191609c02f9e1b0e06c63b4d108b42e906718370837acae14412027d4116011f684ee0cc4866605d514858b0c849e847321bb90dc00ba62d8f04be095909673b8306624ff28426d082c36f81bb6586628c8849e425a058650cc48ddf4855a371c0cec43960dbc0def201505e846eda37791b7c06e2036f01ce81c1c04f9427d226d809b405fe4276082e8b2aa1b880dc20e0e027ca13e909d25b4e09f492a011cd05c205bf8794856502b2c2c2c2f3d18ec0c77065da1a0895cc5c98158e94c9438e211901b8e770a0e6c901a3eef0e6a507d21b806dfc1cd11cd48dbe03700376c0df058b2205c9476104781b880dc20e0e0331282c441b6067142a702b1d41be8e6e439c21b801b8e071606ef8151512d6239a179c85e644b702ee905941989419414b40fbb82f390cec1eb545d502b1d1bde8dbe03748376c08e488e6450d054f022e42e9c179c8736439c236f81b8e0def06ef811c911cc8465235705e84633815701a0e1008474d27f950dc009a7026a017e81c3c0e872919203c095920a94a5a07ddc2e528bce46eda40ecf5ac418c3a8419890ce2854e0563a2a18215614b42e531fec104423d19171c102e437103838a5a419890ce2854e05db82b1d0bcc8a86039b242ac1b7c047246f7965383a623a791b7c0dca06ed81cd81bec40823fca10081026a1720170e20321003280e440dea07d0341207c85c70fda9034236b91b5e86da468781a241a340d96035881a6840661fd64553a03185c70f268242852c832482bdc0c228b6e42429b6f8200280e11b2c8d9746cd2343c0d120d17069701ac00d2c0d8e06db81b1416ae05d90647833d916d485b642a801520152c042c100b890e8290a20e826cc1989205c9476100281b880ce286e102a707ddc158e8bce42f3225b8177410ab025625ca41bde854546df0e2b85c70fb785e7a80cc197c865e432090f58ff70bcf85c70fd785e7a1989198e0cef0338a7fd0400a8b8710032323c0bb2201746d72343c1a6c06ae06c381b181b2c0db605ab833d916d49ebc457b819045f3c7fc11b2c8d974366236691a1e0689068b0345c1a8c0d6a06db81a701abe0cf648a681548ffe42e383f4c40b90dc406e10fbb97b183240120819748499451d0a56820027f590ab09fdc461d830dc3008841a09b30fb747b322e380ba46806179e9973461b818685f3c3abc1d8e875a4ff282e382010760e3a361dc20e988e9b474f236f80dc40dca06ed81b841bec58b2127e855842a402a580a30628a0e0a52d23cb40cc63f9f0630166f05e84567815a0f26c174459bc198934761b4b0faea7dc42010178d4fb0a2d18168e1f884687834381a6c0d3f06cb036d83b8e8daf436c21b690d120d16068d036980d6c0daa034d018d93f2a1fa3475781d841d8e8eca4f32a2e9c0dc406e10bada377d1b8e073805c70bce849fa2f3d3d60914d062d219040c041ebc02ac21504128e8bb6067b26894cc241001127e8bcf423a023a811d607704e8da12690aa81c4b4ee32301c62d41b481b4e0dae031b232f90c82316a32e686790366215611a2c069c229b04004965a24d92e90847c29230736439c236f81b8e0def06ef962c83a623a6d1d3c8dbe0371037281bb606e106fb011c911cc84650256211643ebe8b460af486074ee3c1e901f7658b2179e878e475b81dd81ef40f370fa0a1a1420109f1c43a621d390c820dbe06e381ca01c9e0b1e0f6c018d90c708c5605a382d181ef687be42b8017442ccc7c3c3e388c7f032087cb51a1e0da7031c22d1c168c0f7b43df22e380ae005d1081724ac5290686e2057f12e385e7a19891b2c0be74901833bc0c70867145a382d180e988f7b43df236f8171c05d1039b0bce8331232f90db08d1606d5033bc0ce2863843a622d181b7c07be48d68f5f8f6fa1cd91cdc873846df01b801b8e0726039481d401bbe0b1e047327be4197c86d8468b036a80c708b4603df211687afc2f3d0c8205d20f7402f9d1b2c86cc4687834581ad40dae034e01979229a06790c70a15002ac4480c24088638462b02d1c168c0f7b43df215c02ccc2f3d3dac864102e902f39171c1e601ef70da7490190f8849fa32f91b5c86d84687834581a6c0db6035b036a8229a1ebc031c21561168e0b4602a083ded0f7c894745d382ed8179c8cf642e28323c7bf424fd0aa00548054b1e36865f2315818fe7ac60cc48baa033b05c9825641510ca1c1e481e34078e4f3103c990cc49e9146878771d3d0086d84677834581b540636462b0315c1e368f27422d023991bb686ee46df01b800e4c074c039482c780ce28ba7166f0da706d7018e1197c8c7f05c702d18205c8f274371017440ae012b1439701cc016be9e5729070bcf42f4219891b2c0be7460d8480c24088cef031c23158168c0f274f32a1b880dc20e770bada17f91bb686ee42b8836f80dc0072603a601ca4946437782caa845911cd0bcf48ef845491a1e0d9609270be78a94826b82794141822ca795a09ac103215fc16b20bd089df0f2422b3c0ad0076103be01e49290007dc45c71483835701ac40d6c78ee0800893f4f1e2203c1134089b0200810101d56942f4929a343cee543318f19424fd229a05584547015240a300947447b852184db05fe8da5877843c5491514f0a0779c1b4e8d0f3b8f05e84eff03c681e4c9e140ef38771d1a1e0da705c7018e1205c8b46037103c9d1c8e0e770b98215c02ac005fe46078b1b85e7a17a40c820cbe46d721b611a1e0d16035201ab01b6c0daa031c218d90a9412d608db2499128980b3a04e72192067b42f3d3bd885e90320845cc197c914d036c234580d6c0daa031b2152825ac055848db2150408c44b523bce1dc7468781b481b4e65a61b5e86d84344834581b4c0daa32d30400449fa2f3d11d60402020281dc1273c9d1b42aa0712d3b8c8c070ee52343c1b2c1dc745f3a1b6524060d1708a88347c21f41a381b4e1151087d0d9632e70400449fa11d011d614861bbe11ca12d415e711cd04fa427ca1080805c17a109ec84f94607876cd194c10e04c58a1b88753c17a118ce05fe4623a1ce91b7c1cfa14d4197a21de365a127e853c0a31090e449fa12e4902c2d5c5b741001179e8aba0d9e275490ec00ef707e30201c101c0bd702f707615154c055402ab01310229a8d36469ba1a711a1e0689068b036b80d4a0d5e032f21920139e85180bd6141e8ec0829b83e346854d07c1ce02f3475543ac00cbe46d7236bd0db086d9468781a241a2c0d170352036980d6c0daa068f8277c09cc8a8e09b121561202e05410aae84115087c985a0c6d175b4377243a50dc005d4022c96c78320019200cbc8daf436c21a241a2c0da606d504115287218da144c0a270dca16b785e7a72c8197c8dae46d7a1b610db286da468781a241a2c0d17068d034380d220d36035201aa40d5c06c006c381b181b6c069e035881b281b4c06b606d50347c0d341d2b476b01e1817b4144a48a682898144e6e523a281d170e8d814603a4a1ab83a470a2605139b6f82002747036de9632423e04f09109e10323908724e0800893f423a023a824cc155037d005180a410bcf4e5b073410bd204e0060f81840138c04e40e77018d90c7085a20e78a1550229a8eaf03b083add148c875a423d0249c16ae0b6e03b322e1c3422107b0b94a1bb9341a86e005d301160b63c50e5202e85242c750400428a01558154e1ce54200814810a4c1b8c126d0400420627385198c7376127e92cb449b223d8937c1001127e8fff020c8126509040947446306ac9173e8b460635a164459f47331144c0a2702ab1b9482002277c3978114d0dca2138826b48a8e09e121064093289f60294046f5208a8b3a19ed0400449fa22681136040408de84e68200224fd08e808eb2c650400449fa31fc37821c3a4e4d211d011d408eb03c31ca485a30eff834d234680db45ade36960a3f42aa012651a5c869a4687834681b2c06da32e704004e24871ed28949c4546d52213ca2341001391c884f042b852f8279472291a1e0d4e0a9510198200234380d48040c44e7a10e89f3c1001179e8c1f0926813840cbc840c436ca10e8a7fc1001127e8bcf432086cd8203284340427810e810f41c56460f8480c0c20124d04df018e10cbc840c475ba16881b5c889a022703abc0ec20ec7468782e380d800db60e2d219e82d0c33d90bb0075a4d7005e68200224fd179e8be746cba366d0d120d1a035281a3025e0273e0aa80496147f09bf0e22819000c826f9a08008ed60a252369d1b548d0f068b034381a9e040c421d10198200224fd179e8640032086f5836961be60e0207035183e120308a50481122a00638432f236b91b5e86d8436ca6dbd1a1e0689068b0345c138e0db606d301ad81a3e054a02ac233d90a82051e062d224dd093285a602d2823a80978043e42008947820022f3d17ce8d97434481a94139689ce4427939c820022f3d154c05540df406fc51a1e0dae032f2307c17ce8d97436621a241a2c06a5034e02739080845360800893f469b01a90229a889a044d81010259a272a08009bd8127f0bcf4324019791b5c8daf436c2343c0d120d1606cb036981b540be74cac1204823a023ac51fc3b580f0c144a45370369d1b548dab47cb2343c1a2c0d17069b01a600db00d6e08a681979149e052802ac2147824cc1001127e8bcf45130289c0aac0552055386d14370a8625076b03d5c0fc80bda07b7a29b81f2c9b94032f255fc0a500fea4d1222e1c08f408f7023e05415109e0936469721a611a1e0d16069b036a8128e8c6b425c0168834220b46083d849e43f8410011b5c86da4687834680d48069a0db384e68200224fd0818843e444d01138168e2cfa36961b784324019790db48d1a034d06ded0a4c0a3a09330a3f423d011f0dbbc6dd45e7c2f3d36ca1b6f032f265cd183e0d974a8089cb8200236b90db48d0f068d01a900d3409ca44278215c49b41001127e8bcf4324019791b5c99e04687813900c200d0e035901b0008188a56444d01138090a0b3e43b322d1c168c05a205c383b1d26203b2a0d6086b1468781a241b2c0daf32e70400449fa11d011d408eb024ca34bd0d1206b1147f0400449fa6cc111d60a6e0cb40eef86a721aa11a1e0d1706cb01b64cb9c1001127e9ab14204811301134089b022703abc0ec20ed602008101009421ab84d5a86ad8198c0bcf4324065a10a90065e46d7236bd0db086d9436d2343c0d120d16068b834680d5806b2035c81b001b2c0db6035881ae01afe06ca06d301ad81b540d1f06bd01a68201a052c475ba12140ecc9af042aa01558124e0a46432082f9d256e8cf642ce063885e7a6b08359a85e90d6d015610a34093743ad210d035be8c57076522e1c0ba205a934031488341f12dd431ca1610087c85a60add0aa705232125035a40c6b496ea2d1c168c15ba179e8c6a030082cf90b102bee179e8fff05f3a4add19ec857a02ce031ad18b485d0056f059485e7a190414740a3605f3a24dd0ab08514095ba15e821f429b875d441d06f7c289c27841aa11a2e06d92d6f1a04080109df053706825198e093f4d160453435388a36028d01504197c894746d721b691a1e0d1a035701a680a30848209330400449fa2f3d19de0cc60d1ea192034648548032f2343c1b5e86d8436ca34380d640d9606db01a241a2c0d17029621a780d620d7f036501ad81a3e0d7a024001208120e048502ac2251d2e908a26028a0256811ee04340523231fc0c821a6242b202b28159607a1040381f790f788f66421f22e1c0b0a85a20d069a0f820022f3d1ffe040c489502f9d106c0418060d8259919ec92b745cf02e7d0bb0057802ce02cec16548c560a54869100fd28f7e47b5a3ef80f4c05aa05c706834b94c2e1c1794873646df01cc41d1c0cab0b7d07c6028c21ab91abe8d0f068b836b81b3465ce0cc4874c075317228697036b8197c865e451d0293824cc34d90d388d0f068b036b81abc065e43240518824ca1a611a2c06b606d50156118d68a2602d101f051ede8b870d08841ec2e528ddf4d06a371c174c43962a6685dc25d310234937172986efa42ad1b8e05d221cb19bc42ab01548154e0cc733f508f604b32106049bc408d179c86e2039c21b841b8e0ddf2e530400449fa65a00f8c19d7433c0323833c0197346cb2365d0d988d9b468781a241a2c0d1a069701ac00d40069c0346028fd11ee047c0cbb894785e7a36b91b5e8d0f0344836580d620be7432085208200224fd179e865e46d7236bd0db48d0f0344834681a1c0d3606cb0367c0d62069a0290228fd0c8208f7023e02f9d128e840c424081845085024da127e99670663065a00f8c196e4687834381a6c0d3f06cb0367c1b6c114d0cb9a36bd0db086da4344834581a3406b1035b036a80d3419840cce828fd0ab088f7054b0947849fa15400a82094743d8212e033280499425e0cf6820022f3d08f4047c020621204126c84340895010a01f1e85aa093c818d90c22102f0f910400449fa2f3d0cf2067806470156117ce854103208251d2c64847c020621204126c842612f70bcf465f219790c820c8e17cf06d206d3836b8197c86410cac063682a418af8a2523e591b4e86d4468781a2431b686b102a0823dc51fc2f3d0f420f3a4320819285f3c50e431c41001179e899e02680134409a40eae03b901e800f5408060203017b031ae895a0ca2229b80f3896b931b7163a32850baa19dd0ba60c80064f92d8c649a127e8f364a17a57c024c898e548a68251d1a1e0550069701b481b4e0dae065f214780932897605072356d208a927e468b061f462d417a10cc498e90563a1c691c6c8e3746df01b800dc40710071301ce80e98075007070146419de06714c70a343c1a6c18db08a681e7109d018b1452da19180900065e436d234680d340936421a013d92e9c13e6144c0f3643cca2a1808b00cef0c7ba2a5c31ce5ef2158e98b5471b21c710dc406e006e381b840df80ddf083d825bd11bc88fe2e4f18e3454b8343c2d701e722be0114d26cd17bc09320f3686d3836b8197c8c7f06772315831b424fd1a6c06b20a8d89478c57228980aa40f3643cca62a40bd098bf468785a342f78079c4677813a0316a86e20370838381cee107b027b213e5316289b62e9b0dae032f2191819de064803ce213a0152e18b5437118b18331238dc1d361707158f0711038a17f88b5c968d8c50a62991a1e18a742a418a38c532343c2d1a628e1b5c065e4324029b83ce449b451fc61d41e6c942f421a05e9cc4d419c5153c2b1e2be0126448a68343c1b4e0dae065f2197918fe17a842d104d990a800cef0836a1920191e0d5b431b21e710f4a8d16062b061ec158e854c025624a241e8e85a602d2972f838d238e91b7c0dca06f781ce49fd4613d2f4e84340b1d061950a801859449fa36b925968d0f0258034d82f7809474b290ac78c2b261651b5e86d84344834581b4c0daa031b211280f4485a518b5065e464782e1c3d2c5fd0229a181f02ac235b91a2e0dab0c71093f4c19a1500307e85a20af42343c1a6c17bc0563a1c691b7c0def0256212e00a82251e218686e2038881c502f7e8d0f06d7019790c8c064803ce22a5cbfcc60683042914d469b2343c1b4e0dae032f219200f388638454b81688158e97b00a3b23d1d08945bc2303885a22fbf0679032f243d831c45efd1a1e601a0ab217f70861a1b880e2207140c0004534300c8d0f301b0a1f450da1858319424fd2fe085d205e721cd91b7c0def2fd10d6a06d715bd849fa4c48126c8977128f0d364687836b80cbc8646032401e7109d005190a5d05a20bf9a45352bd234da0f328a870af4824fd0cc48d360677819c51d3c8dca06fb012b109700947447b828fd0d62868906b5836bcadfc57a41a6c0cef0bdea24fd0cc4871a471b238e91b7c06e006e5037bc1cb6074c03780397c0e7204ac4338a12e00ba4094745e5223dc0bb8163242d6031fc0b628b5f442308ff867785ee4158e8546054b85a343ce419890e348e3a46df037280e9807390338a17485e74437009588a9b0868156d88a6a12581a6c9615147f15ed1e6d172a0bb7217842f380f364af80453426cc855005c7049883d145df42f188dbe0388038980e74074c0bc802b1d1c6e86e207071758833121e65150e0cef0ce30ddb038281c68158e879945c381e952ce4079c4274013d92e86050002562119446f419890a8c0559054d81538152e04ac43ce237bd1bec8dbe06e503a7c1d3c16950ce3174c4b2aa1b880dc20e0e038881c501cee1758454d812b11bde8dbe06ed811c911cc8464050d054f0417411c911cc8464286105e8428c82e1c0f4a967203ce213a009ec84f942972303c184c17fa1e6c8b8e093187a282748a1b849fa36b925968d0f047b94f182f4237bd0df086f946df01b800dc40705070f0389c0e220e77027b21464136c09fa0297217f91854143a2e5817a21a3c0d4f0278043e8707039dca2142e38aff411c92a940464105d0a9b023282b1d2ad211ca19fe19c62dfc04480b2405c050a240a26079b21e652e0c04ac4add82a6c08ca171202e4049e833121bd11bd68dbe037101bf80e980e3704c322b1d17740a870ce30def46df01bd00b90166c093d14bf0b1421720b43c12902de2900843a623a6d1b7c06e2037a01b842de484460220882e82e4165d8a5f96ef82d287a28b7483cd9144c04482c510e9b0a2d908b8b69011200b90169f024f21bd11bd48deb46df01b800dc406de0386037780f328a86022c02379158e8a1702320140909b420ba09001658022416c8836f21b851b7c06e2038d0422d12dc2b1e0b905b160df825be150c1e662d3e16c242d116628b5b215480f328a860563a2a5c0f38852943592343c1b5c06480cbd06624b4c82b1d0968096e02a202a18127c86f446f5a36f80dc406f2038481c380e980e6f04fb819c52d160bca433f0563c24941c691c6e8dbe037101b781bd659760a8c0a9703ce257a4b46c5a351a1e0da706d7018e5197c8c56063f8cee8359019202954198912dc05440a360bca8535059b0093c86f446df037bc0dfc0710071303a3809588519054d859d80f4a85dc0232898685b3859c80f388cef2b1b0c960abfa36b91a1e06b202a4052a8240059602b7404ac46f7a1be51b7c06e2037a01b84b1e459802c905966094814f00a3181279127c9658047d082e85351650848b964282a70ac7826d04f686ef01be4a45c119425641c690970431a218686e20370837ac093c893e423f0590c417440211d3c8dca06fb0572825641230b1fc1e7109180a6703d2a1200122e56de105c847e127d06400b01a58c065f415e40b0a86bc468b036a831c432f90a448daf434486b1821882178288411c911cc84640232945f879b257b50b441614480421d311d368dbe03710376c0de806e10aff81279127c8472447322178107e20ba1a1e1ac22c0084b80aff85810095890c346f7a1be10dc40dbe0370037ac1bb606ec024f24388239423eca32429a80c8005420a4115fd45cb02d1c3d1424fd2be0094744ad0430d0dc40deb049f211e820da86ac468781ac0af6434dd0d120d5a20db12660c710a6a02a08a3f822d08e686878369c31c4377d287a2f3a127e9008474f237281bec04ac44ad04184128e8549023102839233e18e2127e8da746d5236ad1a1e0d16068b834d80d5806d806b70283d128e8aa62b7f100843a623a6d1b7c06e2037a01b840b90049e449f21224820c29a80a82065e433c8558824002458091407a543ce255fd192c10ee14af066244bf02a78093c86f446f5a36f80dc4074c0737819c50ba42f2a08008dae436c21b651a1e0d16068b958882002369d1b5486d64687834581a340d0e069b01af01a54561209b2291a09d213e6084a20ba105c8489023309868274050e827505fe82f42122814bc8a5b46178caa8687034d80d280d7a0206241a028a60b0f442b046a85338325832f455e03dc442206edc22bc166e927f11cd154a445701bb920cc1412163c2cde218686e206f58127912fe097e02f322b1d0e728dca1c75071c46e38ddf86758671864b0b6e82f422c6d2ac006050bfd097f0bcd05e8458ba309c58dc24fd1b5c8d0f069b01aa40d58094744fb022f8284c1b790dc28dbe037101bd00e6c06f9049f253a05e74182862fc22b8473424f921c2422e0cc48def437c236f80dc0071a039b01c60158e85e6467f0a9f821004f6836f21b851b7c06e206ed81be411cc8458095906624370a4ba50dc40bb7037c83a6c2116945b0959147a08010400443b94f78517075a8a5c040c83912391d0e488dbe03710371c0e74074c073783a58a6f41208151e14a61e8c8c4602f422698134e0f46427c217280e0a8e0e4707a36f80dc40dc703a6039bc21168e9629cf0bcf430704e682002103109cc8688434486a584ad04ac887804f282f421b9129cc8dca0310018780e7817fa10de10320800840c421f234391a1e1a3a1a6c251e0dbc86e146df01b880de806f90845a24f912d412b228d6179a0dbc86e14974a36f80dc40749074d851ac845c17a10b940bce42f3251ad0c3c06200bfd04f1420022f3d137c106405f3a5120206424fd1b2c86cc4687834581a5c069c29850ac7438d21c711b7c0dc70a308377c4734251d229a0906126d05160f3306a84a480936828b07b485e7a1870186c2f9e1176251e1a548d1a036b14a182f422698134e13da117e11aa175452aa259834da0ce285fe474da1b8873bc2ef85e5419890dbc86e146df01b881d3e0e9b26cf1481211706810c7306e21d370b9702e50f2685178ac78a2d896f8331212b109820bba046fa19c5174e11720ad810321a1e36da1b7c1c16090210321a2e1a6609d0286e0b94520e15ec10320c64143a0958846508e50c4709f3143d1bbf08e6493f859a85df0bcb822c859a881722c5d0dc4391e0b84146d443b021b82254924d26b5043a021b04d69249a10320e34871c471d236f81b8e0dca06f78377c0e724082285e3dea176e19c60cc486614330219d019f419c61a2c06d80cbd093e4870902e86e5073c836f037bc105c845609590ac7454d067185d506718477023bc12748a2f06f5a1b881bbc239a127e898e02628947829c1087837a236f87134413c24f41001253e1426179e86250c6d09af09e506e20dd104f2468b0d4f888585fe85d304ac827d2442c0c4417fa171c0ae7162f0dc70e71054c048f098682ea10e985a30c5a823e040c83a623a6d1b7c06e206ed81b8411cc88af105d0400449fa4fb5154c04c409fa050790812089a044d83b58259a8d0f06d712ce85e7241d4338c30fc2ff445351a6c8d37434e234e91a1e0689068b0345c1a5c0d4e06d3836b80d2c06a506ad01b301aae065e465f246f008008bcf431b21894191c0648064782f9d101c0488024d227d8141e89ce451f04f282f321770256412b10ce28df646e50e9e820022f3d09a004d107570453520ee34de08008bcf49f3a2018080c0bde271d0bcf49e384f4427aa13c24627017a817b4063649d2a369d1b548d0f068b01a60126c8937447b13a382002100408081204271d0400449fa2f3d0c4a13c2444d0226c08020404092b138e820022f3d100e080e02f71362820024594126c893749d9223d8261413a549268103110ae042909892343c0d58128d0a1113ad49d7227d927521aa6251c4eae275413a406b5110c89d1a343c1b5c051e197d04290819139c26b50d0f049fa34d80d58094742a491e4820022058962c1001080c080e066381001179e8be748b28365d126c8689042b810a41ab4403208008bcf49b12134009a20eae09c0a4d99127e85500258024dd26d234ba127e9373065f236b90db48d0f068d034d80d58069a04a3a24d90a920976141d093f49b5024dd1a5c8d0f069b01ab0128e8549141f051e26cd0d0f03560a0f8677067182a501561141e919e1ad50400449fa4d6d0812089a044d83b588dec4d4c08008bcf420623439224e8d0f031291d987e304c912692854a09a6815042ac41ad91a2c069826230b461f75054a099984b2c126e865e469721a610d3286480687834581a2e06a4035481ab00d6c06a802ac227d8141e89ce451d84f289982343c1ad445d2127e8d36035481ab0128e893f428f015610d6c8d16034c045ac49b424fd197c8dae436c21b6925968d0f068b034681a6c06a9035601ad80d340936489e8251d0a9245ae1a5c08f7126f057002e892e182c421af11a2c0daa208b0bcf42f4817a817ac0bd702f604b14228c1127049b224dd25e48400449fa101025d884b0097a032f90db08d16035b113d85e7a180094f41001127e840c444d0226c8dec146452f410010808048125a906de4370a36f80dc40736074d9049839701cc0883c2d9925488e5e481d905a865f218111b5e86891b3d0fff0763a16a83b4c2f3d0c004a56127e9173128f05884864863983448d7f83208cbe88a391b68356050986878da786d721b691a1e0d1a069b01a6895f41001127e840a023a023a80f0c07892471114d126f0bcf460301804197c90f60c730d6f15bf065e4308a36b91a1e367e0ba20b870845a1b880dc2082e4457823991bb68ddf46df0371c0e980738211306e01bcd108b45b321b883984343c697441f06ef410a8507c15280c6c8da746d5a343c1a2e0d3606b7045342ac432f913ec8dae468786a9825622b1d212037be1a1e06a913ed067145d382c782ccc19891bde8df646df037281d3e0e9e0804019c5174e33ba21301bba127e91a2431b225d821e436aa145c045a04732376d0ddc8dbe0370037bc0df8126009590482128f06e20dc308f7128f040045e7a497d09a004d109318f3686d3a343c0d5841b60a940a0f48c786ac82ea096f8200224fd24001251444d0226c1d6e8edb08e02451d1b5c8d0f035601528284c4915249811e348c4914788a48d0e85e7a31d80f120cbe4895236b91a1e343a179e922e091f0478d18ec0789091b8cbe8200224fd179e8bdb0918a11d022ca126a1b5c86da4687834681a6c069a245f114a08a80453449b41001127e8bcf44750481c23c685e9090d2343c1a5c0d6f06bb036b80cbc8c1e08a502c39229a0937441d8adf8687034d81b6c114d08a8024dd228e893f46d7a1b650d120d17035c035e822d4094744bb812f0191c33da179e8c76234d09770ab1063646d5234580db0451e127e8bcf4312831381dac078602f501f050c6c8da7436a236a91a1e0689068b034381a6c06ac035c01a600d78112a08a6824d9126e916a04a3a25dc12ec142623800eb703bb047610c82469a08188906047b094786872343c1b4e18da127e8bcf45f3a36590d988d9b4687834581a340d2e06b5035bc1aec0dae034e01a30197c914d0895024d9126e916a04a3a25dc8ba445cc22ca11272377054a236d111d179f0400449fa46711134089b23550bcf4284a1ab11ab48d0f03448369c1b5c0d97223f045a06ed88e6822c84ac85e7a467417ce91a408c48cbe86478cf685e7a18000a9406364284a369d1a1e1ab2231e365a0800893f48c3211d011d40405024d2126510f40aa608c481979231c8d0f22a506a4035481ab00c9009ce207f06d8468b036a88a8c1001127e8bcf48a6844a8126c893748bca343c1b2c0be748ae845905e7c35a81b5c113c465f215240a3c1562179e8d36434e2343c1a2c0da706d701b3088fc25d8832c100111ec040c456f810b0587445408a3432f90c000c06031b236a91a2c06bc226306d8436ca34581a2e06b606bd044f4128e84810206220ec898c369c168e18e20d348d1a036d1147849fa13180988251e1a6c8d0f06d70323832f42f3d1a5c90f845e7a1a6922388d1a030001b6865f444ac49fc2f3d1a5c0d6a06bb036b8197c9130468b01b3017ce8c0605a38588849fa1a70128e84c6049ba12c08864100110dc087608190bcf468721a311a1e0d1a06d3836b81b360cbe45f3a180031b41a611a2c0daa0c6d04da0a8b05e8430491138200221a808701032182c33ba09ec8a1b44fd09f7826e0545831701370503c15282ac417a109f4861409ed0d9617cf05ac16bf05e8487e817f909d404f6427ca13680c2409f70a1d05e842bb026dc166c860509f50be746878d96886386d883248be782e882c782cd412651a2c1a621a2e1aa21a1e36ba1b5c8d0f0d65066246339073862f0cee86efa42ad1b8e0ba7039c0bce837c84ac825f08df842f08ce83710deb82f4230980c2433fe085c11ca0cc48def46fb236f81b94071a039b03a78158e8bce42f322e9c84bc1308212c8ac745d3838e9179c8dca0e730daa468b06bc868b0daa881d84ac87dda11687b3c19890df20e37073783a6c211684ac42f32130817740ac7433b067183dc211683f8c116008b23daa214008e646eda377d1b7c0dc706f781ce0846c19891bb68ddf46df0371c1bde074c039c012b10ce28bba0bcd085b20f50d0f035481ab0832c1b886ef41538338c2f3920f0166a0dc01ca619fc19c60cc48bba0261019c5158e874c46df071a83710e6f85dd06718256213042f3439bc1d361008179d0dbe0e1d05e844d301d640ee80f3f07a783c69145e04480817213d90dc4383a10fe0444105d0ad7165510630e53068906ad0a0f83a6236f839b4339c3184136451fc152867b417a10c0a06080cc3054a141f0916054f098682002401449fc100110d641020dc01c3213ec142609bc13c60dc039ba20c0343a1a6c8d0f06d39045849fa3ffc1f54251e09f81412099404cc09590def437ca36f80dc40749073b84120330c2638114c235a0de88deb46df01b880e980e6f080405e682f421884187c17fa0d0218e2093c893e4246011f8417410e4206427d8507c239909588ddb46df0def85f3a10311b368d1a0d190c3f09f30dbe037101b781bd6082e4246049e862b8be7874d84020811c37ac1c1c1027449f2108827b41b841bd6082e448b849e86ef01be41cde08e6423921799179c84c1025b04ac86df06de8535830ec279415080a6415620e0a8e0f46df0371c1bde06f602562122824f428985074152828542758417412b1118e20ba2008198a11bc8a160a05100208190d07034286718345234580d38251e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21142 25237 == pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21142 25237 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106)) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b63 : f 63 = true) (b65 : f 65 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 53, 65, 79, 84, 90, 110, 113, 121, 123, 127, 131, 145, 155, 169, 180, 193, 206, 213] := by
    by_contra hno
    have : (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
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
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 127/2=63 by decide, show 127%2=1 by decide] at ek; simp [b63] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (62, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 62 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b26 b32 b39 b42 b45 b55 b56 b60 b61 b63 b65 b72 b77 b84 b90 b96 b103 b106
