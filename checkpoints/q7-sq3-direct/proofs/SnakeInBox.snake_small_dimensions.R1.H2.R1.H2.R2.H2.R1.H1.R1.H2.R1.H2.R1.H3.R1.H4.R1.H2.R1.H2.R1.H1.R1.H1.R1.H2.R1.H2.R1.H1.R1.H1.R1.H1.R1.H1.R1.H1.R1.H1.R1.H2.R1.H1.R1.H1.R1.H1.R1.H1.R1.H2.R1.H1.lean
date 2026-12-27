import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)))))) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))))) (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 43432789794823) (leaf 43433863536647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 1187857))))) (.fork (.fork (.fork (leaf 9346855575561) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469)))) (.fork (.fork (leaf 114909770817679) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863)))) (.fork (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346057)))))) (.fork (.fork (.fork (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (leaf 56628540137479)) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127550160291364786691915910) (leaf 1384489))))) (.fork (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 31338833174537) (leaf 57728185999397)))) (.fork (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 1417261) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 95119232770189) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 105015105872015))))) (.fork (.fork (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 92487031319405306755432466))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 31339638464533)))) (.fork (.fork (leaf 64325255864357) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))) (.fork (.fork (.fork (.fork (leaf 65424767508503) (leaf 34638307581975)) (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55531042054213)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 1646665)) (.fork (leaf 57730333745223) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 128107132035271) (.fork (leaf 128107668906181) (leaf 128107668971721)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))))) (.fork (.fork (.fork (.fork (.fork (leaf 50033081294923) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 1679437) (leaf 59928551710789)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525))))) (.fork (.fork (.fork (leaf 59928551710733) (leaf 59929625468997)) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 139035177109791426989342916)))))) (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 1695823)))) (.fork (.fork (leaf 52232104534087) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887))))) (.fork (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192783)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))) (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 64327672078421)) (.fork (leaf 51133264076821) (.fork (leaf 64327403610181) (leaf 48933972254741)))) (.fork (.fork (leaf 64327403610133) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 135804653068487) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903761928345) (leaf 1794139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601379020)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 69825498701903)))))) (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105))))) (.fork (.fork (.fork (leaf 53332690018385) (leaf 53332690018337)) (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 131407143362735)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511223) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 2039929) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440295513) (leaf 66528440164409)) (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 66527500640313))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 141303956283625) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739)))))) (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243663423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)))) (.fork (.fork (leaf 141304224751809) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4260105)))))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227385)))) (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292927) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))))) (.fork (.fork (.fork (.fork (leaf 4309327) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4211067)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711)))))) (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4555191) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4440531)))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))) (.fork (.fork (.fork (leaf 4538839) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4440565) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4407807) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543863340) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543928876) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 11274616867) (leaf 11275624488))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 94569274638376)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 113260972589096)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 98967589650476)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 12080341044)))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 1925179) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 13691805772)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 113263388508236) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x24d90d02d5e52cfea1540154c0eef03c803d3c1f7c07e82d2321478147d4d0a152e5a100467824d9abca59fd477781e401e9e0fbe03f4012a8b43e5a3729ce07b8824702ef8126c86816cfea12c40a98055102a901dd81dde0f1e03c801e981e9e07de07df03f1c1f9e07e8025512e210c600636acd359fd42e0017040b8407e243f0226780bba55e52cfea3bbc0f200f4f07df01fa2c79d5794b3fa854c03bb03bbc0f2007a607a783ef81f8e0fcf03f40263caae085c002e0817080fc4d8f40fc1040145ff36725133e09a7026a0135409ac076e076f81e181e1e0f4e03d483d781ebe0f6703da0207c0c1458ef2c1e2263c2b888d7a435f235fd0d4c06a906ab81c181bf40e26054b95794b3a885c005df14dd41e7e95229b8759cd079fb67410c61673e2b85420e177c537391251522291393aac306d41e6080289366cb021044104c04440447811200892044a025801db01dbc0eee03bd03bf81e0e0784040f01040095258ef046795794b31c5570024702678152e0bbe2cc8218c0b324952246fba1a981bde599e077bb0c6c1df485c62ba4846eaaf282e3808dc8e464723a1c910e320e36038e0e1b41c9c072993c755e52a1c877182c882efa75fd57940b8005c102e103be91deed983483721d710e320e4611bd596b45ff35794152c08de47232391d0e48901a438c838d80e38075003ae03a7c0e6a05046cb70307d0b18062d0b7d0bfe42c2818782d8d658915de0ae605470237d1c8c87190399039de88b557940bb95626b2ba8f2703f6d891acaca19600f3a07feabcd0401449b21238b26a84760477025781dae0f0e078f81e600f3c58ef2af282678b27285c002e101e51152e0bbe024b2393d0e548e56438c81c781c7e075c076783a5c1d9d292aaae00a9705df15ad2c1ec1a05152e5904468f83c180f380f6607e701fc01ff658ef046782678b24685c102e103fd9b1dc3fbaaae0545b45d7964510b224e8a4318054891bee86a606f7917b81fdcbdc0218d8ff68200a3df90c7a3c204763a1d991d9c8719038f038fc0e300736072b0126509348916a20955e504cf15d91177e077e03d703f18b1de58f044f7963c90b8005c102e101fe10fe88bbe20fb92a3aab802efac1ed5a787bd415c2be2417140b4858e4429e162590a7c099e2bb222ef8a22a3edeb180099e054b9637d0cb15d92b16c58c105df15d910f380f6607e701fc020cc50f92c68a18c00c7a58cd1efd04016c4ba2cf90b0cc62aabca12a3472321c910e32071c072b81ca47b7a376407dbb3a687d343feebb24263c099004c92c5da3feeaf3562e51f9d579a0bbc0a972c5aa3c1abb25624db1648f66abcd0586020021005152e576443ce01fc0a1f2106604a7210591af486be4213011900b1a06a6035482cf90d9406a80318018f4081a8f7e584121398a28543e459fd5d911efc863d6e2d0b17287c859c8200a2ff90af40afa057d815f80ef2079203d401f740fd807f12c41a132a81955f10a91e85c002e0817080fd487e96819361e10a8458770f755876431ec84a83dd35c680bb805da22979445d0d5206be0361037180e2258696c1f8e57849b25948b0a058550259212f408cc508c42f4811e817ee8bde05bda1d410e320e9e02d82225808b24b801f0f045802d823a7d1c6c0e4782e70bce05fba2f78b088896604a7217c40984068942b8a2abc7a183e1e126c84b2423302ded0ea0871903a4b5c7854bd7628200a2ff9082a099f04d38135009aa04d603b703b7c0f0c0f0f07a701ea41ebe07b4040f81828afba0f3f454b816449ba686300a91237dd1bf48dfb435301aa40d540d9f06d701b841bde0706035f01b380e2206d62bfda17000b8205c203d623d59b0000bbe04cf160180f42d7e066d1215724b556010b0023d1a9c2a09af02aa5763a5eb3c7b82a002ef81e8c899e25eb4d38aaf294e41175e099e29b382678afd2d7c82bf795794716cce15a6cd55e502d212ec86bba8f4665eb4abcaaf281e85afca36191ead0936422c84a9d92d4894f237d093666c7a253e6ec42a58a0f689364280a399d0e6a8719038e0395c0e4816522be4a17000b8205c2023821eb11eac8466259504b2a9baa1718171c07ac68dc0f568200a2ff90a3c0a3e056b015b415bc57b744d38135009aa0edf0787d3498200a24d9af5c8414025681e780f128a9602ee56b4abd4a3bb80fba0fce2b4f0f6fa92315e99abf81ee60802d3362bd021de41e0c569e0ee10ce6054b82ff90d02d790460f0347c0f380f7e43e4b57b10c7a0baf29aba17040b851f6208028bfe6af295dad15f40afb03c901fb40f748f87431e94d100fd285c229aba2ebca00ca89f44cf01d251d2e874c6a51a1c640e3c0e3f06d723b3c0e540766073701a9823be0499428221b649f4033feaec88f2f07bd35ac1ad3a8baf05c35357aaf2d23282905237849b21644adea56f92b7b217000b8205c205c395c9d08e4095e076b83c381e3e078943cb21e51147c57352ba401e2908b255e504674557858bc297aaf295cc0ae5cd5e502a1017688a46452f290885488a22e86a9035f01b380dc00dc603889483ca4443c5eabca106e43ae21c641c9e8852abca571c110a2dc4d6d3232ee02aa026bca4401e36126c86816af2948c9178e05e402f30345c0ff087f460fbd71882a1148490bb452112a4504016af295bfd0c700c76083721d710eba8ebe438c838d81c7e0e9e03a8838f8ae0684590457146a9082c859993bf55e5046f216c108c943f6abca539743a4a1c640ea008ce717155e505df81e628fe5491ab79557941e4c0fd7a46509366af295bb112bc2214523bd6c3849b35794a464877e079783f1812ac0f7a4247028f8119e4a44431805489133c0df746fd237ed0d4c06a903550367c1b5c06e106f781b380e2206d62b2f01fe1ad8885a4211102e3893ea385147c7212690aa80478ac1d2b740fe9093645ff21a05abca095e110a2393d1cac8719071f81d701d9e0ece08370ddd5f0d424d913de56b04257569cab4f215300eec0f1e03d301f781f8e0ce62b530123ab4bd57940b8005c102e101f890fc0863d1e4bd11b86735698aaf2d1bc849b3579412bc558a0f1355e5a47b09364340a12c40aa0055102a902a981dde079007df01fa009540a972afaa2ebcacd286302b18018f40f70c4ff42ec157949706906e4be4a1d710eba86a54c0201c641c6c06a603e121ce40e7806b40383032bd195c864103250287d146e8896045b8469ab16a1690ac6053db42ec1596cac5cd23b218d826780fc485c6084a82c5e50cc1001abca51b8032301f89ac6207b84b33148e49e048c660a9122f3c1bee86fc46fd21bf90bf886a606a781aa41aae3ecc06eb01c180db40dee038281c300dd4071106ab01f510cacb8fc42d1014f81a7c557412978335866f41036abcb4e520a3c0a3e2afa07b883f0216446e8e8a3e2b062233cabca4b8345c702678844449f50a91212690f848df746fd237ed08f05230291702ab80d4c06a9035501b840d9c0711036b1583870f43e5e0a804e15abfb08cf2af292e0d133c42220a9121f091beed2270353025390dc238b666ed910703ea414825c9d57940af4077a079301ea40fbc07f0a47d5357a7b709364340b57940aa00aa607a783ef8a67e1f0a17fc8681432e81e10152c063d3ff3523c45ff21a050c1a060e031f031f818fe0691034901e000f02079a079b01ec00fc807ee07fb83ffc2cb609366ad821478147c0f8f47bda2a580c7a1d682adfa399d0e688735438c838d80e380e77039d01c92ad941005126c95d10282213c4396e0416438c21c690e320e36039c81cf0ab5c10b3a221557002c8d5ad8457c35c86731567d9102863025d0a1690ab4a8a96ab4905daa85909ef2a38350ec175e54440ff30a9705df0233c9742899e2745216900c60558e44f79179c0ff2ab7a51102329c1bded45e35270f7b691d90c6c7b801fe68d2c88520d028b171c37a17100e92874a474ba1c641c6c071e075301d581d9e0e9f03b3017209e080d275f0d234d81a6e16ca158c4b8d42b08327cd49c263c099004c9056b815b8aac8877a079301f781fae07ee03f8523c849b21a05a9f489ef2aa3954ad0aa20aa6078f057111af486be46bfb489c0d4c06a906ab81f090e0c0dfa071305488306c4eab0e6aa1f890fc0864a046743c9849b21a05178e05e60797857111af486be46bfb489c0d4c06a906ab83e390e0c0dfa071305488306c4eab0657a1fe10fe8864102e2811640b64b561717d552143c201e700f3c15c4435f21aa41bf415222755d4fe8200a24d9a9fa15c446bd21af91afed227035301aa41aae070606fd038982a441836275587355195e864a0320953fd111e0448022483be90ee492a347232391d0e320e36073b81ce8cd8d41880bb918f208e4076c03cd523caa79211c80ed80f1e079781e680f38508f0f1109364ae2235e91af686be46bfa1a981a9e06a906ab81c181c5c0dfa07131533d1dde079003f281fa0095407b842a5153590c60374745df14258a7261f8a9d5618360ae101f810fc487c262884da2aa64a3bfc0f3207fc07ff148f87bd4164408028936467302a5ca97c54b7423b023b81e6c52d50f13078407bf218f4177c37166442b425a755c1005126cd4ae4447811200f02081e0254950e83b8d52999d56d096031802ef8a4648f7b62f387f9a2e701770a47b18f2177c063d28032dee50e928e9743a621c640e3c0e3f076781ca80ecc0e6e08ef812690d008505423c032fdd0c552350bb540ca19cc542c44f782a580b2254862440d08a8200a2ff90c605470457d02bec0fda508a42ee016790e928e96438c81c701cae07240b29143806e5487e945c701194238424d9a8ac0bbe2a34a1ff01ffc0956a30d545742d2143c8a8b6523e62f381fe54470ab7962a0a37bd0d4c07161e48457585ff21a050cb8065da5333716a2190bfe4340b43808b9c51bc432e019741a3e0fee4e7e82e388afa8ec743b2a1c640e380718072bd0f482e30ecd50e928e965e79a1c640e3804ce2455c9e285b3d1a785df0267808dac69607232391d0e48901a424d21c641c6c071c072701d9611341005126cd3ee431814fada23205910a91231980c6a0df746fd2dc750d4c06a905ef0367c0dc20def035f01b380e2205dc275691738a81454004413012c00f080a971b822e2d9a802fa0208028936420a025780f3c3fc1454b8dc4da11285409c2b040145ff34ff115f541b20d028a9729fc2347e92fc24d90d02d23c42f282678971e387c5b822e120a7601f660b22488129f401dc41efc07baa67709365fafb4920a7c484a905df4acd849b34f7909500bbe94cd093645df12e12928c24d90d0284b1077781e401f7c07e503f4012a809580d1e29ce01ee1a2320a9702c882ef8a78e863029d649de82c882ef8a75e07e069d692a352a44899e06fba37e96e3ab704435301aa417bc5230037081b380e2224651c108e2d90fa8b5359c2b0bcf291d8bfba9d594921fafc54893b3a0df746fd2dc752d0606a60354877bd0d6206b406f781af80e2239049d7709ef054b018f4177c53966e8f05c4a44b05a429c9226780b8d45320fc4d1b8a5f3040145ff2269c09a804d5026b03b7c1e1e0f4f07af81ec40f68536e42a5026780a028e67439aa1cd90e32071c038f0395c0e48072a29b98177482fc18f4177d224a171c05c607ab21eb1a371420e1e7e899e054b9374d0c600bbe29b2a14f8659c1e92177c4dc14a91237dd1bf4b71d435301aa40dc20def035f01c4417f6c5aa9725040145ff21478147c0ad602b682b78a67a89a7026a013541dbe0f0f07a783d7c1e7e87a1682b02a58280c2e387a1416760f7087c2454b010050c7b4bb6091c0591a6710f7b03c483dea91e41005a664882603c201dc5133d413e19cc0a97299214ca0a65452ff47bf218f695041fb4a64a1eea126c895e03c4a18f697041e401f7c07e80200a24d917fc8681465303398152e52ff42a802a980fca068c03dc21f09177c063d04cf1088856469da962d2942b409348e67439a2231c0e320e36106f21c600ec00c0f020b21920aea54bf0a5c09734a47907fc1d09146dc7bd41005126c868142a802a980f200fbe03f281fa00f7087c242a502678a15a2b234733a1c640e301da945df0231c0934841642100211905ac2a5ca540508a0200a24d9a5a68476047703cd80f12899e05df11a5824b4100517fc8681691e218f818fc0c7f032001820182c0d1607bda3e3d31820bbe0ef811798494a899e03ed246480fea87f944d701378137c0504512a21f4509cc04f106f7a1be1082c962643530353c0e308481036a01b641b5e0719029b2393c1d8e0669024d233f908f00cbfa14d0bfe4340a30780cba079e07bf22ef8ffcc3398152e525f07bf21644177c063d067f2f8501d8e8766476721c640e3c0e3f038c0395c1d2e0e56288c0f6f409348fa647dba11e00a7a526f693a82fe917f685e902f402f3c2fc20fee5c378ff686f7a1a980e2c48855b8b2f2428875493817f48bfb6926316096d0606a6037081c18195c8d3e0344a2f3c8de8503a66edd0a382c8949450c6015224633018d41bee8dfa435301aa41bde06be2756917b87f74fd7da490524c4b5991a463d141770a162477b42d24f00a91c860163b9c267c1dbc0f0e03d301ea00f5c07b007b3523c8673016468de42a5e919437bda43b1a46a23cd1272a450571429321495198e047c9d510bbe1ab7bde886cfb48b0368436b91b5e86a606a7837dc1c3e0e0e2cbf06be62f515c2859fa2cf90b0b440e0bb84581766b521c02b8a54c670744670a9141580a4288c66031a8548968b48df7572d5098a615944fa9044150a6a341bf9974ae3220aa84e1502b8b3aa817ee86a002610ac782b0148010d4c06cd070f81a259c2ad0f3a1310d5e0365036b8a26107be0d100efb079701eb41fac0ffa03de228f8a3dc906e43af21c700e5a0bbe7bef51d942e0017040b840fef47f3a1005177c099e288e3446d83ee49f5275d211600e928499423f011b90e32085f567751d644c782ef9ef3442651bde86f8437ca1a981a9e06a9035281b340da80df70368036bc1b2e152205df0dfd41f3e854028de81f19844442c007f3a53387f7c15525eac27bc152c063d28dbd08e832338d5849b21a05177e05e402f281df81e5e07ae07e303f5c0ffc095602ee51a085ff232989468307e8b52a4954322032181bdea1e44353510b824714598a30c851e07c7342b45646c5a504cf0126509348e67439b21c640e3c07660200a2ff93bc609162511a76c9236a042004238846682cc233c133c514c42e001718171c4a4443fc21fd14440ab7a46f7a19100c8c0c86065381a981f1cc5db10f2235981bbc0df7070f81884a214989b4ed9224dc116e046042131cb084c78132009920ad702b7015c02b888d7a46bda1af91afe86a606a781aa41aae07060717037e81c4c514c42e001718171c07f843fa34258c1b4100517fc9080084a810590e308719073381d2493ca903a428222cf918bf3a761bee8dfa46fda1bf90d4c06a903550355c0d940d9f06d701b380dac0d5697ab09fb4200217f909f20428027501101181c8418a1210df746fd21bf90d4c06a906ab81ad00d7c0d566bb944ff643c97c9a46302cf920ad440e975321b20a90dd920d511412119d382267aa84660232051588cc8d002126ca0b9851f05a422a0b8d59b84d08ea2be035e81c3e07160be602539a1481a269728105a17fc858c02c68307da1fa14940eb9040145ff216180b0a46c61d2cbcf3438e013380e492caa0e492e4632c81b460bfc868202f5019103a180bfb5cf593ab81bde86f843530353c0dd20df706eb81688181c8c2616af365405e78ae2d2fce0def437c31f280d4c0d4f06bd0361c0dd206f106fb8387c0e2c06b206eb81bd00e2850c9447b02c18962c10010bfc840d685c81a258b56457c04a722b18090450a404c323039117c06110613507a82ff2191073d60c0e6836a30980ab00aaf59df093665222253c12cd3af21c9e872a438c81c780e30075c039b2baa829431d74294c2b19b85c387d1c4c86a606ab81ac40d680def06bf82fe917f685e99d7705e80663c5e8970fa329c0c881cca4344a2f7db85c1990294c2a580c7a05dc7bab077903c9094e8793d06f8200a24d911de05de03c6a267a5c7c100517fc89a7026a013541dbe0f0f07af9415c3d0c16885abc100517fc89a7026a013541ebe07a147ab21eb1119d2eee1dec07eda06505e83099040145ff22bec0afc0afe077b01fb41fbc07f20304d0098ae221af91afe8a9703548355c1bf40e260c1b479f9591aa25c2cf414051cce8734438c838d89992873a02ae41718200a24d9111e0448022481e040ee4846d47232391d0e320e36073b81d700e7410d10ffea2b980aea05194280050d838311ac1195cca9a1b2b21c411a9e0dee71f9040145ff215e815f40afb02bf02bf80ef2079203d403f780fe406092804a1478147c0f8743dd21528133c05de280d924ca803415700c7a059e43a4a3a590e988719038e038fc1cae0ecf039201d181cdc1ff148ef81411145e15e6152e05de04cf5005831e859e8340b3fc50b8005c102e101fa90fd2859c6547a1d250e948458038c838d80eac0ecf074f93c101a4e85ec0b6105fe67cea18c0659c07d667dd13f100fd4cfdc42d20c0cd863686110653837bd352686a605ef815801bee07166e2f07e9449b21a050b3c874943a523a5d92648719071b01c781d9e38a4074f83b180e54076608ef812693062068044bb019a11a6c2d9a0b3c8e96474bb24c90e38071e039201ca8306205c682e70ad7056f857111af686be46a781aa40db40dfa0a9101ee90b3c8749474ba1d310e32071e071f83b3c0e54076607370477c09328cff4282212040cd204e60a6d4f2603f4b3e1d2b889cd546bd21af91afe95c2032501a980d520d5707c3a1c181bf40e260c1b01fa9119c05c525d24da2a7c2a5ace1b441a059ed8869402f402fed0bf885d805ef13dd00fd485c402ce21d250e3207560767882385d3d21fc9ebcab3a44b3124c8959a859e431ecf05a7ac01a251c3e86a60383032bd195c8641032513d680bf88bde27ae81fa995350da20b880b7a4b5f059c85e702e3a7a653d290d4c07060657a32b90c82064d069f01fa90bf88bce02e2016712f8c2d7e0bfc8d7a037301ba41bbc0df7070f81c580b424f37279a01fa917be064d1c85a17f10b7285e90627985482ec119e96ca856e20b88059c6547a1d291d2e8966071b01c782f980e9f0395017f130620bce0b6105a4234893aac90f2443503f522f3c96fe4b8902fe23e1d9e008bde2782a18f40b3c8749474b21d3192648719038e038fc0ab80750076781d181cdc11df02bca14110a300a2f16ff4e9b0f750be6066f0ba7824713afc126cceeb2566a253c095004aa04ab02598099a4b520200a2ff99de04b7d457d02bee7614100517fc89a7026a9307c3d0c100108e40786078f01e481e5e079a03ce02038127e099e276f117e276dc19189d5c45f80f2b05fe43caa8ab45b8691114643019100e0c8c0e6761889490d4c0c9702fe235980d9a0da606ef02d380a0c05b945bba18a48b50118217be894a92fe0f874457c933849b21db009532b36099b2d4a8f8e253a0802849a4bfc2393d0e548586038c81c780e300e97020b2163459f42d9d5bd42fed8a162fea9d4c57120bd005e90344a2b184a7435e90d7c8d7f435301aa41aae070606fd0389a6c8c100523842ffa2f9313fe14be4e9542e1122049c192e22981a4e76274733a2d0b820fe647fb47c8a744a3fd90b82488102ee4b7da73f01770971085c002e083f9983ee0471659502ef8115d27ba910285c002e083f990f8acdff44b301772702c2d9c9cda0fee02e30233808e08e46438c81d725c0c2ff90d0285c52707a19700cba0c172705938a908b245ee45df0da61219cbd044723a1c910e320e36038e039dc0e62073a039481d948cb80499433f212040ae80aee0288219040a2208ce2716a19280caa87064707a1c210d4c06a90355035981af40d87070f8365c1b8e41ef63d0938c90ad20abf02b0060b00d128cc74f2f057142aa81558129c97cc130d0401428e210c9a8c41f25141e09af270721578119c1026472321c641cee05194273027ed2b2e06ca46cb21a981a9e06cd070f81b40135e4bb415ab228380ac0459e0d133da7970305542615ab5685d7c6a28737a1c641c8c409a0a328a37432889eea0fb811c508e088ae02328231e145c10010aa809af25da137c09baccbc04365236599bcc86a606a7835980d6411a008c317db421e01a950d5086a6035481ac41b3e06ce04539523836521b310d4c06aa06bd0361c0d78094e66ed224180bf0249e157ead5a157e0906130d08af08df047184ff227fd135f06b208028bfe44d38135009aa04d603c303d380f520f5e03d883d9c0f68081f0305017709a7a099e26d9a14f00a80053e07a321e9197ac4bf525f0a1c641c9e0ec7024cade3e6b6424d9119e4d68054b935f40f58cda1269c2253c12cc4d8403d0b2f2496a485c207ab314ce59541714953415b82b888d7a435f235f90d4c06a9035501b281b3e0dae038301aa00daa0d9e26c73c7b82e112ea8e6ad350e5e3c24d9129e4d8403d0a416097aa0f5647a32116011fcd002115e055c08df014350e728719072bc51182e0921fc9ae695c446bd21af91afe86a603548355e350424d98a644acd44a782598983e4b520f4309364340b2e8c0910b4d60994488142e0017040b8407ac47ab224d90d02cd3e269c2253c12cc04582295934e80f42c173472321c910e32071c073b83b3c0eca4bc648ef81a010abc0acf02b8a349d0aa80cce1e8d05da228e1343a69cc24d90e72bfec438c811995c642b9a5e2c2a5c133c4bfb9a0911be717d4d1e9a6f49fb99930400669885f6c447289fe426c319b82ff21a950d508d56435301aa41aae06e1071381c440dfc057142b101a250bd00645032aa1a690c9889ae0bfc8aaf2683827ed447284e80354235590d520d57038881bf80d128c0e43270321e28a41b290d9886a6035501a941af406bc8a2b04d902848573032ac123898d24c852663a2b5c0adc15c446bd21af91afc8d7f435301aa40d540d5703650367c1b5c0706035401b541bf40d9e07131310499ce8a4624f2a1c66664c10010bfc8681465303d1997e807a46658a273809d204ea050701035181c89b704ffa20bc0a1407a142ad133250e320e46039c81d001d7e12a70287214b51a6c1922126c8e5723c34c0d264b93298959a85c002e081eb197fc4c884296a14b119f4057943a2a1d191d1c8719038e01c781cae07290392b61c86bd235ed0d7c86a606a781aa40d9406da035401b54147f312e126c894f04b31307c0f42cb5242e103d5996548e464392a1c640e3c0ecf074711e5849b33231129e096602ae012e812ee07a15a0012d490b843d5a959a85c103d6327ee643527950e320e77978d099605c3913fd2f9286a5435423559300806a603548355c0f428706038881bf8195c8caf4325019048d2e0f56428d239dd0e320726072781ce48ecc126a0abc05720467930d50adc15c446bd21af91afc8d7f435301aa40d540d5703650367c1b5c0706035401b541bf40d9e071313104988a8ace196b04a8c0f5885c1306d040044ff2c20814ccb55f0427c901849b327950e320e572343093644a792f581e8ccbd503d0a22bc237c047142e0060d80b8c1eb2126ccc0d260ca253c97ac0f46660f81e850aa805714370a1b891b8c86a606a781aa40d4a06cd036a01b401b5e0d9797ab08af08df011c5254e05c002e33cff849b32b350b8005c103d63302c93ca8719072b812c908cc04c430270b8625e4c65aa566a17000b8207ac65ff014b5199c49fb049b21a051cae0ecf1ae604b2849b21d016c421d060a80053e07a321e9197ac4bf442b94bdd849b21a0597c28719072781d0009328488025921cb10e5c8e36071f83a180ed40539433e0337c7b6614b6126c8e5703a112a44259424d90aca3ff74259233381caeb64c0a5b08fe9155040044d7827ed606809ff4206a1060105e4b93428521481139c283a170c18048a6504590a1b08ce0a3308ce028ca39dd0e320e46972109af02aa027fd0d9495271b2d0936422c8e2f91c8c91be438c8253c89bc2af8139c56b60b48361903d0a19180aa806565534a57142b8d1a5c657c54890a844543437f24ffcbedd28682df4351c19be33fe17fc86814306818380c7c0c7e063f81e000f020f3603d801f902cb716fe108c1416135e14960bd25f2a7ae410060b8a4a8a0ce409177dd504c20563017f10bd41a260bb119f2126c859125c192df512ad2a36126c84aa951b106e8acf0aae2d334aea449bc89d849b2267894cc894f04b312d4896da45ce054b82ff966004b6e42ae022bc96532d7a0f931d8e0b484691244012d5c152e330025b201f248bef06b617fc855c045792d250b8c0ff6083710c298c98aac542c70da050c3a307e152e07f947c7a1718115f2d260a1016b30ae10253990dc4af3054b92ba88b9d2d0a08e28724438e01ca409348499448b46648200a2ff9194c4b30457d015f80c12497f03f4b2be508b0074a471b03a7c0ec005b142d8217b0324d2c8913de4b29087112ca892baf74a08b0746217fc8681432e819781fdc845805c74b1a85ff21a059604845805c712c550cba065e1a003199120d6847e058f48a88200b27d483ee049a424ca11b908fc085f020b21c611c7c8719071f81d241d7c106e059f241583b70f43a1fdc0f765980041b87c2232ce03e72d4d495e83eba08028bfe457d02bec92fe16720aa8ab1a08028bfe44d3813500f6207b4054b92b881eacc880032304161179e46a243832383992e417f2171c0458256d83cfd08e2850150550724849b211c568008e464392acb5809740719038f03d191d9e0e8e02aa01500f9ec100517fcca8d420a83b7c1e1e0f4f07af81ec4103e060a04cf12adc1eacb61b42e302a5c951e8b170587b22810e323a3e0b480b8e054b92a4d2d6615c224b504a8c0f58ca90654d21c191c1c86a606a781ba40d82071402d0811c108e288b7044b0b1990c8a0aaf02f40ace93a681a6a195e8c870657a32b90c8a064d064bb45a83d0b25a8953c122029c525e8e8f42c5c9264167208028936653322098111e0448022501e040f08099e253c22e3808dc8e46439221c640e38075c074b041b891902ffa1deec880077d2171808dc8e46439221c640e38075003ae03a58766a8bfe458b816710b7c8c3722710401449b32911082804760477012b812bc0f3603cf02678125c8e4f4395239590e32071e071f81d701d9e0e97076702a5c949a8b8e949507946440041ba44442ff97bfe11df059f241586b9a33fe126c868164ef217900bca07ed03fe03ff8133c4a1f03fa22e38152e41f724fa928c024cc1d710e320e9e075fc5e38200a2ff9122c047144571288d082c8719071f21d241c7e0ebe083748c88200a1c600eac1722082d4691244001fe10b8c0a97942d11d80ea104015b1305fa459f42f3c0bf8c5c1458b927e4852e07d9429f128081f1c9058644ea1c190e108937055f81a980d5417cc46e3a4e38200b0a6108e28464022b010590e308719072312a38970a245c1c9e9ddd0ba90e4f439521c640e3c071803ae03a5e0f841005126c980f24f401059223307c20e30be66038c81c981c9e048009350401438c01d40b2b411905bdc24d90d02c99447df01f940fd004ac068f02678152e49cf45c7017180fc0c8800fc5040164dc812651c9e872a438c81c780e30075c074b9270d081d26e208028bfe420b22c780b388b3e461b8307d0c580c5784db09160200a2ff99340858e058b81f89910007e064d3010590e308e3e438c838fc0e920ebe060fa41b882b42ff9212ac956445701868235011c60802c999438c81c600eb80416483710958200a1d24914e0b3e4a3b04168200a24d917fc899e24bda2be815f60afe24bf816710e928e96438c81c701cae07560392011c1096484c6024485d485c7017180fd2c8800fd5496391d305fe45fdb179417ae0caf465728938190e44420d4c0d4f0be621ba41bae0714055781689201c24d91c8c8724438c81c701cae0729304b48fd24891256c92bac651431e8f7e87f7122887bb513fd928e859a058f1255247f422b87a6811c61fdcc94b445702a5c08e2b4004392319910e3875f20802c89e020b3244c38c410059268853c2499124d5171c059c42c31227809328e4f4394a1c640e380718072b81c90210a105a1fdccc32925524ae8c8811c6126c8749474ba1c640e3c0e5703951825854bc30a820022ff90d02865d032f03fb9171c49154417016189202859c5e86010a01d2e87c9438f122500e540fa6454bb793a44f10989152e47fa080285a42440123f91fec8b1702e3122810e320726072781d24152e3793024d21671108e12020800840d48cd0440854bb30c8200a2ff90d028c7e0304117390b48488003fca2c5c0b8c3c26438c8393c1d1e074902ce22a5c09348847161f0bfe4340b238d18fc45ce64403c9e85ff21a059194865c032e923441fdc8b8e0200a2a5c19fcc8c60763a2cf9167e8719058f0161959dc169091000ff6458b8ecd50b8c48a10e930a97198048b8882b0774059f424d90e928e96474ba603d0e32071c038f05fec1cae07240395011b92d4212ca17fcc30a4ee830c298c989c2e19658ab151c9e8666038c8b5290ba4ffba08aa467e0a900ab68295071984c50401472301d2408e284220b39054a7baf071903a682d19e87c245a2f4c570820b0864604a721c1917ac045203530fffdb0ecfff8135e27ee0a0a8e67439aa1cd90e32071c038f0395c0e48072a20bf0796510a25fd9d9ac2ff9183c079e22f38ff682ed486c82d244358352a1aa11aac86a603548355e3b0c1a950d508d56435301aa41aae0706038881bf8195ec697195d06e14b588dc79fab91a88903696b30ae102fed17f48bde0c0212090904a45ce240f920b913de483e031e9215d6ca80cae432545c9a2e09214d1e9e0fbe907b040145ff32110907a8afa057d81fa50fd485c502cea3a5979e6871c0267011608cfc100517fc89a7026a01eb18af6281a7aa1178a8b82483a43f4455b854b018f48aaa17f04b4581a98129c86e10261017708adec58056ab47d923ee01ee01efc0f7647bd01dc40f120f3f9047178a6c973da8717f0b8e240f83ddd8c2f20760be047cd129d47ce22b38f77a34c917389022481223ec81dc40f6a8789079fc7c684f7c8068200a2ff915f40afb02bf03bd81e4e0fbe03f681fa58fc43e1e900807728fd5040145ff31fd1134e04d4026a83d590c7a0a96022c8281d416a873542bb01c700e484a9e8fc8879e03ca2f540152c045905c711f380f2c9ffd6fcb0f8e03e101f240f1407a123e746e6a3eda1ea23d141164171c47dc431e8167576111dbe8fb21eea8f8c8ede8f4517e78b950bfe4340a19700cba0fee47fb273f4219cbdb9085e9cb7a32597e5849b825987b4115f21bdeaf7e8b6b05dc840504c18ebd040042ff31e8909a004d103d301eb80f600f6623d291ee1133c317102ef4687879f227ed0a80053e03d123d1d0ab4099e02b2017786ee211df02bca1d150e8c8719038e01c601caf0d620a78054a04fd8f3e82ef4795820022138230c1005126c8476047701e510f14879644cf0e2f967fa125a080289365fe091ded111e044802248207809520772454b8d950195e864104cf011b51c8e8724471b01c701c9c073a03948287d0934855a0901477123ae23d7c0fda07fc07ff03e3984441fd26ca84770195d0f4f8731469d8eb504714723a38d81d3e05b142d821904179c1d04195f050e450f2156a33f41f11133d19460e0c0711037f1836a3740400829e852082c88d952398d1cbd0bd005e923a08d9590d128def437d3192c8b780d3e069f81a980d543b920352835981af40d87035b11b21129cb6fd04c321172371410011c3e8e2643530355c0d6206b406f7835fc17f4b670637a025398d9084c1020c1528854b91cb08e5a46f68d9146f68e030bce02f4017a4126cc71c470fa38990d4c0d5706f7835fc8de8094e6364212f408f11c468dea4719423c46c8849b232b96cac8def4353035e8129c84bd04cf012691c9e8728438c838d81cae0e5e025931c110ab809771a0007c498af812f108b01f1217f69d0406f7a1be1195e86a606a78387c0de846dd1b5ab575a3750ee4817f68bfa42f485f31171e86a6037921c180d5236fe195d05e81dc90bfb8234b143023541ed50f8887c55ed0c55c82002103508c28418041b08d68200217a017f69d0406f7a1be10df28caf465721a981a9e06a9032101a541bee06e5037a01ba06d9c85ce420c0584a35821a981c3e46bd42f402fed3a0806f84657a353c0d2ab7ce8d7287084e8221aa9b27417f9195e8cae5b2b21be16aee8d4f030a81851f2a4379c0e0c46aa4657a17a00d2a2e7e0bfc8de7070301c18195e8c8e430a018542e842f3c8d222fee0e0c0dfa0713183682ec11a518cf4b1937b7917871ed446949b1185fe8727b1439eea417608cf836608cf505fe46f7a1be90d4c06aa06fb8387c0e100caf5b118cae9eeb0f7500932849a4200a24d9091209160e1732f1845b0116824042f3c3a08d8da0bfc8bfa45fda17a00bd245034be621a981b9e0e060383032bd195c8c8e5b2b22ffc0c2a071042caa353c16de0dce7b7f0401449b211c520cc0e46420b21c6408fcae320802c64217fd44ff42ec114c90d4a86a862cea1a980d520def6dfd059105c711738152e330c8c811c2e6ee50def437d21a980d540df7070f81c20c1b41c9120de16720c38084609cb33000e17077ad2fecddca131e0adf0ae2235e90d7c8d7f435301aa41aae06ca038301aa01bf40e2622ffa18c0195c98360adc019288c3a07f507f32233825468e46438c81d340ea00b46058b9cc182c882e388b9c4616210081f157b4e41ba08028bfe4340a19700cba0c1707fb21f25119c0a9708672f41167aa0724438c81c701cee072903b2812650cfc85741adfb54aa2fe260d98bdc782e8bec0f7e07bba3dec152e0b17861515220657b17b56abe45ce22f703fb885803f9a152e77c20bfc89ff5adc968c9a2c95228244c28b8557b70882a502679ee041c21299274ca0c922d7e080289364477023bc0bb817f41e0b879682ff237bd0df486a60355037dc1c3e3689438401a250c48064e1c718c0e85ff21a050c180691848117db89ff0401449b2112008940efa42e302c5c0bb85c361ebe07ed8a990bfe4340a1832120437bd0df486a603550387c0e1045a70d130def437ca1be90d4c06a9035501a941aee06b60bc5456d82f8c56885ebb5d082d22da782b10a27828e8193865741ce50e748719071b01c600eb80734794f051e6e0b05fe4352a35390d5086a606a781aa41b9e0def070301c181b9c06be038882fed17f48654469781a250be20bdf04a722f58191c8bff030a8f6fc2cacda0db4b4524dc36c70b876ee37f371cb05dc784109377bd50e67439aa1c640e380e570392455885ff21a0518fc064007bda63043ed515707b763e7a0800b8de1c712235971b4253a7bd4253a08028b1702ee0ecd5852e429143a4a13380e323626229a0471854b3dac83f122a580c7b15122ca44a8e162e429711bd0bfe4340a19700cba0ff6454b0177019fc9dbe766b0eff03cc81ff01ffc07f847bd2f32c742405dc79314536629fb71d912a21911f05c28f88a6c96e906fba37e90d4c06a9035d01af9c5dc28f82a4513fe08aaacee20e0ecd66abe0b86063744ff86f7af6c90d4c06a52fb706e146e321a980d5206a506bd035dc2fb65fb61b3e86d043530353c0d4a0d7a06bb451583832383d0d4c06a90352835e81aee17db6ce3065543833141c707c2338ff8c39193af0871903ae2b458417845482f502f5868b485f1129d06a6035481a942fb6f7ca0bfcb66005fd2daf4be64fd7d175e44ee4253015301ddc0f1f03d283d380fba0fc603f203f381a0e06861f32214f1f2b4fe3889be8bbf077f01e601ebc0fc703f603fdc1ff610994b74a2a5c0a803e111f3f09364340b0484891e85e402f2817981a4c079907af81fb40ff80ffe02ed02a5c894807d042a0105f42dd2417b04a730d340fe8c4b303eca2afc82ae3a5f42f890d44195c864a032681fe10b880b1705bd21d410ea28719071b01d240ebad512122e067202eaa1d591d5c8758438c838d81c7e0e4f073f01d100a423e0d4573849985231006d0a7c16e920f5905ec129c8abf21a69055c080085fe5896027fd13fc84ea02748d5f50c2c09b720008cafa0d490d5d0a780540029f1109d0b4844352217111fc6a6a87da07db81e340ee807d67c230401623a21044104c078103c203be9133c091703390cc6424cc1005126cc46c420a011d811dc0f3603cf438b8200a2ff98870c4412226a2bec15fc0fde03f9024d9122e0672221a21d591d5c8758438c838d81c7e0e4f076381cb00ed007440497a477c11fc067e4259229580acaf8360ce4444521b4b0eed0b908ea6438c8393c970c2ff90d02865e21dd8ff682bc02b9c56de8e57439621c641c6c0ec70743443383e683e980fa30d9a299d0c6e122e5352122e06721f06afd5914ac19fa126c868142a8815481f7c07e503f43ecd849b21a0587d295c204a7212f48834855102a901f51133c3e0d4e9592e18200a24d9881a888f022403bdd0ee8899e05c7011b90e48871c039492e18200a24d98722099e02c890fe10802893645ff22be815f607e943e6a2e380b388749474ba1c640e3c0e57039532cfa1f623fb91f6e8fa64a4922e3865ac048a024ca393d0e320e57210b39f51f08902e43e550e70129c8d7a435f235fd0d4c06a906ab81b281bde0e060383037e81c4c0cae4657a60d80c9406410200a24d9875c3fc121e3a112008920772477ba1dd11df4899e02b20e2f97fcc28de86d0059105ff21a05876c865c032e819781f6e8fa647fb2f850122e0b1702eb21d590e33007217fc868161b330da518fe0640068b0d46c3fac24d90d02855102a902a980fa8c3a502fe234f98cd417f91a5e0c8e430b013f97c1a84e60743aaec028d412f487288eef03c803ef80fca07e8211187c28200a24d9870e8414023b023b81e6c079e03c6a2678125e8e4f4a2bb2ee8200b0de1104c078103c201dc91dee8ee644cf04a9d1c8e8724471b01c700ecb03660b22436804cf10dbc73ea43711f088f7f9f08908083e743fb90f928fa6422c82e3865ac11c60ff30d9a0802c35f17fd3e1107cf21f290ce40b17048b902e218542be815f643271f0f0bfe4340a18f80c8053060e52f6f62dd241eb20bd82539097a433883af0e0f618d21aa4136ccd320bfc85a4218d90d1c6684868284e7040042ff22ffc6b7c86a6035281ba40b44432645f710c3c74be8ac6218d032586574100517fc8591217ba2be815f60ef6079383ef8864e85a4218d81fa90b8c099e04670d8902ce4f4303f4c17f12f98bf69432201aa46c3a8d9704ffa27f9106e09d6081b0b67492b05fe43832383d673686a60354832580e2c0d970350a18a04ff41a081a5e06991efd84790657c2ff96600106e0e170ddc91c9e872a472b2ab150e32071e071f83b3c1d2e0ece08ef8167919fe8c3e3ba30401449b21a0584b885a4216a21544154c0eef03c801f940fd042d542e30233885b68e77439e21c641c6c0e4603a481c680eba08de422b010590b1ad512146e8519432501398195c95b113fd2bc90fc542a5216221e100f3c427742ed02f3c0b8c099e054b817f10be23a5f44671055c67aa3ede857cc25d42e30267a0f042678152ec64208028936615a2223c08900449022510a250b8c099e8511099e024702a5c6320330015e4841b884ecb2ce05e78d6f91f5e85fc43531055cbe642ff90c180f3602ed02f3c0bf8899e054b82f780be225d71d2fb055c3ed411c11c8c8724438c81c700eb80e966a893cf31e7e8b3e85ff21a0518fc0640146f0401480f093695e48efa846fa39191c8e8719071b01d400e743d1444d7027fd1b2ea2ec035483be91c1e0b171c5b8cae95e48ff682ff2d6d066848ac602f88ce44181cb3b70ad78df78200a17d80e30072203ab03ad8082c891605d7210d108c817d60802871803ab01059122c175a56d01e5a7f820401449b22ff90d02c242432e019740d20078407f722e38133c0a9708330da61254ebd04439221c640e380e570394812c90932847e5cd70681611fa1a49cfac1005126cc2244447811200892095f040f012a41dee8b8e04cf02a5c6d3088df47232391d0e488719071b01c701c9c073a03b28f4517c348a570901421f43f022e38133c41f7254f099e054b8c64084040fe642f8017f17c22330002f4041b874beb2ce056301934195c87064707a1a980d5206a506c381b980dd20dde06cb8891444ae058a33710b8e20fb84a9d2ca48e574396a1c640e380749071b81d7a0f8439190e488719038e01c600eb80e9608371deb84ffa27f9136c04da280d3ffe0b3aa27fd0d4c04d903830d6f8195c8caf482c019160e1c233808e08e46439221c640e38075c074b041b9d9ac1238839a0f8703e483e3c0ee407c203c502678152f07067ffc167544ffa1a9809b207061adf032b920b035b41a2d234fd9a5c2ff90d02b3000837070b8659c377243e02393d1cacaac560ab81c641c7e3a5f476783b380d3811df1bb98cff924a87c583e52136409b0501a08028bfe420a8269c09aa04d6076f83c3c1e9e07b103da0207c152e417207a3215002dd2099e20be81e8582f6094e425e906410e33060e126c8e5702592157082e2873a471b0391c254e08af0238a3d590b8cd7760e4c0e4f039c812697a289831090109af1fff09ff86bd235fd0d4c0d57038303898195cbf9d195f08ce11bf0a4682e108af0a1b048e20a2a245c091207a4429f05ba482ce8495829309364340b053009648e57439721c641c7e074003b51055c74be869c0693a3338156e14b66b6885e802750d6f90bf889fe43530365d1af406a91fb4894e855b023f852ca14b20aec2b6f42962d93072bc267882808ab6047f0c14829650499126c86814334819c819bc07a4429f04d9d0e320e570767812c91a4e84bd034a0253974be8d7b435f215801a9e06a9035c81b680daad58226ce87191ff723338467c126608028bfe449b825987fca853c02a0014f80bd2401b20842135009ac0edf078783d3c0f48bcfe448b819c80e320a76472783a191c6cfaaa08028936607d2105008ec08ee025703cd80f3c0f1744cf024bd1c9e94576f0f0401449b22ff981ac8afb057f03bd81f7c0fde03f901f350fac89170339017590eac8eae43ac21c641c6c0e3f072783b1c0e58076803a2012c956de11df02b2824bd0cfc8a560a75075d03b4041b9bcb424d917fc86816060a19700cba0cbe034801e101f4c8fb75f0a103091c6c071a0396012c96ec885651f078e4f83943793a0580d4d51f2e07d10773019c8122e40b8198632ce85738adbd0e58872d471b01c701d0c0e7f657d09364340b02790aa2055203f281f517c1a891703a123a190e320e36072783b1c0eba106e20010499a038a333c80f8878103ed219c8122e409045738adbd0e58bf56471b0295a040424d980fe0f8f42ad04d9d0e320e5703a10ffc90964872842b2838d80a74873a0295100f8743053a8b59817f117bcc1da7c22877443390245c7e2a0bfe475301d580eb805c80ee805d68200a24d917fc868142fb1011d111e044a03c08255c0ee88672048b8f85d1d8e8764438c838d81d4c0756075b01d7048bc8e9f03ad017200bac8bde02c702c5c0bf88c1f477d217d52ccc14ce034501dc91dee85ee0647816145b342ff90d0285f61f08a18f818fe0d1603ed219c8122e3e142013824bd7fe68728472b21c641c6c0e3f075301d581d3e075a0767017200bac85ee067f2534c0b32059a05af87f58200a23fc80388719038c03a980eac3cfe420b2172010ce175a1c9ede4e126c868142f2017941dfe079907af81fb40ff80ffe03e821f650ce4091702eaa1d591d5c8719071b0393c1d8e071a03ae8dd2120dc05786f1b040d58c90706837485a283652365d0d4c06a906fb8387c1c1e56e2126c868142b28159969ac393c24d424d91cae04b242440499849b2f7f8340c1ce50e748719071b0395c1c8ef09e225a391a2dd2048e0edea17f917dc3fbb4341034f80d400cae4383238391c1e870843530353c0d5206aa0378859d41b1c06f4070b0365c1b8e0b8f04ffa15c50aaa04b402ec8ff0d0c300c2f0ba33189033285d18200a24d908ec079443c522a5db4c417f974beb5b45adf21a980d4a0d7a06df01bd81c3e3faa06572313813fc8d97435483719fc9438391c1e870846a781aa40d5406c106cb8371c13fe89fe4344a1561ac2c17f90d9435be04ffa18587f268682069f834f8676ed6126b361a261bee18361c7f0e3f02fe410010bfc899f026801344134c0ede078701e980f5007ad03d701ec01ecc04fe4365236591b2e86a606a781aa41af40e1f06d781be41c1e0cae454b8fd9c129cbe1103d1215007ed205fc42e501724527c5f310984cda60bd205fc5f08834f80f44868942a0011f124fc10010bfcbf554268013440f4a07ad027f2f829f3fc6e7472bcf870152e3ec002ee0fd2d177e0f5e07e381fb01ff6faa27e8a854c07a701f741f8c0fce7ced093645ff21a057c8a8540029f0fc890bc805e507af81fb40ff80ffe03e821f650ce4091702eaa1d591d5c8758438c838d81c7e0e4f076381d740e88049942bc02b9c0cfcb78d453ba333d98dc10057e3e84157e2509364340afc507d7a855102a901f517c1a891703a121c6541ec2ff9183c09364340a12387dfe8bbf02f2017941ebe0fc603fe03ff87c8a853e03eca19c8122e05d543ab2fb1c75742ff90d02bee8432e019740cbc069003c203f381ff63e141f22a14f81f6e89171b6fa2f3c0bd03e3f05fd22f780baa91fe0ead040145ff2fb5d09a804d6076f83d381e9e0f5e1f22a14f80f488672048b829d90e84bead1d0d09364340afaa10a98055102a903f1c0fca3e45429f01f510ce409171f06a1d091d0c8719071b0393c1d8e075d08370712424cc3c7c0f3036b27c8b040145ff2faa115f60afe077b01f740fd83e45429f01f590ce4091702eb21d591d5c8719071b0393c0e582b6f0933048e1f4f23bf81fee10994b74a15000a7c0f9f5f3807d89f3b0f9150a80053e02c88db7d179e05e81f1f82fe917bc17cc435301c18195cb65647132355c1afe094e42f80fa0073ea3e111a9aa3e790ce4091704cf0f7d99674f8003ba41b291b2e86a6035481be41c1e0bfb45fd2e37c657c15381ddc07e402508341c0d0cf95e7ccc37f5483721d710ebc8719038e0393c0e5a2b6f7b7b0e3e4a3ab7bb82ff295e10dc28dc646e3a1a980d5206aa06fb8cd541b2e07081add8c0e9f29a15007c223e5a0de817424af096e90370a371d17f68bfa435301aa8179e06f603840cd950be48c97195d16e905fda2fe96d063a5f5f0117cc8200217f91bde86f8437ca1be92dd2966603530353c0d5206aa02a0014f86aee86c803788387c1ade06f406cb81c2017fe0b8f0344a32b9195e864e030a018580c2a04fe42e82277d080423ee093c093e7c21075c0767841b88f4c19f919fc86a45ce9057815b7a73e833f4d5bdbfac17a5b6fc1c640e840672048b853a9abf0def83652365d0d4c06a9070f81be41c1e3904195d06a6069f10cc84cf30768898106e872b83b3c6fe8917a0ad2345306572d43c657cadbd980441b9162e075d4e188bae8200235dc1b2e04944493a27fd13fc841d60bb09661d0bbde48340af78c17fcb7800d03096679db057815b7a395d0e5c8719071f83b1c0ed40680467fa3378383287de660043466600ad166fc8f74a1c9e91a67b9f33000e170ddc917fc8e4f439523959558a8719038f038fc1d9e073607670477c0a0a85045b2b8cff82e316b48200210a458b4cf30200cd8dc200417706f76dfce1cce8735438c81c701cae07243a2f0ab71a4f0def437ca1a980d5206a506bd368a82ee01718162e1c2e79e511e70801075c43af21c640e380e4603969d1785c73d7e8200217f97ae0899f0268013441dbc0f0e03d301ea00f5c07b007b30f6080f548bd61ec60f6340c7a3cfa0a8427ee0d948d97517601a980d5206f6037c8383c0bf8b8fc195d0b8e1ebf03cf90a84eeae080290d143ae21d791d7c8719038e038fc1c8c072d071f0594808e290857a01093645ff2ee3d0a843a121ea78f5407a9c8b8e031e818e018ec07b807bf03dec1e7e07ba060fa1d710ebc8ebe438c81c701c7e0e460396838f8096496521e8c81ed52d665a2e0c7a1e260c7a1dc6126c8bfe431e818e018ec07b807bf03dec1e7e07ba060fa1d710eba875e475f21c641c6c071c071f839180ea2072d03a7038f8096496527a610e464b19a1c640e9a2d1e168c0f7645eb0f4a1299c0f7742e302c5de0cc2fed7a4407b55e8ca171879943dde20b08452032301c196c3a86a6035281ba44552168a08028471423821158118c105a0a1a8a1e455381904781e32be783824da17fcb5c6183f0b8e02ce21d251d2c8719038e0395c0e4874661c8c0ec70953a15e033f422b820b4d86c7ab4e9dc49b424d920dc875c43af21c640e380e4603968cfc108cc12ca78d224da167c874943a621c641c7ef24a7956853c0200217f9799e8bb71e712134009a207b21d883ce082ff2e785e3c410010bfc84d004d301010101e0f3e454781e8908f205550292a36bd1a9e0d5f06bb01be1d8d4f2b079920a96079f3c89854b0f7a924a8f769d14210010bfc84d00268826980c080549054701e891e8e855516a3a36b91b5e86a606a781b641c2e0d96037101be013f4857142b0060b019ac0bfb448f85359cf085fe82ff2f05514fc39e17943040145ff214150a0889bf04df121882ee0f16c78d8f2260ff285c61d9aa2c5c0e928719784d3b3543a4a1d310e320e3f038c01d701cdcaeaa0bfc868202b002f7c56a8b70b0308a1e48b45a5f9c1bde86f8437ca1a981a9e06a906bd01bc40de806b006bb82e3ddc0424d90b8c3c69766b0bb71e37237bd768206a60c16074881bee0e1f0e12bb0985db8eea9d83c10010808080f78c30749474b21c640e380e570392012c92ca4d77a2d1686f9435481ac01aee044171c3040042ff2e8a109a004d103d301eb80f600f660202018082d168def437c21be50d4c0d4f035481bc40d8206e5037a0365c171e09fb431b0f0c8766a0f5742ed017a408f40b9f45cf216110b482da742d501a540970855577450749474ba1c640e3c0ecf03b3017680bd2047a05cfa477ced545949aa1424d91cae0750025922f9c08cc2dfa17fc8681432e0197467f4395c0ea004b2423302f9c5bdc2c5c6d08ecd60bb83bad1dd78eecc781a8542745107085a2991e39ddaaef9077528eff03cc83d7c0fda07fc07ff01f6576683b3503fc217f90bb405e9023d05a2d2fce36ee06f7a1be10df286a606a781aa41af406f106fb8387c0de806b006bb82e3c306c8b9f5dc0218480a8227ad434abba28200a24d917fc868142a802a981dde079007a783ef80fca07e803ea2ecd0766a07e25de622e3820ac0b3f459f216180b1c0b1e236305fe43f02b70d492a86440323032181bde94ce43e121a9843c88ca706b3037781bee0e1f0310818903136a0de5b448109823043de80f70eea6150e3a281d96a1a09dacc1e980f5ceea61f9e07fe775339cc13f7068276933b01434201a0876b23b731dc7a15040bfc85da02f4811e82d168def437c21a981a9e06f1037a03858171e38c945cf230b8332c37bd171e86a60de3168b46f7a1be10df286a606a781aa40d4a0d7a037881bd00d600d7705c7877b0080085da02f4811e86ce2adaa45cf21068109e11060ce41c2e100887ffdd5cc1001133e0ede078701ea00f600f66040783d1d385c06720fff8804475720f3e42a105a2d1bde86f9435301aa40d700d770487011e80bb4249a080085fe45db82a1c769284d0026881010101e3b4a431b027ed6a9c0d974a640bfa9d8c968b9da082fe917f6b6954350025bc217695300ae30def437ca1be90d4c06a90355037dc0e1c0708085d833d90d3a32ba0b8ce1ba0e92874c438c838fc0e30075c07373ab985db82a1c3a443b231d83a37bd0d4c0df7070f842edd84c10010808080f1d8c82fed305886a606af01ae8088260ba1bde86f9435301aa40d7006b006bb824380882249e0c6c09fb43652365d0d4c06a9037cb5589b7d06898bc5874985db82a1c3a440bfb5c80a2f5cae4417f974d439e102ff2ea3075f4899f75150bfe5d532eb7875b8877442ed017a408f4168b4339037bd0df09fff100881a981a9e0505428221bc41c3e06f404f382e3c0d128c1f45cfa1384198e3b9a0802ba7517fd1c2e1d6a03d1c0f1a047a1bf981f2971cae88a17fc86720fff88044757685da02f4811e82d16850546f7a1be10a0886a606a78279c0de20e1f037a0307d171e0689427082e7d198e3c5e0bfcbab37515040145ff214150a0889e704f31b598200217f909a009a61ca8011e82d1696a0037c21e891a9e054106d785259d368ea6575383a9e42a10e9851e1c3a4d1e8f0f6e43c4ba4d876f01dc50a84e92e080085fe5d470e98509a009a603d1211e82d1685551d37052582a1015043db417f90f6005da02f4811e82d16b6ee06f7a1be10d4c0d4f0378837dc1c3e06f405c781a25173e8662034a8e7ac6074395c0e84c1aa15f40afb03eb216790ce407494e9c8e9788cd86f883d401ee90a84e986126c8bfe4340a19700cba0cbe03c201e7874043ede744e3a2974a90689470fa1c450d4c06a90383037e82a4435be0657ad455a2d4e92574943a4b1d260e8a01edc8f7b03393a489d1407899d1407719d1407ba9d1407b6849b2e8e019fcb7965cf8a333c0ed0876942c7087dc1c6c071c025923ab80ea8048d661509364340a3b1d0e320e5707678e899096485f40693a1a500d128e1f4353037bcb45c3cfd3bda5a2e08f2e88a126c8e57122f2123425945a2d1bde86f843530353c0da80e1f06d78148049b41a26135c14a673bc853c02a1029f87422e83e0c7a3dea0c7a0f3e73dd39ef049b22ff90d02b9fb432e01974197c0d1f03c201e781f6e85dc067f23b1d0e320e5703a1012c90aca734a73dc87ae03d803cf91e8e85dc73bf0bfe4306818380f02e7b217fc8ccf6cc907a60b45a1769cf443cd9b84c17f90cac8622195f0def437d21a980d5406a5035b05e29c6f41964196ce3260ce48f7a080085fe5c862267c09a004d10269026981e1c07a603d903d98101e060203020e72510fc09fa46cba1aa40df25a2e1e7cb94e02ed07488729639875cc9a37bd0df086f946fb21a981a9e06a906ab836f80de20704070f860b00da00714038101b90171e06895b83815600f4085715cd4032bd0d2aae920c600ca70637a1a69721a8cbf0330832780f448ac745478137814be05054733a1cd10e320e36039f01d040a44e2f617f68bfa5c82225b83058871043530353c0d680dee0234a16e02f9432b90cac86301cbd02fed12dc096f05eb82f583058b5cb43530367c285437bd0df086f946fb21a981a9e06a906ab8385c1c3e06d006d7835dc0e04070e037201a256e0e0c6f42ac01a540f4085714293019e90f44866d429902a3c09bc055a052f824990a0a84780733a1cd10e320e36039f01d040a44da1a0aaa37f30f45068202ed0e52510fe38d4720d392b1c9b82fed17f4896e0350034f817be05714370a371d0d4c06aa06b3036980d6c0a2702310469837c21be91bec8d4f03550355c0d8206d0070381c200dc8370772270569025b025bc09680bfb4e820b6a91bde86f9437d21a980d5206aa06b301ae00db20702035b0243908d28a675c6b819a818de32ba0ae28d3f032b23239113c0bd62fcd0511193f390a2d171dae08010def5c7da1a980d4a5e2a176c087f71d70bfb45fd22f5cbba42edc217636fa6d2b096f0bbd182c869f05f28200237bd0df286fa435301aa40d5406a506bb81ad811acb8e2444b8259c081a842a09230bfb4c17225b81aee88d6435486b5853f015043e54184432b42e1c235411e80bb412521a5e5f3208d488d65b61225b96d4c12f808b836820925064d0327046285b3b03386f7a1be50df486a6035481aa80d700d77035b0235912ceb5b20bd2ae921bee8dfa437f21a980d520d57035d01af81aacd9c60bd0dbb2119cd50a0ab404de0a5b09274c17025fc4a742c5c5bdc19282df424d971308edf078783d3c1ebe07b103da03d1971488719072783b1c6f2c876a471f81cb856dee26e126c8e5707678adbc23be378c4767238fc1cac0499424d21224a39c2ff90d02b884460f019700cba0d1f034801e100f3c0fa6467f23b1d1d9c8719071f81c601cae0e5615b7b7649c310e1ed70f8387a4340a1a480f00078170a70eff70b30ee670b309365c2ca257c1deeb873438c82e39c36c39181d8e379542bc100a82e202c5c59f42ff90eb80ecf08ef8de350ecc871e074b82cfd167c85853ba1040145ff22be815f60fbe03f683f780f9ab79c0b3d37831c28a1a050d22069203c001e686bac1fd617fc86815c2401f401f2e1c2e04cf0ddc96600ddf6126c86815c14217900bca07f444cf02ff970688719072781d246e909056038d238f91c6c0e3f075703af9c15c2ff90e30075603ae0dd210e54871e074b84158183e867002c70ba7849b21a056fea84ac068f01f81133c0bfe5c0921c640e300ea603ab03ad80eb8374842e401ca90e3c0e971bfd8415860fc2ff91c9e07490763812656e90871a438ea38f91c6c071e071f83ab81d6e0755075f017206ff60c1f42c28333c0b3c8ba619fd05f6033801638174e8b3e42e205f59beb0bfe90ef8d278200a2ff96fd2379548efa1a901d9e9d83038c8399db974100517fc8ec75ba60766846708de85ff215e056de8e574396a1c640e380e67076381d780a0a8504467fad95c3404df2d0af02b6f472ba1cb50e5c8719038e038fc1d8e075e6eaf377108ef8dd786ed00bfe472783b1c6ec886804396a1cb9199e0cce038e038fc0ebcc6721c6e93e56ebd040145ff22be815f60ef6079383ef80fda0fde03dd21f35177c059e43a4a3a5d0e988719038f038fc1cae0ecf039501d981cdc2b6f08ef812690d008a570a0b0749474ba1c640e3c0ecf03b30477dbc641a016cc6de360932849a42448245997841a90199c1a026e9e2ffa0d028cff434023378199c349e1c9eb756438c83b3c8efc24d9095c095e6e2733000e170ddc91c9e8e565562a1c641c7e0ecf07670477c19fe8cde03381c1a997104018767a1da50ed48719038e038fc1c9e0e3703973764838c8395c0eb8372c0200a24d90932849a447f823f8be242ff90e308e3e438c838fc1d8e0ebe1b4d868085ff2393d1cac8719071f81d701d9c0cff4340219c196641c640e3c075c039b372e973704018200a2ff91dde079007df01f940fd007e043dc22ef8133c0b8e084004254082c8718471f21c641c7e0e6703a483af80a0890561b138b3e8282a4868282439591c7eda760802893645ff22be815f60ef6079381fa50b3c8b8e0843a1d2508b04f3a1bee8dfa435301aa41bde06be3a0f370b181d078403cf077c07f743cd81e2ea2144727a39590e320e3f03ae369d82ff21888c7acd7183fac191434d42ab8089c142a0c8a61561bee8dfa435301aa41bde1def4388b656825f025f862da11aa0bfc8caf4657234bc0c84069505fda30390df28625035481c3833c41c192fe61c220bfcb66005fd25fc10d4c0dcf038302cbd165c8cae42c0818981a7cd16a17f69d0406f7a1be10df28caf465721a981a9e06a90378837dc1c3e06e5037a01ba0171e040042ff243186d6a0c0e464b01a250c88069502e722e7d083c16120800889704b3810350854124a0d4c0dcf038302cb9165e8cae431301605b16417f90c2a06140b9d0401449b2209c082804760477012b812bc0f3603cf01770133c092f4727a39590e320e3f03ae041b86d320f1745ff2ab15199c0ccf6339053d6d0b045904cf3400870fb55e82ff2d5610d4c07060386832bd195c8cf7467b218500c4ad8b21aeed9c61c3e1c7242b10689826f052c9977078d95cf05d48341356a841b040d85ff2393d0e508e565562a1c641c6c0e3f03ae03b3c0e740ece08ef8144119fe8c3f3ba317182e5d0bfb45fd217a00bd217cc435301ad00e0c317d0235232b90982d98a183e8cce3b070d3e196e894e86f7a1be50df486a6035481aa81bee06e8038410cd861fa1f885fda5dd45fd41c190e109d04435301aa80bd005e9037d17eb838c8740820025a0c6c7c15b8470fa1c451c4c86a603548355c0d6806a806bf9679820021c190e1286a606ab81a941af45a1210ee62520bfc8caf4657274180c88362c464b018980d12b34360c305fe46072d1691bee8d3e399f0c5f183f058d0232107288380470864301910ad9c1c641c6c0e570723b5df95930caf882e849983d625339aeec32980c6006350633054891bee8dfa435301aa40dc20dd606f781af80dd4099e1aeea2d9c0b8c05a21af4a2bfc6bf604714723a38d80e7407600286a28790aba1922126c88960457816b50b588641032202f5868b4894e425e82b1809648571472ba2a9c0e3207390a1d0936459fa421d0e928e96445781c640e380e570392012c908cc11c2492a1eb208009d9d15342235956c4089e29ad0bfe430703cd80fc807ee07fbb5c684a721a64098415c60c5c307e0ad0349e0d128c8e470fa1a98703417102ce42ff90d02863e063f031fc0c800d16335d04320a3905fe436501c1813fc8c4e195d05fe4ae2273551af48c4e6a67068206838d66c195e870647072383d0d4c0d4f035481a941af40dbe0378837dc1c3e0d6f036081bd01b2e15c404ffa27f966f08569685505fe432101a601a5e0c0e46fba1bf11bf486fe43530353c0d520d57036001b280dc20dbf035f0355813fe89fe4ae20d0a42b8cc1a46afa8c8e52bc032581c0cb3430d1305fe46072ce6c1bee8caf43533543837c2c19c37d42fed3a0806f84657a353c1c0e323a20dc875e598021c700e5aadbe1a5e06990657a1c213a4486aa06e381be8663415c63b3e391e147ec1ce632210020d1297cc469f01a8012de11e4195d0e1f05fda2fe96a9c06894c16213080d2c33694a658cf7869f01a78195c959019ed3548438cb518872781ce40e8a07496a81106e167d0e06191d05c5022c88df8200ad4691c6c071a039601d740ed0041655b78d4846a6212660a80053e0f9506a6036509fe9a9581f110f9207c5483701710aff4d4951fec8fee42e201618162e1672126c91df02bca15709aa42ff90d02863e032003e3d2ba8126a0b8860a61ccc073c6a2d0732073b827b828e417f90c2c064204ffacd550d4c1b2a080085fe46978d41909a007b204ffa1a2566861b2a0bfcb4e304ff21b291b2e86cc435301aa40d540d7a070f81be41c3c0689432c019640cb40cb6065b83c1c0f3a0f6707e781fc40ffc0fff0300030180cf234e542f48425d0984c18a152e05de681d040042ff23138144c34c304ffa1b291b2c86a606a7835e80d9006cd0374837780e080e1f03680381c193e868943000d318212e8abf02610130013be842e69210bd604b70cc88647417f90c2c345a432c019640cb40cb6065b83c1c0f3a0f6707e781fc40ffc0fff1a428d2786952184d4200235e90d7c86a60354838180d50d28208008abf04efa1b210d9286a606a7838181a9c040d426c119e8200213a4085c085607db21518691284c21a4721a980dd20dde03820327d0b748b4e0b430def038682fe90cf20baf681d2b3446dfa353c1af661360800b4581a340253917ac04b51a378323909b0347742160acd109229cd11b7d04004206a1a951a9c86a606a781ae80d72cff21c0c8e0743530353c0d700dbe06bb34378200235e91af686be43530353c0d5206ba035c836fc0d502b340206a10759fe457242ff41aa46fd4130812fc05da0493ab6a05fd410010bfc870647072383d0e1086a606a781aa40d5406a506bd01b201b7c06e906ef037dc1c3e06c106cb81c380df409ff44ff2426409a033fa1a04343484a72acd0096acff20bfc848e1a06a2ebc6842342a449f81a2549423402673719af0200217f10984094e559a01035083a0837097105fe432c019640cb40cb6065b83c1c1e6e079d07b383f3c0fe207fe07ff81800180c0d06033c82a5c133ccc3e17f48bfb4261066bd1e6ecc060bfc8782025001a2549420c0e430b030bd9dc42e380934847154ad87298248a14c448741a100d0406a0069f82b180ac4056002fe22fe9175ecfb608e08b3e4a3b965282002cfa013be84060407184d8200217f90c5233c9422201118111c0ed703b701dd80ef2077e0773ab1980a8c077c44cf023380b8c04014833011c11c8c8724438c81c701cae0729024ca4dc40914105a309a847203c303c780f240f2f03cd01e700f188546048b82f3c0b4205b903caa19c86632a0f20bd09e5e080085fe426805ba4181c85fc46fba1bf11bf486fe45eb01a981a9e06a906ab81b280dba06e1036201af81aac09fe42b8a253956b0040d442b010b04c3410010bfc87064707a1a980d520df706cb8303909a027fe0bfc8c860657a1c191c1c8e0f438421a981a9e06a9035501ba40dbc0dd706cb8371c0b4409ff42b8a1860136c05ad425b055982748121029b417f9181c864204db81860136c0c2f0657a1c210d540dc702b8a1a640ab008fb3a6b0dc60707815c50d3032be0bfcb34919afa1e940f5a0602668b05fe4b74842646696b355435301b280e0c09ff430b0caf82ff237dc1c3e068952bc2af2d1b8c861603548365c4ffc17f9233acc260bfc87dc07eb018040d12b30943530e1f82ff25ba42132332b060723218195eabcb0383238391c1e86a606a781aa40dd20e1f06eb8365c0b44068944ffa17a80c302d5e1bee8dfa435301aa40dc207060388895e030c632be13fe850a46cba28390d52051207078cae83160c1f82610bfa85ff2393d65dca33e438c830d81d4c075603ae0cc2c60fccb140fec9df05980106e82c8017202eb41b280dc20e060383027fd0ae28caf42848c8e82f490978200a24d90eb8875e475f21c640e380e3f072781cb41c7c049a424ca1224122c32de0965040149ed893685ff2393d1cac8719071f81d701d9e0ece08ef833fd28760671183f049a424ca24586596847e082d0d7a46bda1a981a9e0def06f7017c85fd424d91c8c8724438c81c701cae07290b5104b2848b819c8a09c333c60fc1005126c8489048b012c9643e105a0b48319d45b38c0cd0c8c07c845e7b2bd8290853a9942224dc0be005fc46f7a1be10df28df643530353c0d520d5703528361c0d9006d906ef036381b5e06de06cb81b90215e32a4431831a482002ca58630e856902b082afc1f6ca9c503df227f913be8402183faca345274329c65180571455f813001f6c8b7742d28c4bd08f099960800856902aca895c6090840d426d023e8527c10016472318743180c94d154e326c46f7a1be10d4c0d4f035281ae01af406d9037a0c140212eb0484206a1554084c07d25839a7ec82fe22fed17bc05d812eb8a1111f6cb25903e921554212e8d7a46bda1a981a9e0700035c81b6860e631be17fc88ff14b421269199e0cce56c1040042b8a1b850dc48dc6437221a981a9e06a906ab81a940d700d7a036c81b041b1c0daf037a0365c0e040df6084ba2fed60a005d818fc040d82af015a4126c868142fb0233c215e31ef43180c83c0bf88bde14222c8650912321f02592157008fc049a58afa1ca1558a8d37071b01d682f6c395d0e5ca1f7438c838fc161ca58e09328e4f4394a1c640e380ecf16a521d1823be055d0af3040046f7a1be10df286a606a781aa40d4a0d7a0360836381b5e06f406cb81ba00e041097585f0103563f085d802c0016202cb4a72c18de84b8423c011f04cca04dd07db213a44fd41001634e31d646f7a1be10df286fa43530353c0d5206aa0352835e81b7c06f406cb81c20212e8cae464f02b1d617c040d4213071618cfc10050bf88bfb45ef09194385c284447db21038105c115515d501ef9637286a6035881b180d940dae06eb01c1813fe8cae426ea16d4149c847c05cb822982d6410010d4a0d7a0206a425d09d209fe46cb2365d1a9e06a90360836bc1bae06f407078a72c467e32ba20dc875c54b5117a837d21aa80e100cae4325304683df213a44ff4c6403fd4ad9460fc273c206c35e91af686a606a7837bc1bdc05f20bf90def435306a5821ca24682e305ad920dc863808bd21190a25c163420b41001107c137616ce3033432301f210bbc314b03df2c5c456de317262f506b403830c5cc2354464862aa8d4f06bd8c5000ae2b1610dc305b8195d05f062c7072d438e01d78568a75ce08008def437d21a980d540d87035b0261908d2884f2faf220f46f7a1a980db2c54e126c849a4727a1ca10e320e36072b83978096488af097906da18a8b035981aa4648568a8639063b845e9565c84f123b7313d4352a1aa10d4c06a90370837bc0d7c057144cf08840212e896605eb30bc987e224dc0be0099e189322918179e05fc437c237d91a9e0d57036f01b915a3c2f3c0bf8aba00ba30d9646cba353c0d5206de06e32b4783e92c47d154e311b46cba1aa40df2883e0ae286e446ab837d9107c10016222040d426d027fd08300a4f46d7a353c0df0883e084c08be020021005620409fe44278261922aa06c5483701aa4385c0db6153984168273013a41f6c891703390159186fcc374212e8d7a46bda1a981a9e06ca036e81b840d7206da02b8a2a9c0ab28a4604cf0c1cc1f6c891703390159061be84e6027b013d413f689ae024ca45209bd429dd3a50ae2a12cc0bd6186ca267985e415c50dc48dc646e3a1b911a9e06a903550355c0d820d8e06d78375c0de80d970384037d8195c8bfb42fe216d4618007d245272259cd01c291860fe88f7058305d1820022a9c0aaa04b4025b01f49613e86a606af01ad00d940dd606f781c1860b80bfb42fe232b9175e05b502dc016b108d2307003df227fd60680b27020d0440835281ae00db2307c02fe21be10df28d4f0354836380de80d97184481ef9611e8baf173f040042e8a2c18081a863d021329be82002c1fd610809ff420d05d18200220f82e8c100113fc841913f704004206a137581a42f780bbc307003df2c1cc1f6c89170339047f922f4299d0a6884e9090b04de031e814155088a2064667a96895d684b283712371d1a9e06aa070381c20191c32be0bb42fea1b9e0def02caa16a45fdc10b0206c10010d8c0dd606f781c180bf88cae426ea16d4107c16b20e829720125f0400420102c180ba284780242899940a683eda0f7c854a606b040145df041b90eb8875d43af245e90e320e36038e0231c1c8c0e4f039e01cb409328432234b11e85f3314c308012dc344c781320099204ca04cb02b5c0adc0adf1809032bd0e0c86a606bd0c08d0f0498160800b01e4204810280f00bdf66034878503d281eb4ae2410016028879103ee01014081040125f0287e45efb063017ff212980a980a9e054f81dd41ddc078e078f81e941e9c07dc03ee83f180fc807e607e70341c0d0cbd1e080085fe57eea134009a4076d03c281eb40f6404040ae2235e91afe86a606ab81ac41b3e0dd606f781c181c4e0e26050b01959114c064d0344a69d40d3485ae45af216d4172c2fda0800afce43bc01e441fac0fdf020281020200886a606eb01c184b48865643269a7597e5a1e000f04bdf60bfcaf81432c019640cb40cb6065b83c1c1e6e079d07b383f3c0fe207fe07ff81800180c1097454b835e91af686be46bf21a981a9e06a9035501ac41b3e0dae06eb0379c0e000706038681b680d500d9e032b23278141c2f9503df2be6523248baf033d031bd179e05800b9d050451040139814ce3eda0800840145df02f3c54ce040d4213070b8082caf88427d0299c26f43eda142c052603e4222980fa4aa14457f8b5e97bea1e681feeb87e0d4c35ea5ef08f0603ce03f381ff6b87e5e1684a602a602a78153e0775077701e381e3e0f4e03ee83f181a0e068617a3832bd0e0c8e0e4707a1a981a9e06a906fb81ac80da00dd706cb82a5c0bba2f59431c14728200217f928e4af4b031083dbd181c935305e78160816bc88a6441b820bc4ffc46482258850544171198831802a5c179e2f0f46fba1bf11bf686fe43530353c0d540d5703588367c1b5c0dd606f381c180e1406da0386037981aac0656464b8100119cc0bbe08f4051c95e200f6f431a82e3c5e44040d42132f1b820022c1854ce8b5e4332a20d8106e149619ac0670178b03e9d280c299e25c2a7eb02b2013d81c9e8719571511910a09152207b7a47a023f614120bfcae4545d7817e80bf22eab45df82f181df60efe079701e601ebc0fc703f601a145d880caf432b218c0193c0c9702ec82a5c5dd61522060721ef10c2011e80282213c8902410010bfc8df7437e237e91bf686fe43530353c0d5206aa06ab81ac41b3e0dd6038001b680e1806ce036b035584a5e05ae45aba2838081a88a6461302c98142c84260637a13e8135e0a3f07cfa33584fd60a670fb105fe4383238390d4c0d4f0366837781bee06b203680375c4a5e05ae45aba4011114caead0507028590c300c0e464b816255b8c3278117e2dde0800ae6a0657a4c90455a22ec0383238391c1e86a606a781aa41c3e071603590375c0e2806b0125d8b87d08e408e7023a01db00f0c0f1e03c903cbc100e080e054b8b9e00d12864d0350a176008802e7f03c4218f423d005044273047f55a4417f913fe89fe43140303909b2061859df0694034d232fc5ce6ab4420dd040155628331c1e2c9c2e024d2126511fe0916082d040043180b9205c3e84720473811d00ed80786078f01e481e5e2e58434101a50152eb9660d4c389e19ccb7ca56dc152203c422a5c23d005044273047f40f188a66436ca1b690d4c0d4f038301c413a941001088c088e5c652e3e17200b87d0eec077e5c730f1e0797ae3982ff217800bc20bc616940bf682002b885088c088e1714032bd179e05fe525da37590ddaa696435301aa80c242c66438a869a8383238390d4c0d4f16332375c0bd492ee5c3e8a975c27094e46bd21af91afea337435301aa41aae07060713837e81c4c71fe0800847204730239c08e8076c03c301e4819cc0bbe05e78b7610c602df515aa0adb817ec952205ef02f7c0f10868943882919423240d4f03c6214110db404e614cd0682034a2df2837a0b9f8e170760c5bdc137a0f192de1032b2325c23242baa03c4254890c6a06fc4a060353c0a68870c19ad05fe438329e5d0d4c0612036c837dc181c8c460a6904014657a53381c1c8bf646a782f7c1b5e225253cba1a50197e2b440837070b8558a049a424ca9368122c27e81e2d040055bd2af105b4e8816040b8239811ce094604a38b6b10ad805da05e7817f917f686f853d6aad51299c8d4f030901c5034d42f3c0bb4092645fda53206bbc10010bfcad33449b81274093c093e04b302f585a86840c026801344134c0ede078701e980f5007ae03d803d98101e06020302092551bde86f8437ca1be956a886a606a781aa40d540682034a015601acc06e606ef01bc40d820daf037a01c501aee0d97038101c203526869a4657a3278197e063006730b51c5ad2059118df0492424a229f8487424d90a8409fa4637021f808c005da023d0249909708481044b01628171e05dc05cf216980b748bde16a521c641c8c0ec70340215e023be846d43b5211941c7e072e0965068147678823922f414f00a9207a2423c85259697892555a7e8630299d05fe524aaaca04f5aab544a67230980c24063502ac2764825928030693cb1705a5c87dc07eb0af915c5c17f95a4485e005e301eb4213294ce437c29eb51a9e0c2606eb8b578200217f959ba84d00268813480eda07a50202018080c08249546f7a1be10df286fa46fb2ad510d4c0d4f035481aa81aae068202f5035e81b0e06f1035901b401bae06f4038a035dc1b2e0702035b01c200dc81a9344a726154195e85f016770339818deacf11572ab32843f81650114c2d7a0a8409fa443f0229816bc85ae45b70176859c28569069702619123cabbe0d34857142e6825f84934b2310a98054d02a702a78153e0775077703c7c1f8c07e407e701a18592a2cca07b7a15085796919c579109ef165ba29f80ae2abc846e3a1a980d5406c8036c8385c0e100656464f0325c19ac05344533a241c4ef43e9d596686300a672b8b82b2013c00bfcab8b437c237d94f5a94ce46a78355c184e06d00372028584af087c142a083e5909bc055a02812399d0e6a8719038e0395c1d9e074608ef859482bcc2a1c0ae2abc846e3a1a980d540df70384042ec657c10010bfcac6a1594092551bde86f8437ca9eb5299cab5443530353c0d520c260309018c00c6a068202f501a941af406b206eb835dc4ec89a9344a722d790ad80aaf0fca82299105e5c620800844504470b1855c5c37781c3e0689432682f7c5bbc17f94f5aab5445ff817a8e36410010a782c4a420481028088c088e02520129458a20a960ee12c4c42f5092ed1baea49e4d2d2b6e0a912b6696138b0a0579086a606bd0361c0d9006d906fb8385c58742c3943d283e9d579605451edf0a8e0fb1094e42f8092550df486aa0384032bd0cac8c9e03268325c58588a8e1e8f10bb0a910335c152c87b6151c1f5608008a9602a48b055081807a503d681e895790a4954353037d956a88d7a06ab81558129c86e4558d2c0b15e42af7d0d4c06300352837dc579a07bc07b7ab248200217f915ec0af702be01f701fac0405020401f3157c8225455f4a17a817dc2b714326869d50d128abf04830387d0e2086a606a781ac40dc20dd60362015c50b5a898642aa01178453496910bf88dd642f801a9880241be156a88d4f02f50375d2d2417f9579086a60352837dc579a07bc07b781ed9492aab2815aa29eb5299c85ea02ab03318184c9d922fb62bc952bc2548890b45ba55e2c1b841bde2578084ca49582ff218140c0c0659032d032d81a1c0d0f03c103cdc0c000c0615c38aebd176c0bcf15c5a16000df0ab9f0b9d071c0e7b2b9d45eb2ba4833901594091a29de08028bfe4282a141109e404f136b305da023d05a2d173e86f846a786f48eee874995c5a37bd0df286fa435301aa40d5406a506bd035dc0e040708084ba32bd18de85420bed9718872b84b285e7965c839f01d080a4214e6176e0a87033d21c350e1c86a60354835e80df20bfa45fda17c017ac253a179ead1a0f00079a03f201fb81ffead860efc0f2f07eba495832b261742dcc5df049b437dd1bf486a6035481c180e229d4a08e40f26492b2b4e195f0681476701da8eddc113446b4ad5124ac393d1cac9d83038c838fc183e8ecf07671f03826c013682acc14f40aa815c61bde86fa435301aa81c3e07084ea50706512921a980c9a0bdf06ef0b778533078c82ac857182c8ab2288250bfe8340a1d710ebc8719038e03b1c0ed211df15948d27838c0416838321c210d4c06aa06bd01be8a95413a4139e2b1e0bb0058005fda70c05af4100517fc90544282a10388bdc337833f4ac944f5a925650b216ba0c6814ce492b10bd38b1040042ff2ab85081804d0026881db40f0a07a503d301eb40f5c07b003d903d980808080f030101810492a8def437c21be50df486a606a781aa40d5406f1070f835bc0de8071403580365c0e0407080657a19590c60064d0344a2a5c55dc0c6f4330017640d34855802ab023ec171e2e7e177c2ae342b6014f80d348f47465f8ab14133c4b86126e2478114d09fa446784409332218c051260a9702ff2a6dd0c0a0658032c81968196c0cb706870343c0f040f07079b81e741ece0fcf03f881ff81ffe060006030a785177caafe157e15c61c9e8e56438c838fc1d9e0ece23d304005548a37591bae86ec4376a1bb90d4c0d4f035481aa81aae06a506bd01b340db20d96037c038381b1e06d8037a836180da405fc432b22f780be02844464f02539105c0a0e12328a700081aa9cb07db213a414ce853542b48213c097089fa423e04dd82002100554ae8def437c21be90d4c0d4f035501a941af406cd036c81b040da00daf037a01c200cac8c9e05070a99c081a84260e170105954e6094e54e00a9983e4424d9097a099e153503ed94cca92e1423f04f38727c13a54e0c26bd103c5f24235494e0200425394aea04004200a1035084c1c2e020b2a72c16bc8aff04cf0a8500fa4847c2fd504004200a17f117f68bde02f80a111081c082e123283ed9541607c85519019590e0c8e0e4707a1a981a9e06a90352835e80db20d8e06d78365c081a894e42748299d0a6a85690427827e909ba847c149d197242da816e015fe0b9702d7226780800aa1b435301a941af406d90206a253909d20966029aa120422f4049954ad2271d4aec1ac40d680dae1508a12d8149c07d244e3023fc52ba126a212e88a6435f211a90d5206a82f93040054f40425d1af48d7b435f21a981a9e06a906d701c18393606da03540195948dc85ae4206a327815fe0b97044b013a414ce853544cf015a40902154e452701265135c07d24394223fc84dc2ab808a405ae45af216d4172e15dd0cad29ca0637a1c010e02870245df01a981a9e06a90352835e81b5e0dd7037a01be41c1e05fc432b217c00b6a252f02d7222592e2c5cf90df286a903870176433d41411441004e607db22afc533c2ab808a4285e126c9d730e2c212c90e6c89970244a20a94cf218c40c6c0c6714d889eb4b9f410010bfc8af603bc01e440fb80fd612d2237591bae86a606a781be01c1c05fc45fda195917be06763e0504004200aa36c213205fc45fda2f7817be05f005d78a4c10c6a0c6614a8215e80ef0077a03c883c980f5207dc03ef03f5c0fdc07f00202810204b488dd64376a70b80d4c06aa070f840111b0c07150344a15600d348cbf02e60331c097087cc422903e190ab4099e14b405ca1082c8719048b1367847f8271814bc849a4b90074183a483b1c0ed4059e48ef82e9867fc1ca525ce871c0e49093645ff287dc183e84b242c7019c00912059e4a49a45e8200254894d2c140c06fba1bf11bf4a4bb03530353c0d5206e103830389c0e18071112bc091b919ac22384344a2e5808e408e7023a01e481e5e079c034d215a40a6824650f1905fe54910a46d4af086e246e3a353c0d540dd703840195948dc8c97061321e482ff21804180e25a44637a375d1a9e1c06080085fe547d211c811cc08e7023a011d409440792079781e7048ca078c54832325c188c0624032b214d522621c1a0bfca1e44613018484ef085d142b48379d0d4c06d9070b8335829a410010bfca495476b81de40efc0f060203092ed1bac8dd74376a9a590d4c0d4f035502ffc184c2465035c01b641c2e0e1f070701c5419ac0ee7424281a2549361a023a1f05fe46f7a1be10df286fa46fb21a981a9e06a903550355c0d700d7a06c381b200da806d9070b8387c0d640dd7038a01ac00d6c07080372092ec4b48065652bc09eb5193c064d064b818d4184c0b5745af2168016dc05b50344a743d0ad2055802ab02abc514c0400445327e5508d4880e0885040042010201c13bc094e451f8a2544c34100517fc8afa057d81ee90fac859e510421d311c7e39ba19ac0a67090d040042ff214f00ad4056c141da1008100c08070202820b850b028744583818d40c24276447b7a15301ddc0f1f07a701f741f8c07e407e702ef808029c2e020b2267887b417f94f5a2696084c817f117f6a2385297a2f780be00baf054f03c7c0fba0fc607e70726d0d4c06b8036c837dc090a0c0e46230189014dc24651f4f14d71c1d040042ff219600cb20cb6078381e741ece0fcf03f881ff81ffe0bbe05830a1100bf886f846a78375c0de894c608028bde0e1705ca1082c8719048b0393c133c12660bfca73a1412a15e81e4c0fd703f801804180e25a446eba353c0df0070102fe22fed17bc0baf0677831bd0a7c24650fab05fe540aa12940f0424bb46eb2375d0ddaa69643530353c0d540612070f838380e2a9d4e4f86840042ff219600cb20cb6078383cdc0f3a0f6707e781fc40ffc0fff0300030184fce8def437c21be50d4c0d4f035481a940de807020206a10980bba27f042ec82a1814fe0b9f43df23ed908f091f218de8540029f01f491f6c84014e170999511fe105a080085fc45fda2f780be00baf0677891941f6c853e0637a1c010e02870243530353c0d5206a506bd01b041bae0e0f0206a425d48dc842605cb812e108a407c844cf042bc4bae1c5807db214f83df41001389a275145d789de04d2c27ad084c8925508e408e60473811d008ea076c03c303c780f240f2f03cd01e70385c9e9a0bfc8def437d21a980d540df70384268f82fe22f7817be2790457f82e58486ea797032b2325c43c88540029f03c594da01e320e0c8e0e43530353c1c3e0714034d068982ff22d7916aea46e4cb90726d0b6c0e0e4707a1a98328e0d4f035481b641bee0689437a01b702a440c0e42e8a31180c480cc74c1b040042ff218d4184c061213b22239808ea094702e8a379d0de886f543530353c0d520e1f037c038380dd891ca4ebc0b5746eba353c0df01099444105a00e4da88e10d4c06f8437d2387c1a9e06aa038a01c200d3422470cad05fe45fda37bd0df086fa43530353c0d540df7070f81bd00e2807080a91019590c9a0c9710f2230980c241d0f02e721788344c10010a980a9e054f81dd41ddc078e078f83d380fb807dd07e301f900fcc0fce024f012844dda040d421302ef80bfca71d534b218400c6a0c2607b7a8805346c9c5416bc8b574e4da1a981bee10bb0e1726e882ff230984dfc85a60e2689b080bfca6cf10f22303909f80df7435301ac40d680d9f06f781c18142c05fc432b222990b7011aa0bfc85ae4e4da1a981bee1522060723dbd0c420c97032b238391a9e06d0050b81f05236a92960d4a8d5643530355c1bac9b72080085fe535fa30980b4c2696136d010350d4a8d5643530355c0e0c06fe3a9904014213010594d8426cf10f2215000a7c0f9647d3a23fd332c325c0b1206564383238390d4c0d4f06ef01ac80da00b76450b01174453426b813ee24a51edf040042ff29a344d2c0b574e4da1a980d4a06d906fb810352a440c0e47b7a325c188c0624032b238390e10870946a781aa81aae06b2036801be81adc05fc42db09a7d135c929608008a16133da22993ffe846a43390213c14dc3e9e0bfc8dd646eba1a981a9e0df7070703039192e195a080085fe4308018d4184e220607b7a99ed1bac86ee43530355c0d4a0d7a036901035142c04264ccd04004200a2d5d393686a60352835e8081a8426020b299ad0df08d4f0368028582b9a401a48dc8e0e46a781b40142c1c58200d09174871040042ff232bd0e0c8e0e4707a1c210e1286a606a781aa40d540d570352835e80d9006cd06d301b641b7c0dde0378837dc1bfe0e17070f81ac81ade06c106c701b401b5e0dd7037a037f81c2c071403580365c0db80dc7037d035b8213205fc45fda2f7817be05f005d7892ec4aaa257e12d2097490a78056a02b609831153c0a9f03c701f98093c040d460722e3c0bb20582066b02d7916ae85b6130b817450c328a4711f7040042ff230bc0cc80a160453211a9085017c90427829b82a2417f94c080b5e42c102e5c181c84b8079b90978200217f94bec25fb4473011d41e6e05d15135868982ff28f75129c8659065b1dbc8200210050bfc858205cb830390cb00f07079b81e741ece0fcf03f881ff81ffe040d4aee810980f90899e08bd041b8385c041652eb83ed90a7a053e03e921ef9138c9296122e12e143390393d0e32917a4af025a0444b010010bfca5c50344a9255181c88e6023a816080cc417460800840142ff219600cb20cb6065b83c1c1e6e079d07b383f3c0fe207fe07ff8425d081a84b602290259c152e0426052701f210ba287d244cf0455415fe106e0e1701059138c48c2080085fe457b015f05abc10010bfc85ae45af215f0080085fe42c102e5c181c8658078383cdc0f3a0f6707e781fc40ffc0fff084ba10350970899e054b810980aaa0aae026e81f21215e115508370716029861efa080088070202820b84ae6257642a6815382b8c253908a00b0616bd0400429e015b04ad6094e4228012e1083c2d7a080085fe42a603bb81e3e0f4e03ee83f180fcc0fce060722c1c16bc8837030ca32fc133c14724338018e02e509b1419fd040042ff23018180e062105ff8325c4a588402040388f75171e054d02a702a7c1a0e05715297a16d00b6c0515129b818a94a7404ee454301501299c100114fe94d2160c94c6080086750336214f4160c066505af220d82e8c100116ae841c0b5d25231129215300a9a054e07e3015c50a78099e28e5040042ff2341c0d2823dd4473011d008ea0786078f01e481e5e079a03ce02038093824e24273018a449f4856c034d233b8172c0cc705af22d5d0b6c2505427c04dc927fa13a013ec0a0e023502858453411080a88846a04eb856e445342ff90d02a4da078b2152049cc24ed03c4218f43b060c1f427087624503c928413fe85714220234b84948a4a30ba304dc426ea9284155e15c6499ca4d8126d0137109ba89fe42202227d2524331c0aac293a0ad8069a46770149009b88b96029f02d5d0cd805b40c5524bc42b5015b00d348cee05cb02d7916ae85b402db018a90a2c066c4507014f8142c0442023508a684fda4b8820021114111c16ba08008bfe4239023980ed80786078f01e481e5e079a03ce01e21493e0a96031e8760c1e2c8c1f42708267891048c54234c169808d02dda09d404e8158f05560a4b063506a783838657c195948dc8c9e06eb227790d4c1b22080085fe512a22ebc47ba8630111c2267c09a004d10269026981dbc0f0e03d301ea00f5c07b007b301010101e0602030205fd00bb291e6122e220848188498854ba475822f046a88efa76ac727c70b847f88c6e48db05fc45ef81a250c8819720cad0bcf02fe22f7817be05f0122da14f81e8e89170339091790e320e4f076387124970c3a980eac05c80bab24360344a387d0e208e2643530353c1aae0d5e035a01b000d940dd6035c81b680e180d7f04fd2121419ac094e4220214d4113c0f474234a245c0b6c05ac4d01a2bfc0aaa07a2521ba23fc26f21262483410060802869403220760c4812241142ac01558155e094e43d121e811af48d7b43530353c1bac1c9b11c082d5d0b5c8f47457f82258122e0564120aa23fc082c9728458f01c640e92167a09308e4f438c8773cb94415c50dc48dc746a781aa81bae0714038423e782b4890050d4c0dd607138726c0d348b9616af0da6070f88f91193c1a490a290bcf02ec017f118de8bdf02f801c010e02870243530353c0d520d7a070f8375c0e280e0f04a721a250c880558032b21a69172c65ca0d7006d906df0385c090a14e4158f1fff4411040042ff28ab445d8233711e408b8d133e04d0026881348134c0ede078701e980f5007ae03d803d98101e06044657040042ff214f00ad4056c11d005174455291114543014f80e0c8e0e43530353c1bfe0e17070f81b041bae0714112c01a250c8805ea02fe21a690be0066c04a728964081aa3a644eb226b82ff21988172c0c0e4cb901624315410010bfc84d00268826980f4c07ae03d803d980808080f0302017642fe822b2449b82f580bf88bdf11be28e051a9e07100344a1910195e8706435301ae00db20e1746fd06b9036d01c30090a0cd614dd0f47448b819c846b00f3e51b521a981b5c0db702b2013c0466a8a77465f81d090e320ec7031e8cfe870f81a250c8805640278032bd14ee8e0e43a123a191a9e0719071b01c501d8e0768034d2477ce99c13f90bb0234643530387c0d1286440657a38391c1e8d4f035481b040e2806b0034d21101113c74d21abc06c006eb01c1808808cae444f016d4d01c393d1cac8719071f83b3c1d9c11df0cfd0d7a5155a30a879f2151109e00528453ba11e00e84871907278267824d427ec1e7ca30b4322017a8195e85fc4383238390be006a606a7835e80d820daf038a025390ab0069a48ae01e81152c8c520b6c16ba3a68863d04b3814943ae607a24b2901378215e14160bb28c121af48d7f43530355c0e0c0e2644910a96112c01a251c3e871043530353c0e0c06b9036d01c3020b007a05107a17c019ac17f40242818f40a6a1d6807a3a5948232488220d948d97435301aa41c3e0e0f0657232bd0c9a618e080085fe4a2e88aa52222870647072383d0d4c0d4f0354835e81b0e0dde038b01b041b1c071406cb88ad0181c8c97115e8253917ac05fc45ef889490c880558034d28964081a89d604fda74d1198e045209bb05fe42f8017f10bd4225245630895c0d42862824f70c861158888404a742f580bf88bdf111f225286fba89390d4c064423890400512c089490c8805ea0657a17f10e0c8e0e4707a1c210be006a606a781aa40d5406ad06bd036f81bee0dff070b81b041bae0714035801b701b8e094e42ac01a6944b2040d5137a89c1192e0589113fa339c0c5484ec02768ac79139a13b40c5485320bfa01760172c1d3445aba22780b6c088710bd066c0563a13b0315489ac2ff417f90ae28cee1135019886074325c0b120b9605af22d5d113c05b6112e018a90cd88a7e0298021790bb0221e09da17f40663854482281d3485efa20f8200222f83a5216f217f48bdf399b224e0344a4445264a387e1bee8dfa435301aa40e0c0711065721934344c10f8206c100113fe89fe44eb013a8081a84da0f9505ea02fe217c0129c8558309717db13ff06300ce8888812a448c6606fba37e90d4c06a906eb0389c0e221ee543268329c399a868942f5017f1393619724c3e216b9096c68de0bfca1de43268325c194e220e485da37e90d5207110344a17a8e26c1005126c84760477049882f802f3c2fe48791184c06120cba9f02838f01ca824cc13c02824155050b42ff91cce9fff438c819c0d9bc2ff90e308e3e4905a1c641c7e0e67075f0141118bc307e17fc8e574396a1cb90e32071c071f83b1c0ebc076a3e090400429e02a381edc8abf0483014d9130c885613bd05fe4607231bd1bee86a60e0105f4096505fe50e527e950d4c07000383019590c8c0611032207b943d388c0e46238785517bc0bdf02f802fb8428675060bfc8bcf02fe22fed17bc0bdf02f802ebc40421ee5085d8850c42c00c0e43108857c1ef6077103c481ee81efc0f3f03daa3de80f70218f04a722598430c88c7049b22ff943260c1f50d2a1c641cae42ce1c9e0749076382a5c08029c2e020b22c380b3c8b3f4236012652fac8ba60397233fd1c7e076a23bf093643af21c700e5a42ce1af48d7b46bfa1a981a9e0d5703830377c1c4c66b642dc0a970200a2ff93ea49c2e072ba1cb50e5c8416438c81c701c7e0456072301ce41d8e075e03b5011b5183e91df02bb0271ce2342ff9163c0a970fa92395d0e5a872e438c81c701c7e0749076381d780ed44dfe41d817fa152c215a47af81ec40f68845217fc868150a908509183c065d03c201e78ffcc2ff90d02860c0306818f818fc0c7f032001a440d240781079b01820182c0d16335908b73f4d09364340a84510bca0eff03cc83d7c0fda0f8e4ff7a84d83bc684c208028430058f0217c0a089dde0ba9040145ff246d439408505481781cd10e6c8e6e420b238d80e3c0e3f022b02c380e74072a03b301d300b3c8b3f423601265174c0cff467f22bb80c3a144208028bfe4340a83ed134e04d503d0a3d3c40128505466f0399d0e688736438c838d80e3c0ecf039d01d981a4e91df02ae81a011a6c143a126c85fe4340a83690aa00aa6077781e401f7c07c24ff7a22dc41d086210607218440c2406564992a08d8200a837908600b1e042f814111cce8719075301d58e9641005236a20b548179e178200a24d917fc86815035a82e115f40afb057f03bd81e4e059e43a4a3a590e988719038e038fc1cae0756076781c900e8c0e6e0b2902e9d23be0504466f0349d0aba0579451782b39005482cd3ffa099e201505054b87850d8200a24d9415884760477023bc3bc66e7a3ae620a93fdf071c0e6b040142ff21a05116e20725041a1038137c05054733a1cd90e32071e076781d9823be0680465f882350d4c0706032b21844181c86210e502199819bc349e1af40d870373037781c3e18bd44a721a253d4a04b63bb30936503e819590e0c86a606bd2077849b219100d128e2646ab835fc129c8966025921005118c70be08029fff0905814150a0889be021804168200a17f917fc8f8703b901e28385c204c502807ffc0a0a850442180105909c42055435301c180cac861106072188500942ff91c3e0689434a0760c88d419c00802a035046384168200a80950ce00cde1019a1a980e0c0656432201a251c4c8d5706bf8253912cc2035020b213c40a088e67438c839bc141e44de0802840e35f90681470f81a25349206940c5ea349d112c0ecf43b521c641c7e0e4603971abe8fff8482c0a0aa0180a090646032b21c190d4c0d7a070f8253934920452317b040145ff213c809e2041642710307d0eb89d83438c81a901d8e33fe0ed48e3f0e5d1ff10965040145ff2269c09a80f4f07af81ec40f680a06454b0399d3a721cda0e489d63438e013c8b5bc2ff90d02865c0db9a33f909e20766481805048b29022bc236c10010bfc9cce45d787f5d0d4c06a506bd0387c0d1285ea02fe269240be018bd44a7212d808a01ddc0206a3039084c06210e581ca082ff21c000e0c06564320818440c880c0e4344a1884188e07104f0aa353c17bc05f005f70377c3c2c8bfe4340a32983b6489bf0282a399d0e6c8e6e438c81c781c7e0e7703b083b3c0ecc074c0ed487ea50d1c06520e4522c7809e2059e428e230f8a4e4477c0d0086663b2305b638310d7a06c381b981bbc0e1f0fcc01a250bd405fc4d24817c0317a889e129d0bdf0c5421178d39c10010bfc864d064b8329c3ee48def437c21be90d4c0d4f035501a941af40d8706fb8387c1bae0714035b01c20181c86894c49a17a8089a1845044f0743d081a846a44a7261f00ad2084f130d05fe4faf83039184c06120f8121a980d680dd60383075310bd40bd60d3aa1a2508bc04694c2e01134c45c37dd0df88dfa43530353c0d5206c406e70377c0d7c07110eda07504ea347b610c9a0c97065387c841eec87f403f0054892ca40df746fd21a980d520def071381af80e220689434a017a0f9d415c523be055e0af305fc45fda2f780be00baf04a7225980ab01d1c434d22b38197e1ea8438c839181d8e046d43402115823be9dc143b4212301c6c0730131d1f1246fba37e90d4c06a906eb037bc1c4e07110344a17a80bf8997245fda68e0c3e417f92a440c0e47bd01ee0184c06120b2907bf83e0486a606eb01c18179e7532183e91df3ac90e1f0cb801a250bd466960d028def437c21be90d4c0d4f03550387c1bae0714038401a253126869402f5022583a1e846d4553839190e4a8719038f03b3c1d1c74be1bee86fc46fd21a981a9e06a9038301b101b9c0ddf035f01c443d4a195a126c85fe428887a651bee86fc46fd21a981a9e06a906f7838180e0c0d670362037381bbe06be037501c440cac86110f4e22ebc3d4a0f7643fa01f800b420c8e4eeb031982ca4069402fe22f780be0094e44b3012c9159c1ea742130770508ac046d472321c643890787608c0058a16ed040042ff219100d128bdf0c54217f133f08c473b591def45fd22f7ce67454881ef407b807bb259480bb8040142ff278fd0d4c0d6606bd0361c0dcc0dde070f81c583cd086fa4d49a1aa817be0708032b2184431368c0e4310831180d4284c002b0011811edc84260f38011b508ac0416471ba4f949f0c2ff91c8c8724438c81c700eb80ecf03b2943c849b27951097a05f00259217f13a8c88af02f50130008da8689472321c910d428719038e019a41d9e0765240b093642ff269cd129c8bde05ef8259817ac06894259269240ab00ace0c5ea7770112c0c0e4236a18841c8c87193c3b0401449b217f91bde07000383019590c220644060721884188e1e1545ef02f7c0be0068947132355c1afe094e44b3012c9159c1e1d438c839181c9e0ec70236a711008ac0416424604998200a1c601cbe098e424606f4508ac105a3830748e0bf89a7345fd2756d169c04c002dca69741bbe9d050d1305fe426402b5c0adc15c446bd235ed0d7c8d7f43530353c0d520d5703830389c1c5c0dfa0713054881eec9c7f432203218194e0689460722f7cc7ac2e38b5b437bc3bac2fee2fce17db2dd3040145ff24158167e8b3e460fa1618163e105a09e4067002c701411174e8e67438c875682ff218440c240656434d27508707417f91c0c0706032b21844ecf419c060fc163860fc2ff90d028ecf076b0349d23be0cde06a3233fd0ca00764460fa38d8138e426a08029d9b4e1684168dc60e9782f485fc84b385d18693a477c0cdc33fe08028bfe458f818b8906411783084253a17fc8c1f4e50275983ae42ddd0b7288570b1507191d9f0cbf0d0109364340a1544154c07b84ebc073e109e205044c1d8519871b0e9f86978c8e8a9125000be4c10050d02871803ab03b3c082c8d27458f0123019bc2eba17fc868145fda2ebc3b060c1f44df814151cce8736438c81c781d9e07663af7068143ae21d790e32071c076381da4ebdc1ca490dc477c1a4e8cde19ff07244eb1a72dd0e3804f42d6f0bfe472ba1cb53a2c8719038e0399c0ebc05054282226fc8694395d3a2c87190278915e83380cff85ff239190e488719038e01d700e6a1d2a183f05fe432b269cd0c220b4e060726139188c0ddf43782353c0d54071007178614c344c17f93936065645aba325c184c303a0bf885ea0344a1934c544353c38a41ad01bac0def0234a227830dc8c970653987c838c81c781d9e0766240b0b8f0ba305cc09710cbf0cfd0bfa45ef817c0e914349d23be0acf0af305c80ba91d1f1c9f09bf0a0b042d130d0e86438c838d80e8a076823cb184e195d07064e8221a98c1641c643a1425390be02fea126c87f403f004b28b2912a785c704718b2910ce8200a395d0e5a8719038e0399c1c6e6d9a0bfc86420e3c0caf8383274110d4c05ea070f86898ae20bfa86431cf986a78710838321c210d4c06aa06bd01be82b882fee0af01652467da6c5072bc18d0657c100517fc86814653072fd0cb8065d068f81a40182e068d0e3187154082c8505438c21c691c6e8719071b01c701d8e073c03b101cb419f6965202ba011b508e0850c0e6b22d9c0ca428de0b8c3fda0ae015c44e680cae8246853a835306ba89928d7a89108bfa8d4982fe917f685f034eb05fe42b8057110cac8cae435f218440d520dfa181d0fe642e305be8200a71611cce8719038c0105908ac099e08db0401472321c910e32071c038c01cd4db34100517fc8c0f04df840bc0a0a8416439aa1cd9392e8456038e01c780c3a072403b31aa385ff246d4183e850548ae875c86f781c180bf885b50cad04014733a1cd10e6a8719071b01c700e30073a03920105908ac09be369b1c874353037dce3bc37bc0e00070602fe216d4195c99d10e398c6f82ff219590c9a0c970344a69d4181c86120d3505fe432083218181c862136af06cd06d30387c0a0c068943270a2782ff237bd0df086a606a7837dc1bae0c0e464305ae849b21a0508ac09be0282a1cd138aa8e3602a802a980e7414360a0a8504427911b58200a399d0e6a8719038e01c601cae072436ef10bb46fba1a981bde5cfa0af033fe1cae165238810510430e8680871ba38f90e380e3f384f0bfe4607816380ce01c37438c83a980eac05c8174f0e46074781d2408da859e422b0b0f871b0eae8a6b86f8820b21c611c6e8e3e438c81c701c7e0ec703b483af8e10c42ed176e0df749108bfb85ff21a05241691df0338033780d008c1f43330d27820021005126c85fe45ff21a0535260bfb4d24a2ebc1c3e87104388a1c491c4c86a606a781aa40d540d57035a01b001bac0de7038301c281ace0da7036d01aa00de40dfa06cf035fc0cac8b8f085d85488129c86410308819180c8809660607214180c420624062306a5434008426021506d2d09aa0aa602248190037520f7a03c481ee81efc07b5454b86ee437a28719072303b1c37626eee126c868146530395c1cbe0732073b81d841d9e04b24b290477c159c046d44c721c91091a071c04f701d940a3893ef19ff0e46039c9b4d8200a225808ac1a03420b26808241686721edd0bfe4286011b50af01652434021cb5187e470208028936454b06e2d082804760477023bc12bc078a43cf06e6d0e320e4f09310bfe4340a1d580eb80ecf02eaa307d23be0cde04df8349d0a0a8666039b21a010e3c1d9a08028bfe4dba22be815f607ed07c3a16790e928e9643a621c640e380e3f072b81c901cdc16520282a1430236c10592ca4045608db1b654200a2ff90d02865c032e81f2519fc8ec743b321c640e3c0718039b0573420b4100517fc9b570507a39bd0e708719038e0399c1c6e075e0282a105909c4307e080291b50282a40bc20340734420b238d808ac073a0288215d8236c2ff90d029ad8463f06ba9152c1b360d948100517fc9b1b420901dc90f08099e0805239192034871904df81d7060fc100517fc8681465302be815f60afe02cf21d250e32075603b084fbc5d3c1005126c86814653011d811dc08ef04cf012691c9e871903ab01d8427de175608028bfe4d88a269c09a80f4f07af9b13838c8ec78282a457489bc10050d028ca60d7e26c0508ac0416438c21c690e320e36073381d880a0a8652434691b585ff21a0535f2865c08da971187c701f080f926a720802868146530644d0e320718072b81d84082c865244df01a340d1c0d1e080d1abe83dc03de80ee2078907bf03cfc152e099e09bd03db934041a03444b011b51c8c87190399027b889bc6a6c357a07b807bd01dc40f1207ba07bf03cfc0f6a8a970200a6acc1edc85640339028dd24160e77439e210590e320e36022b039180e58165208db0a960d5b063043566078d03d201dd0d5a4630435661f5a35429a020d01a22580b54096702e8a32fc0cca853d029b21578146e8e77438c839181d8e046d42bc06808c6081f500fb218c107db826788fcc2ff90c1a060e03c083cd8351a3dee0800845d34f30def437d21a980d540e1f038418648200267d034be845d022f069cd17be05b60d3a869251c3e8711471321a980d520d57035a037580d500d7f0206a61140b58841a11ad05ea05eb17df82ff217f117ac094e46bd235ed0d7c86a606a781aa40e00070606ef837e80cac90bb030882d3818de8c470b731a3605e79a4982ff2695d188e1a5042dca61f46bdc17f9181c8c6f437e219d01a9e0e2e0d4305fe46238311833f086a1437821aa8717c17f117f68bdf02f8016d80d128644032b21c191c1c86a606a7835e81bae071404a722d5d0ab00b960d3504004200a17f91c3e87104388a1c491c4c86a606a781aa40d540d570360037580e0c0d6706d381b681bbe06a806fd036781afe0656430881918181c8f8f428302a580c480c470623067e00bf88bfb42f8016d8129c9a004213010a8318207da4d010680d112c19b7020b226f8b88c51e02d6415b00ad214da0800840d423021140144e85ac42b48107825c42f58169c094e426085b98200210050bfc8c9703268329c0b700b6e02fe217a817ac0689470fa1c451c4c86a603548355c1bac06a806fd035fc181c894e4613022f8152c05ad4206a2258105c045107c7a66dc307c105a0bfc8632031a030391bee86fc46fd21a981a9e06a906f781c181bbe07110ce021934194e665a0cac86440344a2f7c0bf88b4e05fd216482dcc16842dcc1c610e348719071b01ce40e780a1f42b90a3782f4068985c718298c4d86568cb1a325c0c9a0ca70ccb06624179e05fc42f8016d40b5c8dd646eba1bb50d4c0d4f0355035e81c3e0701038a86148344c17f90c680c0e46fba37e90d4c06a906eb01c440d1285ea05fda2c98cb9465e91bee8dfa435301aa41bac0700071381c440d1285ea02fe22fed30f884b6309505fe4607230980c241970435303758179e05fc42da8b5786bd0387c0d1285ea02fe217c00b6a094e45aba12d80dda869a4355071582ff26441112c186e4c31212d808a4096604b70114017be0f8f45fda2ebc328e06894322019590e0c8e0e43530353c1bee0714034d21848181c863232790e1f438821c450d4c0d4f035481c181bbe0dfa032b216a0c2741001126c85fe4322019590e0c8e0e4707a1a981a9e06a9035281ab40db20df7038a01ac00e04040d485d81a69197e0612054b031bd0c480c470623063040fb498c54443a213c14fc053642af0644d0e320e57073b852cc25941ce41d8e14b8143f05fe4c5ea1a980d580d5e036001c180cac86110322063d00d128bdf02fe22f58169c0b7746efa1bc11a9e06aa06bd81bf01c5e094e460722b18188c1a86080085fe438821c451c4c8d4f03548355c0d5c06da06ef81aa01bf40d7f0c2723039169c05a5031901890188e0c46054b017f117f685f005d782539318207da4c66a6348110e8402110d091f0248029f80a6c8569097104004c6281035133c1192047b81415135c20fe084c085e424082678b13413c00ac805044c1d851a86bd0361c0dcc0dde06fb8387c3136065647072353c0d820dd70c5401a250bd405fc45fda2d790be0094e42ac14788200217f917be0bfa42fe216f10b240bd6062382539158c09864216858a82ff218440c880c0e4344a311c17be16f210dc10360bfc8c9703268329c181c86894613017a85af410011abc06b406eb011a9088484290c3e017f10bd40b4f0344a16e90e208d4f1bbf05fe42f8016d4129c86be46bfa1aa41aae0dfa0713030390d128c2602f50b578c3122f7c0be0094e46bd235fd0d4c0d570383038980cac86440d1305fc45ab02d3c0cac8b774c130706870fa1c450d4c06a9035a01aa02f1411aa155e285a129c8ac60d43094e4c160156030942fee307417fa0bd2253a0c8406620d3505fe465381a690cec061218df0400422e81178b4dc19340b70068945eb85fc8278828d90a08915d1cef0b76432b2311c0c22303a0bfc8cae4657a325c0c9a5f3e126c84cd025c849a85fda12d424a435e81c3e1653129d17da454b81774c1241a986ef44d5024cc2678115c04580c0da1c641c9e0499483581224a2b41005126c8718072b81059096488c60487812650e52871c039204708200a24d90e928e97438c81c780e300e5703950444c20b45f250d4a86a846ab21a980d520d57038301c440dfc56e208028586021002cfd09348e97438f072a82ed17e5835301aa80df405da0b4585fb05fdc5c604a7417a02f982fea0aaa12e20e9290bc082d05da2f0f047a0971168b05fda2fe90bd005f005ef825390d128d7f46ab8e26894904008bb985d75152e5f36105e1036126c896602f4812c917f6898705d78499860721908344c5eb8be1c35e81c3e1685129d0400421b021d8206c3a7d1c6c1d2a2224105a080288cf04cf011c51c8e9633471b01098081c073a074f81d680b64968905e703e3d2e809666037ca22190d521ac2080085f602ed05e1c2f1c8def4353035e82f2604714723a58cd1c6c0426039d03a7c0eb4040d42d925a2408780bce02f723e3d1ef689660b6b894e8b5e859490b648e57438c8e9e8b2f25de51d3c91252ca50400421d010d4206c1a950d5086a60354837bc0d7c07110b4582fed17f49686129d0997026684b2869f85718b2f23a7d1c6c0e4708e305e8069f068984c7857111af486be46bfa1a980d520d570383037e81c4c04714723a38d80e740e9f03ad05a241f1e95b8431802a5cb5b41005126c85f60b56016c50b64858605e705c7c2e7e853c0ba0237bd0d4c0d7a04a7225980bdc875943ad21c641c6c0718072b8391c082c84b24b5e8231823745cf05fdc2a5cb9ec17645fdc5ce4b5b42ebc2e6287192e670b360b98a1c642e6696e9031e8f7b82fe22f78b94424d90bec0e4f2e59094e423d049483ac817b9099a097609350401438c03a980eac041642e402458163c17521c6c1ca2097a16e507c7a2a5c2dfa970b0b890f7b82002176809288927447b01208206c18f4b5b428790a0a873a471b0734859f25af82df424d92dd2854003e8a1568143e8739439d21c641c6c0e570394012c9099a5a9608028bfb42fe22ebc17bc05f00b62a1fe50b320b7a43a8a1d491c6c071c038d03a9c1d5e041642e4024582ea437bd0d4c0df70a9116988b5e85b752ca207f942f8017f12ccc0a961ef716d707bda59980bf885f00b2887f98b28811c50ff287244b19a17c00e3805fc439a837bd0df486a60355037dc1c3e07080adc218c085ec17f117bc05f003fca2c5c16f48b3e4a49875082fb013382ca485ee472ba1c643acc1cd428242ef8133c10802c530def437d21a980d540df7070f81c20adc43a791d3e8719071b0395c1c8e165208e3054003e8a2ef811fc126a130e12660802850542822138013cc105a129c8897081b05e9097105fe437ca1be90d5206aa06cb81c2013fc89ff4657a32b9189c0616181d05da02f48bfb82fb016c9298217ba0bd005f10d130d6e2cf3040046fba37e90dfc86a603548355c0d6806be06ab011a911ac844c022714d68200217f90d4a0df7070f856e11c1e86a906cb827fd13fc84d8026c8103513ac303a1bde86fa435301aa81bee0e1f038405488adc416c9179c05da17f705c002e0817080ff296510feb04164232016342df42f5c344c591449b424d92c86846402c6816f90ea08751438c838d81c8c072c081321330099c12ca080289364b1984099099804ce0a2b012c91cae872d438c81c701d3c0e3702d8a161820b410051c8c8e47438c838d80e300e9f020b21618115c16c608029066084a84168200a12651c9e87284394a1ca91cac8719071b01c700e3c0e3f038c0395c1cbe0732073b81cf80e840ea603ab01c801cbc0731039d01d041d3e075a076301c900e6c0e97076701059105c15d10afea17000b8407f542c30b3f8200a24d90bec15aa423c023fc0840047e04230211c2ba807d14259217b816cc0f8f425e81fd50aa8064605e785774195e95e30a91014147bdc37dd1bf486a6035481b000d7c575e0e0c8e0e43530353c1af406c10ae20253908a412e20802842004230a1e828f028f81f1e8f7b44df050582ff219300c9c0c0e4344a37e90d521c460a24283a099004c9129d0d7a435f235fd0d4c06a906ab81c181bf40e262b710a0e22b905fe4657a32b9190e0645060723258344c383d0d52365e0d4c06ca13ff055404d78565c2b8c1005126c94c0029101f692a4007d1429e8563d084804220a4d8141413dc0a36428d215c8098a04bc096506e146e321a980d520df706cb854884fdc532c707c1679167e85c0058b81fe5171c07f54ac121478147c0f8f47bda26f8973c55a5099004c902b7025391af486be46bf21a980d5206aa06cf81c181bf40d9e0888a54881ef6850544df026b81f1e864602888283850b41001126c953d0aa201095135c046d445b85515137c0f8f42aa019180a2204650259225982a9c86a60352835e81b0e040d44a722afc0be00484130d0d9f0370828590ae28a0e455f83679129c86aa1afd09ee0a350936422a8235c0964898e42e9019a067f410050abc05720a97a10840a0a100f47bda1550135e14e342b8a548923381b86084a846d450f81391145e14120bf885f0129d045408d306a606a781b340da00a0e0a1505fe463313cd8200a24d9148c15104211010840b3c8b3f429622bb80ae4097702592235c131c85d219ff040042ff2536c167e842542e0026b809c009c607bda3e3d147c053e05c7017180fea87f943230538d18cc0635031b03039280c140c06fba1bf11bf686fe43530353c0d540d57036501c180e1806d606ab027e90cac8a3f0206a213c0c9a0cd60a6b04004a2e84161081a8e0f427481aa41b2e27ee126c949b02e405330a63c353c6ebc253908b810360ce4175a162e07f94a67017f117bc532a1bde921f0df50ab6097906a90e1d06720bab06aa0df506a90df310954236a12c90b30529213f6842813ff055c143f09364a5b812c9294605210339033fd0ae814ea15dc1a020aca14b20290819c829d4119451bc1005126c94a3025921594295484220a4a8b3f8a4ca1720212a8598049b211b5098c17520bec0ab6022a812f129360b3f45c705ed82ba068082fb016182f6c10950ce4053a42950cfe846b8a37859fa1c643a4c1005126c8bfe4340a19700cba0cbe07d323edd290c049949ee049a8200a393d0e508e56438c838d81c7e071803a083b38082c867e447f82bb829742e5c25c44774837438f91c7e0ebe20dd08fe096504a602a681538153c0a9f03ba83bb80f1c0f1f03d283d380fb807dd03f201f981f9c049e034304f30287a9453276506a546ab21a981aae0706037f1111838c94548200a408049b41d708374231c2896859a048b0126508688e4f438c87228200a2ff920d68470438c81c910eb8071c060fa1ca41d2c0c37024ca21982ce450d4a174307d0d0291df0340233fd0ccc0cdf1a4f11324727a1c640e4408c7048b02c7821a4100517fc919208bd01410183e8f6f4308028f827dc13fe020b220b8212a85c005c7017181f7e87e149bd03e9d280c140c05332299d09020669024ca393d1cac8719071f83b3c1d9c48160bfc86da49922353c18cc06fc181d040042ff213a809d20c0e4206a1bf91aae355a0e308e37438c81c701c9e0749076381da409328bfe4905a477c0d008c3e05d3059e835106528200a14f80a800fa747cb24f8c082c8e3749eca1c700ed2477e11fe137909350bfe471f24f641c7e0ebe183f0488047f023fc80f41a050e308e374905a1c640e380cdf076381da41a4e86660d01112509650635181d04e609d884ec817fc922208bd03dbd183e8a3e09ce214f80a800fa747cb24edd1c9e8e56438c838fc1d9e0ece274b0401424ca126914de08ff2419117a20dd040145ff210c809328e4f472b21c641c7e075c076783b38183e922207b7a28f82738854007cb241b823be0ccf0d01040142ff22ff926ca86300633018d40c6c0c0e437e2353c0db4070c05df04d9826f684320433812651c9e872a472b21c640e3c0e3f03ae03b3c1d2e0ece060fa477c0b3c8c3e0d01136c4970a393d1cac8719071f83b3c1d9c11df03390cff849b2126509348488023f04b287d3a27b914cc8732424091fe87278499827b11c9894e04d351c8c8724438c81c700e300e5703948177408028936424ca126908640416423f01224259417f90c8c105848ae21c1909b2467608008401449b22ff921961283095084ad813fc89fb420c826b8263c8c0f062f84cbc08e084714909a1c611c6e8719038e03a3c0e92072d02cea1088161e84582167040045c7017181f7e87e14939a213c26480a66027b0fa783530706836ca1b690d4c0d4f038301bf0888c100108028bfe496222e380b8c0fbf43f0a49cd109c0429096f81f050bba117a060fa4bf8082c8718438d238dd0e320e36038e0393c1d8e0e6603b48126513dc91df05378cff849b22ff908ac0b0e0236a119425ce0499424d211f809648e57439721c641c7e07490763848ad0ed4059e430e8477c174c33ee1c9e8728438c838d81cae07202171091702ee849982ff2416124c289af026c81c191c1c870843530353c0d540dde0378837dc1ade06f406e38303911f60571464b816f116ec85f905f781698171e2e7a126c84704238a484d112c0e37438e01cb408ca04b2422c022bc1f7e92610f8305fe43652365d0d4c06a906fb8383c195c8caf495283039190c0c8707dfa1f05171c045908e30c9703f0a1718119c11c217fc862c094604a410c38307e080084ca02b8a1b851b8c86a6035481a941b2e09fe4437810f0206c2ff925180c1f430d1287875f245e91c7e0b37071f121385ff2307d186e0c3624bf04014213010c008e08b8e02e303efd0fc2927304fda1b291b2e86a60354837dc1c1e44460800926a0888a37dd0dfc86a606ab81b281aac498e080087064707a1a980d5206a506cb81035083227fa0c8c11c320b10936492221c610e348e37438c838d80e380e4f03a0039980e5a09ee4922a2cdc08e084714232812c9097204580457825dc1f7e87c1452f1225848b84998200a484d082c8b8e059b83efd24568719072b848dc0f8286460919915c885c21c8522b0871c1ced11c704d783e5911fe049a4212a1ca11c6c1c821c9e0739024d2456011fe07c147cb21918135e45720c7a47ee0d4c37be23d014160d4c06aa06fb81c20888c122424cc138409c00c1f427a041686e3a32bd0d541c22080284704238a10c0082c845608e387c1820b21c611c6e8719038e03b1c0ed211df19ff040145ff247e5183e843203ae244b824cc279813ce47e609e204f20200a2ff923d00bbe0282a45e8183e84e2061f810590e308e37438c81c701d8e076908ef868085df1192821c010f4206c477c2bcc1c210ae286aa1b8f04b2423291378340a1a908ee4406c3af4351c693c2ff9183e91a723af07191c8d093645ff2307d236a875d43af2231c1c6c071c0236a1cf00e5a08af0286113487d3a3358533c2258115c11ad221f0706195f115a142f04e0027091b1860fa1c703af424d91c8c8e47438c838d81cae073a025921570286c100517fc89be04df81059183e8e3e471f8ebe87dfa38390c8c0d4f03680a17860fa39190e321d72126c846d428e222bc159c12ca0804229e0e4811c6179e323a181c86a61bef0d4f1b5f06a543530d5e84d7026f80f82850a450b21918453c449c8b7413c408008bfe48b7045e80a0a89ae0279013c0183e8fa744df813840f828f96428f01429142c853d032301495106c229e204e8401449b21d710ebc8ebe438c81c701c7e0e46072781cb41c7c458a080289364733a1cd50e6c8719038e01c780e300e57039201ca8082c8499424d210808a4c399c28241c64733c2859195e86d046a78e0e822b011b5145c287a0802893643ae21d791d7c8719038e038fc1c8c0e4f0396838f8851411f884ec100517fc8e4f439421ca50e320e36038e01c601cae075c039001c90082c8c1f461b90b8862b0c1f849b2395c1cee04b245670519848b0499835306d9824d21d710e32393e0e3239de08029123020b213c422488e67482421c6472bc18f428244199171c05c607dfa1f8522228706435301b64885413c860fc1d710ebc8719038e0393c0e5a0499448784b2886085fe864b8c0e822b022b80f828fbf428f105885ff21c611c7c8719071f8393c1cce0ebe024ca4344090205054282213c809e010b2460fa3e9d0a7a04e11f2d0bfe448b02c7809328e4f439421ca90e320e36038f01d700e900736074b843440a0a908042cf22e380c402c3e08028e464392240690e32071c038c01d700e520735086881265093485044423010c820b413d060fc2ff90c78063a183f05c5204d10c6195d0706195d05c002e0817080fc290261f7f05fe4597a2cb90b020626181d0cae4657a325c190c303a09e214120e321c620bfc863106338c0e849b21158084a846d423f011942594139809e00a661f4f0401449b2399d0e6a8736438c81c700e3c0718072b81c900e541048024ca1269082c847e022b012c9130e11b61c6c0720084b05e002f085fc86870343c4a7410052114049a4394a1ca90e38071e039203a5c08e28422167f040142100211c08e29070167f09364238a11c108b008c609650401483a812650e52872a438e01c780e480e970238210c459f4100510be0866023822cf90e48871c1d2d0bfe463b018e060fc10051c8c0e4f02382217c24cc1c611c6e8719038e039181c9e072d024ca1269126c84714238212e4130e12ca0b840646195f0b8e02c28b3f8200a2ff920748719038c0395c0eb8041648240141518ee0639183f0401449b21cd50e6c871c038f01c900e540499424d2217c121e046d425c84b28200a393c1cce04994282a14050c72043208178416839521c7839b42ff90e308e3e438c838fc1cce0ebe0282a31dc60fc1005126c84704238a119008cc08ae022c0105909648e37438e072d85ff239190e488719038e01d700e6a05054280a18b00c78307e17fc8681431f019000a1c3e3e08028936444781120236c1f040f8c253a080086a506bd010351fac253a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19029 23124 == neg 13 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 76 ||| neg 87 ||| pos 88 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 13 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 76 ||| neg 87 ||| pos 88 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19029 23124 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 13 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 76 ||| neg 87 ||| pos 88 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124)) (b13 : f 13 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b87 : f 87 = true) (b88 : f 88 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [27, 65, 85, 86, 97, 106, 113, 123, 128, 136, 145, 153, 175, 176, 193, 201, 212, 215, 249] := by
    by_contra hno
    have : (neg 13 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 76 ||| neg 87 ||| pos 88 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b13 b32 b42 b43 b48 b53 b56 b61 b64 b68 b72 b76 b87 b88 b96 b100 b106 b107 b124
