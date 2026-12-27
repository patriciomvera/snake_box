import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 37935634358277))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 40134925950983) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)) (.fork (leaf 114908697059469) (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 29139004465157) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 47832447049751)))) (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279848181778))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 87421443301511) (leaf 100615985504407))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 123317222723171364021371016))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 3959676955) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 6107127819)))))) (.fork (.fork (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 14698143899))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229502117))) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 26940786663461) (leaf 22542605918217)) (.fork (leaf 26940786663433) (.fork (leaf 31338833158153) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)) (.fork (leaf 103915460059277) (.fork (leaf 130304812884133) (leaf 130304812884109)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 131403384971407))) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325255864341))))) (.fork (.fork (.fork (leaf 64325524299813) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 103915996995733))) (.fork (leaf 134702859460787) (.fork (leaf 134702859460773) (leaf 134702859460757)))))) (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 65424767508519) (.fork (leaf 34638307680295) (leaf 65425170161703))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 135802505322675)))) (.fork (.fork (leaf 135801968418967) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 66524816023593)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))))))) (.fork (.fork (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217)))))) (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 125908377215173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341)))) (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 1646665) (.fork (leaf 48933166964745) (leaf 57730333745221)))))) (.fork (.fork (.fork (.fork (leaf 48933166948361) (leaf 48933703852041)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59929625469003)))) (.fork (.fork (leaf 51132458688525) (.fork (leaf 59929625468997) (leaf 51132458639373))) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 52232238784583))) (.fork (leaf 61029271347279) (.fork (leaf 52232104534087) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 61029271330891) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412361))) (.fork (leaf 53331750395977) (.fork (leaf 132505178579145) (leaf 114912724066449)))))) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020455122562727954) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 134704470319301) (leaf 134704470319253))) (.fork (leaf 134704738771093) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426915254295)))) (.fork (.fork (leaf 65427317907527) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 118211661586583))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804116164759) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153)))) (.fork (.fork (leaf 70925010280529) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 64328745918563) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65427989127267))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 65427854876743)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 141303419363561)))) (.fork (.fork (leaf 132507192074449) (leaf 141303419347177)) (.fork (leaf 132507057856721) (.fork (leaf 141303419314385) (leaf 132506789224625))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582258228) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 66528440393785) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)))) (.fork (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833451)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255266907))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16980599003) (.fork (leaf 17114816747) (leaf 17114816731)))) (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 141304224768221)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889394241)) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 4227341)) (.fork (leaf 4292877) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4276503) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 4210995)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4292927) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4292939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))) (.fork (leaf 4243795) (.fork (leaf 4276563) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4342113) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4227437) (.fork (leaf 4292973) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))) (.fork (leaf 4440477) (.fork (leaf 4538781) (leaf 4407711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4506021) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4440499)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4555191) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (leaf 4489661)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4506061) (leaf 4489681)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4522453)))) (.fork (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4538839) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4555249) (.fork (leaf 4407799) (leaf 4424185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13690830859)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11677319187)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 112160387203096) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 11543207980))) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 11543470124))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 12080341044)))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 876635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37850546188)))))) (.fork (.fork (.fork (.fork (leaf 38387613732) (leaf 38924746820)) (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39327498320)))) (.fork (.fork (leaf 39461732434) (.fork (leaf 5046837) (leaf 5128809))) (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374525))))) (.fork (.fork (.fork (leaf 5374599) (leaf 5456529)) (.fork (leaf 5538459) (.fork (leaf 5620389) (leaf 46847615557)))) (.fork (.fork (leaf 47653020231) (.fork (leaf 48458424905) (leaf 49263829579))) (.fork (leaf 6021709) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffda1a685880200228fd0a4085aa47ff1434da318555e440b812501254092b072f81cc40e9c0e9f077f81e000f0c0f0e03c481e280f188f1b03c701018ab0c8528050381de1138c1a4b98f905206869b55dc0ef08bbe2abd8271c147e8fff6869a198a77b428fd0a5412da4c3584bc851fa14811ffed0d34331027189dec8a3f47ffb434da318091e096d21da919de86784334019a88a888ceb0354835380b3805460573120d8200214810b548ffe2869b4630aa528a6b029b039e80e7c075a075b83c1c0f7c0f7f03e703e780fa207d203ea23eac0fac04040407154fc1e5489c60d259323126b27d5e147e8fff6869a281c177c0adb051fa3ffda1a6866202a921a711a76869e4667019a819ae0cee035f01ab81af612da983d0469451fa148118de8ffe07ffb434d0cc454484238014100a0a0a0e050781ce81cee0eae03ac01e041f0c07c407c503e390f9007c902360236818ec054e2a5ea25bc140e0bbe076f2249c138e515f42950692ca99cd4ee5895219990cd88cce066d01a701aee0d660319353cd14ee055242a3526882d53434da31805b44310c5448200228fd1ffed0d3433107314a9b654e3025f27964391e7242147e8fff6869a19881a1e9a8c466d034f8cfa428fd0b548fff6869a198831be869e469f2335c19b40d7b068786e64633546300f828570090408f31a4cc0f3b5d02a19a80ce4068c06b7152fd0874885f379705aa47ff314f829023c9d138c0ede451fa3ffda1a6866228c61457d091c052802951305c9fc407c16a4e216700a8c54576a4da33380bb40ce60340034581a4c069c06ad01ae01aee0aaa6a338b4ba8c645448200228fd1ffed0d34331146300b3805462a2ba333819cc0680068b034980d380d5a035c035dc1696d474055522a993f948ab6029e02aec157406b046b32263c0cd00cda079da35280cd8316a02b52103108823d2aa1a6d4674fe521ac10d648668066b833ac0d520d4f0573015f9a8922bee08008a3f42d523ffda1a6866202a9231990b880419055d82ae8185e88a604c7824f8275428fd1ffed0d343311463019d40d4b03540357c15cc1fca02bf22bed94368c46972f0a3f47ff1434da85207ec07ed03a381d1e0764076503c681f1e0fc607e383f3c0fd00eeb6a1a214a0140f489e147e8fff6869a1988a3185263496d219e919b406c122ddc544851fa14810b548c6f47ffb434d18b6066228c61443ca7ea85b005ed02f6c0bdc0bde05ef831ec0e880e8b03b083b181e2c0f8b03f4816b00c744bf402a703edd0ee889c7260b815c0124e1e6103cc2482098100a0705df08f31a4cc07a169fca333819dc12da98830a3f47ffb434d0cc5303a0b548c6f69d8a183018f4074803a503b2c1d9c0f1e03e501fa816b40b5e02a701dd9147e852047ffb434d0cc453bb0d05a6a301aee86bc46bda33380cd00cd70333033b81a6e069e096d148b41f7689c7051fa1481a1a6d18c29dea25bc177c312a0493815c024101a4b11e622aada4cc0a7b47a3a26ece47d4630982e3cda147e85206869b4630140e0501050303cd90f78cb2c1ecf0469451fa148118ded0d368c614d81163e059002c881d041d0c075e075f83c3c1f0e07e003f2015381dccd396450381404140c0f2e43dcb2cb07afc1481138e0a3f429023ffda1a6866228c614dd512de537a291682d390fb48d5a4357215c0199c066a0493848200ccc0d5f0343035e84798b12a29335112851fa3ffda1a6866202954fdf851fa3ffda1a6866228c603cb9982e4fe103ed22d2d1ab486ae4667019a80ccc06a406af834ec3f94192a670ec544a99594d541dbe0eee077501cb81d340ed628fc948b4259148a2147e85206869b4cbd1cec0eaf03ac81e080f8c0f9629a3214a0140e079444e34fd7851fa14811ffed0d3433114630a4c6852a096d233b90cf089c70667019a80d000684034e019a40d6250a422b481e519c901edaa64e874903b3147e690cc11a911de0e96072f21005147e852047ffb434d18b606622980a14a0140e4fd8298b2209808620e5b0733a271a7eed4630a6165310472d03a289f7239fea3185219444b01d88a2461d4608028b564497024bc09300499039803a780ea00f17a4250a3f47ffb498d091c091f0293014a8a5ec8730039903a7a8fcd4bc8a5ba8896072d51f98200a11a9a31804310435021ac1cb6074616bb14b8d0ae01f9317f1a800475d8399e147e8fff6869a316c0cc4492e0e8104004234a14811ffed18c2948147e510cc0434074501008080a054e04e394a6ca4d0d2ca07333305e955c25bc147e8fff6869a316c0cc4518c2956215680ae01f9a26be248203496059c02a314a4d9fa64ea043522352918cc8cce0334034d81aac0d5a096a235f8405029ee1ffe8e7f42b7149d4147e8fff6869a1988a52686a446a5233380cd006c2035301ac01afd178aa1a6d18c0fe52692c0d60866806a5115111ffe859c02a3056a8200211a50a40d0d368c6011301136076204e394a01982e0eba6934349e5a4f0bcc73f9550d343a8a2ef8a4f68570a4cf0eba6934349d41ffe859c02a3057e851fa3ffda1a68662035421aa5199c066806bb81b080d600d7e22fe8632858b51caa8c63ef6a869a316ca3193a5a147e852047ff03ffda1a6866228aa9495108620e5a073b01d081d140e8e44e3cf3287ff14898a49a873203c101e20a4323c6a1ffc5241074783b281f1e0fc703f4028fd1ffed0d343311463278ec18e1a21e523c432401d1a8add47f8a45a523703ca1481c3cb411a9147e852047ffb434d18b6066204e3148a511df3f76147e8fff6869a198a73953f5e8afd48143b94c3d68afc28fd0c708ffe07ffb434d0cc406450323032381d2c0ecf07ed24b22799428fd0a408fff6869a1988244409c79eaf052047ffb434d0b10520b44e30f5fc3bcc28fd1ffed0d343314f3282902271c147e8fff6869a316c0cc4058802b84fd5851fa3ffda1a6866202c44ea88200a11a9147e85204247014a00a5412da4677219e10cf48cce0335033680d000684034e019a40d6206c128e7a1050089c089e076383b3c1d3689c72852028fd1ffed0d34331146300ea488cb46d7a36381c4c1fb426de124c075dc2d59a3728b7602de14724775546328e0c28fd1ffed0d34331146300b1045bb058b0e2cc7a9840a9131e85fb85be4180d0a3e453785ab34630a3588b7b07772b5c09df20a3f47ffb434d0cc4518c230407dea8521434da31830f528d203b5d1dac4c179ad9040145ab34679125c092f27250779a8ca9434d24440a3f47ffb434d0cc4518c230dd18d87ffb434d0ab40588051fa3ffda1a68662056dbfee8200a28fd16ac8ffe07ffb434d0cc40a6a0537814e00a7405be073d83ad81e0c0f7e07cf83e981f4e0faa47d703ebca2d085281d03a1dc519dc8678433d233380cd40cda06bb81ac40d8205889207052044e3828fd1ffed0d3462d819880b104e719f6f0a3f47ffb434d0cc53dde147e852047ffb434d0cc409c79eef04004234a14811ffc0896044d0236c1cb60e9e075783ad81d7c076203b221d9811ae512303a8a271ca1a6d110288c11d201d748bbe0d2583a690a40857004938fbd4241023cc458b028fd1ffed0d3462d819889d2c2c601e4583a991d568754449b0285c3ee8bd684613cd71829023ffda1a689c602c4028fd1ffed0d3433113635982f444e1d348b1a25f3139f515bca8f231383aea1e7e89bb4ce51222a1a70a3f4290218e1163c064903a103a1c1d7c0760078701e201f0c0f9e03e801f840fc40fca07e5943990a50052a096d23b9d19dc867844e3833380cd40684034e019a40d620a3f47ffb434d0cc405881d67915a41e5ece480f75052044e3828fd1ffed0d3462d819880b1050d966d2a15b00adc4fd51f6d0a3f47ffb434d0cc40f2f4503cea887ff1431d08620e5a0398039d80e840e8a074721d240e5cba1e1d2f0ffe285001fb01fb40e8f03b203b280f180f1a07c703e3c0fa80faa07e303f1c1f9e07e807eda3bad163649bb451fa14a00a5412da4677219e1199c066a034001a100d3806690358942851ffebacf45a54feb8b4916ff8290341581f2e0fde07e701f980fdc076807eb03f5c0fb007cc03ec81da40f22074c03c803bbda1168a671ea610248290341c40f3889c6277c228fd1ffe891e052b84b6919dc8cef433c330a4199c0668033503ef955e4069c06ad033ac0d520d4e25d2a2b9a7f6428fd0a408fff44e38249ca0b6891e048f814a00a5412da67ea233b90cf08b4a0667019a80d000684034e019a40d633fae9df20fff47df32a59161d26b60a408ccb280e1413d0f040f17078fcfe3851fa2d590c70b77d4294014a8a07e502545bd03078183e0c8e074b03b3c1ddc8b1b5de70b5645bb82f680ec40ec703c503e280fa407e003f503ba93e7c92da42b6033b90cf08cce033501a000d08069c033481ac49fd6079942f51b988235214810c70cfe34284014240eb207c017f78edf851fa14811ffe8b1e074383af80ec00f0e03c403e181f3c07d003f081f881f940fcb2498a3b9d3496091e052b814a00a5412da4677233bd0cf089c70667019a00cd40680034201a701ab40ceb0354819a41a9c06b1057313fac1e5e85ea1427a15c01f6cc98545873aff8200216a962543a050dcd8e73c097ca9f512fd12c876034c177b830fff660bb36e8d258ebd07ffc1cc40e7c074a03a0215c27dec156a5eec3ffd15b73f120ab53ed2760011a60b548b5646bba1af1199c066803520357c1a2e4d7b0305217f0174c10ce51e819e887ff01cf00eb2078203e001f189b5a3e3e0802882703a313e643a0414819830399a0f800f9b42b8010019f5c8817039883a7c1e1d3bda080085aa67ce229a814d60536039f03adc9f400fff456d8a2680aa485da9b590a3f450383ca9349733c29f328e7e03e84f77851fb3e31140e4f9067c8a3a1c0ec01a4b9ac91a4b9c870e6703a90699d1e5f387a08d4863867bca16480b280e8703b0028fd0a40cf7a0797a3b9d124e4f7c03d0226ee722c21f83470a7aa9d443ffe9d504e639eaf0a3f47ff13d5d0eb00eff03c083df81f140f8e43e492e6118b64f5a27ada1568982e4d7c65fb03c9d140e1a4b051fa148134c489bb079da3b79124f3a6697481f060ad80570257687c185ab23ff89e888b7605bb816f01d14078a03f42f6c518b64f4842b6015c095da1f729e8c492e0fb90fff42ad4e648200a3ff89e6484140415039681d3e0eca476793cd09e6a8c5b279b2692e719d2e9075dcddf43b4c15b00ae136f608008ffe2792210200e600e7b074733ca10ad805709add4f2625d20e7f82903304039743ff89e280fda03c603c681f544f15678d03ff88a883bae1ffe8adb14ac8a2684dbd3afe1ffd29de16accef625c613c389e1885be95030b5645bdbd699ead0ddf49df0079c429023ffd0a9c474807df215c09af88eef4493848209d2c07a45bcbac4a915b69b7a0ae0fbda9b4acc1755e5040042d52316c9da484940495024ac092c0f0603c70201c080c0b5f07ffa2b6c7d5e314703b5315111ffe859c1411b18380b50866a06ad219d00cec0686034a01a580d540cce0352035bc0d7d2cde9cf44e560200a28fd0a408b566753a29bc0a70053a07d793ab1140c050103b8a1eb91ede89270457cebda668a7f2a737c18e17a980b160a928b181919a38b32479a36bd7874aa4306c70b4540c94a7ff03950315ccdd414810ee289270d25cddca7410fff87ffb3a759d424ba403ef02b6e6d2d3a7e60bd3a043194148198203bba1ffece7c42ad13a1a73242fd89d2c8c0753d7087e0d2b02d5917ec4e8e430521504174c67a210fc044a436a236a91b1c06c803830383e605428fd1ffe8f37450382b6e6c2435dd199c0d4b03541baba3114af0a7390c7ac3cb415b00ae04aed26f701f781f364da518c7079687ffa15680add2bb60800ce6b42a30212e70c43ffd15b6314702ce0151850468ae69c2d0adb9c870401423523ff8104c08270435021ac11de047803a303a3d1d2c4e3b1ccf040145ab23ff8125c092f024c012641e2e0f1a478f937bd1dac8b162319897f829022c58124f1c5a147e8a077de704014235338dd10d4086b03a30b5d89c749f9362ad0a3f4733a281e6c2538cd1d8e2d79270b8eea8200a11a9147e852067082281c140c0501270a33879089c089e03a923aa90eac89c60fe7236bd95ec8d8e07131fb4987ace17820023ffd0b380546263e8de202a953040290419a80d5415fa0a408e9b0cd32271a6784100508d4cdf642270227808a00410074da148116ac89c726f6a1768983a0632430f02c58119c8daf46c701c001c340e260583a42000ba82a6e0a4089c726d289b780a40b14426080ed79eac0779a57687858200a2d599ba68a6a0537814e00a740e7e075b01d701e0c07c007cf81f400ee2852044938a5647d5e1fca0633218481ffe8b162481b233647bc100508d4cdc84435021ac11de047826b4215c040b09f93371704014235336cd089c089e023b023b81d3e0eb7074db36f095da3aee0ae01fcf46d7a1b651b1c06ca07130391c1c7461429b588eaf03c003dfc1f0e4d8426b20794a6d222c781d7c0f0e07cf136949b083cbe12df33c29b184d9f66d0225be6bf53620795410010b54cd8d26c7224a81256049603a70201c080c0b5f03b5335f00f08beaf13e592d1a2a2535f26c3c25be6c1c1e180f9c4d7c257687daa6be3e09a6bf92bb40f2ccc3462890400664b210289af04aed1d75075a03e74cf0a60a852085f302fd836201cd21ffc0896075783af80ec4076443b34c1787ffa1af1503635ea080084089ad3077003b921dd25ddd2bb473fc1cc40e7c0e8b26a987408235228fd0c708fff6678214200a12050a03c003dfc1f1607ca032212f390cc44d5203e12488a576c3ffd0b10052042b8134ad0d8c8d8f46cba36380d9006cc06d7837281c6e0e36071587ed09a660edf4da22130514ce1a4a05ab23d699a6a07b642580259e697515a4983b3092147e8a06028083d698b841eda16fc860105f78609876fb34100a4089270cce1348852b23eaf0fe54d118200a28fd140c050107ad21ed9506ca832037321b281b5604494225221e8082c8857042b09fa82d5231990c6486122682816d10c280f5a541b222bc1b96944009e5062290fd0401429027ed10bcc0e2646c701b501b5e06e106e50249c0892844a443f021e8082c8857042b025fd2d34232e08d48a3f431c23ffd992c859202ca03c381f3c07e107e5023ac926286620911133513f68cccf4713238ad1b1c06cc036a036bc1c1c0d970773a15c2655c3b9d999e8570999d29590fe54c27a5490fb6829022d59996a86c646c7a365d36888d8e036401b3014ce06d406e5038381b4c0e2b02612130599700b7e5474812c8a4142d5917de05cc158d4ca346e5a1b991b9c86c80365036581c1e0dab036d010050a408927190781125082c8856058b08cf8290213090982a9591f5787f28124e199c141b06dd00f6087ba660d9f748200216a999048a6b029b01f441f560404040712e35147e8fff433101620990c4c171f35055a096a233389892a0d298f8858624be930a118b69bae876a1002147e85aa4637a3ffd982e4c7045b3818f093688fbb462d8198a514c28fd0a408fff66209311d124e4c6343310ddf41f7cb147144d126fe2a2530dd147ecc4e25768a56451343eaf0fe513159140c050107af317e83dc416a918cc863262a22151835f6055242e23c4882002201c080c07844a89aec0c08612d8e147e8fff6614219880ed44aed0ee50a3f42d5231bd1ffe85ee05ef126cd0cc44bf4260a0fb7a5c60ddf494ea3efa0ccc86694336233380cd40cda06ad035dc1afe0d660fe54c1e940923cc9bbe8eef94ac89b785134a6323ee89fb20fe5262ec0d62866a4db13b0418cd0d774eaa8d7a851fa28180a023d5e138c052054090a2111e641481138e057003ba2fbd4124eec6a1a2c06b806bb87268d7942fd810fc6996147e852045ab218e1137609ba03d0a1ea1628a8bf6043f07e8117fe06000cf421720133c8a263db7288855743ea887ffb2fad75de87744677a19a01a940ada1895c54487ffb2f850b0c0b0f22a1877485eb05fb826e646304c06c53983ba315111ffe856e4fc10ffe25d1b2f4d0f040788078b83c691e3e122209643d5a87ff12f3497948f8f49110ddf43e643ff81d1e92227b1b0ffe25de81fb01fb40764076503e381f540fc607e381fa01dd6cba293650fff42c44bb5877301da80e5c0e9a076f01dda4d843ffd936a4b8c25cc0efe87ad23db124da0ddf40ed00eef43ec01f640ed20fce0587126b64ce46272576c62725cac3ff80fd80e8e074783b280f180f1a07c703e3c0fa924a21ffd2a3a0800884b08b90a3f65c92281e5c443ff897184aed478381f516efa1f621ffc049403c62ddf43c8428fd0a408ffe05030140496e84aed424a01cc41d3e0780078303c380f14078c43c701da90ef08efa65b2877e829023ff814d4073e075b83c1c1efe0f9e03e901f510fac0770479523db91eb689c6097cc5fa8200216a91ffc06ae433501a181a760d7a18a592bb50928092a0495812581cbe0731074f81e001e0c0f0e03c501e311e36078e04038101816be4b4622a2076a8c7f316508c1c323e46ad219a8199c0674033b01a500d2c0d4e035501a901ade0a3f429022b980ed4cb2b4503828180a020778477d21df9138d28da0a4092c8258581de108600927259003be9946c1ce64623077e851fb2c28962c8a4b050b8a7a40ef49208159b21768c8ec11a518de8fff427522759114c8c27046b031f908b80b3a31ff0bbe96090a3f4637a31180c6289ef4613b32d8234a28fd1ffc0fff4319212f1187e0c4604dd017f80b38054602bf24df456bc36bd0db48d8e06cb038981b9d15560a4089271e45be348200211a595b8880f02188237c1cb40730073b039ec0e840e8a03a401d2477f4ca0922a2072e851fb2a4912de4a9e254fa281c177c4aca4282039dc1d5c075807bf03e181f1407c803e4927124e541001147e85aa4637a3ffd95448c1a030703b2c16b40b5e0d05a6a301aee86bc46bd235ed199c066803350335c0ccc0ce703408349c0d5c069e1895016a515568aaa42cb014f0081888a60214873e112f68a4b04dd9bc59e07a1d7893926f42952d2a6e0f020f0f078f3be787ff01fb00ec80f8e07e33c03a4da926d06efa0f978e910ffe252c92a2c950e878107c72ddf47cbc10051ffc08261ec68e8f829023ff893320ffe254023ea96efa1f661ffc4a7503f603f681d940f8f07e303f1c0fd00fdb64dd8eeba4da8ddf49368076824d329bf88b28323e4c7f263d40cd40d5a46ada35380d540cce0334033b80d4806a11b3e2100108d285aa4637a3ffd0b380546937504004234a14811ffc0c5b2514a22580898089b0237023781cb60e9e075783ad81d7c076203b223b2c0ecc075144e3129048a883a6a147e98f51dd5863f43f940e9a6517a28180a0207544755a14818bf4c5de4533814b80a6018dc3f690fff5d9323199941c2b024b8c05a8a512a1e041e1e0f1e92610ffe250e01fb01d1e0eca07c703e3c1f540fc6924f0af693f105aa4c6a016d131be869e466b835ec18cc8632430a031180f58c5fa1ed705aa4310815f00b688a770aa505aa47ffa16700a8c05a846ad21ab9199c066a06a581aa01abe0d3b0fe50154914ee0ae6560749ef430601d281d9c07ca07d703f280fd445440eed0b56431c3279516ee0c8f032401d181d8e0f8a03f046348200a2d5961ea49d824eaa29bc0a740e7e03ae03df80f800f9f03e848f0874b01f240fc92496939c4930458f03a181d7e0f8722a20ee68282039dc0eb00f8622a20ede86ad233380ccc0d5f1895192a87ffa16700b508d5a5d78a3bf87ffa16700a8c0ae6646d0b1b7b690ae6057da15f91096323d0819377d0fcd377d0fdd377d1fad0fdb42c63db2851fa3ffd0cc524c2147e8fff62a1a16188e90856e029445a08235214811ffc499c423b023b81d8e0eca43b4a332dd65414811ffc499043c101e201e2e0f1a478f81e455eba077944e33b0187ff126141fb40e8f07c783ea81f8e07e807eda3bad0b19150e9294497b1bbe8f5a47b1a0fd703ec81f324abc9b3d26e67ed208d48520431c2123861ea49694284014240e7807c003e303e580f988edf43ca2332c0bd4058c6287052064b1a3e9c1f5e07d94665bac585ab3256916ec0746077523f5d0b1817d516f9451ea4ab03f780e9845441ddf05204665925481e6eeb1616ac863842f50ec05183c0c1f074b0ae40777411a90a408638459302c9c0c920e8703e801f881f960474047581908190e0fce4773a3cbd6efa85ea066581630138c048e17e10cdcd980cddf47e74316c24440ffe2325924941d940f1a07c783ea81f8e0ffe8c63052045ab218e1138e491b45bb816f0191e06480763c6348200a28fd16acc8cb4537814e00a74075c03e001f401f5e48f0429404b690ee28cee433c219e9199c066a066d035dc0d6206c1058b07f280c648c666469a18787822070a47b7a3638118c0e1a160f06be45772333816546836147e8520646e0638851fa14810c708fff42b706324333e07714fe50249c162c3d4c0a928e2cc919a151346ad233380d7c48d34503014040f5c8f6f4457815e515de9655461d1a6983192319955f8061203d7222bc2bcc1c297272385a0a9c0401429022d591ffec8b34497024bc0ea0078203c4015b890c40779476b2249c12fe8dca46e7236381b2c0db7036d02c59b32418e1915a8646064703b3c8c363bba08d48a3f4290218e11ffec88c42c902c9c0ec0056e243103cbd1dce8927244ea140644d5226525b4c569243e87ba8c648667c3f940b16063331c580c2407ba5f3001ec1115e3c8b4a820578851fa14818f20856c243e21d641dbec73164310249c0a5012da43ca315a40f6c8b168e2d040142352148190c08927230da1138113c040e0465a36bd0db086da46c701b201b2c0e2606ff8373890c407524fda0130990c60b162fa51cea16ad0a3f4503c5a0874d9161190b61a6722d00ed7851fa25bc903e18c90ccf89d943f94484f076da28180c64aafc18cd0a3f4290320d90a02076e6420a7ed11c4ca7c146c701284143e482006e5097fa2e1237291b968d8e036401b181b6e0de61571867e48f2c9f060a40a7680319231990ed8bc1102508287c0edcc82004bfa37291b968d8e0364036dc1c4c0e4706f3067e43f6810248f2d04b020b504004200a28fd091c0a470293014a00a5412da4677233bd0cf0c5690667019a00cd4076e468b01a701aee0d07068f019a40d621fca0319231993fc2061e030903b6d8fa89fb44607018181c4c8e27438a238ad1b1c06c8036501b301b3406d4037901c981b3c06e006f581c041b740e4a06cb91ef1088c47de020b220b808b4094702062211d109c0a760aa5046a4290218e112cc08ca0443027fd08f4851c137b864aa2e1237291b9686e646c701b200d9406c60367036dc1b7e070007238366c1bcc0dab071d0ab8c8f2c076c63de31ea81db484b04f810401444731ed0082c89660465010b91535131a08d48520431c21168128e087704f3a11e90a220464543904004200a1100088c479e421202138082c8552422d0251c14ec211e0800840c543c01060105e09a64264217f0973c148109420a1f18b5068710bf468c61ffec713239891d208e920e9b076ba15b88b089513544d0fabc3192276506ad27f28199c476d0fda028fd8ec08a06028083b6d0edcc5c246e521b991b1c06ca03630391c1c742ae3083ea7c1871321c511c568d8e036501b300da80dba06cb867e40892844a5592a7c18290218c918cca75d157e0f0440ed88edb43b721284143e45974fda238990e288d8e036501b501b940dba04bfa67e47ab6416a162d1d1e12def0be0802846a45ab3186d089c089e02280103811cc07524fe7a36bd0db086d946c701b200d940dff09ea238e80a8885ca3f63046a451fa14810c708fff4284014280eb20edf42b70d770124e18c90ccf81e513f940b16238b01ed90a023e8a063323d690c2408af1e45a6ad42794b1812e781fb42ccf046a451fa18e11ffe848e0523814980a50052a096d233b919de86784667019a00cd40d1606bb8341c1a3c0669035891ba50a12050a03ac83b7d0adc45a022b487f280f2887b64ff0818c9118c0f5a430f013f950648b160b9e1fb48200214811ffe856e22c2316808ad21fca235327f8418cc8612058b03a6c1dae876e476db19913f6885e202f3038990e288e2b46c701b280d9806d0036a037280de40718071b836e81c940d970224a11292048044004370ac940ed8c6b2441701168128e040c44f3a25fd084c0511025806b8d5f5e3b6a08028416443fa1090110e19a2543c03b69093409a64264217f159a4100508d48fff42b7116808ad21fca0ff0818c918cc861e030911a358c36889e044f811400820075259b121d591b5ebc3d46c70259df31c10050a408fff42d103a6c1dae876e476db19913f6885e6071321c511c568d8e036501b300da006d40379037f80e140e1f06dd0365c0892844a5592919a50840045a04a3821dc0af489e742888b368235221fd0a880482047f057aa2e126d341b9486e646c701b280d8c0e4706d5838e855c6044942252305d182c907d08660110010dc0be602fe01db11db484c8549689a68200a11a9147e852047ffa21a810d62d7602b703979124e088e46d5a1b280db20b161e458b1801cde87394503115a425b4fa2a8c363baa534888ab274b461b1dd7052063152299c36881b4b4be013d88b4c8514d0e04870446c7036580d8c06da660d0daf436d236381b2c0e2603820420158f42d590c70c60842f8017c40be40b6f06430b5e4162c05204493902a6282c337d0ce08cce0335033b825b4a08e147e8fff62c6a14a014940a070280815b80b1018c9187ac5fca2cf05aaa2f5917ba2a2422bc8bee1fb48bbd046a4290218e11c4c871462d9236380d940c3a33190520449382c59f3bd1650504698fe43350356d1a9c06aa03340361815cc05aa4cc811674e734100508d485204cc1115552cce0dca46e5a1b991b1c06c8036501b181b6e0dde0723837981bf62ae3092c822bc119688bf0230811e9082c851004a3aafa8200a13050984c5bc44b30251c8014c3c45ab433b90cf08cce0335035dc0d621fca03192ac086334100508d48e26438a238ad1b1c06ca0366036bc0de40dba06cb8232d117e0461023d21059128e668a147ec4fb6bb9062102da231bd187e2b02063f22f9db18480d80984aae362b706be4360a333819b40d5a033d04b68c7f42d590c708af6091111511183c06100308816da2c143ffd0add154a0a408fff56b80249c0a9c056e22a93157512de0b160c098cc457cee86d84364037fc1c2c4569096d0fa280f68bc5144a3822bc0a8815e619dc8678433d233380cd40cda06bb81ac40d821fca06332f044319428fd1ffe8f375e0f2217810be091e048f906585ab24bed61de130a8a9c12da149ba6324fe5416a919dc86784667019a80d38066903588637c3f949f0a162c180d0bea85fb84c7a05204493899e45be440a9204344588c16222b94de428fd16ac863847ff03ffd88b08bda02f8017c40be40e8a03b101e281f1407d203f001fa10fd40b6f06430b5e485de07dc628f2198a282c28fd0a408fd75bbea332c0a50052a096d233b90cf08cce033501a100cd206b10b792ec692d0a8daf5ce78e8141b1c07b243d1237799c143ffd0b100a3f47ffa15380adc4490227d01e65785e852a75c944c1466701a701ab40d770200a11a91ffe85a21d8d236bd0db08d8e036401c001c34071103688375c1c2c1513496d219e10cf4866a066d019a40d6206c10fe5018c918cc9fe1030f01848782207b247bb222bc501408c6226301611166e05a145a5a11c809180b2a0447215e9084021fe08008545054da15490848638208d28a3f47ffa199819d40cee06af81af825b41fca0e30a667c526e98e803192356d1abc8c664334033687634a7291e08833dc0d4206b9034d036bd0db087b247bb236380d900dda06eb89b84501407a943d1213704ed4a71f028702cac0a588a2f0238a99ad11ee552208008a3f42d523ffd149e0528029102928140e0a060280863244dfc199f03cca1ec91eec9fca1fc42a4dd1b5e86d846c701b201bb40dd70a89aa2684dc2280a06ad2356d0f5287a24667019a019d40688035a01af81a2e06a1035c836184eec8b2b101624f2018bc05b4454702fe80aa485d2429e01098206411a5147e85204637a3ff81ffec409428281418141c0a0f039d03ab81dfe07be03e203e390f9009c7081210bbc759a07c147cba15b80cc405880235214810c70bb1a4c09851341b5e86d8436ca36380d9006ca03690371c0dd00dde037d038681c7c072a036881b781bae0e16038801c641c74424221560f6f81e4e87ac45df0f77c1ed6be53611881470146e0a5a051b03ced0c94847a550c0806c740a859903350241d0d18086e66d10469451fa148118de8ffe07ffb0f6d18f40748076581fb1138e102421778eb341f7687ee42b7019880b103b1a4c09851341b5e86d8436ca36380d9006ca03690371c0df40e1a071f01b440e320e3a21210a14d1aee8d7a4667019a819dc06ae096d1bd58200211a5147e85204637a3ff81ffec3b4458f816400b22074103af01e180f9c0fbf07e324170138e3acd217781f990fb4866202c4015b816968d5a46ada33380cd0066603520357c0d42192a59b6010311094cdaa147e852042d5231bd1ffc0fff61a7216c40b640bdb02f702f780e88076107e7a16b818ee09c7081210bbc759a0fb747eb215b80cc40588020021005147e8fff5d8d2604c289a0daf436c21b651b1c06c8036501b481b7e0dc70374037780df40e1a071f01ca80da206de06eb838580e200719071d10908855807985edf01ec5177c435e0dee8c4a87bd8853c020621090151e1c91420b22aa9137609ba045701a711a7687a143d4233380cd4043c1beb833b80d5c18990b530a3f42950ebbd19dc8cef433c233380cd0066a0342035dc1aec066903192c4a836a4189a08008469451fa14811ffec0fd44e38f65020483acd20f32198885de42f102c40ec693026144d06d7a1b610db28d8e036401b280da40dbf06e381ba01bbc06fa070d038f80e5406d1036f0375c1c2c0710038c838e8848442ac1edf0272c863842a9440b0225c0898089a85d104004234a11a9147e85204204810c810cc0867073fa39991cdc8bbe1e17a14980a5442ff46bba1af1199c066803470345c66d00734611881ce1210441801cd70632463327dd00c3c2729439c2f0f5199c3e53425501a107b3e04bc449b0734872f81d3a154c10050ae0044a60538fbd410f43302119f0a3f5f478ec693026144d075d236bd0db086d946c701b200d9406d206e381ba01bbc06fa070d038f80e5406d1036f0375c1c2c0710038c838e884840751450382ef8785e8a47029310ab00ea8c2b60755af94d7b3e0ea6449b013a91a4c8d274667019a00d78063253948c668fba235dd0d788cce0334034a81abe06be06c30f07027c4148116acc21e0c710a3f431c23ffd7d1e3b1a4c09851341b5e86d8436ca36380d9006ca03690371c0dd00dde06f501be81c340e3e039501b441bae0e16038801c641c740588212110a09140e05011edf23c99115e420f5d8b2548943ac10010b548fff613b229ac0a6c0404040703ca91f348adb09ad41e9a12b9099c63d607964d258544d38ba199f06ad27f28846006324633233384e521e4a08008a3f42d523ffd1254092b03bc21e11177c0adb1f5789f2c846004bc44dd826e9f0641001147e85aa429504b6919dc86784667019a80d080d770358909191254092b03bc22ef825e47f2875c642300ff087928200a18e13f6826890b338e280098484c1534d0f6314d40280e44b7222b8108c094a1f1ac1eb9ecfbe53829022d590c7088af2107a287c762cbd8c4309030ec1874416f157ca18c116fc864a5348a187a108c22bc841e8a1f1d8b2f63118760c3a20b78abe516fc864a5348a31580cbc04624fc50b56431c2be7c098804e620f70192983f00b7e60f822ea80ba83d6620fe8f6317b4284f04231269182352148114b405100c3613c5829022d591ffe85a2061d8279909e485cc30dd0b5660f58b7e829021444187413ca0c7097130c950fff42ad015b9f04d076c0ed00a3f52d1107010fb0079020ed214a414ac0a5778673a8f1d2f0a3f431c3070112de41a34294014080a00377d07b523ded7f1088c606d7a1b611b1c06c80a26822bc5f3c86e806ef037a81bae1519143abb1685ab218e17d1e3b1a4c09896881b5e86d843ce236380d9016a90fda09a242cce38a003690371c0df40e1a071f01b440e3204c24260a9a687b18a80e535026a38235228fd0a408fff44b7904606efa411a5f478ec693026144d07df236bd0db086d942b7036380d9006ca0369036fc0dd00dde070d01c680dbc06e206eb838e882f889ba04dd83d590f48b7d71ec6261091474e2420a40c15207ab305ad115e416f1ec62df5c0a22051002620be7835bef59a0a408a5a122ba30e8c21411a9147e852047b53058114540a5a051d0610908f4b87c82873d8c5f298df5c1ef6bde65d02ade5d0cd40550033c01a640d4406ae06bfb339851fa267c1314413907b5305207b18be53050b0e6807bdc28fd0a408a2a052d105087b02f79a0a40a4a042ed0f87109080a3707bdaf6dc6254e23e08028b56431c22738115e41221ec62abe54d22881a02311049d762ca657061d02df90c948a9a54830b5657cf0253d09cc0b9709e50a3f429022858143e2f9e1ef32bded733e3dee785e3e8f1f7d0a3f429504b6919dc86784667019a80d0806690358814814cd03b1a46d7ae814625439cf0dcd836380f48897e47b52377809340a1f04578abe5ec6428fd0a408ffe074701d900f1807d42071226dc14cc30f5427003d1981d40fdb5c4da14a025b4905d740b0a3f450383ffd0b103a055d71819a825b4c33e147e8ffe07ffb02d512de408807eda19888130aaf01f768fa19812e0fba428083d19819e0f665f94bf2a851fa31bd1ffc40a0450b8291c25b48cee4677a19e10cf48cce0334019a819b406c206c581ac40d82181313918f07071400c7e43d522fed9ab428fd1ffc079a605503f6d3f0840841c4da3d990a50052a4169054e813106d449b3acc6836325f991b1c0462023001b501b5ef5c60a408ffe0271102201fb6bf03604baabc0349701fa343ab8a24c13012880d8c8d8f4bf3236380d900462023001b501b4c202f443da4948fc20de5141c4391d28964afa7f108daf46c7037781c8e1f846fdd0a3f47ff03ffd0b44066202c41004c1f74c01d44e70fe217e520daf436ca36380d9406d206db837a80e000e1a0388836ac0e1240431aee071740f34a8366024a293c0a44050107bba23180ae405aa45ab23ff80892bfbe0a89a110012fe8d5a425502ea809600cce05bf21ea90d1c0b7f27ef0ffe1fac011250894ab251fc18f468235228fd16ac8ffe0294014a825b48cee433c219e975c60cce0335033680f348d77035881b04506c9fca0319231990c3c3c1107bba2318803e04495fdf025fd12cc0baa025802a6c088a848c0b090fff42d10572851fa3ff81ecc8a061f4624b690cf09fe1433501ac4fe541001147e85aa47ff015687fdc289a1f578a5644dbc1fca14c62fff01ecc8a060319231990c28272942da23338173e0d367fa53f885f94836bd0db08d8e0364036dc1b7e0dde06f5038680e220e4706cdbfd08200228fd0b548fff448f814a025b48cee433c219e9199c066a066d034d80d380d5606ad035dc0cd206b1036087f280c648c6654c6280a00b688b9f02a92106453dc1005147e8ffe1f578a5643f9426de18a201e69506cbfb0428083ddd118c3fbe04bfa2598351afe7a0802852045ab23ffd0b44094702520105916fc8a9a155022e9c0b088a3766c30c664319218480c3c08af0290218e1506cbf954273223187f3c097f4cfea2768497c0a370f99064a8200a2d5912cc1b1c05d50105916fc8a86043d08478200a11a90a40863844f3213c9128e05110288010590c94847a4231135882342233d1154045602312ea0823523ff81ffe85a207dd2fd483496199f137f071743f9429374c74031990c64861204578ec69289a3f58036c2b318089486c804370544d1c2c071006ad2356d199c0668067501af80d4206b913b529c7c192c0b2b02b1229d824be15ea1ffe85a21d8d21b650d9407090ae5046a429022d590c708ffe1f91215b038ba151346ad233380d7c3f2a03cd280e57618861e1e08822bc7634944d092f0ab711eee8daf4298829680a22051006c706a690c94847a46df838680e5405a0065f2f97c175c8fe655e0a0da0d8c97e646c70118808c00daf0962046885ab23ff87e32079a557802abd155c9a1d454b13b3829023ffd0b4408af1d8d2604c289a2adc436c2b3186f0e0511028801b200894a0394368838580e200612043fa2cd8a65c28fd1ffc0fff44e70fa307d403ed207a32285c7de0079a44dd81621f79cec691b5e9d200db33a055d71819a9867c3ffd0b101a4b7dd72af0056f9422851fa3ff852b21fca1d8d236bd1b1c0dde06f50272c7d5e0c664fba018c91eee861e1394a231809fcb89e425803338145407aa4697a015851fa3ffd7d78856c02b803cf9142e058818c70a5640f2c9fca0c068ddfc3f683b1a4c0988f682cce0f4e43dc21371006448207d5a3eb81f47879685ab260346efe197d0fda07eb9343a8c16498204c186bbaa2606bd4faac7d1e3cfa147e8a1704ddbe9d943ca6aa421008e264715a36380d9806d43f430ffe07ed2fa3c3ef43ffd0b100bbe17d5ac4a90ccc8ccf4667019a01aee1b0c063327dd07af618ca3026144d166323c187ffa2b69f3ec3ffd0b101c5d0fe53e6087ff0f6500f348f77557802318343a84c14bf31b74891107174333e1fca06332f27c31942d590c708ffe060f818400c2205b807ed23cdd1ef488c61e1ea59b93026144d04b3036bd598c0d8e0cbe01c001c340a9b160f199f3ee9046a4239011800888091b46dfa36380da006d406d7822397c3a233a08028b56431c2231826e61813092f051347634acc61ec62f6281b5e86d846c701b201bbc0dea0c01a1b44139604fe535002ebc18ae041645bf21929115c0a87032a184d9ee1a15c421008e26438a238ad6f220d8e036501b301b3406d0036a036bc0dc207020385036e81b2e044a5ed802339115608ae10ff046a4a268ec69598c047a436c221ec0d90088e4225218181b1e06dc03748375c564a67d60ef48ef75ef13dfd8200216a91ffe8a6b029b01f380fa207d847cd22ef80b1018e80aa50c6f47ffa1e180f120784477d21df90f208bbe02c40667c2a268c66431923569184e062025a10aab434e234ed199c066a0677281787ffa1e911e7e058877e30520451b0604dec5416a97ba48cce0333034a81abe312a14c621a7919ae0d7b06332ac29495416a90d380d770319231990c44061402da2359919b4066c189502aad1554853c504118330a92bdbf87ffa2b683e0c15c543a428fd7b7407924503079c851fa281c0a043daa147e9771450d175a87ff03f6d2dece2a66efa3f5e0802846a45ab2118808c00416423d21500115c08770423a2539172e05c80b95057995208aac9ec6411a90a408638452d029780a380a37150c0192908f485994cfb05204493815c4241017ee1bbf84200a2e4ddf43a641481124e99ea0a408927133c8cc450a688daf4513014481b1ca86e142e399e6f2f052047ffa1620138ef562199e86694336219a00cd40cda06bb035fc1acc2afc18950401423521481124e04684225220f811fc80be6efa3f7a13aca84b18cd0520431c2192914761ac35596a376d1b1c06c806d781b71b324421823541e455ebaec067aaa3d5142b63adb851fa3ffd197e06627a8f05205ea5a299c20488ed6458b125e851faf521140ef51e7a8c3b010f230ed64290231bd1ffebcc61d860f4847a44866a033c01a280d18069903560708d15b40785449388088162c3d115e5383bd90c243d1b063f232ac7a4a85da031c2d91c182e85f93499063246bba3339e6dc1ac5d83c1af91afe8cce0335035dc0d62ec1a184e0efb4457827990de48de646c701b201b6e06d8533d0a3f4290216a918de8fff501da18c50cd40d774339019e00d14068c069701a640d5806ae06bf8361c199c1c2346af81ad015b41b9d03c2af29c124e2022077b2f36d0c72050e02962f3900c9c8b4e42fa02b2c167c056602da217490958095b0a350c6f47ffa2d1c19340b2e10058261c131e9baa08750c6f47ffa31f91956059e05a7228fd0a4086384ff302cbd7166125e029627c050c948a2a049b014d10a223bee51361ac20a40861e1e4e83bed7944078544938f29c162c3cb54613880ed0cd40678034c81ab81b0ef1ea147e85204637a249c40440ef6450b8f1104076866a034c835fc0a588caf18fd0a3f4290226ec1dec892740450fff456d080e52a26920a4e530a3f42902f229137609ba077b21df1124e0a1f0844af2390d940de70278a15d8278442250d9406d904578468858b0f17178a4052047ffa80ed0cd40678034c81ab81afe0d870e11a2b680f0a89270234a28fd18de8fff5e1e8d91c1dfc86221e382326db2fc11a5147e85aa47ffa2d39167c04714f2d2287817cc052c460ba27ac0bb40c664fc8835dd09788cce05c397d38290231bd78a4203b4335035fc18fc8620077f2249de1ec1848115e09e64379237991b1c06c806db81b6024b2d9920b548c6f4310830fcd5f418780c5c27294667035dc3ee80efe4463027f92ffe233e08d48daf436ca36380d940db706d5a00d851fa1490149c399e541d0a3f47ffaf079197e06621e14215b9df3c3ff81ffebbfa02b70d7711d6c0ebe03b101d9163c41da21ffe8ada781f0a3f42d5231bd1ffeaafc0311018800b688c7e459582869585c16a9763031be1ffc3bf81e008ef9c6bb8bc034218839680e840e8a074721d25df8cef9c77f4d7721ffc0896072d83af80ec4076443b33bf687ff0ec14747439d81d5ed77277ce3bf11bbe8ec140ed0d772147e8520450382ef831d009c71df40d771774e3a6a77ca1cba0e600e9e6bb904004234a1481774e84320433010d01cf60927058b0ec6924bc2df2133c851342a4a0daf436c236380d9006e806ef0375c767e3b8a5dde08edd1ab686ae4334019a80d42203b43090abf01cdcbb1617cf81cd10e70a7ac317705aa47ffa1af91afc8d7f4667019a00cd406a006ad03528407685a953d9016d114ee0b860ac10c6f47ffa35dd31e235ea0800846942902d7710898089a044d83ad8766c0b1604938b7c84cf23b395bbf849782a4a3b1a4a26836bd0db08d8e036401ba01bbc0dd7070b0ecfc770e063246bba9c9c6bd428fd76e48cce069501ae80d7c23b74357219a80d0c203b430909ca40ea8bb1617cf83a991d5689bb0c5da1881da7c28fd0b548fff4342035681aee05a942d428f0118cc8b2a059b816781afc86120334034ac1a940d761dac816d10c4cbb4f4523012e84f7416a94f64862205cf811001d56855257dfa29d8115615ea0b548b5645ab82dfc0c280b8a031322df90ea884bc4a900ec5809540ea7522b82ffcd47c357d0d628cce0335035681afe8f0231ba23c34d5e1c1e82d523ffd31fa3b264310816d114ee055242be016a11ab486ae4667019a80d7c2b0240770c6f47ffa18c91aee8d7a4667019a80d5006be035702bf931d616a6162c144d6cc9062203102afe8235214810c708a1f198fa14d109cc851c122b828dd8af435690d5c8cce03350357c1af41b9d0c65377d1d2f2aed0c650cdf53938670862dbad29d718471820023ffd0b380546188e273991696857e49b1a212c188e117216968d5a4e5c233380cccc4aa18de8c7b031f12da82188396c0e620e77039f03a181d16074a096d233b90cf08cce033501a100d3806690358bacf9d6c0ce000ae01e16147e8528096d2eb450cf09a6a62550af6758b0a3f42951f6198950692ce5f4a8804c84b77f4b6f0401420a020a81d36858c597f0401451fa3ffd0b143a031bbea1238123c091f0523814a00a543ab7441531208200a11a57528882702188396c0e620e77039f03a181d16074a072f211c519dc86784667019a80d0806690358897192de4a5b74713238a9740a39cf06c7036581cd48e6f4379038fc0de2ce0a74a63a895d47a3cad0bd4e2aa5440331146cba4ded0d980e2b4b6f0469429022d591dbc0ee603b883a680e5c0ed75971811c50bd427e10677a49dc505615101412a4dec416e066802612130571400e3f439021c852f0804aa0dba036380d9006ca03b721b481b8e06fa070d01b441bf63a5b029a29a8012dc8bae115d86088200a9a453f700424042d821686cba861e0b0904695d1101dd00eec077003b503b781dcc0771074d01cb865c604714677219e1199c066a0342019a40d6205205d0286e6c739e312a03b623b6d097c897e450f8187009343a2652dba38991c548d8e06cb01bc80df80e3f0378813c50a68a56709cd27df13fd83b6912ac1dba74123a1e1d0ea3ad9334439ed3344e82119dc86784667019a80d0806690358899a108028b564537814e81e0c0fa607d70e73c740a07ae5a70079e8535266892d123df81f3e4b6a0cd2312a3dc10401451fa148116ac882b024a024b8125e0498024c81cc00e640e9e03a801e041e0e0f0f078b03c78082205ba1ce7212380a50052a096d23b5919dc86784667019a80d08066903588e761739e312a0dcd8e75d1df69ae8052d0e42077b45a49c5541481739e312a0dcd83bed35d00ef6450fb984989520aa82902e2b50bb405e902f501de571e20ef6476b2e5c0124e046a451fa14810c70b984450b0287c0a240a26077da1408733a125e03252313c73588d8e06db81c001c34047a423001681507c28fd1b5e06fc03930e6340ef8b664436e21b201bd6260a077f2973d1456175a62550a3f44dd01df1565a8d8e036a037580df807261cc6a1c911c9686c803660376c1b7667860c70864a4d61a376d0ddc86c806cb01b700e58923a08d48520431c214d14ca806fc46fd237ed1b1c06c80365036dc1c340e4706eb81b64133484cc42fd021ed92fc11a9147e85204515029680a5c394f44dd01df114740a3b1caea391d1c968d8e0366037581b761083099906384325217e813348dd646eba1bb11b1c06c806cb036dc0e540dfa0394248e851fae4201df68502051fa31bd0c70925e1c9aac4a90cd2975a4335028681afe0c7e4655819290bf4099a46eb2375d1b1c06c806db81b61b32428fd72488d8e06eb026694dd405fa077f2e4ad143498d218de86385375019291dfc8cab1aa5253986db837a80df40e4703950942808d28a3f4637a3bf94a72a6345c47a1a110a180a1a036f236f9199c06c80366033b80d7c0dfa0394811c518fca48e4aaf061c04578bf2d0de48de646f3a36380d9006ca06db81be81c8e072a036c037e80e400e4f02332923818d6a56702300313c51f428fd0a40b79744dd8c4a90ccc8669466b23b59199c066a066b8249c1a2c0d26069781a281afe069209d50e2cc71a88a2a052d0c5b01df688af17e5a6ad4234428fd0a408534450b0e3190a040500077da59681dfc861c04630b43c4b5631ae147e852c5c5ea36381b5e04684228822bc6f7c3bee147e8c6f46f5098281dfc8a2b051701df118fc8c96565b06fc46fda36380d940db7036cb66482902271c1dacb65b6cf70ffe1bbe83a380ec8078c03ea03ea9c4dc1481137edf620a4084de47b50dde06f50272c4ff4def40a408ffe0775ade58124e267916f901e69373085da70f5387c08f504694235228fd18de8638529ca98d10d088a1a02860333819dc06be0238a31f909080cab023d2192910f60599402d0a3f429023ff826e6147c0d25851343026125e09ed2b3181b5e86d846c701b201b7e0dde06f501b781c2c0e4e1bf703d99139605021c0203d19706c312a1c2aa285814b437d7130501ea91eee89ba4b9f0469451fa148118de8ffe029a228a84ace0f775c1b81ea91374095612e7a94e51434050c03422333819dc06880347034a80d7c15274238a2618390a8c7e4242a6629c110b56851fa148116ac8ffe0333219a5199c066a0697835681afe13aa1c07014d11454256707bbae071137407aa5be626109171e061905bf218a0635c11a9147e8c6f47ffa5d6914340c7e4bb8a2cfc09080b4f423d22ca810f6805a147e852047ff0285814b437d7130501ea91eee89ba62db0a3f5bcba26ec142e085f189525d690ccc8669466b21490199c066a066b833980d080d160693034bc0d140d7f034937e98290218e10c382a284288aea28234a28fd1ffc0f6644e58285c62d88502049b028a86f7c84bc53050229911ee0f774daa84c689e804c18200a11a90a40863842890289808f4864a42220223966a44a3e0802846a4290218e10a688a3b051d0192908f48619043d85045111cb35824f53782147f052047ff026dc0a640a5b052f81380137c04e2187aa3d190f54b36d4775a28fd1ffc37930dcc2ba7c0bb40f66589521408142e0936033325d69302633114667028ac1b5e868407bba36380978862a025519e49a328a3f89b985bfd6f082d5a2dfe937359e90e26438a238ad1b1c06ca036601b501b740d975661041908190ffe07ffa15b1574c2f1c179e2dfa66940a17049b19ab87132512c955410050a408b5646658d06914d40a6f029c014e40a740e7b073f03ad80eb80f0607bf01f001f3e07d007d303e9c1f5c0faf040f0104816dc05b90d258271c6ca8b67d42ed017a80c0c06040795a1dc55338b75542c33380851fa14810c7089271a432262c69c007ae42810dc916254925e0333219a5199c066a06ad035fc2754373603d3226e86954064a5ab5acced0d900726436c036381b6ed9926e5e8d8e06db8cd516cc8b33b4c1906d88637a18e11b5e07261b322ccec0db8864a4364032ac1cacccea6cd43355051fa49786e148d8e06db81ba01bbc0dea03950d991139606d8436ca1b200d9406e206eb839381bf6248e03d32262813743571651b0c6f431c236bc0dc20dd6038501c986cc884684467a12a00db88451045b01180118c06c807b7a1b901bb60e1b038903958096c36891b730999d6ce006844343233380cd40cee035f01a64669cd9fa08008a3f4290218e1148c0a4b04dd01e996d5e8cce0337034a81abe06be1b6421878189e04f943252256c0970095a05130cced33f8840c44cf2356d14ee086e561104004637a18e11ffe85a202c0a31ad0b42861206558197818fc89b6558da11001ab697604334033dc1a4e2b3502762103109700a8f085504004637a18e11ffe85a2067b034981ab42b1b1b4a8160518d685a14309032ac0cbc04ec463f226d9127404b806bf211000818866805479f298290218e11ffe8c67062782bb90c948b2a051302d3d133cb351560f0a3f4637a18e10ccc86695b3ca33380cd409ba06ad035fc667e1e9a0b14d98e15ccc4726cd4125e504b0666433628f8d199c0cda04ad81a101acc188933f90d5a4357233380cd40d5f034323e5871fa39191b1c06cc06db836d8304a11aa08d4852043b8a249d4e8414b1165c60da19d60d2b268305204297014c024b2a65406dda60dd412c3f9d6c100f2b42f501dc5163636181b2183e6d34b83647060bad8bc60b438e9402886ca0230312982ad049dc407a8c175b1b818e124bc22905412a36382d468ca64fff063842fd041d50d940721031b2313cd264618c7ffc1481500e85f9030e09ffd1b1c06e106e5037bc0df8070a071f812a40c6ca8254260218a80e4886c80372025b909ac2c180a690520431c214b80a601259532a036dd1b7686364637236380d980e3707258305d36b8305a12de35e4029021dc50b180927031c2d1b01f36b4865a70049dc407a8c1742fd09ffd1b1c06d40370837580df80e3f0254018d9504a8cb703922392d0d9006cc071b036ec6bca89970cdc86019a8c860182ed01dc50a4089271a3603e6d690cb5da137f0c4a98cfc11a5147e8520431c23ffd0b0c34cd1a7001eb90a0433551abb231fc189e35a3451d818006b54357b429a267c40d9006fc436f0377c1b1c09cb06f5038685620a60a0583a160511ec08ab043d8241d1ede88b6059b8112116540b4f422003569199c0cee0c1b176082902144856208d8e036a038dc363a182a147e852043d3226e86b1c8a16052d014484b9e0f6f446307ab5160e8d8e070da38790df806c803660377c1bdc548a08d485205abda1b200db806e203748375c0950098a0266221ec08f48460028f016800b0a85344d4d8e1a8290218e11bf40e1b152a0534831c2d5246ac8357042fd1a4c9a6e85209ab5a1b201c6c071c0300860a8290218e10dd2072404c501929144ca8ba147e85204637a18e169e4350b0325232580c320a261a88a36381b6e0dbf06ef037a81c34072a04e58d4d40c14b52f4515098281ede97cb4ccf12d00d090a3f4290218e1148c09ba03d32d3c86a16064a464b01864144c351146c7036dc1b7e0e1a03950d4bc0c14871c471da1b201b2c0e4e037f248e823523ffd0bf835194364038581c9c2a2e42bca2bb9282209ab04d502ca808f4a654023004a5118d68b37030f069bc5a7c11a90a408daa06fd014d1135e0a3a084184488370837580df80e370254093e0305414811c8e872447252392d1b1c06c8036501b300da806e106eb01bf01c6e06e406ed837ac0de00dbb025401829139624f8452d0ce0ccf0c18e10c0405fa03252391d1c968d8e036601b500dc20dd6037e036ec095019b944cb821ec3f047fba0a40861c050fb4d9850b029684b9e260a1edf08af02bca1c291c2c870c46c701b200d980dde06fd01c800de8941662548a9e092f01999199e86694667019a00cd40d5a06a5035fc27540c6f431c23ffd693834ad0325232ac189e0c7e459582d3d166e0581470d21c391b1c06ca06d784225a48c17e86676a6e70c150a3f4637a3ffd19560c4f063f22cac14340b4f4bad22cdc145405814c440cbe831c217f06920064a53ffa18002fbe8d8e0387236bc0d941106119f0c6f47ffa325866768c7e4727216780d900ad746d51b16851fa31bd1ffe879e44dd8cdb5625486664334a9bf9199c066a02a8034bc0d400d5a033c035fc5b3a13aa03d72c5b166ce0b4f432c08d1463f428fd0ab431db42c30d14068c8079e44ddb36d843f02fd834908e0e4707a1c211b1c06c806cb036dc1c34071a072381ca81bf4071c039401829491c17df0c03085f189522a780aa006664334a33590fe487f14667019a819ae0671069f8353c0ab00ae607f321fd10ffc0ffb07fd01ff01fee0ff603fd01fe41fde07f807f701fd81fd60fea1a128d0a91316087e043b0fdf83cf2b674095207ae449b07f0823521b850dc48d8e0364036dc1b5406d80224a4ec421b4233e16ac863859b022dd817b405f002f8817c8191e0648074501d180ec40ec703c503e280fa407e003f502dac16de337f42f501e6534960eea42902b5e43e7c892702b801f716700858616f9099e467a818130235228fd0a40b3114a26851f01b5e86d85663036380d900dc706ed037781bd40dd719c78cdb40f44b38204e581ec9545c8502050b029680a24260a023d23dd94b9e1af30f53046942352148118de8fff589521540289a147c0c09819990cd2a6585663033380cd40daf436c234bc0d400d5a033c035fc1b1c06c809d5036fc1b8e0dda06ef037a81bae338f19d281e89468a0c7e42cf02d3d0b2c33670238ac5b0090807b2423d21441514411a9147e852047fface08139607b2551721408142c0a5a028905d694c14047a59b383dd908c00b4f58b682cdc33601ea6147e852044dd826e80f4487a959c10272c545c8a5a0cf0a5d304c1412da0a408a1f5451317e633f337d458d8eea87752b5e40c108e37471d236380d9406c606db81b64bf3c1b191b2e8d8e0366038ad36b42b683ed4262d87741001105ecda6109c15aa08322afe126c131a08d28a3f4637a3ffd0b2c61a228e63a6e0a38168608d4b25942c304b2064ba3335423b023b98904221c08b0105a357e3ffe62dc28fe18deb3500c7108c7211f086e11f50e47159030cd8234a28fd62daab2a566f0a3f4637a285c62d8893618b6813b1145c0987063f2325ce4d4ac6c18fc8cab03252186532ecac6c63f428fd18deb16c51a2b32d8235218e1665084790284014241f2c332c1dbf0a2e18fd05204e6b2249c5e4496de16ac8638598f23078183e0646074b031ad2faa3bba6626148265ea8e870773acc414b6e8e264715a36380d980daf06cbb311850f822bc2794cc342904148141ea330c0493b30686d7a36d91b1c06cc0713039189464100508d088cf44570118820b414812d3232f709462c4ed0e4486ca06cb01be41beec3f62f081699251932f0197888f704b443b5e4b8c397a0802846a4290225bc65ca886a043583979124e088e58e49b98933401dd996e4391d1c948d8e0365038fc0e2825b756650520431c21cb80ee00ee603ba01da81dbc326042a881540625486664667a19a5199c06680335034bc0d400d5a068f019e00d140d7f09d50ca2d13160986194621780179425b747132389d0e288e2a46c701b200d940d96036a01b841bac06f2037e038fc0e4c06e406f5839581b7406ea072501bc44a2e19f9124703b691314329c430e09529143e997e0a4089cb1949014d1651aa567030301db90892844020d10520450b0296862da254b0edd2490099d23b3451b0a3f43b6226ec650c23b344790469451fa31bd0c708fff45e5096dd1c4c87144715238ad1b1c06ca06cb01b300da806e10379038fc1b740e4a03788365c4782077251a2831f91956059e032522d3d0c3205960635a11c561ae051918b60edb986c0fff83252945823d422581cb60eaf075f31b1990004b200c70b252432303cdd0bd4c882641a324e474381d8190b4c90d0bd425b74b440399c0e2886ca06dd03b5d163612592651324003a906e6076bcc8e164026e621afec5320a78082f02a922e6c62a89f421cbc0e9b4cf90469451fa16a91ffe866009d521af91afc8cce0334035681a9406a906bb06dc939cc857e49b1a22dc090a062445cda7b285ab218e1183c0c1f064703a581d9e0eee463522c6ca3e43cbd0bd40ee7458d85e1c6250978425190542043d0ac78235214810c708508028481cf00eb20f9603ca23b7d163605ea627f0b1b628531f9474583b181f1607e103f4899a03ba4c7c90a080e7703ac03e180f9226681dbd31e8458f01d081d7c0f0e07cf03f285f56b12a4d25a6de98f121cc41d3e078003c7099a03b54692c63b28e76075783dfc1f0e07ca17d5a9b798954c5c82590319818d9ac72108620e5b039f03a180e940e96072f2bf8d6254a6fe0e6aaa87836a4c7010c18074903b301f580fc8316f537f312a98be0c5f462fe23ca1895219990cd28cce0335035680cf00d7f0de81c2398d82396c0eccc5fe63588431039f01d297d5cc67862fa23ce0200216a95f568a6b029b029b80f9c040404070a24c3b84c61c51fc28fd0c18074903eb01f90630e79c66324318d430601d240ecc07d6631d0431072d81cf80e94317e5f57318318bf8c5f44cd0072e03b82fab901e2717414ac1b9b526f317c18be8c5fc4794c5fa4cd03a6a62f4c4aa4cd01dda0ee0b17040a306664334a33380cd40d5a033c035fc37a081261d368b1b597f0b1b4c652d703ce30a56541d15af147f0a3f42811edc8805a37291b9686e6481f236380d9006ca0363038981bae0dab202d098a023d2a03c325437290dcc8d8e0365038989eb4816140021d020b548ffe02e0016d130fc2efe131e84c645c385f689d528238200216a914d60536154d0d4b536e0d4e82b8281c98951c3d989f05208235211d811dcc4de124e1699029a253080dcc0721097dac4b026143a6d28e6a99906d7a36d925f684c246c701b301c4c0e4611e98b5682a312de90148400836c88cf8235214810c70b11b188b011a9623e8476165f8e9b8b79039781dbe9f2261f03ffe0c708646064703a581d9e58ee164c0b27032483a1c0ec00474047581908190e0ee757e10249c2d32128c536b21c810e42872246c701b200d940d96036301be80df00dfb06e706dd847b405142593059c02a309b989c8414811ffc09c70271079a8261213050948a04212de30cc076f83ff861cc8eeb42902332c777c3bbd1dce0e9b07ff0beb01dd68eee077501481138e0ed607ffa39780ee20adb4b3d0520431c218a8189e04e60325214444cb47f4a0d5c0d7f5cbd1f340c95040145ab2b3886164892e0497812641df6879157ae8153816360a3f57bda14001dfc8520449385968118c09fe46f5236381b5e06f2071fafd0829022d590c708ffe17dcac24516f40c1e060f81918191c0e96076783f690f688ccb184fa16380bd2b40e6134203c16b801f790ae079c6147e858617bda31ad0a000e3f4723222bc3a7c3dea0a408ffe183683a3c1d940f8f07d503f1c0fd00f66583da299c3f088e4747252392d1b1c06ca0366036bc0d920dbb4cb1054e02902249c5f568a3f47ff016185ef685000457818701eee862a1511846882902332c6036856c02b8811a9147e8520431c2c08c60a830464284014280e78075903e303d691636092717bda51150a0025b74b9e07b68235218e10b240b2703f101ec1387a85860457818705a1a857852dba5f00385411a9147e852045ab218e11636302d43a303b1c16d6064103d92bded124e0570028003dd9115e061c0463018a85be40c6b5764a11c92d5cbf0d181e0bca12dba38991b1c0daf037081bc85fb898c60a408e7e03ae01f000fa007ae4e1ea16197e3c4b203e7c301743e02fc982a702c6c0a40affe18088249d807c11a95fd018e25f868bca12dba38990e288e2b46c701b280d9806d406d781b840de40dba06cb8bf8c5fb8996208d48520431c214200a120f5a4493814d10df88dfb46c701b281c4c072112db963684938271c0a6886fc46c7038984b6e735a164c0b1b051fabded0a0059260802846a4290221a810d62d76049384488200a11a90a40844e044f0227c081c0eaa44a78249c13cc863408cd08af030e0119918d684fc13cd08af030e09e783ae0bf103d74b6750a60053254712efb0a412cbf3731062a0463075c4583411a90a408db706df811e9146e7d421ffc07d907e701d301ed48fdb43e603f5c0ed20fde5f5d05fc134d054e17d521618349670f6147eaf7b428003ded0a40892704e3823185f3e9024445798d08457811a90a40863856f9099e4118c18d00233236bd1b1c0db706df8be280a688a37028e0b9e008f4864a42ccae038235214810c708a5a0288814400c94847a42d0050e5196e128f45ff022180c007b7a541c1ee04335019e00d14068c034c81ab81afe0d8707ff0bd655eba2f6507ed03a3c1d940f8f07d503f1c0fd016f61fb70520466583f380e9807cc07eb81da41fbc54960a408ffe078d2332c3c8c10050a408b5657232bcc9125c0499039901d400f040788078b83c7c1df687914493811a90c70861c0457827990de48de6437a236380d9006cc06db8391c0db0072003860119918d685800627811800af097cc0c95046a4290218e11ffc2f211788214200a1207c003e303e3d1f2c07cc52dba271c124e1a9c1c4d046a431c23ff80b240b2703e801f881f8e8fcb07e721ec14b6e8e26430e022bc1b1c070a0af1040147ff0bc2510540ec707652b2fc3b4c3ff85e020f6a473783d990f6407ae03da2632829023ff85df48faa47d781f65124eb67616ac8638577923078183e0e9607ef251f0635c100508d4852047ff0bb8110d4086b03a303a3d0e98ad7612dba249c1c4c8d8e036a011210ad898c60a408b56431c23ff85d6687e845b5819041fae9f3e56bc8249c0ae008af030e0b7c84cf22ec942880b8111b1c147c06ef25058200a3ffd0b44046846d7a1b611b6c8d8e036401b301bbc0dff070b01c401c8c0b360635a15e90c5405444273021184f3414810c708ffe174883f6d124e08af030e0ba7d0a22046846d7a36d91b1c06cc0723839180c948c4f18d70460405f0b5644578187008d0947c036c21b6918d686c806cb02e9c1bcc0e2f151f0bd782902271c0a4089271745ab3c52dbc11a5147e85204637a22bc5cbcadf2133c8b9840a688a2a02962286c0a1c0471463f2121019562e05023522d590c7086c60369036dc1bbc06fa070d01c441c4c0e471663011e955f2864a42e4030e816fca4570f6c01750293c9a460a40851102882e5d8d259c238234a11a90c708fff4587011a11b5e86d946c701b280d8c0db706df8391c1b560adb023d2192947820484023004a3d5c383efa08d2846a4290218e11ffc0fff56f581e440fb20fce03a603da91fb687cc07eb81da41fbc2c8044938271c161c1cef07df2abc8115e2df2170b899e40a6885110288011a11b5e8d8e06db836fc1c8e047a43252121008c0128f4238a11000888043810da8f568234a28fd0a408c6f47ffa28a814b4052c450d8143808e2ab07063f21210169e8cab05950b80d1b1c0daf08d106384363036dc1bbc071a072385f7555f2864a491601b61187406c8122b81b881c2c14c155e706f246f3236380d9006c606db81b60beec14811ffc165916ef83d990f640eaa03d803bec0f5c07b404e3adce96868148116ac863856e3a296814b6052e16d30b7510c22511608028b5656e68b73d093251161ffcb6865b3c3ffe0802846a420a020a8089c089e5b7b0401423524be45b788414041501138113c0ec707678b430233411a508d48a3f45ab218e15af82d6d4475012105a360471450d814b15b4c2da3460f031b91c8c86cc0230022bc1b6c119a16ac863847ff2d5687ff0b65c5ae28fff56ce82b6d318c100516ac8a6f029d0207816dc7be208028a3f45ab231bd1ffc0fff44978126009320f1a569783bf94b9e0a2e04c381df118fcab2d4d6682cb81b1c0785471b838fc0ae00c6e558e8c17829023ff85082b5ce0a408ffe04e387e8829023ff8138e3a3e1ffc12c807d51b98829023ff8138e3f6a08d4852045ab218e15ac28c1e074b031b91c7ea65446c701440fbac100516acad5a4497012640e640f175a750b56431c23ff85aa485f002f881fa1409018220802846a429023ff85a76053442880b50d104e086a0435810d81d1e881b040fa6018235211e91b6e8d8e071f831b909dc09de5a752d051bf72d3346dba36ed1b1c06cc071f8392cbf9c11a90a40847a42882d258290222fc5a4c8dea46c7036bc0df80e3f168b8466845f89fa8235211e9115404f04379237991b1c06c8072381c80bf9c14810a22061a132a0c6e829a2277c637411a9122e09160224a233d2d2c36ae117e1800119f08af408b0daf46db236380d980e26072383918dadc1b280e4258da0802846a45ab218e1183c07b44637238fd1c8c8d8e036601b181b6e0db6092cace685ab22f18179c2dfa0802846a471321c511c568d8e036501b301b5e0dba06cb8233d08d088aa022b1319851fa27380a040a17049b0b29d0bb41ae844bf219a80d0886854687a6b090d14068c035601ab81afe0cce0334033680a480d5f0693834dc0d720d3e598306d446d5a36380d9406c64ce72c124d25acb98200a11a90a40844e044f03b3d5cfc16a918de8fff565587c1c169e8658063f2325c0be804ec42da266a8151c2a9e57760beb05f5030acb99411a90a40863847ff0b21d164c0e8703b001e200fa007e207e3a3f2c1f9c8ccb051fa1481541c1ee0433501a280d18069906bf8271c0a58ac8042c30a13d0ae00fb655dd964987ff0b1fd0eb2078203e003e3d39ac1f32349679461ffc2c79076503c681f541b981fb70b565635a2ddc0b780ec707eba7b810cd41f3e433c01ab81afe204942c316f28200a148116acac3b15fca12640e640750078f81e451996b17e118c233e147e8520550707b810cd40678034501a300d3206ae06bf8271c5824852c45f3028a8588ca9e942b8016180f0aabbb077f25968565c982a182e871c471da1b201b2c06f8037f0b0f50b0c49de1ffe9f18353b0401451fa148116ac8a6f029c014e80fb28ccb16068a8383dc0866a034501a300d3209c70493814b114542c1245f30305d0e388e3a471da1b200d940d96037c038580e4206fe029a22c6c0c708c6e432901451115617b115df1c9a484aa261d133e20733da9056c051faa8383dc09c3d4335016180d14068c034c835fc0ae0052c47cdaaeec1ede88c60315018d931062c1e147e852055c3a15b057322ba903a601da4541c1ee04e1ea19a80b0c0678033e01a280d1806990357035fc138e05700493814b11f7c8a2a15dd83ded118c152515e921144576e8666466b2333819ae0d26034919ab85ab218e108d098d006d7a1b611b1c06c806ef037a81c4c180347270272c095404fe4ba4a18b018ae061205bf2192917dc8d0a147e8c6f4b88828b959cc14810c7084510455822b853908d8e06f781bf00e4c0534428a281400ca48d0a0802846a42902332c573a844e044f01481387a858604938a88023341481387a858604e3a631829022d590c708c1e060f83a581d9e0fde4665831a91c7e8e4646c701b300d8c0db706db0496532c4148116ac863855b8a3078183e0e960767816d80c800fde4665831a90e408721436401b280e320e3a04e38748817ee305e0802846a42902ada1089c076946658accd0b0c813e0802846a451fa1481569a886a04358239c0e988ccb150707b810cd406990296228a80a4089c70493811211b548dae4cf8a1b200d9806f8038f280b8d2584b200a40aa0e0f70270f50cd40586034501a30124e12081318873bc32fa0fbe460ba2f983934a0a1212b098713818c7e8286047189039a50822919c285f31a718d259d1b89462613d412c148109c0aca2313618da0c708dda0723a50284ab01108a96c67e4089484494200a11a90878087b085e0416872381ca958dc15c4a29c184817cc193a0a40863847ffa32581656064a45a7a313c0c000a3b059b8cbe8235218e11b6e0e470395247d85f3864e831106e5c31945d8420f411a518de8fff459f13be8cc805b482d5231bd187e0621063f230982da416a93fa831be0a688520431c2279d09e08c3a0d3404e6921d894f87ffa2b687df42d590bc805e816fd0c6f47ffa16a5266416a23706a8f617960c0e0603818140bc269c620488e474725236380d940dca038a1b76954f0604c0802846a4290218e126e6144d0234249781b5e86d846c701b201bbc0dea070d01b781bcc0e16154fa2978555e2ab50325232d80cb42ab242c0a118808c008c6020b211e909cc04f04279220fc15ce9b5e0c708c9e064f857a831c232d80cb4161208028b56431c229fc0a800b7e420b21188554004e60279230e815d4064a465b058283161f33954d2a828c0984dcc08d09ab554950401429024dcc302604684a8e8497821000daf436c21b650aac8d8e036401b280a800dde070d01c441bcc0dfb020b214d108c4a94e0802846a429022d590c708ffe03f404dcc3026144d02342547424bc0daf436c21b651b1c06c80365037781c340711036f037981bf6053455250a94d08c4046004630105908f484e60db5013c109e48556441f81298187426d745bf2192915ce0ba7032f05818235218e11ffe85a215208192918741ed8096605848200a2d59152c0a9705bf21059187652fe187405980af50638432f019702c2417204f3c2b687dd44dcc3026151d084013c28290214b824b2a65406dba36e91b1c06ca037901bc1514410050dc40dd7026722669107e12a2115e061c0635a13c90c54139a18d68db643660e4686d7a99251b1c0e264b6f128f0c950638472385f04f56c11a90a4088ab023d228dc0a688dfb436501b649ed42a6c2c241001147e85aa47ffa1490149c13aa4d6105d680d7c8d7f4360233380cd40cd7034001a700d621ee0105506e6c12fc84be4f91a169053e2883a024f072e4553c10010b54840c4250210a417162a9e10fc7e8217ec68ee0a40856c14ac8a675508829db14c681da81dac1c3d149ba7f281dde8ccb4f93046a429023c180ee2a93742ed07f28124e07d9466582c6c24bc2825471fa39191b1c06cc06db836d8c12c100108028469423521b181b6e0416423d210900908040c4ce104718200a2d59534804c24260a4d1c53588d8e03630371c47b41b74020b225b9108c05d80aad052046d781c281c3e0468424901240289280be1b948dce46c7036581b6e06da092c846894cda15c07cdca6340ae01dca1b9486e646e7236380d940d9607130391c1c740722092a06218304415c14c4c66a015548a8f5093040042d524b2052e08494049581e114f96185454a181481124e151346af233680d340a3f458b068754d1216990c068604c32709b1c51470401429022d59387a29604e2e89bf8526e9fca02ed0a585125c077943c8aa0b02614a3a1494c1e140f2ca8e814a18a55d509c9fca46afa9b70358c28fd0a40a84d07df2249c162c26860c9c268752d32180d0c0983cf9363823da0dba03d791e9c87b8450ba00c8fda238990e288e2b46c701b280d980daf06dd0365c24b20b162fbb05aa47ffa71744dfc1c7602d4a16a1340e8cce034e1c6f82d5231994cd818ca0c2816d20a4089271492a6e603c84720c2a2686ae4335034ec521e2912471321c511c568d8e036501b301b5e0dba06cb8a44d162c5a664cb01e72522026610f390b164d9904004200a2d591c8e8e4a46c701b281b5e0dca036481c5051f00aa649c8214f01734040c45bf21090082ca89c03ce216289f341001080285aa45ab22a3c151c040c42da220b816fe041645bf2a3a40f38858a26ab04b425f70a3f4290229981996102446070391d1c948d8e0365037280d920714146381e401f7ca03c0a89a1e711abc9a3549e884bed36ec23da066d01e9136e80f6a47ab21a68142e15ae1ef728b3051fa1e10387a07964d1aa4f4425f69b7611ed03cf936e80f5e47a72285c0f708a2b1006214b1374a7f2a38ba27cb0a89a1001147e85aa46af233680d34192a449586151346a93d1097da6dd847b4077a4dba03be91dee8a170ad7077e84a51a35833406a9834e234ed199c066a035703ffd15b6a0d20a408fff449384bf50bb40554434e234ed199c066a056d9d5382902271c0a40a879452f014c414ce10244cf8839291c9686ca036601b241b768f0637486e360b54895f42e71a75861d064a8200a6ca440680c17460b2a1a4155e9453455721500306a38ae0e048e064703a36380d9006ca036301b381b6e06fa070d01c441c4c0716038d0391c30be0d9b070b01c400e320dfb29fb0a3f479b21fb9140e682e16368a3637303efa0a40858c4d950d27433406bc8200216a9081885b44fe51c1f87ff0a10125903f3e138e3c6a25900ffe03c603e380fa8052047ff0138941bc163133f470f43cd413093638130619dc06be38470dea46f5a36380d900dca06c793958665837291b9c8d8e06cb0391c0e44063842c5124d833c01ab81afe9b8a080085aa4cd402a3cd6242fd933dc19a00cd40d5703571a3d8234a3ffd0d4406ae0dea0abe82b807ea4fda4259c5bf421eca90c1005082ca6a009832050182f0520450f812844cd4162824ee203d46372305d1c7e85f906c7018e11c340e470bef864a8235214810c70858a0d070518818dc97280cfc838fd0e40872146c701b200d940dde06f3039381bf60534525f028dc0c94847a42fd26f7854d058482f523cc82a312eb82c50683828c4128c4cfc838fd0e40872146c701b200d940e470395039381bf6923a0ac485960595811c54e0031fa0d08a7c70d0d0ed742f5267c8667019a819dc06be03571c618cfa05b4876f27ad938e27ed11c4c87144715236380d940d960379036e81c9406f1122b867e4cebc16a9173c0a8e02a922ad856b41cb93d5429dc17d4158208008a3f42d523ffd0ed8877403bb03bbd0ed40770074d03b980ee486620e2e8667c3f94276513b42293c0a440a4a050306f74476e8d5a46ada1ab9199c06680335033a80d100ce7067b8345c0d4206b906c3034ec4eec8b2b09e4016d1151c0552429e01031114e084a0425899acbb0416a918de8fff463f216784ed40c5f4d37230bd17f60bea05c518649010a2fa939e463a018cca7640c651a0c0d7d0c6f47ffa9d75199c0d5a02d4a62782d44100108d28a3f42d523ffd0ccc0cea067701a9038c28d5b43340339c19ee06a1035c836184e52271f139e22cac0a1c13c802da22e7c173c0552429e01031114e084a1335861a4238c100118de8fff463f28085195c0caf061f8188014ee055244270103108bc082f02b021589159e05963e5506140613a0218667019a80d7c06ae476f0fff459582fac184e193a17d40beb1010a6f08290218e109828dca46e5a1b991b1c06c80365036dc0dd00dda06ef038981c8e0de6038c837ec1c7419f9026209bd448ae05344d61920e851fa2fac0a1c263a0cac048515af06664334a33380cd40d5a033c035fce30c1481144e504616ac8c3b0c18a30ec18742fde0b5486324318a682c0b8230be313a3ffe0a408638452d265c8c19071c82d52152015548b9b15f71cd31fff05204258028d826cc19990cd28cce0335035680cf00d7f38470459120f0b5646e5038fc09848c6e431b22e5c91ac3ffd0b1015251345a1569363c99244c8485304c9b16f209b9810050a408b56431c2604c343a980d13448130547b41b740493851342d5213d946d7a1b610db28d8e036401b280da40dc7037d038681c7c06d1038c836ac1bf6269a029a29a80082c896e44a502eb932b4100508d4881a042b82239090221fe080286384fdc09a450968085a042d816110cb8316a0802846a420b220fc111c8917088b16f211e60fbe89b98603430264f460a4089270c9c25a64289a1a1d49ed250949cdc9925321421ec483c16291edc7e6860bc14d10df88dfb46c701b280d8c0db7036c97dd82d526e7430cca03b4319212f917147d46147e8438050d88fa858da5a282d5225f9097c9b52449da535832b04f982c605f54e49c92f80c9485fa46b3099a428e18278278a11684a7c1630beec17e0d31c1821194e2fde0a408e3f4390a36380d940db706fd98d58290214b824b298dc28c50daf46db236380d980e2607238391896045090119e8462095504af8960438990e288e2b46c701b280d980daf06dd0365cbf3c6b082eb46d4a26e696de0802846a4290296b910d4086b021b01cc40e7c0e86040d8207c1cbca5c712e3225bc4c02a5b747132389d0e288e2a46c701b200d940d9606d781b841bac06f2037e038fc0dc80ddb06f5839280de226080493a5dc83150231827f4148114540a5a02970959c4a0a25084bc90a3f4290254402518934d071fa1c810e428d8e036401b281b8e0dda06ef037a80dc40dd706fd8249c4bb88a2a052d097a01cde85024bc908af0a22a119913ec139a147e8e6f4b87039a93dc08a17033501a64baa428fd0a408534450b097500e72850012e7971783150231809fc846644ed89cb851fa28ac3d1e89560d6104ea9097c9e911aff25c512d60e67851fa1481137409bb039b239a9304425b70946238fd4b6c8d8e051d81800fc944e005ab418e11c7e872046c701b201c8e0dd70a90864a92cf29688773417a8b79411a91c7e8e4646c701b301b6e0db6023d222ac23342d5937308bca02f017fe85ab28f704a0285da05e50178016fc8e264713a1c511c548d8e036401b281b2c06d4037901bf01c7e07260372037ac1bec0e5606dd039280de2137303b501dc01daea51712a10950c1db4a55545150959c0edc8956025f21a1135848cce0348834a84ad40edb42720187013de861e18d70a3f450d014312b0c14810c70851c0315019290c3231ae08d28c6f43b7294e50d088cce067701af808e28c7e4242032ac51f428fd0a40a54a04e583b6d4a96076e451589441142c7f9e0c54806a0a408638430e031ad189e064a42889fe784cfa53d851fa62050a00061c11e1076e929da67e522f43b6d49a094c60b549b52425f262240cd8895b066d035982da428fd0ed88a170d74224d80cd4097e434501a300d5c0d7f0d612261c393493aa05150131910dc0fff4cfc811290c08057003b924f940abc2d3e49a828fe189e05a00230031ad08cc8aeb160d04004bad06b0812fc84be449d1b848315023184ff428fd0a0005021eaf061c045787b60635c6b0c3254544026f61462127b2496449ee8e4746c7036bcbeec68d029045090960428fd0ed40770076ba8a35363e20b70946238fd0e40872146c701b200d9406d206df8371c0dd00dde06f5038680e2c071a072381ca80dc40dd706f301be01c2c07190727037ec499e89ba04dd83b690ed899f9491d0520431c215c033f20772523da923813140eda525d21870143e0534525f019290bf423f40c11046a4290214780a38616e08d48a3f4290218e1310209cb076da92800a688a1602890289808f4864a42d00313c278a201a03b7228ac12ac1e8f4d6104ea9097c85dc312304014235214810c708a5a1249819290a3c047a443d85c3910340445111d05fa0a60854851334843c0951046a4290218e149068a5a051d828e80c94847a430c817e8a08c11a90a408638429a21448144c047a4c40064a8234a28fd18de8fff43b629151133e245e0c4083b6d3dc08936050b819a80cf0068a034601ab81afe098709d501319131c843805f58157808e28c7e459f8b4f8290218e10c382457029a290c90a225f7a08d48520452d18618200a148116ac8638476d2908c0c108be612162187048648a5a121c8192929820ca605bf218a04876041644a782a6809e285d9427d04e68bfb011682bd4148116ac8638463f8147017ee84e62f6d046a4290218e10a688510028899bd851fa62041db69ee0450b819a80d180d7f103a1095851fa1481180c17b51207862041db69ee0450b819a80cf006990357035fc2754052c4f5028d08145408f63087046a451fa14810c70a3f44627832e817fc0cbb029a228580a20047a51fc813980edc850004ab028ac3584175a0d6609778200a11900b0899af4216128f82352148116ac86384325218050a220caa4314017580a688599023d25ee812341612147e85024155066643362333819b4068406b306e6c25f417a826f68f5208028b564260a1309096404b1275923cc47590c6e431b22ebc9e942dfc151c16d208620e7b479505700fd49ff982c502d5947648bca02f002df926e61cba477e8f020c5431ae0ae06e0e27548ede1ab486ae4667019a81abe0d3b0dcd86818e0f431bd1ffe85a94c9b05a891d8a5bc8397415c044fe137b0b7908e7d457604014925051a02e448608471fa8a251b1c0e470be2225282f48105a08008a3f4290218e11dbc233342fe030182f5a924a071fa1c810e428d8e036401b281b6e0dc706ef037a81c8e0e4e06fd867e42f6a0776076ba81440ed40772477301dd010be085e020621999199e86694667019a00cd40d16069781a801ab40d1e06a5019e00d140d7f0e11a4ea8153c055011ab01db1130c235903252313c17fc0cbb0300014d11db48a1f04dd0272c390a201a0edd05204637a8cd47ffc28fd18de863847ffa26ec468a0c7e4655816780c948b4f42b4a8d09156e055c0525025d826443ffd16560beb45810469451fa31bd1ffe8c96063f21678169e8b2a02cb032a908e28a1630f70c960513182f8d9581dd0363e060845f308c05131605fa0200211a90a408c6f431c23ffd1daea05103b501dc910be085e0773010310ccc86694667019a80ce206a006ad019e01afe1c2349d5015402a20128c4a31038fd1b1c0e4703950192919560c7e459582d3d0ac493e5421ca14789abc8bf51b1c0e2609a6a2fb871f88a38ba9436dc1c8e19f909f303b7836560774076ba81440ed4077247730100108d28a3f42d522d5918de863847ffa1db11376085f042f010310ccc86694336233380cd40cda0350035681ace06b8033c035fc1acc1c2349d506e6c0aa022c042cb02cac08e28c7e428c832ac0c948bee05bf22e680b68849c02e321859142e05022eb5046947ffa1589169e84382825040145ab218e14544229046c7038982e448720439121b201b2c06e2070b01c641b9c04c24dbb02e5817ee84a9430c83298084208460af50520431c25e100bf406364b91238990e288d8e0365037280df80dba0725013090c948996032e1fe7871f88a310c3231ba42508a0a16ac8dca038c175c85ab249d116fc872245d7036581b9c130644f6a27e101fa735876fc18e10c922182433f0638511e088e816ac86385130219100f28a26544e7085591c4c8e2750a5036380d900dca071b838d809828c1645d70601910483d690c381b764be10c6e90c106dbc37521b14060ba30592f5a8e3f439021c850e448d8e036401b281b2c0db7072381b440dc40de606d58373833f217b502252891536ec816e08028792511fa1080107e045a30f50b56443fa6ca8cd1418e14470864910c121a28e74088d537301cba147ea23144dd86e603b646e6837a21d451114088a5139c20a44b648edf9104a2278dcc0e9a82a7088912cb23b7e37301ba90d8a0305d182c8be602fe049d11c7e87204390a36380d9006ca06db81c001c340e4706f3036ac33f217b5084d811290892886e02202204871326dbd1b1c0f5a471f9636851fa87bd148e0526029403b980ee0076c476d24b6919dc8cef433c233380cd0066a068b034783dc084c8425c89a6820023ffd43a2a051042f821781dcc076c476d21dc90818856e03332333d0cd28cce0334019a819cc0cf6068b0356819d6067e068f019e01afe1c2349d502c38a15411a9147e8fff477301dc00ed88eda43b923b6d0adc203c4587086d50a520a4a0280058d50edc8cce0315034580990849a0cd1011e9110c046402461ce98f70219a80cf0067c067f01a301a3e06ae06bf84ea82c6a8cce067301a1028549af14675a6e6d0cd01ac20f60a04544578ee7823522d590c709b9442c9016500f60a0454e640187008b40c6e471fa1c810e42872246c701b200d940d960713037fc1c2c0e3a038206c802ecc8c1742e505448235214810c7089ce105222c780b240b260593816500e840e87075f01d801e1c0f8607cf01f841f9409c71094084ec1e5ea1624bc2031b90c6ca13d4713236381c6e1785182d040150ab23899342a8d8e0385038dc1c7e0c164bc82211808422bbe2d7486ca071d0305d182c9274439021c890d900d9603710373902dc10051c4c9a1546c701b501b940e37071f81305182c979044d7020fc447c6db9278c4f46147e85021095226ec137407a047a7a84c01dce85204493a0b5836a236b91b1c06cc071301c78847482d041d484860d8c8d9746c701b301c6e0e3f07159481851fa148141fe07a0450b824d83dc0866a033c01a280d18069906bf84ea80a588ee7449385d140f748469451fa31bd2e22051605170261c08e28c7e426327269359a086e05f3068e47db410050a408ee74493882dc08948449421e083bc082c86c646cba36380d980e3f0715928c8200a10b008c408cf4b1e85828200228fd0a4085aa442f821781dce840c449381999199e8669433625d14199c06680335033680f7486840693034780d140d660dcd883140f408a17049b05d690978851604ad827a82ee285b4461509d684c582618416e04494220042081e9ea0b543632365d1b1c06cc071b838ac84741b512d7a36ae21241006080092da4677219e1199c066a0342019a40d6220290200216a93736188904bf26ad025f480fc40a8209f40d304380f50098782902271c36de1ba90d8a0305d182c8be60bd6a38fd0e428d8e0365036dc1c8e0dab084d8806c40b00a3f47ffa6e6033f207760dcd03b980ed4077403b621dc90ee0072e074d03b690adc0a17049b081c925b48cee466703458367e1322275404383d41044a4224a21b808801095468b233380d7c13aa2c6b052044e386dbc36280c17460b25eb50e4087224364036580dc40dce0d88a2d59098493392ea704014235221a810d6223e0802846a4227204f8dcc0770898b86388200a11a90a40845004730271cd9f415b0e11c18701c749ce718dd046a431c21648164e07b0430e1ccc829021384dca449dc60b480b47ffc1ac41af480de333e18c90dce8c668364a6214ca0c1b511b568d8e036501b18d914100524c611aa0adc72aa147e850e05f5864e842f1a538637a3ffd184c0b2f063f232b85a5c2fd900ec16a918de8d5f035f1fcc843f068f04cdc67a851fc100513f684fe442d096b84558907826e052c8235238dd0e3c8d8e0366036dc1b5c13b108f51fc7147f0c6f47ffa35dd1af49fc14667019a80d7c06ae0fe98c7e836a236b91b1c06cc07130391c0e3c1fb4276b1b7c0ff9236380da80e370dc1a60a49dac36dc1c8e1b834d2913b582902391d1c968d8e036601bf01b7619f90a690a3f47ffa143814360b2f34e105aa4637a33b90cf0867a4667019a819b40d77035881b040c648c6646139fcd85970b4e8290214440c3413ca0a40892711970614063f230f82da416a917740bb60b690a2b0fba27db01af492da033513db8234a28fd1aee8d7a4667019a819dc0699096d126c8235218e10cbc091a147d0b5642f11faa85dd1f7487130391c20480b5643052305d174c05e616fd0e26438a238ad1b1c06ca036601b501b740d97370705204fcd0182914bc053105339a9e871ba1c791b1c06cc0363036dc1b5c6e0e3eca14821bb4136a18de868446872333819ae06be06bd831990c6486200311031f9184c6a320a409eda0c71046a4290218e114740a3b023d236dd1b768d8e0366038dc1c9618270c150db708f505aa4637a31990c6486140613818800c446afa0b548cee433c233380cd40d7703589f55852f014c414ce19f10891040042d5212500e600e9e03c083c1c1e1e0f16078f1f4f83df01f3896d431990c648614031105b482e805b4845f891b896d233b90cf086794667019a819ae0684034e019a40d621b9b04bf212f93e3a05b44f349a7d829022d591ffc0b7703a303b1c0fd08fd746658271cf3dc32ac63f425a84ffc11a91b5e86d846c701b201b6e06de0f94047a8f930469866f042a821f022a8d32433b819f6090e08e305aa4d7407c6c3e3a05b44f3484a0820026ac82d5410013122893a34fb0469451fa148118de8efb450b83b590a588927051501960090c0534463f211c5192c08f60a290c6f4f8082cbd3d400c9a04c39c9a8234a28fd18de8fff4597011f018fc84c6428c09878457814811996061c058d815e50e148e16470ba1c311b1c06c806cb01b301bbc06d80390037180de804664635a253c13cc84fc09cd06b10dcd9ae886e3825acd50c285c2964481c32541990198c192a0a4085344279227dc273411a5147e8c6f47ff024d8142e17110f50223583d7c85de0dcda357d0d648cce066b834980d6c1ea74349017d9192e5cb208d28c6f4d7426bc53d0a866a034221a152e64868c0667019a0192e04c843488349c11ee66ae08d48db706ef037a808f489cb34650a3f4342034581a5e09774e4d21340296411a5147e9e990dcd86ba135e2866a3d0f0469451fa357d0d628cce0335034bc0cf049b20cd406b137370a3f4515825580a589ac2025f234bd33586e6e0cf0126b35850469451fa31bd35d09b070335031f90cf00699028c1ab6829022d590c7085f002f88323c0c900eea43052249ccbec2d590c708c1e060f81f791ddc9d22058d8c6b8200216a91a1c069e025f225f90ba2083a0aa90dd646eba36380d9006c606db836a8dc1c4f0c51fc16a90d38869e46670335c1abe0d7b0d3a85b4851fa14810b548c6f4edc232fc19960a660533878f916cc0b67060d018f01d960b5a05af01fb9140e743a08d28a3f42d5231bd1ffe9e0642d8816c817b40c7b074581d841d8c0f8b03f081fa40b58063a07eb24091140e0bbe0f0403edd3c1c869c469d234ed0d3c8d3e4667019a00cd40cd7066d033b80d7206990357035ec1a1e05a942d42319912fc85960617a13a0d574100115568aaa429e06f74151e10320ae012070ee91dd70eee077e50e7c0eb707bf83e780fa407d607cd240910ae012070ee11df543af01e1839706f42080085aa4ef7a1d38100e0b5b3a7104004234a16a9387a8806046b81da1177c1d7d0ec4a1a710d3c8d3e46670335c19b40d5f06bd8343cd3bc28fd140e07d803b401e40e1ec28fd3ba08a0703f301f600ed007903905040042d52771d14d6053603e701f61154c8bbe31d11dc443af01e18e55410013b781dbf43a70201ce9c472091d7c1d9e0ed105aa45ad863740ed0720a08008469451fa758108140816044b023781cb60eaf075f01d840ec40ecb03b303a6939c41d8a4ed18768131ba767e147e8a070eb287688ecf06e603b4414810b548c6f47ffa2ef8357409c702d4a16a116561d8b02da2357d0d628cce0335035dc1afe13310c650b9a32ed1bba1d7505aa4555a2aa914f68d36469ba33380cd00d5f0342816d10ba212fa0b548fff4eb8219a80d5c05a94eb6831991af68cd7068701a78dcfc620c31b416a90d0c0d3b373f05aa4637a17100c980aab4597a34e90cd0355e147e8500028103aad3a881d52080085aa4ea8229ac0a6c07ce03e883eac154c869c469da33380cd40cee035f01ab8e11c10010b549d25474f81e181e1c0789078d8201c16b61d384dcc076a858d81870115e0c6e471fa39191b1c06cc06db836d824b208c608cd0a3f43c82281c177c1858434221a150d0c8d0f4667019a00cd40cda067701af81a6e06ae069f07184e494746d0c1807e9387b0e3f4390a36380d9406c606db836acdc1c16a918de9ce4460d018f00e940ece03e503f280fd40b5a05af073b8e86c73e0e83428fd0eec9d0945039cfa8e7d8741837301fba08008bbe063326a301aee8d7b46670335c0ccc069e0e47840c8e7c01fb916366cae08008bbe063326a30097c8d7b42148335c0d3c2aaa0ae06ee2147e8fff4331073a03f7417302a244b2c2c246e603bb41b28390c3ffd0a8c65fa39061ca5387b0529051fa1490149c13aa4d6101af91afe8cce033501a700d6272fa16365b6e37580ebb373105a942d4211a518de8fff459d02cec9c1431b90af0872043640e1685fb0305d2f7c68ee0ccc866c4667033680d08069c06b3016a937361ba2025f22aa90ba216d208008d5a4357233380cd4066606af81a181a761b9b0555a726012fc883a08191c824de206f411ab499ac38ed05aa4637a2f680bdc0bde063d83a2c1d8c0f8b03f086fe0e4cc24d8c4d472247dbc10010d0c0d3b025f210a455541630960429ec555c6f9020046abc55541001147e8a0705df02aad107425fa0a4089c70dd206edc3ba428fd14566c56380270f638ba1b9b0e3b071f119dc9c79389b1c614e3621af90a780cce034e0aab82d5235690d5c8cce0335019981a7619f40555a29dc2da4100138c286be46bfa33380cd40684069b01a700cd21c5a081904694637a3ffd275462fe0d6298c9433517c58200228fd0b548aab455521524085204be44bd214a4171605b44c648a7b8200216a919dc86784667019a80d08069c033481ac408189b9b0555a2aa90a920429377904004e0886f4038561c350e11a33b9386419e2080086be46bfa33380cd4069c033481ac408189b9b35591c1c0e11a1af91afe8cce033501a700d6270861ffe93aa27131b9b0e0f229e8555c16a937366e720b548cee433c233380cd4069c035886e6c155699a8053d05b48200216a91ab486ae4667019a80ccc0d5f069d86e6c15568aaa4cd402a3c0b688a7a081905aa4637a17b817bc0c7b076301f840ae00fb74df7214f037e81bd11fad0a3f450382ef837960aab4de91bc68200228fd1ffe9bd107eb21988140e0bbe0dee81031151e0aaa4dcb21a71109e0cce03520ad68234a3ffd0ccc86694667019a81ab4067802d4a16a10b2c504a241234ea37301dd208d28c6f47ffa2c7c0b20169a0800841a041b025f933482aae0a78684a13ae128208d28c6f47ffa2c7c0b200fbf02d3269c8dcdc16d1171625ea0ae012c80dd201481124e12070cbe84ed51c4c871446c701b280da80dba37070b1b37530ae615f70937131d1b140db78305937204ed62e56357e1b2e906136f905aa434201a7012fc8b8b155715050b5519a80b691b8f0b551b981dbd0b8a12fd0b1b2de51b540b5504be4cd20aaa8db786c50182c907d4bde17ad82ef017702da46aa4370686d446d7236380d980e26072381c789dac255c2064100508d499f909d88112908929aab08f506c64364a36380d940e37072513b5897da6c70261410052cba2d5a1ffe8ada02ce05a68db3863885ab23059182e8bab31090401442301158278438990e288d8e0365038dc1c7e0e4a060b2305d18dc86364328122385ab218e118dc8636461b8186893dc25584c3c2e6c0b9c27be080084be44bf22568127410320e289b183339040146e501c0809828aaf45572216c9dbc1b191b2e8d8e0366038ac98b421b8225418e11ffe85a20d8a03059182e97ad471fa1c811b1c06c807130391c1c2c071009da85ed40af08ca6166d16950eed0b96129f0e3746c701b181c6e8e3a46c701b281c4c0e0709dc8401871ba5af471d4265c2254100516ac8947025213978365036e8cfcc1100224c2558269448f828d092e5340916f21daf04004234a10c810ce263e147e8c6f434c01af0356e14b20b5486be46bfa33380cd40684035886ba1097c897e4735a12b0a1343ffd0c42059c02d5231bd1ffe864c06131a74822204da86178c6684bf21270080085aa44bf212f9126e04ac04ab9ac4833481a180d62097e424e1ac185ab230590c148b8e17ef046a45ab218e11b6e0dc70374037681c8e072a023d213100c9486000ba601369096c848c05d78cbe821c17f98200210050934093704f32103108b40424082d1a830b69060009b31706147f05aa4d4205b482cf065982da231f90d62866a1aff05aa46ad269f0357432bc319450c0238c540c6f3424e834fa16d21716049e02aa210a4206411c5090c14b2151e2aaa10f40886082d0db74976036e91b7686ca036601c501c966a4208d48db7085599fd8cf8844a856d85a8829a2363837e42318162e19fd44ffa36381bd68daf03640363c0db85fbe21004ed60dd00dda30690456082d05aa434223439199c0cd706af835ec341616d2350010021acc840c466d066c84bf212f9126e04ae08190cce03350357c0d0c0d7a02da212f90ba018ca169c85b44cd60d5a8d028b568c910b4e8905031bd0d7c0d8a032c8c7e833506698bd8a147032546188334c1e720ab215920b34241e1296266a08d28c6f47ffa11c008d80c763489040145ab229bc0a720f9b45fb1a1f838f21b301b5c112a10be10320e3c86cc1b5d10754cbe81b280e2841f624bc192a15b63ffe115e0b1608d1040145ab229bc0a721592285e8698434d219a019b40d5706af02cbc2d4c68dc6ebc15c010fc2b2a15948e0f4364036a822546850723c2669135414d2117e13fa08d48520431c236dc1bbc0e470cfc81929098486e64365037ec0a68851c028f0139808f4845909e10570043f184e8c0684c286e52372d1b1c06c803740375c1314266a1c4c8d8e06e504c282d5231bd17b60bde0ac1058a2a210d5a0b530cce316305aa4637a3068183618c632583ffe14ee2aae16fc8e26438a236380d940e37072504090305437a84ffc16a91f4c0fae0b69046a429021244124c11ea1314133a08008fff42b718e3829021b510dac8d8e06cb0391c0dfc66c6137409bb1e750b5642f622df92f8038ba1bbc0dea04e589fb8235214810a24047a422201361136c84c9026501810cdcc11a90a40863847132389d0e288d8e036401b280df80ddb0375014d1204004c4026c2136508880600023d2289c325428fd1ffe850c02cb021bc47d411e90c948c4f02d00cbe82352148108908444023d214480a6884d4099910240a69044412370dc706f5025ac4ffc33386afc272827541001083829ee1ffe8adb32690a3f45038ed78687a336869f414810a20045913cf0fff46bba64c46bd410051c4c8e2b46c701b300da80dca06cb81129089284c149d904c2831083ffd0b38054a15f70daf06dd03928119690240325222fc0a38047a428818dc8713238ad1b1c06cc2a5f059c15f711402259040142b882f582534044a485404168cba063a0c9a428fd0b548fff42808281c140c194402d4a16a10b2c0b2b0ca802aa9173e19600c91233380d700d7706178c5f829022d591ffc0896072d83abc0ec4076443b303a691d568751449382c582e7819332cdd0c6f434e234e90d3c8cce03340335c0d7c06b906bd831f9185e64d60d5c866a069d9934836321b251b2e8d8e036501b301c6e0e4a0715907d858b06034260c2cac969432b862fc2a3855542df90bcc599e199c066a0357016a50b508596059599228200216a91ab486ae4667019a80ccc0d3b31cd04694637a3ffd19dc06be25b905204637a18e10c648c6644bd83118187e061203bc21df918fc8c96061383be9115e0a1f02508279d0de48de646c701b201b6e0e4706fd049642048064a428e0534861f8afe8c750fff8637a3ffd1abe86b14667019a81ab40d7f31db0c6f47ffa1a711a768cce033501af80d5c05a942d422cac907c16a526cc16a218de98aa1fff18df02da22ed815548aab42a4814f0206429dc17742aae14ee62c20a408e26438a236380d9406fc06dd0496429a415200c420aaa496706328723a392d1b1c06cc06d7836ec24b2119a08d28c6f47ffa357d0d628cce0335035680cf00d7f02d4a16a10b2c0b2b25b905aa46ad21ab9199c066a06af835e80b688bb60311063286ad1513851fa31bd1ffe866205dd02aad0d388d3b434f233380cd40cd7035f01ab81af605a942d4218c916564cc60b103bbe15b43ffe310437aa30f828fe08d2846a47ffa2ca80b2c09070238a121023d416a90d7c8d7f4667019a80d0806b102da21778c354395d0d941c3a243818e22f4a40920b922dfa1c348d8e1c7f185d1daf05a0030013dd86afa33386b54285c4c741464296414811ffe85a2030e031b90e4086c806f3038580e2009e7493d015e90a202cda0b4011ea2ff81a12127625fa167c2b5e165617bb08e305aa4bfd897e84c3898e8595864e8c2a8a3f851b028e8c2dc38981c8e426e147e85021db7047a427301164279410010b54892b30a90a071ddf040042d5224a812ee1de220484ed62cb6392a2f7e159208d48520431c2289c0ca4047a42bd211801c2c950308cd05140a690520431c236dc1c8e125909ed219290db28a3b0365037ec29a41b30725c1458238c2a5c9bf4131026cc5fb8a00c1b2072742df917fe182218fc8caa42cf144e8200a4dcc268e60521c9686cc1b7705fa0c95180d201704684467a22ac968c14810c708e264713a1c511b1c06c80365037581bb60e4a0a90819290c005ca6082c86c64364a36380d940daf06dd13da8290237291b9c93a546c703658092406c606db81b68beec37781bd409cb13f509fa4bfe8daf89b98b7e86c70dea86670cee8be682eec2da428fd17d6050e131f04014211021184f3c18e118dc8636430d12368a3997e7838121c111b1c0d960363036dc0db412592fbb06c64364a36380d940daf06dd04964467c5f1c31c418003254100508d488cf42342118008c4047a422a0416871fa49d8a124357c2da4100508d4844e0228023989ea45f242d54166423d41a11145c4b4212fc85ce12ef0cb7065d058186bf93aa826124951288e373a18ae192a1b1c389a182e8e0f4364071c894d8e3f828c8c7e823521481121e09160a690b9609e30b56431c230d80c3241de08d48520423f0241829a418e118dc8636493a21864196e0714432521b287254100516ac97850bc8238fd0e448d8e06cb038680e340dce097da2eb80962085a042d818050c708cba065b85848637249d10c380c360713236380dc20dca025484c282902249cb4cc5df91c7e872246c7036580d8c0e262ec50b56431c218d924e88cb705d5838991c4e8d8e0364037281c6c100b0c030469451fa31bd0cd2866a033c035fc08e28c7e4286028b8bad411a90c70859205938aee86e713d183340cdb8234a33b819f6152908e30bf745cb04c2851fa19990cd28cce0335034bc1afe5c02172c12a60e300e37071f8182118dc8c3617ef0401426d2215c26cc28fd142e09360b9909778200a5cf0290a8e3f4723236380d9806c606db17358200a38991c568d8e0366036bc1b2e08cf4234211849b441a110d0a8cce033401a441a4e09ca13ad0cce1a5f0aff0aad0a3b09b50e474725236380d940e3f038a148585ab231b90c6c9281461b0391d16fc8d8e05d78372897dc4b3c6ad41cd909b484d845ff84b685fb82ff8304428fd12ac0a2b2e150b56426621339172c12a2147e8a17049b025dd0d0886864667019a80d7c069909d5052c87ff03f681d1e0f8f03f4051f02dec16934b5b12598200a14810c708a672dcf04014290218e11ffc16db07ed03a3c1f1e07e8049385a4d198c066403252391d1c948e4b46c701b280d980daf0364836ec9fc4100508d48520466585b242d72886a043581d181d2c092704e3822390da88dab46c701b281c4c519208d48520431c214200a1207c607cb0249c138e0534437e237ed1b1c06ca071301c84946414812c7609272d630dba46dda1b280d98071428a9052045ab218e12d2685f002f88271c0c108e37471d236380d940db7036c93d9839021c890d900d960371038581b9c0aef4261222bc254c389926268d8e260506ca0db30520449384ca09f445a202d1885ea079783cac0ef259ea1ffc0f1a07d503f1cb42c3ff80ea485ea1d95052045ab23ff82cf485ea05e382f3c1fb40e8f07c781fa0b384148116ac8ffe073381e500f348799079b82f280bc0092709940b7e82352233d08d08461045f822ac26de11ea08028b5646d7a1b691b1c0d9603630373825f684c244b30259c9d641b2838a418a877f411a90c708508028514468200a148116ac8a6f029d01dc51ede93d44493823180d9006d8119f046a4290218e1164e0ee743dd23f39124e062a04630233d160c8daf46c70e1a85ab218e1183c0eee4a3e0c6e830e0c6e8200211a5147e85aa4637a3ffd0ccc066e0675033b819f60d06034701a901abe06b4035d01af81b1415d646ada35790cd00cda067b8345c0d4206b906c301a682bcc15fb0238a286c11f49602063f216780a300bfb032ca14b115ae89a645cf810a409e805b444afa103117d456b60b548beb0264215890c9c84e905c58c2e8200228fd0b548c6f47ffa2cf8145e15294af4831f90a1c0beb02642158910740b8b0206210a0a7fc16a917f615d90cb3046942d5231bd1ffe8b2b02cb050cc270e0c7e4238a2fec0cb29529456ba269915f454c608d28c6f47ffa544d2b8e859c05a7a2cac0b2c1433063f211c517f60659457b95298200211a5147e8c6f47ffa568927ea8b3e02cf04e1c08e28c7e4a1f02fac2b5a040c44ab82178151e15484215219a0117686980280028ac29641001126e04c8468d2346d19ae0cda067d0351c11f4841c0ac50469451fa31bd1ffe9575451781484145605180a19811c518940c7e45a7a2fac2b0c056242b0a2b380ad0040042d522a7c14ee053c02da2103112bc174a080085aa4351235191a8e866a066b833680d040cfa03620346c11f4864e426422e2809d2554e08008469451fa16a918de8fff4a9e811c50b2c0a1b05a7a167818fc8beb0aa4219a00d30052c4aa921a891a8c8d4743350335c19b40682067d01b101a3608fa432721321171409cf041b893f8200216a90ac48561453b814f00ad005b44206225784d34339c19ee0d1703508361811f484c842b121939107604e9114f05aa4637a3ffd167c152945a7a2cac18fc8bfb032ca269915ae84f602e88c4b86e50365c9cac28fd1ffe8b3e0517948087ffa2cf848741a200d1c51a60a408a67092f1024846315198a8d8520851fa2558145627ba0e049276280105fa051304ce82902315c0a3804fe429a2287c4e5c3ffd0b508b3e2a050638471321c5124948d8e0365038fc1c94063646372313c90d42eeca1fc38590d901b621ffe85a949be05a88637a52f87ffc100508d48b56431c23ffd0b440571060b2305d20fa14dc463f832dc19740bf7453f81724172c14e5020b2532d166c8480024108478200a11a9152e058444638215808f48449447d947f8200a11a90a408b56431c219290c0286500a6083298152c0bab0a65810592928047a449314a88200a11a90a80057a441f01160111e844a4244047a83650dfb85ab22da8a5e412984f3c52c026ac52e60c708c7f05f7144f82d523ffd296013aa05a7a3569199c06a406af94a982d5235f91afe86680335035280d6213f615af04014290218e1293c064a45ff017650c10885a090a0bf78290218e11ffe85a2063f8289c0b42053442c22232851f411a90a408b56431c2231c0b0884890246024680b40042e429a21929175c0ca70c110b56431b251f863741114224c49d060b451bc487415c4447c30d80c522dfa08028e3f4723236380d9806c606db836d824b24fe20802846a422702278467419f919fe8668066b81a240d20098609a30e37471d236380d940e470390928186dba36ed1b1c06cc071f8392c96042d59155e8aae454b82a5825f00b7e42e50c178725928185ab22abd155c8a7f279f06010c110b2a169f0db749b7a363808c4496a115c1340119d0d960e450f5a430e022bc18dc84f2439021b206f342edc2da411a5147e8c6f450d814389af4231818ae08cf465f236bd1b1c1caa147e8a2f028c1363850d852c8234a28fd18de85050283052c8234a28fd18de941e1fff049c0b6912040d8d0e46494b12b385ab22abd155c8a7e279f141045a302cf80b3c0471463f2286c11f48beb026424254126e229e167c11c60b3232aa08d28a3f4637a3ffd169e8b2b02cb031f908e2851805fd82699121c909e04ab845e856f13ae8200a1c090e088d8e06cb01b181b6e06da0996126d84d322fe82da428fd0b548c6f47ffa2d3d16560c7e45fd81460134c909e032ca1740625c4de4269a13dc08030c6f431c23ffd166e059e063f232580c948c4f197d135524db06990a5912590996126a85ab24f389e14391c1c7441f61c2c071026790b9716fd12fb49cd84c2854b0b7e8703a1c150d9406cc071d0373c98442f9c184c193a276c38ea18ac0bfe197d0a1e0c9d05890557a10050b124ee208e2867a42cf033680d8231fa155e933002a00416836506e6860ba456c60b417305bf420fc9d6c1481124c043e0895053e155f0857082d0b7e44a50416851fa31bd1ffe866003308c7e8235237291b9c8d8e06cb036dc0db41259023d21180467c100516ac8946025102df90968105a080292fb426122598128e105a0b548ffe069d835ac15548aa642e10bbf82d4a16a108d28c6f47ffa2cf80b3c047145970c7e85e5017805bf4400020b4121422e416789b1c365d20c206c64364a36380d940e3f07251281838a24ca10d940dba24b3040146dba36e91b1c06ca06d781b24936c22b820b436386dbc3ffd16760b3a0234a31bd1ffe85960595811c518fc867a466d06c1896d24b5467742218947c23d823d42cac63f44d34119e932c445f036dd24680d8e071f928186d7a36d91b1c06cc072383918940c100516ac92fb442d812d02504155a117413e615bc054002ab22bfc0c708fff42d11270829022d59138c12fb42612305912944c0e0c980cae18fd0b56455722abd0a984a0a08d488cf4234222f8916c100508d48e26438a238ad1b1c06ca0366036bc1b740d970467a11a1115608ae023d222f820b4329c28a42d591b940e37261104014713238ad1b1c06cc06d7837281b2e046842612108420b4305d182c92fb426122e58175c2dfa08028daf06e50233d10b44bee0a4089c72407052044e304c1849385208200a38dd1c748d8e036501b181b6e06d9070382abd082c925925cd0d8e1c6f0fff42ce04b79215416a217cc1822084411a21c6e8e3a46c701b281c4c0e470390925487ffa16702b4c11c5167e31fa08d28a3f47ffa2478123e11c6199c0cdf034e12c782cf0c7e8230047a863f2333835f41a7919ae35ee1234168616ac85d615370a3e0a6909c70a410aa642a922ef82184100508d484560455126385ab24a2031c4100508d48e4747252392d1b1c06ca0366036bc0d920dbb253f04014235238fd1c8c8d8e036601b181b6e0db6253f04014235238990e288e2b46c701b280d980daf06dd0365c119e8468420b2118092ac3638723c1188152e08cf48518aae836601188850c148112368582452d015d0655414810a3c05a012370b564637218d9186c48d618dc86364627818a00c94861816fd0a7f16fd0b56431c231b90c6c8619061b04854325418e10c320ca60af512530c710d8e06db925985ab231b90c6c8c36243b0aef42bca194459b443f020b414b1145e11c60802846a4467a11a108c008ab0457011e9082c8dba436506c982410b368723a48d11b1c046006d788cf8235214810920049208f5045408f512250c710e37471d236380d940e470390831b90c6c8619246d0638471321c511b1c06ca071b838fc1c9406084637218d90c32488e0c708e37471d236380d940e26072381c8490e4313c325418a05bf411a91c8e8e4b46c701b301b5e0dbb242308ab08f5046a471ba38e91b1c06ca06db81b64908c18d924420cb70c9505881fff0b564637218d90c300bab16fd0c6e490c8194032542d5918dc863642e4831385bf414480b08865e0a69047a44558468859d0c7e8288864a82bf22bed188c1172199c356a0cd01a8620488e4748762455d1b1c36be0802846a48f7238990e288e2b46c701b280d9806d406d7838dc1b740d970224a1129182e8c1645f3017f02176437a08028fff48aaa469021d8112c083e8305d182c8be602fe0456c21360f9a47a5a2b68239e86d446d5236ad1b1c06c8036501b181bbc0de6036c81059236411cb045708cb8224a11290880086e215d046a429022d590c7086d446d521b591b1c06c806cb036dc0df00719037f011e9117e09160273014d1194e051445fba129808ac05c913cd08f6022a011a10b0c11a946670337c0d38115e08610469467701a9008e2844215ad0fff48a00305d182c8be602fe042ed0d940d9f036c81b980de006f608ab8426c22b60f9a456d011880a408b564467a232d0b0c11670224a1b510dac8d8e06cb036dc1b7e06fa038d01bf822ea917b428f018050bac0bae085d0520431c214d112368ca7065d064a82352148116ac8638423d223fc1154053444e5832ec0c028a3e45d582eb84ff4100508800857056b213040d488f2a466701a700aa48bbe058d87d885ab218e117de05f920ef040148a4846a8200a11a922629140060ba305917cc05fc085da1b280db2113a4723a392d1b1c06cc036a036ec0892844a442b10d98200a1c79219486cc042b036b8224c17f0213610bb47a5a1b280db204620467a161887dc43b022580c17460b22f988904100508d48e37471d21c791b1c06ca036601b181b6e06d906d710e082352148116ac863847ffa17f021360f4b4883a1b281b4e0dab06fd81125089484400222a21b8122e053446538192917fc0b7e45f790b0836c910182352369c1b560449424504458200a1b24082c90fb42c3022b8234411a5147e8c6f47ffa2b6c2140869c469da33380cd40cee035201af80d5c10d615ad040142352391d1c948e4b46c701b280d9806d406d781b241b760449422521059107c08770465a122823d42218119688fe08f5044202b4a11c50b3c091f063f21984165c16a61ffe8adb15ad0c17484d8c168235238dd1c74871e46c701b280d980db7036c836b8119684494225223f8110c11ea08d48fff46d5836e80892844a42200221810dc047a421f03e6915b40560456b242a4350422fc23d43569199c1a920802883e0210011a1155e86da46cb070486db08cf87ffa2b6c553428fd14560956134d0b56431c22ffc0c000b7e45f7064a851fa285c126c13220892844a4443810f020b42d59182e8c1642fc02ffc5bf411a91b560dba0224a11290888087b08f50a3f44dd106885ab22f2c0bc22dfa16ac8638460ba30590bf005fa05bf22ff8325411a90a408dab06dd037ec1c74044942252305d10f60997023d2245c29a428fd1456095609a304004234a1f580fc841820d9838ae081884714334a19a833c42c780fc0409208028b5644b30259c209204c242f302df91c4c87144715a36380d9406cc06eb01ba81b2e410608028dca46e5a36380d9006c603740375c082c898a021e04cc8235214810c708dca46e5a1b991b1c06c80365036dc1bb40e4706eb836ac1bf610200812014d114740a3b023d2192910f605fa044721350267414810c708cc70665064a8235214810c70851205130296808f4864a4222018004db4100516ac84b102590105916fc843c0251017e0111c89a71337040145ab21309098284a204a3012c409640b7e420b238ad0d98365e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17834 21929 == pos 8 ||| pos 12 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 12 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17834 21929 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 5 (by decide)), (sz.holeEC 9 (by decide))⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 13 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scStep1C 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 6 0 (by decide))⟩, ⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scIncC 9 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩, ⟨(sz.scCapC 13 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 12 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| neg 107)) (b8 : f 8 = false) (b12 : f 12 = false) (b36 : f 36 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b92 : f 92 = false) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 24, 73, 79, 84, 136, 145, 184, 206, 213, 215] := by
    by_contra hno
    have : (pos 8 ||| pos 12 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b36 b39 b42 b68 b72 b92 b103 b106 b107
