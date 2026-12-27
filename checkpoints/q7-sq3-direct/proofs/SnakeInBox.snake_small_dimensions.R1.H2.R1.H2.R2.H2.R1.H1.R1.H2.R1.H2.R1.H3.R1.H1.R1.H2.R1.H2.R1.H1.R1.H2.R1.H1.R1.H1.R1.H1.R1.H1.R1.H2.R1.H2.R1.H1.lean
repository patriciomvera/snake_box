import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 4496334851) (leaf 4496351235)))) (.fork (.fork (leaf 4496384003) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 1122313)) (.fork (leaf 40133315338247) (.fork (leaf 40133315338245) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 119690002524450360552145028))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)) (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 1187857) (leaf 9346855575561))) (.fork (leaf 18143082831885) (.fork (leaf 44531361898509) (leaf 44531361898505)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119307280507017)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 6107160603) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251))) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817))) (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894341157))) (.fork (leaf 55528357404677) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229436549)))) (.fork (.fork (leaf 126943852662114104741478532) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567))) (.fork (leaf 56628540137479) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)))))) (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 31338833174565) (leaf 57727112241189)) (.fork (leaf 57728185999399) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128104447402149) (.fork (leaf 97318121824393) (leaf 128104984289447)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128104447402121) (leaf 97318121808009)) (.fork (leaf 128104984289445) (.fork (leaf 128104447385737) (leaf 128104984289417)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 59926403915789))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 25841409253391)) (.fork (leaf 61026049810471) (.fork (leaf 34637770743823) (leaf 34637770711055)))) (.fork (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751783081)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)))) (.fork (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 103915996881045))) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65425170161715) (.fork (leaf 65425170161703) (leaf 65424633159703))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 100617327796375)) (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135802505322647)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138589) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042021381))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 125907840344261) (leaf 112713432342661)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 118211393167559) (leaf 127007083520135)) (.fork (leaf 118211393151111) (.fork (leaf 1646665) (leaf 44535120453701))))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57729796874311) (.fork (leaf 57729796874309) (leaf 57729796874249)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 130306960629957) (leaf 130306960629901)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 131406606491851))))) (.fork (.fork (.fork (leaf 131405532717199) (leaf 131405532684431)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 1712209) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 132506252353743) (leaf 132506252353741))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51132995625029) (leaf 64327672045651)) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327672045637)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232641470535)) (.fork (leaf 65427317907539) (.fork (leaf 65426781003847) (leaf 47834326425623)))) (.fork (.fork (leaf 65427317907527) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718556701) (leaf 105181121531399715726983244)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890863261) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418591)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 122609976598687) (.fork (leaf 123710025212121) (leaf 145080544100153216969933008)))))) (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 65428391780451))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100627510491568734376) (leaf 147498100659037338361987240))) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228))) (.fork (leaf 110016824881924623630434348) (.fork (leaf 132507057823949) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361578709332567638062) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773452495))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 141303419363561)))) (.fork (.fork (leaf 132507192074417) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 136905641205941) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 70926621139061)))) (.fork (.fork (leaf 66528440393833) (leaf 66528440393785)) (.fork (leaf 70926621139049) (.fork (leaf 66528440295481) (leaf 70926621122665))))) (.fork (.fork (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615675)))) (.fork (.fork (leaf 8523833435) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114816755)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 70926889607285))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889607277) (leaf 70926889607261)) (.fork (leaf 68727732084845) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 70927023825007))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 116061638510497148659695712) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141303956250817) (leaf 141303956119745))) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4276485)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4276487) (.fork (leaf 4309255) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4210959) (.fork (leaf 4292879) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4325687))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4325719) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4211043))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))) (.fork (.fork (leaf 4243813) (leaf 4276581)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4292989) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4292993) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4473221)))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4505993) (.fork (leaf 4538761) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4424137) (leaf 4473289))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4522457) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4555241) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))))) (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491)))))) (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396)))))) (.fork (.fork (.fork (.fork (leaf 113261241024556) (leaf 116559775957036)) (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916)))))) (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412)))))) (.fork (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 13825171534)))) (.fork (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (leaf 136353267253326)) (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))))) (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ff81ffc0fff2fbc18e218af207f207f303f9d0fe80fea070f0387c1ccc0e6703a881d481eae07ac03df03df81f9e07e8c6c507fe07ff18df8c6ec8a0f039201d141e8c07ac719487b083ff03ff80e600e9e03d501ef00fd0e3291fb507fe07ff03ffcbef0636003f903f981fce87f407f5038781c3e0e66073381d440ea40f5703df03df81f9e0f9a5d0b0febb19798d4cc6b48fff03a4b8d5318dc1ff81ffe624c313ea3e7915f58c6ebef0b142bef00425319018cd5c650857431a40b1400ffc62ed455de347afbc2c66b19117de0c67a4c004507837fc1eb407b457dda2e5af30d7de01c0c0f4607bf83e3d58f48b9604dd3e2f87ff83e6c0e54074903d203dae5cdc1ff80e720eaf03d901f141feecc00c499631b421298c80c5e28730074f01ea80f793002173c0e6a075383d6c0f812e6e0ffc63174753989307f741ff8bef063054493037b81c6c0745074783a781d56875a715a82aec6828624f141f8307d14bf7c5e0ffc624c313ea1c501cde07b007ed18ad4c49a624f050701839092406117179296fd1b6c869c037891d983ff0fae83ff18bac1cdc0eab07af83e1a60042aecc58c62d1316a18b70c5c262de450781c901e8d3002110e072503944c009a0a1893f16cc29a81c9e07a298015f782f1298b381cee07b498010dea038081c1260041c680e8c07489801283f1ae5082911a7c069e06ad8375cc2b93306bef0092606f7038d80e8a0e8f03ad2d050c49e283f2f920d72859809ecd5882a34f81baf857208008b2743ff03ff8bef0628f44930249c0928092b06f7038d80e8a0e8f03a8a3aad0eb48abb31278d050507e5b2d1ae5039fd56725f17452f826e8183c8e7a45f5086e954e20e8644fb028a812ee90f909dd0ffe313eb8a05c49807f203fa038781c3e0e66073381d481eae07ac03df626d83ff03fd81f0c07f6c4f107fe07ff17de00ff8e24c1fd707fe07ff189ac1fce8e1e070f839981cce075207ab81eb01efc0fcf742d059443ff189300e280e6f03ab01ec01f0e625c45ad81651c4bc05b80b4d07fe3126b414850702be8092407fe07d736620c49e25bf460f236d90d3806f108ec861186edac1146ef566207d743ffcc3a4896f04dd0662c08d48fff2fbc187c4c4766232423c011e41c1c8e2607171882838c411a91ffe5f780477023bc1cac8736073b1882839e43ffcbef015bf3114a3d1c0f6c8f7b07c7188283e457de0c3fae21c474703d9c1ed4850605cb012482f0a86c85b0ba606db17416510c22df78310721694186e0ffb428302e58401e8ddb434e0357c5be4a9f6bef0620943a803ad9172cc44ebef0620445cb040990fe2d052bef030f043f8b6e010a0c06dc50800dba87ff83e5c0f980f9b07cf81f400e0c072a03a501e901e940f6b50dd0fff2fbc015d050dedf782ff4011a9bef061e4423c01c481c4c0e2e7cd35f7830f0a2be83fd57de0bf425f7830eba221c0de80e6b073b01cf1172cd74ebef00afa03e403fec1d6d1732bf3c61cb44db01c701d7e075e0230567e8adf987150e34074603a401d43090c16510c228fff2fbc18659179605e902f5030dc0c380e2b071701ce41cec07b203e283fbc0fa08ffb43b4b50a11576048e027f186910ae8057a03f323efd52d887d858d782ef83c35867d0a602df24307280286afc1f61a26e060e4282028181e4e8f3f5c7009e207dfc3ffcbef0618703e603e6c1f3e0706070701ca81cac07a407a503dac0f6c29c70fa304004234b7de015765feb30aba1014110e04450223037a80e480e4f039801cd00e700e77438e2d050507e5b2d071f2d72841488d3e06eb83778c2b80c1e45f5086e954e207224515027d8129e09de466ba19b118de0639065d01a01b25c165114be0504166022ced8a757de0c29a8a6a070301c100e500f4607bf83e3dc1cc3dbabef0614303b301da91c7406f803b003af80df260e60ec55f78309001ed00fe20e2f03e403da80ff20ffa2a142123809fc612c45bd01f65bef007e0457797de0177c0f0e58d79848c3bc57de0b65a077847872b0e86cbe51bc3091a2bbc3f041189c0b6118608c150a20b28e0b4304e38419141e0701039281e880f540f5a1a0a0a0fc63248532052f882911a7c0dde060fa307943748be602d323d390bfc0aea0f5160f74389039ac0f5c07c107eb150a168280576141f83f1dbd9c8fab42990297e67e411a9c1e4847a2a1422bbc7a7d83b91ef65428457787b9b075b5a0515de1c2ac194846a70699839911df50a2c1c43414141f980898c9411a90b28861142c082c1811ce5b8046db236dd0d380d3b036f01aa00da05fec34d10aef072d83edc6828283f18c9214c814be4cfcc16d07d43063350a115de396e0b28b414141f8c6490a640a5f1052234f81bbc0c1f460f286e917cc05a642ff150a115de05760fb50469442d011b80de807000703838680e200e2a2d7d85f99a850b4140647a192509fc283f0637831d8b65a0cff032f01be96cb237dec1288a0f038081c940f4407aa07ad180947a5d82290e240e6b03d701f041fac3414141f97b39c0443eae0802846a6ffe981b5081c0478038b15a05091c0708703aaa0fd0dbc8dbf434e034f81b6c0de63017214c81776fa9e67248532052f8137099f80df6437e30ea870bd8069c0d0873a07b301f1b012d8159a850848e027f08eb5635e04624230b817116fc371628de0edb876dae0c18842b65f065d29cb6c4e4100508d4e0213012a1120089208172a142123809fc602d45bd02e18507e86de46df236fd0d380d3b069f036d81aec0d8706f3180b90a58053005df038fd096c31af04f50118908c28e4644a7822a808ac097a532643c893d0061199c9214c814be04dc267e038fd0e3cc3aa1cbd3414141f8ce490a64b4760c228729168eab7c90d6486a205dd90a183d303dbc1f5e6014541fa1cb1a0a4ce490a640a5f026e16be80b28d428427f01cb00ee0877e5a0a082915874365f2210a34f84f10367946ef01e310b68269a183f046a42ca218450b020b06038703dec11ce5b8046db236dd0d380d3b036f01aa00da035f3443d578cafbc015d0bfce8afa0fe35f78163317f810e240e6b03d701f0660457de0bf9e885a038081c100e2c0718437cb5a050af4048e027f0385d0e14a96c58d787b3838457de0bf988afa0f915fc9071d03afa4b24100508d4df782fd1a1120089208ee037a01c940e50073a039e350a10af4048e027f039791cb6be6d14b62391919368c9f58d78281818de063c071fa33fc197c04dc028d0d92d6ba6894e141fa27a9b84636fabef05fa0457d0f6aaf3617de161dc3ffcbef0057e03860386c1cbe0731074f83d581ef407e903f501fb81f2e87f0455d82be80b2886115a0a0a0fc63248532052f882911a7c0dde060fa307943748be602d3217f0187c86f1434e036d84b7e3e9e0c2087fe07ff03ffc180c5f4d42bf030bc0e180e1b072f81cc40e9c0e9f07ab03ddc1ef40fcf43f481fa80fd88fdb03f703e5d98000636055d97d6909b009babea55f5142ba0ce4959245f5345cb901583b254b84995e1d9268285e2703b2226da657c1001164e87fe07ff03ffcbde6892604938125012540deb06f701c641c6c074403a283a3c0e928e9e03a8a3a981d4e0eab475703abc0c6c0abb2f7a0d050be46df242f928c1045980b64e1b130d9040a68842802828e7a8813406c84dd406caf8a96cb456725f1744dd039e913fc0977465d231bc199405c2bdf33041168e8e9685bd040981cf489b604ff025dd1974865e465f231bc18ec063c0328833281a4e0649066f81a484cc81c142f7fa2bb83a64305d1d2c8bbe073fa1cf98a5cfeda09b80e7f5fdb210e0145c26aabcd83a5a164e861043ff03ff81ffe5ec542cd02e78173e05d002e8830b80e200712039a039ac0ea807ae03e083f580fec8fef03f923e6d98000636055d97b28bdaa84da1dd54c081a0a17b34bd9c89ba03b32170a80ccc10680642de8204c501e0ecd04f904ff01d9913744c08bc170b27430821ff81ffc0fff2f3ea2cdc179605e605e7030ac1c540716039c01ce80eb00f6603e303f780ff00b2b059783fd90fe88f9f6600018d815765e7e2f50a13e413fc076844dd1782dbcd83ebebd2a89ba026e01da1a8508785477721238bd2e85781f7d040042e144efaf3f81001682831926f1382de80ed0d4284247015e4182c8d1f43492349918de063c063d831b8197c06500878b53584bdc15d27494136877741ff81ffc0fff2f2fa283c0e02072503a301e880f4887aa07aba3d6c1ebe87b2031b02aeef35c15d22b9d7988bcc006116f31ab7c90d6486a206f3b226968e8f4b85770f4ea5cbafbba2b98f4b820022c9d0ffc0ffe07ff9788d14d40a6b029b038180e080e4e039401d201e8c0f6b43de01ef90f800f8643e28201c0b300636055d9790d0ae845731edd34142f129789c1d7e89b604ff017080edcde39457707b8854d219c919ce8cea61d6231bc18ec0c7b0328832d819940d2703248337c197e26640e0a101ac878c26e8204cc44e08505e121d7f07fe07ff03ffcbc0e888706f501c680e480e4f039521cc01ccc8e6a073721ce40c6c0abbbc2109ba0282de0baf061782009242d1d1caf0aee1cb5341408130c104e72515cc72bc1ff81ffe5b682e0aa15d0b64e84f90292014940a4c051e0290827f813fe09fb027e17061bbd65ddc437a039590e6c0e6f473b038e90c6c0abb02be3e1f823521ff81ffe085a023c011e41c1c8e26038a238b80df28636055d826e80af94b8e080287fe07ff9773908200e8e03a521d401d54075643ac839ed0c6c0abbb48d07fe07ff971741fee0e2703d803e1c1fb40fee07cf23b3d0f24879e42be0124815ec07de47e523eb9b3105da84533018d0b6d486f14379237992148069c069d834f80d580d6606bb8361c0d3c16582e333b488200a11a90b2887fe2e88a295c0a5c09b703c221dd9bad68b7a04c38130812fe5d80445d01178118c5d85434e034dc1abe04116e33223d90d68886a069f0351c0d840dd7041b227590b5c2f9e0b2886c003750275916b62f9e0b2886116ebb1748cba4a86b0469d8361c1bb45cba66630d37469d21a790d380d3b069f01ab01ad606d203589754c465c704c82665d4a469ba34e90d3c869c069d834f80d5806c006b58361c0da406b106f317534baa608cb4260825f813acb33142f6406d82352114491b888f6458f01216e8c4184511741072214104014b2c174d508bc08c60208a1284ba72869c06af971991ace86b4469d834f80d7806c2ba6f0d7703600263909e2273e0802dd232e92a357d0d60869c069d81ab01aee0d870465a1148082284b404f5227284c7411a9ba4023da0c228b0e0228c8e4824282c68ba2e08cb435621a701ad406d12e7109178200a1148082284b4021d0478448bc100508d4dcda150c8704cb9f016580cb132a141aee86bc434e034ec1ad40d672e330232d08a40451246e2104511ec8b1e021d028d848bc1ff81a6e8d3a434f316310d380d3b069f0231c0d900d6b036901ac41bcc5cdb4242828d8163454a1048ba1e110eec8436085b231d822460baf02ac8156191dd7314308c184516f45cad469ba34e90d3c8d3f434e034ec1a7c06a0035601b000d900d8706ed01ac41bcc0d7f2e62222e8903042820c22dcb8423201300130c5cbc1998a425461f416510c2285b90316060082352184511968451047b228d8187c85344273013900c591d4a080296582e47a34f81ab60d7a036101b101b7e06e42e4d8232d08a40411425a013111394405413dd040142ca21178082284a10262216e809e404f402788173116b71d4e0d6206b4035b01b280db80de62e33172110d3806ac06bbc71f8235218450ffc0d86036f171a1163c0b0e061f223d90c4c0a3702428245d10ec043603c221dd9216cc133063b018e819ce06812a83123a10c12c14b7c8b0611640c05918200a11a91174045e0463023d908228b0e0513367a8308a18d8acfc89ba2e29a18781c340f7b07ef815f2b1243ffcb89407ce03e801c181e94057c024902bda977416510c228abb2e11216900bd205ea05eb818701e4e8f3f4249170a4b86e16580cb132a141af4c8b18e710d37469d21a790d380d3b069f035dc0d800d870358866e88e5e1667445d04f6a3b22231c2cb084c0069d227b91a76361eb83c8700070381c4631ecd87d172e540b2e0ca3d79f0fc2bdab0fc1ff81ffc0fffb81707fe07ff03ffcb6d884f904ff027fc13f604fc2e0003f981fce8fea070f0387c1cce075203d603df80fd05af51f3507fe07ff96df0b7e407cc03e703e790fa00706070701d281e9407b6031b52938200a11a90c2287fe2deca206c081c0478023c838980e288e2e037ca2aec0c6c09ba187821248204c86de46dfa1a701a7c0db606f32aa18200a1ff833245bce420801bd81d1c0750075501d590eb362920ffc5bb707fb81ec01f0e0fda07f703b3d0f24879e424916e643d46db6a4378a37991bce869c069f01a880d58069e03595b928200a11a90b288611431b159f913745b9142d2030dc0c380f27479fa12480fb0db9902c922c9916340b0e047b2357d0d62869c069f01ab00d3c1658023431da0467c36d90db8869c069f034dc1abe0d5b0b2c48b0adc621c001c0e0e1a0388db119b0fa2e5c2b7e5b876da3d40b881321b790d3806c806db16e006c29629208d4861142c08160858fc100508d487fe07ff82078103e088f0224023b811de0e56439b039bd1cec1992031b5b6badb25b27ada754288308a18d061f43ff8084a4b9b070f581aada016d800ffc0aee0fbd3624431b056fcb6b68aee1f6f0401423523ffcb694881e040f8223c089008ee072b239d815765b4c44dd15b95889d50a10af0396e608e4f402da322bb83dcc3ffc54228abb2d97225bc5a1f62920ffc0ffe07ff821680de806f603800381c0e0c8e1a070f21c441c4e8e2b031b02aec68285b2c02bcd428826e3b0a84dd0409860822cc04282b62883ff03ff81ffe5af9442d01bd00dec0700070381c191c340e1e43888389d1c564c00031b02aecb61806f844dd118f46828102618208b3010bb8383e164e896f04db01708b5f617e64647a19257cc08c6f063b033fc1a4e065e034887050ae6825ea0918048ea5510ffe2c0d16b34b5e83eaaad3a3b2e0ffc5af1431b0fae83ff03eb91ffe07c9455d96b48b5aa89ba03eb16b95151c2b1db32d046a6d6fa23b811de5a7115f55996ad6e36b6c6be5665ab5b48b977af55996426d0d84c1bec0ede7c430a8e2ccb226d83b142de80fb05ace44dd3d7a82e107628200a11a90ffc0ffe07ff96ab11036040e023c011e41c1c8e1f471301c511c5c5988031b16ad00df2d42744db012380b8457422ce6070a84dd02eec34a28b7a05cb82ef8b38684d90df907fe07ff03ffcb50807cc07cd21f381f3c87d0072b01d281e9407b6055d018d850dc857c07ff96a2949c085c20e3c226e819fe86814637831d819360ca613320a2410ad043e90282d62a87ff9670d09b204da04db14e003b0c11a90ffc0ffe2cc4169a111dc08ef0733a1cd81cde8e76031b02a38b4ea2beab3870b7a02e10ce49137438eab4dc89ba05cbb392871d350a1136c048e2ba11673072dc1ff81ffc5a5347a383dec1efc87c207c3a3e380c6c0a8e2d2b226e87c3e319245bd1670d09b2415a0ec09f9a04db59c383ff03ff8b48a8e8e03a801d491d54075643ac818d8151c3e232ce48e7b82be3e2383ff16649b3d40ff703d803f68b308da04431802bd81f94da350767a26d80af805c2adc9096f03ff168c00af85954b32d07fe03ef306b40ffc1c78467fa1a010d0286824683231bc0c720c76031e031ec191e064a064d819500cb00cc6066f033bc19f40688068f81904196e0ccb0337033d81a2e069a0653019841a540cee063d10fa416f60b7f03bb213683d3290460ffc595403ff015f0b32c8b7a02e103b3d38f08cff4340a341918de0c76063d8326c194c0d2a063d09990382859ed0282d9ec83ff589f824907a6526fc18450c6c59d8430f03f5c1fbe0a8e2cef1670d09b209b629bf0eca85bd07e6d1374361f42ee014c165ed671d1ece0a8e1b099674512de05c2aeb10ebe44dd1673516f4f5eaadc95ca2669a3c721e66897a84db0170ace1d6691b3842b1d054715b92bd542de849a607694e3c233fd0d028c6f063b0323c19360ca613320ac7408d2d9aa0777a2ef80f0cd9ad42312ea0536e412480a0a226c4c970af603f330fa409240505113624dfacc2315cdb32a599a1b0fb665cb33685c202828ece82be599685bd015f0b32c84da1dd756e4b01704d804dd01372c6e41ff81ffc0fe607f3a3fa80f5807e81e642136013755ec20ffc0ffe055b815707f3c18450ffc58d90adf9653d0a620a6605339654d0c6c063407e5230f90de28de646f3a1a701a7c06a20356036680d3c0dbf0359165987612595643ff01708550c3b3e0ffc0b7a2a7016559b2120ecf44db01ff8790cd95a03c933adc3ef410058f18045213d408cf83ff15b9109b41dda0ffc0ffe07f3a2f1eca1c1ff81ffc594007f3b650d16f43cc8426c026e809b858ae2c6e8ecb9d94a1368136d62e60ffc34142c7603f29b22284d804db0293c147c05220767b64c8092458ef4b7f07fe05bd012480a0a53b31052296fd0f3c8d3e06db21f790bf24793434f0356c1af4069c097101a412cb0046846af818e4119e844a03350229c8f1804f043c9225380be02a12138d58fb42990297c41488d3e034f0366cb1dd64228b041652761256e442e1071e119fe86814637831d819360ca6133210fa444d897b6b1dc049203ff082914b7e8d3e034f0366c761256e442e103b3d0a0a77ca16f40a8eadc93d1744db163946324b41605bd02efac6ec14c841488d3e034f0366c8aec05c2026e15b92ba243c1d1d9cc31a1dd705682c5ba136409b409b60adf811a90c2287fe07ff162e41fce8ecf43c222c58afd68a5a0533818d021480c3e4378a1bc90d380d3b06db035ac0b208b0e047b221d81176245e1ffc58a40ee907fe07ff162b1162c0fe607f3aeca516f4580b47ff02e5ebd7c56fcb120896f2c51b629076528b7a05cbd80b831b3d1783ff03ff81fced898afd704624230a1f7908008469444b81131af6c18450a620a660533818d0187caa8645bd57e782ca218450ffc0ffe2c1583f9d1d9ed8602c30a1510b0ea8634061f21bc50de48de6434e034ec1a7c0d9a036b01b501b7e2d4e02d322afc16ed3d8eb0dc20a4469f01a781b3606d406d7586296f92247c1abe86b04358a42800d380d3b069f036680dac06d42c21855082e1580b82ca22de8b07e8b3b02d715f9cafe80b9b42a2161295be4891f06afa1ac10d6290a0034e034ec1a7c0d9a036b01b52c22482911a7c069e06cd81b501b5c0a9f4200a2afc0ae484213f6157e702ca2d050afe805a642e7216e4b060adf2435821ac51a760d3e036b01b52c16482911a7c06d406d702afe7b1c3ff8b04a57af42ca218d8682869a2b0408b7a1d94a18d80b84f45eb03886362c0d95d418c94eca5171f602e0ffc0ffe07ff8109497360fe607f3a3fa81c3e0e6703a901eb01efc07e81db58f9a83ff03ff81ffe57c007fb81c501cde075603d803e1c1fb40fee07f3a3e791f948fae455b82c5815ec57e72bf583b3dae855fca1b8eafb3a277040043ff01f7978e4097b44bd343683bb412480a0a25bf6bb9a0a48308a1ff80a620a67031a04290187c86f14379237990d380d3b069f01ab01b6c06d6034f01b500fbcbcf82be895db4767c100508d487fe02c822c380fbc8abf047b2f1c812f6897a5e77822ec0f24857244672151956543ff81ffe549c07ff03ffcaf540fe607f50387c1cce075203d601fa01f34d7b044dd572d87ff03b2d799084dc03ba30c683c1411a90b28861147ff821e8af10858102c102c180e1c075007bd83f5c1fbe08e703e621f890fa88abb057b02c7d1b6c8db7434e034ec0dbc06a80368017700b4c8bae02aa215590a8021ae0b28861147ff95da90b4805a5061b018701c5c0e7603e821f990fb08abb058b15db115ec04920282816498afe8db6469f01a700d3c0d5b06af859627bad50a17c563efeae5c5765439b150a17c56396e1ffe575803e7038380e940f4a03db01d850f92d71954fb22ae85124a17a157615bf2baa35d46ba9d3ada76a550a17c561f4a177d5d1a09b857316ba595d219dba1be61cf68e7e618d0740a2b993b51a850be2b86390eff618d07728593a31b90c748c7a4637831d818f60cba068f834a81a0c097a4e0a0305d0c1885b619b00b3a83b121dc186341dfa13755c621ffc0fff07f30387c1ccf4e6e0c228fff2b8c218780e1c073207bd83f5c0f9887d46b1222aec0a6053d002ee2cbd87ff87ca87ff95bccae1807ce070701d281e9407b607cb21f2515ec0aba50dd0abb2a05856fc08d486115f0f95bf5142e050c03d4a1e99162c050502490a4242c9410057c42be2f440d8385d0e109026424902c5821a81b7a0802846a47ff82078103e088f0224023b81cac87360396215706724bde10282d3ec8200a11a90ffc0ffe07ff815a0a9c03a092aab95b19103c081f04478112011dc08ef072b2399d0e6c0e6f473b01cb10ab80636024914a497c3e09ba028294fadf17c1ff81ffc0fff2b5aa3d1c0f6c8f7b07bf21f081f0e8f8e07b7a15700c6c049229492f87e76dc10010ffc0ffe07ff95a701fcc0fe747f50387c0ea407ac03f403e69ad3a0ecb6a719532c6e30d4e502a102fbc12f4897b61d631b184dd3c7e823521ff81ffe568c423d03a381e948f5e03d823d9c15760636024914a49137405057ae75618431b159f0acfcd4e32a659539412f4897b672603b9eb3fc3ffca84e383a1dd750a21d9c0ecaa85104014235216511ffe096f04dd159ad103604790707238981c5c0708455d82eec672485b8a81905050593b58a91f7ec1ad2a6595931382886320693a1a511a548c6f031c831d80ce40cef067d0347c19ec0d0e068b81a04aca00c1645f79574c59d410017c8a85422adbd5d0830834d051a3e86914349231bc18ec063c067f81a181a2c0d270324819d00c3084006b1821508aba08a9a429e010191074041e022023bbd10ce1454216d0b27459d358ac1dde85d4a6cd418a1ddf0fff2b121587d0e948eaa055dbe2187ff83f5c0f988abb29e8361f87ff958680f9c07c9455d5383855d856fdf10c1ff81ffe0ff7038a01d581fb40fee07cf23eb9a9d00ab70767a12480a0a54f32b03b06b43ef41001164e861043ff1532cab9255e703ef34d051a3e86904349231bc0c72063c0343034581a4e0684033a157400c308b3a5f22829dc15348a860203357a5093c802e16b485d440170b2743ff070510c640d27434a234a90fbc8c6f031c831d80ce40cef067d034381a2e55d0059d249957c8a0a77211d22b5854d41ff80a840bef054d354590a78150d176d040043ff155f4875855b24e0a2349d0d288d2a43ef231bc0c720c76068f833d824ca8c1642a102a690a780562020321079f36410010c2087fe060ba347d0d2086914637818e418ec0651065b019e81a4e067803420337c0c30d58e42a102a69ab1e07de429e01019106e1119020f012b80f08857043cf21620a766851a2a550a5aaadb0b2743ff02ce917b407de42002184114ee556c454d35455150c040644afa105014543362159f0b2745f7817e41674d56f43ff0148038288c07034a21f790c724109065b895e83ff155b03ef4299aab254d0514ee0d1f4349231bc0c780cb6033a55228308a18d0187c86f14379237990d380d3b069f035dc1b0e069e06dfd54a820021238877043c329d22118508c48c6f0455822b80ce40d1f21e984068593a16510c2087fe0b2c01f79835a54cb29a0a347d0d2086914349231bc0c720c76031e01944196c0686068b0349c0cf00684066f819d00c308bdb2a8315481129c098f42622126016bc05a642da02ce914ee5515054d22a1825842c9d0b2887fe2a8401e11176c5516059d22d380bc0169a0a842dbe080084694308229dc16b48a9a462383118150c05294567a10191456da6a0ffc418a0eed04004200a2c9d0b2887fe05f502fbc0bf20b3a43cf22d3814ee05a6454d225a8150c333142032117942dc1ff819fe86814637831d81a3e0ca6069509990382854cba9a554e32a65953311974b33da9a32664561b22fbdb8b431b90c748c7a4637831d818f60d1f069503418382916e208c28462420f0105020354d043ef432f951bc863c05f781a4860bc1ffaa18418410ffc06260309018c40bec29971f3010eb0182e8d1f434821a450d248c6f031c831d80c780c6e0323019440cc0067a067f834581a4e0699032c8331c0cf0068403448337c197c537c455b14e90a9048531053315244a93d50c616340876045d091787ff03ffc0c6c0fe607f50387c1cce075203d603df80fd00f9a45e3bb2987ff03ffc12de5483431b03f981fd40e1f073381d480f580f7e03f40f17c7cd41ffa9d341ff8a8ce85322a3c225bc137409b703c234f20145e14a61ffc5471426e151c01d9687745c18078283ff5431826e151a8a5508ece4775ae0c0783c3b291dceb8300f03046a43ff03ff8a83e545e423d01eb11ebc54280f6107fe07ff03ffca8a007cc07cd21f381f3c87d00707039580e9407b615018761820021ff81ffc54272a1c03f981fce8fea073381d481efc07e81d94a3b2d56fc27b544bd225ed6e308b4e27260a7f40a8429cf094154334767225e912f6ce4c1dd707fe2a1683b3d12f4897b67260776aa1423b2912f4897b67260ee7824952a8823521ff81ffc0479070fa38980e288492a5250401423521ff81ffc0fff04b79502ca7fe881b023c011e41c1c8e1f471301c511c5c070859c9217700b9112d60ffc0ffe07ff81ca41e8e07b647bd83df90f840f8747c70f87d830414140802846a43ff03ff81ffe53ea440f0223c089008ee0477839591cce87360737a39d87c3e33924249145b081341ff81ffc0fff29d4228bc0a52d3d729ed83f981fce8fea03a901eb00fd03c7e1f350f4f07ff81f291f7f4f4e0ffc0fff29bd0175a9e1d4f216c3e95bf0235218457c42be1f02c0816080ea03de7163f07fe07ff94ea80bac07de4200211a5164ed31042ec02ce914ee0bde054d22d69150c04064413010507c7688fe159f25bf5052236d91a7c069c034f0356c1abe1658774f07fe20c507de83ff14e804016d37a0fbd04614231222ac115d0f221ffc0fff29cb83f981fd4075203d601fa079903e6a08d48fff29c6a11e81e948f5e07b38239811d610676c3f538861f394de81f7e0fbba70f0eefa7030fff29bf01f300e94286e424952ee8adf83ffc1dbebe215ead07d484432e7d422150628099453700294a8d910a300a77085b22a69150c10e608008469428808d7111be854202c482a690ae0853c34a50b2747ff03ffca66c53461f24231d8192e065a033c81a44a6828a470e0a218c81a4e8d2b4637818f0198c0cfa033101328133e899e44330219c127e8586044f82d5c0b582b3e14760520299f231d80d22060c460ba2fbdf22c100108d2866103320132880a4899f446b531e8200211a50c2085f0028714c610a40060c468fa1a410d228c6f031c831d80cc00d270663834bc099406184312b0149133e858404870121810cc04064a49220fca2a4ebbd7c909c14463b01a44182c8bef02fca9158200211a50c6205f605178305d586c43ac068fa1a410d228c6f031c831d80ca20660066501a640cf00cdf02648315d0a5289ae44d5a243c107408df42032226c11fc053c054d215a4565d4b71157652e3297423a7c1ef54b86a5ccbe1f0f9152e1471b8f88c75b4386c7c3ef9a6a5bc873122b98fa79f0f81cf22e643ffc1f2e0e0e072b01d280f6c07d147cb21f29a59e84d9077da2ef83e4c3ffc0f928aba295514ab0177c0efb695f14ab938f08681463b032981a5426640e0a076f926fc3ffc13f604fc078ba3cbd32c48d77435e235e90d380d3b069f01bc40db406ca036e287887ff9062876fc184573081a7a16f4288e52dd0fff294903e5c1f360f9f03e801c181c1c0e5603a503d280f6c076144db14a4d0ae80afa143881f450f94a89254070fff53ff0abb280b3413ca50e885a037a01bd80e000e0707159300a7e954a15136d46ea0802846a4308a21e8a4d48478070d81c581c5c080f040b01be5a4e80a8e021621a919a161a960ae80afa057b01c611c2e870a42e1027f878e43cf89e1d040142ca349310e520f4707bd01f181f1c040a040d02cf80b440760692b1495d0ae80afa19c9335603e4421ea92a421e8a4a220a4469f01a968b2421e80af80afa0216343185cd411a90c22d1bb450b8143014340726074703d581ecc0f67075f348e50ae80afa26bba3da916f409fe9e6f521e45bd1488d180c0a0e141fa1b790d3806c806db05e150b2484dc076da3bdd1e9ecfa84292814980a3c052104fb51ea87b5227f80bc80f4f45774f36a901a27f89e7e0edb5b0fa9a184d1e84dc2796217080f4ca664063b03bdd15d64d9643248199819be068c03d4a36d90db8869c069f034dc1ab6f26e1ed48a0e076db371509b80ef768ec214940a4c051e0290827d813f40f2b43c4a3d3da3d251ef03d4b071e8f542ffc117e0c1e427b2b2546edd47883d3416511b6c86dc434e034f80dbc0dde4d3104004593a16499b2c0b1603d4b09e9165404a902a142e99b2f89990a378400b5c18231d81974864906558199019be068a0695031bc18dc0cff03d323d3d0b28cfa00e1781ea5a23a0b1602c9242e91b6c85fe372d4dbe080151b8276a215d275b411a50c20d18c457f01cc41d3e0fdb03f7146b90ae9135a0b28b4141052234f81bbc518d18c92297c09b8078068c701fc1183e8c1e42f602fa8437484e0153882f981e6c85a647db299610bfc29f743f0a33fd15d40c6f0325033bcbc7c301a657ca0fe6584100508d4d15c440f0223c0890073a073b01020102e516328b5b45b80e7889fe28bb02339140e05020390a39199bf61c7a10f406ac435721a700d4006de03530412821642838507ec58f119d087a18c92297c119c86ae435001a98151c10b20ae80afa057b01cf10b8409fe2743871e82ca21845a25a8bcb02f4817a89cb207d8689b944e01ff689fe02e1011a5164e8bbe0777a1e194d0c26795d3a224d84cc80c7605950199019be0d2a1f3d8705063a888df4433ba3e82352371da2681b92141c183a08d48ddb46ef21a701a7c0d5f036e01649164c8b1a3f9750c0286a0d05041488d3e034f01a941ab60dde054714358a1dc4c06452f813705a3b445e164e8b4e059d2e27c09520baf724b04014235216510c22887a2878a3018183c8c1f50dd22f9854e205a642da017f80bf80c3e4378a7f490d380db602c921228119c882f0216220dc1f5e50f944fb079888fda31d8194c266403b823e990efccd020fa50faf03eca27fa6254a0fc5a3a0faf2873a13e45a3a50e20fb34f7644ff1438c5a3b312a177c040043b821f498f1a0aee1e39025e912f6849a02032255c6d9af8f60802887aa1550401443d015d00af80afa057b02328a182ce9228622102408183e294216237290d44353a8b98c57304ff4ed5a85d339285bd142e10ae80afa0465101910a5c04dc98670401443d0d0504148b192469f0295c0a5c0a5f026e01a941bbc0a8e285421024081810b2a11e852504ff027d813f4509f47fd23cf954e23c9a4a68a9f7467fa1a0518de0c7610dd2323c194c2a7103bd21db10f308799527a1071c3cd42c9d0b28861042e10170416fc506945e7017a01ff48785477723079183ea1ba553882f981e7c85a644a7828a80bfc04ee47e5a335d0cd88cda466da31bc0c720c76031e032e80c7006520643025dd4cc88c22164e85944308a2ce90d028c7606530999044d82534460f2307d43748be602d3217f00bfc0c3e4378a1a701b6c25bf03bf21dc11f4ccfa00fa50b27430821664173e05d002e8818580e200712073581d500f5c07c107f781d99136c4c081a0a082911a7c0dde2813a2de80b844c1d43fca297c09b80c1e478322fa8437484e0153883ce913ec094f05150996957e826aea03e07f945070a0fca03489f610dd2a9c479d427f81f568bbe078331554775530751dd484dc22aa8f06a735a2de8a0168712073581d500f5c07c107f7930205a3a3eae08008b27430833b3c9fae8bcb02f302f38179e0c2a071501c580e74075807b301f18184c07685a0a08291136c283f069f03fe90d3c0d5b04ff03ebd4b7e8db6434e0357c1f7c8aee060b2347d0d2086924637818e40c780c6e033c033ec197c423a44bd214f0080c84aa079f21409dd3d3f4510b406f40380038ac5a3a383e0802846a4308b3dc49f88881b0207011e01c5c0718541fa1b793bc036fe9f3c8726074703d1c1eac0f67075f23da9507e89b6050701b790dc2869c035101ab00d900db60350811a1119e978542c9213701db68ef747a7b3e940f4ccfa0058b07a98200a27d813f40f2b63b40789a6812d97d332411a90b28861167c3a17a40bd40e7607fda28380c1c8ddb46ef21bc10d380d3e03510357c0db80d5e02c922c99119e848a3f970401423533df5103c081f0447811200e78846662c7a83f9a0a13b6c9eee8eb6474ba2eedf584a0fc5a3a1f660802846a42342ece4467c30189da889b604ff132bc0b28cf3d67a013d751c5c0e7602cf01684151d3d8a0a88f3fe17348aeb037221f991a7d15fe9eb68aee1cb70a8e1823882911a7c069e06ad81b907c520aee057581ee40fb4cf4a4503814081e34cf410f33040142342233d117e08be03cca104508a40f1a66fd877185770f4f85038140a6ff411a90c22cf21450b828681ece4f2c07a7af3e078e4097a44bda126079de0789450393ca4bc2c13701db6c31a1def05944364a1b291a760d3e03608993d16b613a20802846a4308b3c2d111e0448073b011c408e8046643562356d0d380d3e06af81bc40db8059256d38c3e84bd225ed9d4637da0b288a8e277d238b80b3c05a107dfa2e6979f03c720372225e912f68eef469f139308afe1f9a0802cedb276d33bac41488d3e034f0356c0dc83e29168e93ae9140e08cf62c00468838521c2179f03c72058b025e912f6bcef06fda281c30d80dfe45df0253c37e437d986341bf20e0ab47a9dac870a470bb39f43844b4749d121dc21c74076903b003af80df2f45e0ae80afa057b13b0909b009b6071d01da40ec00ebe037c839ec809c1d8a9d76885a037a01bd80e000e070715c63da7584eb683e921e3179f03c727e1d0e3a03b481d801d7c06f9073dc963a26b13a691ecc0f6a47a7a1ea513fc3cf81e3901e9912f4897b673aa3ad820029a3d09340c760203234a812ae1c141483456ca74913a4c0f900718075b01cf01ff7173213fd3a3217960716039d01d600f8c45731f5f4e81618fa2ef80fa4ce851f4d0e5e472daf3e078e410f16726097b877781c781cfc0df69cef3cf81e39043c512f68bbe273a86fc83b823b7a2b9c12a4095029ce48fda33fd18ec0c6f06950347c382915b20b2886116709a16900b4a0bcb02f4817a817ae061c0715838b81cec07ee07f781da5136c4e4a42ba02be815ec24d307fda1f991f7e89fe1e390f3e021e2897b4777a10014d0ef96a9c360eef671b23018183490ba506a2376d0ddc86f0434e034ec0d440d3706af81b041abc2b830274b1e30467c11a5164e8ffb5269827f84d0c268f5332031d80fb08cdf069507050177c07865d3a30c6916540aeb1f3d81f9911be8b160288061b00a528a2a1e7f04f905070281c0a040ffb4793a3cfd9bf63bbe08d4861166b42285c0a180a1a038003a381e8e0f5603d703d981d7c89b626bb937d109f20a0e0503814081ed487894795a3b6d4d0c268f5e55a14384cc80c7605153aa6820022c9d1db6cd9246031371509b80ef766e1a14940a3c052104fb03cad9b9407a966c983d3d838e427a42da02ca80a8404a92167a31d80c740642032f012f109340406441b821bc084088a70467a1ab10d3806ba06c3012d84f5422fc17fe08cf427b2b254356414d16c70d85e6cbe2664020021e999b58a9f742e082df819fe86804340a341918de0639063b031ec191e0cc6066f01a2019960d17063d40579c183002d19748c760637832ac0cc80d2a06370335c1e9ecd020e1781ea5162c10d84c36042e9114e0f2b45f50253c27841649162c07a945750f4f8234a2c9d1ed4b61f44ff017084d0c04dc1347a1e994cc80ef7463b10c6974e88cdf069502bac16541c1403d4af9ec162c08df4c360144056da3cae0ae80afa07b523d3d0b8409fe1e390f3e021e2897b5e7781e25140e361f426e431f8200a11a99a82888f022401bd00e620e6b039d038e9136c4d5642ba02be87c5e873c426e0170a18fc184563248466452f813700d588d5e486c21c791c7e869c035101bc40de00e5b461f23168183c073c44ff02bba18d42c9d0c20cc20426c014b814be04dc261413485173e05d002e8818580e20071203aa01d9998100eea47832d05041488d3e034f0356c1bbc08cf4234330f40ff289fe02e145558200a184599c0881b042d0386c0e2c06f946fb21bf199c84cfb038c21c299a0e89f604fd037f91bf6aa7146eda37790d380d3e037881b71550cd97c4cc807086681133f070bc2c9d15d441c7214a22ca809530a7e162c430a08d28b2744ff0170874e8a679534301c2186348b2a063b0999015d63e7b066f834a81c2e88df4e0a02c580a20186c181e852982ba02be8863e85c20e310469665fa23780dec0e2a037c21be91beeccd642ba442f9a0a082911a7c069e06ad83778119e8468661e81c251c5e8aee04ff0170878e4097a42548253c7cb406fe445f8e168467b30f4234530cc682820a4469f01a781ab60dde0467a11a1114e044a16ab930f47a2eccad43f83015915dc3eda08008b276645a2cac165e0ffa477721e1513fc05c22005a31d80c920ca603320199819be068a034609990713e0faf5b4c896fd080c8db6463721a7018de0d5f065d0ee9c21e2894f1e7d061043ff03ff898ca07d943bc23c394b7e8db6434e0357c774e478c03d021e5113ec0a2a04a7814380932365f04bba999019748cbb432f231bc0c720c76066b819a819be0d360278227190a528c4e061f8c6684ff017089894a5bf46db21a701abe3ba723c6131640ee28aee7e2526861347a999018ec064903330337c0d184c4e03bcaf2ac3bd50c6979360aee057587da83bf21dc14cf2a686218d231d84cc80aeb03248199819be068c1e4d8fa682ca21845183c8c1f50dd22f988f1885a64359217f0851415d0985c8e9f03ac110c073dd30ac0ed044ed0ec544d622b983ebe2184381c0e0a0f7a03e081f180ec0ad1e42ba4430a60ea381c0f82d74e164e8610660322e7c0ba005d1030b01c400e24075403b3226d898102cc05d850d8fd1dd48f06427c8283880c715560ae845731f5735d3442d01bd8980285748c7b31781c1f0b27430821ff81ffe042525cda2e780ba005d1038801c481cd6075403d701f041fac07f647f782cb81f368636055d812486c84861144b7826e80a0a4ba645bd040990b8805c805cb01b791b7c8dbf437021b85207e87f942130e8250d380d3b069f01a800d440574057b031b90c7086ac06bb81b000d9006ea06b5835d81b0e06b106f3035fc0d420fc747dd231bc0c720c3e468f832dc19960be722f381e41137c05f004fd81831182c8520052782fa80bf204b0079d226ac146e0f06425909eb82ca21845368a19bc1f160263d61fa0bca45d702ddc55a129fa08500a8e22d39262a5cac26e81576c2d608d485944308a1ff81ffe0460024912e0d0b02058207ed21f311d948636055d814141374362a597b061143ff129f496ca85310533018d80c68457947fb03fdc1c4e071403ab01ec00fd80fee0767a30f937163a094378a1a700fbc8d7723c6a27ec09f807924dda879e83ff03ffc964e0f9703e703e791f3e07d00383038380e940f4a03b0ae82594e4884e0282826e818dc8638431d231e90ae80afa057b031bc0c720c76063d81f451f2c87ca4325019c819de0d1f0657033d8194c0d2a068306e2c4cc81c1418022147813f604fc03e4a3c5d1e5e8aba254286ed5543247ea035e2232d1a760451246e21b68587c1ff8963e8e8e07af01ec11ece0ebe455dca6783ff1279c962a0769076701be41cf60ecf653922aee4b2418410ffc4ac907fb03fdc1c4e071403ab01fb01fdc3a09653921098109c0c6e431c218e918f48574057d02bd818de0639063b031ec0ff88fca43ef219280cb00cc60339033bc0d100d1f0697032b819ec069a0653034a81a0c1b8b13320705060088524028f0148413f604fc03c921e7995ae89b703bb21e1180f4860505f7817d8817618620802846a65428a8648b181bb563f50232d08a404510208a23d909680a36238509ba055d92b08957e86f6075501d65852c21681c4c0e2e614b04694235329c90ae80afa057b056fc94fe8bcb071581fb81f7e8ffb43f32e8253716084e0637218e10c748c7a63c6a31bc0c720c76063d814940a4c051e0290827ec09f8064a032a019c819de0d1f0657033d8194c0d2a068303c9d1e7eaa1903ec32a148fd408cb42250114491b888f645838121411be88ff44338eef86afa1ac50d380d3e06bb81a78ca6518f5852cc74861f41ff81ffe0e0707a381ed90f840f8747c701d81157606368b1b07fe07ff9298d1d1c0f4a47af01ec11ece0ebe455d818d8137405051eba2d8c1b0bc1ff81ffe4a57437b01d291d54075643ac839ed1576063604dd30a583ff03ffc94960f9703e703e791f3e07d0038301d850c6c05055515061143ff1279c94828a66031b018d01fee0fee15660ecf83ff1289c1fec0ff7071381fb01fdc49de0213021389466869e469f0663505241ff8331a07fe1052234f81ab608cf423431e300fbca1fc4dc5c99582352165115764a0345e5838ac0fdc05a103b4ae82593bc09ba0637218e918f49df2153e878c918de0c76063d81649164ca00f63c50347c1a540d06058703efd11ec8aee1802224580a422da60a694a014adfa5fc876701d900ed006f810523277874128d3e0637218e918f4869e06ad831bc18ec0c7b0467a11a11a3e0d2a068303b198f180eba50fe227edd0c41ff814be0531028281da41d9c06f80767a2aed852c1ff81abe86b1435921a701a7c06a20356036d81bb6069e06df8379c935849c9452f814140ed20ece0767a2aed6f7c1ff8119e846864db8803c937e0fee0767a1ff1331a87620c228abb24cc016492b7e076a461f2316860f526cd9330076903b449a783ff03fd81c4e0426042706e2c932a1f7a0ffc05310533018d854683b3e0ffc08cf42343266d933eaa3444dd0389e4cf41be0084c084e0dc5c99783ff03b190fbc89ba546949954adfc98c8200a1ff81c4e105263c6a27ec09f8079263b4079e855d897f24b541ff81ffe0b7a24b101da40ec28ece03b003b281d7c06f9073d81d900ed006f80767ae8250c6c0abb024912590682820a4541f834f80ed4869e06ad925a51abe869c06db096fc3b15259c8f1a3b1a09f204fc1dd38ebb82ba115cc3b1418450ffc0fff245783fd81fee0e27038a01d580f600f8703f603f681fdc0f9e442781098109c3a094637218e10c748c77463d212480a0a0c6f031c831d80c780c7b0325019500cd2067206778347c195c0cf60653034a80cd00d061332124590c600a66031a115e5187c86f14379237991bce869c069d834f80d4406ac06bb8361c0d3c06b2248ba15d015ec0fca43ef3172d0a3c09fb027e01e490f3cc7ea769107fe9209059443ff124340ff885c502e482be80b4c998d207f07fe0e0a122d491a049031052234f80d3c0d5b1dd3c8b48234a11a90ffc0574057b1172d1f9487de47d7214780a4209fb027e01e490f3cc7ea247322c1c161c08f642428237d91d0869c03560232d089443fe0dbc06f191830611646e0232d0d588d5b434e034f80de206dc083905918200a11a908a20452047b228d81634059146db21a701a6e0d6a215107fe06afa1ac50d64869c069f01a881b6c0dbf06f387a8d0ae80af607e521f79164e8594430821845187c8626030c22f6c0c128bef059d216e094fc1ff8cc6c1e7909f8478d0fbd0d3e0d951bf108d50fff031b017100b900b9604dd1221515760f9703e601f381f3e07d00383038380e940f4a03db01f45204cba09436f236fd0dc2869c069f01a88092405050356035dc0d9006b103509221d13f604fc078ba3cbd8e291c7e1ffe478d0f95040142ca218451ffe47bf4537814e41c0e070507a381ed91ef40f7b03e101f181f1c040a03e42213c084c084e1d04a31b90c70863a463ba31e9092405050637818e418ec063c063d819280ca806690339033bc1a3e0d2e064d032b819ec0ca60695019a01a0c26640e0a11f0909c0483546afa1ac90d3806a206a781b201b3e0de7061f321101e5c84fc8f810a37029a2286c0f7286104308a21e80a688a260435830f92aa48aab431302c1e404c11a90c22c7ce42ba02bd88b968f7643dca14780a4204fc079731fa8901008cb4356235691ab6869c069d834f80de206a8036801b280db84817047b241d98bc430fa08d2846a43082184510f4048502380237d116c47fc0435830f91556862605d392428234a11a908940451047b2121411be88b623f991ff011fe88671dbd06104583816100b22861842c4017d815bc85610c130db7469d81aa00da03ea9076f255496ba20b0711ff0469423522c9d0c2088a7045d023d911ee08df444f91f610c0a0bde05ed82ce90c30854202c485708593a182517de0b3a453b82b390ad40ad60244a21fc2a6411a941488d3e06ad811a1119e845103dca23d98f1a88ba027e0f2e878b227ec8f1a1ee60b2886114adf91c290b4a0bcb02f4817a817ae0c37030e038ac1c5c07ee07fda213c084c084e1d04a31b90c70863a463ba31e9092405050637818e418ec063c063d819280cd20cef068f833d81a540668068311d9c8ef047910793a27ee3c742bac0bf2305e8efe0f3f427e03efd15dcf3e20802ba3108d5046a43652365d1a7c06a206ad836ec08d088cf42c921144e72d1d050d9086ca434e034f81a6e0d5b774f040146afa1ac50d380d3e035601a7808d088cf47dfa2bb879f089fb027e03c9d1e7e8452326f0574057b1172d13f604fc0793a3cfd8ea48d5f435821a701a7606c006c391d4d0a5404e9427422318097c27ba8e8813da8e8286c84364a1b290d380d3b069f034dc1b0c06c106ad835e88e5e3b4844f5a2318097c13aa08d4c7382395a34dd1a74869c069d81b001b0f1cc608d48d77435e21a701a760d86036091cbc5d8c14d208d4852a051b06fb8274d1c508e3e86ac46ad21a701a760d860360813d913dc852a025f04e88200a11a9119684510229023d908228a36025a043e179aa14d20802846a445d0117811ec84114513012840a6884f2098904014235216510c20861147ff91af11036085a042f810c008f0047907072386c0e2c080f038c21699109e042604270e8250dbc8dbf4637218e10c748c77463d21a701a7c04920637818e418ec063c063d81b301b3e0db606f3019280cd20cef068f834b819ec0d2a033403418382846ca059322c1c0a82070a461f2c47d15dc3cf8431302e9c0a42490a0c20861142ba02bd88b968541038521484623e8aaa45d382c1c187c862624850fff234c81f301f3e070603a503d280fa2884f02130213874128c6e431c218e918ee8c7a4282831bc0c720c76031e031ec503c864a0334833bc1a3e0cf60695019a01a0c0574057b0a23a2e5c10050b288611632ea1258125c092f037b03a380ea00758075b2213c084c084e1d04af8b918dc8638431d231dd18f484920282835dd0d788d7a4637818e418ec063c063d81a701a760d3e0325019a419de0d1f067b034a80cd00d0606c301bc40d820dd61052215d015ec0c3e45f39172d13f604fc03a123a1d09d48a37046309ea82ca216990dbc8dbe46dfa1b810dc2869c069d834f80d4006a20356035dc0d8006c806db01ba81ad60d7606c381ac41bcc0d7f0350918f009243d741a0a215d00a0a463862b98e0f8235218450b02058220fb084f02130213874128c6e431c218e918ee8c7a4637818e418ec063c063d819280cd20cef068f832dc19ec0d2a0334034186c2806115a0a2b7c88ba88524029301478187cc5cc44fd813f08c1e45dd630582f9c15ec45e71e370b27430821798179c182608d28b274308218458bf8060945ef02f6c16748542061f218980c308aff02c00adb82352184517d4060505f7817d8353604b0061f22f9c8bce09be0787a28dc09ec89eb445d012c811ec8779447bb95da2f1042750a38053442ef3cdf82352184516360c5f1ea788f68235218451e3487995da4222e811ec909d5e8c8c3e8593a18418b9c85e605e7030587fd42bd88b9645730fb304694308316ed6008c5b7457f016000fc285f003062305915948a4702fc82fbc691872261f6c1ce903ed315d460bc11a5164e8610580222bf815fe0580023605e3d0fc2889f05ef02b2d1674854905f78adb8200a11a90ffc0fff040f0207c111e04480477023bc0de80e56439b039bd1cec0e3a431b02aec137430d3424901414204c88cb436f21a70356426e985ac16511a6e86a1434e01a881aee06e104c7a132112d45a060b9405c60b4d08be5595046a435881b70164c859245872c1583ff031ac0c6c1ff22094ec26164ebe64204f404e426c014c80a5c0a5f04dd013722b441841182e860c42fb10888593a18418164455242cd02cd8173e05d002e881858185c0710039a01d9980a60eea4783315550b84b0128016c051063b4052820022c9d8a5a8927024a037ac0e32074403a703ab81cf4873e473fb150812eeb79a8a8309fe58a10977465d21979197c8c6f063b018f00ca20cca06938192419be0692057d01d690b841c141fdb2305d145c707e08d286106282a14200a120a1606ff8391c0f4207b1061381d791db48ef659978100115f40af603da23d390f5085c2133cae0c118ec0cba465fa19900ccc068a0637831ec208e8c6e067f833a810cc04064437844644d542c9d0c20c4ed459b81798179c0c2a071501ce016560b2f03b421e151ddcc4f342928b1390b84b0da0800ac3c42e1027f88016c062182d04004234b1365080a08db038e238ed1c7c8afa057b039dd1cb4872e42e1027f878e4097a42548f8f57ec4f8fe89aa8f7703b222bea02b41001164ec42f05d781790177644b64535814d8100c080702cc03afd0edc877c6260224681236048e0803307c5f20512dc83e20afa054d23e3d0ce48ce74675227fa1fad0e703dc41182259c1651349218468860075c475ba2be815ec076a476323b1d835e0b27430821ff81ffe418a4292814980a3c0521027e027ec82660eba6243a2ca817de054220a581825829a0bdb20af2186118de0686034c82dbd18ae912342c4831d8216c868a026882eaa02941001164ec43a4637818f8191e064a032a01960198c0688222002ce90d0086814683218e418ec0c7b0320832b8196e0ccb034d032980cc20c7a222591188080c893f043788c9d216c841e024290630244c100108d284020209014f010cc04b0020b2110113568498021b010e0132e08df60d6023dc11fe860945838f9152b7a858818af0400622321008082804b0464f04004234a1019113e886f046b10b6830822f780c12c1ac42fb10426218c2c9d0c208cff069382ce917bc060960d6217d80ba8186283e30c7e08008404037c21be91bee8afa057b038bd0e128e1642e1027f878e426757cb5365f161d0118508c4c41054fba2df819fe86804340a34194db88c6f031c831d818f6049a6db304004593a3ffc8016b830463b032e919768cbf4324819900ccc0cdf034501a3018de0639063d831b80ce20cea21fba2ca8713e053e7d5736991f3dc3c8a1d6231bc18ec0c7b0328832d819940d2703248337c197e1c14864104615e350462820022c9d877043c30230a1189115608ae21e4231bc0ce40d1f21e989b70080c8b3a431d231d81a541c147cc904004234a20a8112c0a9a446fa2b68194e8c17463d81a58e0a4100108d28c6e03288dd7c20342c9d1936865054cba31bc18f60632067f8349c1a4c3e6416750b2745950150817de43ac054d2ad150ca0a997463d818c81a4c305e0ce4b6230ce904004234a13f86cbe2c3a0230a1189115608ae1e350237d53ee08961397b830820022c9d0c208ffe0535814d814dc059602cc03afd09fc434342e103e3d0af407ba61bba19450ca48c6f031c8326c19de0cfa068d033d80cfc0d1e0230a9e2056f808ab21bc218480b140bf615b705f28475046961b9a31d8193cb08e08d287fe07ff832ac195e0664066f81a281a54434c21ad0237d10ce08970231223fd0c9c8584031c82ea80cf00d1b026822b39093217ca0c2084380517022ac0a5284614244a19390b120639030c219e0187e0621159504694308228ec0a200511046fa1861087008ab8269046943ff02a690ce48ce7433a233a918de0c76031e031ec0ca20cca068b0192419be0c9f065f8118508c4897b444b8237d08700a2e0455811010f74899604cd015e8135c852947c7a18c42ecd01ac4bd50be513fc4318077f21dc54d0c26646bd7040059a68f1c879f0097a44bdb0c2d7060049a020322bd812ae3e5a1dff0ed6457b012a4095029ce43b9247ed6b86b48c067fa31d818de0d2a03390347c38280a9a456b0c17a0e53072d83e4c1c8420022c9d852c8b2a02a1012a48530429f4293014780a4209f62167a31d80c740642032f0339c09788a9a424d0101910de0420422c0fa8008d2861051878237d08808c8f46378349c724a85d8030c21611f4d411a50c2086490653032ac0cc80666067f01a281a5442a4421c021bc11be88672155a31b90c708c6f031c819c819340cf6068702a69116c42b2030c217e9c98418411ffc061202c20162811fe8ac60add040043082101971eeb9ff444d8311847fc1101740204bc465d231be14d4d97c7060c00b5fa7ad9ac65d431b80c808c3e123405257e9f42944292ac4e8200211a584f437161f3d8e0c1801688df5fa7a32e918ec08670288024d818de064903320199819be068c085b2133918dc36990268907cc20342c9d0c208526028f0148413ec3e88211a231b90c70863a463d231bc0c720c76063d832e8198c06720677833e8195c0d1e034d034a81a0c0b3a453b8e57d126c0a9a42a73091484a039a642ea0186184748569056b8315d09a90322164e861042f8816a80c3084d044cf221f809a410b642c48c578593a184117ec856c056b02b680c24423a42d50134110fd032208d28ffe07ff82b39159488fa0b0d04004234a2c9d0c208ffe07ff9082118ec0c7f032f0339c0cf20681059d229dc72be8936054d212a0080c8866020b2226c11be843802202323d0c908c6f031c8349c0d320cc7067d81341099c85aa02ea013480c30858602c482b2915ac315e080084694324819900d1439021cc12e57d19748cbf4637831ec0c800cea11878da3508808a86021c0101911be889b6cc90afa0fc141c960e801708839c41ca45bf0170453ee8cff434021a051a0c8c6f031c831d818f60c8f0663033780d10064106658345c194c0c7a133203bf9461036d4428f0148413ec04ba73050afa02e10f8f82e110729838e0afa1e1d0af6589f05c2057d077894fba2df80b820cff434021a051a0c8c6f031c831d818f60c8f032a0331819bc068803208332c1a2e0ca6063d09990461024f66da92c074e09824688abc2c9d0c2085f60302904240c30c0ea46378323c198c06720677834b8818a40c74312a21bc150c0a9a453b81580167486804340a18e418ec0cf60653042d9090a045802b7216202eb25d8628f6416b20c0a28ec147e052005178ff7d7c8b05e282ee85f602fc8f914648c41091332070507c90a9160c1904004234ab0d87cc011ba0932a31d8195e3fdf5f242144071f2237e080084694593a2ca817de3fec561b0f98011ac043805170110110ccf3fa080086580663019c80d100a9a429e010190c70863a463d218e418ec0c7b034d032981a0d01ea10de095b826f0d27434a234a91a5686964637818e418ec063c063d8323c0ca806580663019c80d100641031d01988194f044a16de89af55fa0d0f82c484898200211a5164e8d1f434821a450d248c6f031c831d80c780c6e0320019440cc00cff063f032a80cb20cc70344819240ce84112059d229dc15348a86020322198093c04405b4d8416820022c9d16540542054d214f0080c893f04ada3278200211a5164e87fe0693a1a511a5486964637818e418ec0c7b0339033bc19960d17031d01a0422460ca702ec82ce9135e8a77021c021bc153488df420322b5811362b3a08008b2743ff031b819940cff068b02ce90bb205d4053b9035c080c8866024f0134116b48664463b068582002100810de0a861c92a26b9153491234673231d80c720649034201101132c2d6a091242da0800c0bb080d04004308221980a780a9a456b02b3915948414062304d08593a18e118f48639063d832dc1a0c04b0203e8b3a8593a18416c86364217dd8b1e880d80afa057b010a00ec80768038e03b191d8e876a43ae23add084c084e0dc58e82518dc8638431d231e979f08c6f031c831d818f60526028f0148409f809fb032c033180d100d1f0697032dc0d340ca606950341880f48bef17fc817d8167484b0030c2175072ba85840c4b04694593a18410ffc0fff0304a2f7817b60b3a449f82ea80c3085d87d6f0bea0c1304281cf540660258a707d145c09a7216d0bee04ed3e489f17a17083fcc347d18ec0c6f0324832980cc80666066f81a280d180c6e1c4fb6b58308230bdfb0441fc2ca427f960250034234d002d145c043857eb0baf05dd81770177c40485f5a213b8234a11a9164e8594430821845187c86f14379237991bceb19a434e034ec1a7c06a205bd02f180d800d9f06db035ac1aec0d8706ed035f81b7e06b202d3240985be40b4e02d702d6c16bc3eea159c8fad9160e0b0e058f023d9090a400542cd02cd8173e05d1030b030b80e200734077521d991e0c87f944ff1002d18ec0ca6150840088200218e80cbccbb208d28ca60332235d8200aff681cf40ebf03b201da00ebc071c037c041510ed48ec65e7d22bd80c000ec75ff6213e409f80ebb445d028d813de8917442304b68234af3e022263fe5463b032985420ff7e164e8681193a82ce917de054224810ca606558199019be0d2a561d04004593afed87f6e8a6b029b038181c9c07a107bb81f10100c080703b723e3d0ef88a9a44ff019c919ce8cea4637831d818f6065106938401919be0cbf1332070500a20097a485b2269c294cfc31fd0c100108d28b2744938125012540deb038c81d100e9c073e425e232e919768c6f031c81944198e08df4433814402674100108d2bf924217021781c5e8df7437d227f84cf28c760324819982fcc8a3f135d0469430821ff81ffe3f77428401424142c0e47061383b69665e0ef643da29a3d70608c76065d219900ccc068a0637826ad17540c6e067f8a7384cf4100108d2bf6144470236c1cee8e3e471da396913fc26795e39031d812f48d2a025482bd8382835095f1fa1cb90becf9167eba87f047db227f9aa1cfcd81e1c877843f02fd3d09f209fa04fb01e510f408af61e6c028d80c00a2ae08d2861043ff03ffc6cbe383053320237d19748cbb432f2144018de0639063b031b81a4e0caa066381a2419be1c2f1c7ba14a50c402eaa13fc3f1d5f9383b590ee2bc7204bd22538129e0af6050381db10c003cd8051b09ef9347ae9d04d0c0c76077f29990191c10b65e3904c104bd411a9160e0b0e047b212147e24ba74134301de51dfca6644fbb0ed743b8af2cc79f0097b5e77897a820022c9d0c20859c02f302f3818540c2b071501ce01ff4878544ff03059586c0d1f434821a450d248c6f031c831d80c780c6e03288331c0d120649066f832f812f484a802032e27c7774d90c6c842fbb163d010a008d28b27430821ff81ffe0e7a03b201da00e38105443b52e82509b2084e0637218e10c748c7a4637818e418ec0c7b057b01960198c0688068f81a68194c0d2a068303b191d8e9c14059d2c01117de051e0290827ec0c12893f05ed82ea80c30bcfa4b6204d082aa22abc2c8c379963348d3e06dfa83f8308a2be8187cad1d5f3e8de7854d220f8203411a910f4f3f208028611440d821681bd43e2f5ca8283f8328a194918de063906478332dd00c11a50c2088df518781101191e86484637818e419940d270655034bc13548618447fa265c0ac818960ca28ca64637831d8191e0cba066301a200c7439021cafb982835101ac96f94100170608438065d2197918de0c760637033281a2c0649066f8da64705c110271c0adf2164e854202db0adf842d037a80e3086f945cb3e2f83082305d0c1885f67a350c8f4324a31bc18ec0d270348a90a8200211a50c20be3f533a2f8f50bec0c76146f019901a54097b430c2db350a220622042d821784cfc184119be0d2a27830b27430822f6c17bc1cc30c3126e4153529061685267494830a2c933a411a50c20b24613320237d087004404647acd0d18de05f6069386189869b3928200af8982ca41415605c123813fef8060b288b3f05a30b9a824b024b80a0a13120dec071a04b78f45d080285944308a25bc13743d595eb28f7cd14de0539038281ca41e8e0f7b02050cced7c0e8b0e11388353c1b3e087a05e3021ac555cf7fd0b1819f3434e0367c178c15520800bd2908d3087a1efba1a701a9e0d9f06db0554920ec21ae1abe2df202c8a2f18879c11a90c22bde142c081608160c075002ee0f7950a602cbd42c8a40994f6236da6c3e85c8081322f19eabc10050b28bd6d1ebe21258125c092f071b83a38167e0b46199da2de87b4a8b1a058b016301d368505074d211a508d48611461f21bc50de48de7434e034ec0d440d77036001ba81b0e0dda03590131117ce0600047b21190118e04ea04f7023dc0e848e87473f227ec0be0050e02fc8b0d8648c0c16446fa347d14560c6f1b943aef882c2f605090a0e9a4308a84f10d380d77036001ba817ce0bbb061f21bc91a760d8706ed0141415ec04c4474da180008c808c704f7013a81d0e8742427e028a80bf205f0088983059777eb33d1a3f046a4308a2eec2b228b0e3d353d6f5ebc81415b0fc40990dbc869c0364012480a0a5e166c3e9785481329ec43644cced7370409a0802846a4308a206c08f0333b45dd8e5408134136409b40ede1ead0d84c667690580813236fd1a7c0de620b90bbe0f0307a603ea3d53836f21a700d980d9f79a3333b42e2017201edef53a144c14d209240505039601c207a0a8e97036f236f91b7e86e04370a1a701a760d3e035001a880d580d77036001b140d9006cc06cf81ba81ad60d7606c381ac41b3c0de606bf81a840aa4165805e3011a979d2184679f03c670230a1189089808970203220f808a808df4328ac91918de056403390a9a85ed061885130317c29a4d0507a1486f146f3a1a700d440db603590b7c84b7e3d0518c9226e83b14f40c6324853204dd0b4743b141d891d2e409a0c22bd004d420e9788133cfb858b0571820324f48a4941200435c5d6c308c39f8204c3ade18dc863a463d231bc18ec0c7b068f834a81a0cf1820be029fd467fa1a0518de0c7678d73cd1458702c78187c8be7047b2177818bc05344513a100579aa04c45e6c0ed20122e884612dd08c6045d026fc27541005139604a10f5608cb8200a15510aac84190a8304004231211850898041e080d0ffe03f901fd01c3c0e6603a883d5c0f7c0f7e07e78e8581fd6bb6b1e428d89079023b2945bd0f1f81d96bc7d0fb90cba465f231bc0c780cff069381a483828eb3e08d2a68f5343012640a1c0c761332019840cc80cdf069501328382804ce4294a219ced04100108028b275d3a2e0c116540936065d232ed6d320c6f031c831b818fc040642090219814f40411420b222f9cfc47f4c200c3ff809f209fe1e2f8ecb87ff026d81d96850578bf04004593a3ff878e4097a44bdadc6112ae05b608820e214203432e9197c8c6f031e033fc1a4e069278c10d1f516304695648222adbafc326d0ca08c6f063d833fc1a4e0d260e0a33069dc38ee2116f4102645cb817100b9006de46df236fd0dc086e1434e034ec1a7c06a0035101ab01ade0d770364036bc1aec0d8f036b037680d620de606d501a846ca237191b120596008d4861147ff0adec7832bb7e1e150232d1f54bc2d422e02ef811ec8a26029a2317851d41005082284a177af04014235218451ffc0452022882afc082288f6422e0233d15f68faa42c70151815ce862c0c030ffe078faeee80f38bc0a0467a11a108028ffe07d52f02d101c0424025304c49dec840182002100508d2846a47ff03ffc1f5487dc457da17c00ad0324613320ef540c188d1f434821a4518de0639063b031b819d60644033c01924157c3be00465a22f811760411447b2104811ee0406446fa28ac10dc3aef42202143821a410010802844a0567214f0080c88370208a106809888bbe12dd0b2747ff03ffc382886320693a34a918de0c760677833e81a3e0676034083059157c05f8059d229dc159c8aca422705868234a305d75de8d1f450f109284eb8ee9d77428a470e0a2349d1a548c6f063b019a4199e04de07ff01f7115f685f0045f813890894232e0802846a4467a11a108bc08ba766f0ffe07ff81f7115f685f002b4022fc0c1888cb468fa1a4108940c6f031c8333819d6066a033c033ec09bc0abe02b321389143c0a1f0b0d0ffe76750ffe027e027ec0f388f1f5dbf0e999767aaa816e330401481322e5c0dbc8dbe46dfa1b850d380d3b069f01a880d580d7706d78361c0d6206a11b2885961da6c10051ffc04251d9aa13e413fc04fc04fd83b2d0f388f1f44dd0ecf5204c8b97036f236f91b7e86e1434e034ec1a7c06a20356035dc1b5e0d87035881a846ca23b48445f8117815f626990823040142352232d08a404510208a23d909680a360262227284f54e999376a9bfd6e332b7a765308be045d8104508a023da1ffc3a094637218e918f48c6f063b031ec1a3e0d2a06830e8603ee4ebc0761884250dc583ff808503a094765a18e90a0a0c761d33232980c600a671b8ca99900de28de655432a8c50d380d3e02ba035dc0d3c0dbf04c7aeae43ba4ec190a62e86e1774e85e080285945ae4b6589d332dc651bcc8d3e06df8ebe91ffc05c20765a3ea9177c3aa70f050ffe1d7a03b2d1f548bbe1d3c078287ff0e7dc1ffc3aee0f050a6674cd3ad60a533a6643180299c6e3286f146f321a701a7c0d77034f036fc1ffc3acd533223299194eaa86463b031ec0ae80681034b0b0d96d6cc91a19bc8cdf4637831d819fe0d270348818315fd6305e1ffc2a864b2c0a8c50ae8098f43ba2eaf919bc8cdf4637831d819fe0d270348b6b88200a16511ffc3a7f1d4405a682ca23ff818dc863a463d231bc18ec0c7b066f0347c1a540d061d3f81831182e85a657f58128878fcea91d0dc337c1a549e160b288ffe0318014c46e3286f146f321a701a7c0d77034f036fc38f08cff4340a3ea918de0c76066f032984cc805dc02d321dd108028ffe0e70aa8c5128c04a20208a3c7d0968050e15b6879c843302259946c10051ffc2b7344b581438082284a11e3f0ffe1d33a2d380ee8b8305347a9a1819748c761332031bc0c920664066f81a281a540cff747739950b2904004234a2c9d1ffc3a1b426c026e809b80ecb43c121dd113fc04281347a9a180b840c7613320e0c10c92066403330337c0d14068c0695032e938280c6f0637033fc74768b2a049b0da64080c88660220210e011be85100294a269826742c9d0c20b89f059d2e8bd09520a3b02888e4950bb0186208a404513d5b04005c1829a3d4d0c0cba463b0999018de064903320337c0d140d2a1c4f831b8382804064294a21bc145cc75271a00ffe15bf38d28577300498cd37228603031a8740c8ffe021403b2d1374050605cb0e82c71a0e74e1ffc19846c5104004427010982034e7c1507e8dbf469f03799cfb41101132c26aa0c2087fe07ff81861175405d80fea38f7822508ce85df0faa87ff38d1820022a6d0a9c883b0413840687ff0e38d09f205240292814780a4239d244dd066101ffc19bc0da28e75d73b6079c4200a59603ab8898f44a3159087ff013e81e3e84a23ab90ffe0b2c0263d55a0e3461ffce34a1ffc0ecb427f027d813f4079c478fae635174e0bae03ba216511ffc39921cca22bdc1f8c87dc47d52e6200b28b997434e0376c736a05a646dfa34f81bcc84ee164e8ffe05ff02ee81836878242f60e69816748cff5ca7831bc191e0cc60344398282e0829dc126c0b5a4683a1a110d0a8c6f031c831d818dc0648065d819907204e57e0b2886de15bf05a682ca2e63c308c16510c2285741538a5b4c6edc3ff83308394807ff0e54c7d5418450b6805a646dfa34f81bcc6a12164e861043ff03ff8167486804340a1a091a0c8639063b018f018f60641064d032b819ec067e068b83478194c0d2a0677031e87200a30f0309011010bb20bf6021c021bc722c08b602c532ed849b0170425e411a50ffc0638431d218e418ec0ccb068b832980bb2c8f20b28861145dd9a4a8d358dbf867fa341918de0c7b06478331818f4e40a0b28861147ff02cec169c0be61c77a15d015ee0fc643ee23ea9726e0bca58cd01ba11a7ce4ce1ffc04dc03c12e4bc3ba4377818368bfb187d05d816df0b274308a2ebc17763916059d2a7dc09520542085e39218200231b819941ccc080d06e206ed8306d17d438e845b7a29d80d0cb7270637832e825e4100119fe86804340a341918de0639063b031ec191e0654066301a200c820ccb06530198418f439021b9023278200212e102cc10010c2087fe07ff82ea80c30b8f7421c01624d2ac100108d290b6446fa21bc10ce0406424d04d08308a3ff854e28ddb434e01bc435083eaa09520b7e02a102a694dca2dbe70580ffe15bd38db864fad9290c780b7e04ab29678593a3ff8141c388442da02ca8719e89ba1c680c66842763eaa1ffc66121ffc0ecb45bf0e26c330805944308a3ff8716a319a188581699175c0bca4374234f81bbc0c1f460f216c40fb88c3e45fd03f1915d4379d1f55040047ff013700f04877442548e0c16cbe0cba465da197918de0639063b031b819940cc703448192419be389f1bb484068234a18410ffc0fff6ee90ffe02ba03ea90ab83886426e01e090ee884a91c182d97c1974865e465fa31bc18ec0c7b0637019000c920cea6ecd319a4277049a0ee90ffe1c2922bdc1f8c87dc47d5215707062859444dd0757133781b45024c05960131e894e1c370c3f51b9c869c036f1a688200a2c9d1ffc0b4e04a301288167487744208a3c7d19fe86804340a341912cc050e0637818e418ec0c7b03c12323c0ca80cc6034401904194c0c7a463d0ffe1c19226e8708e8bae1bf1ad9451abe8faa434e01571c16ca83c706eb64e1c208d9445456e02a0b288d5f4358a1a701a7c0ddb034f030792cb005bc131f05945bf1a16996ca29c011b7f0ffe1b8c0ecb9b8f212684bdc2198203437385e542c9d1ffc048c048d0246c147e0a460527099910ca2865246532283818de0639063b018f819740cc60339019041996063a03408dfac16748b4e1c0683b2d0b822b7f12f70ffe04dd06611c04ca9bd532c16511ffc19bc0da285960131e894e1bf1a2bdc1f8c8faa5bfc816990dbc869c06e730fd8200210051ffc096704b5025ac0f04879c4208a1048080c886f05430116821043ff80b6837e242ba0df8c1d968ffe1be1077484dd2ac982ca23ff86f7a05a6436f236fd0dc2869c069f01a881aee0dce06f301a8433080ffe03ba2df081d9689ba0eae259601794849804c7a2e9c6e440baf04a7013410f04843e135f29f71b25a25ed12ae049a207104004593a3ff86f620ecb54fb8d92d12f68b6e04ab82a69105640e21ffc198407ff01f7108028ffe04dd066f03ab884980251025180ee88f1f4208a20dc20708866029e0227820b4de6412f4b7965b2b0cba87ff012a4177c1e0a08008469430821ff81ffc0fff04bd232e91976865e465fa31bc0c720c76063d831b80c80065103300332819540cc7033881a240c920cdf0675028386ebc84dc03c121dd16ed20406424d0219808808438046fa144009a084ce45d521880134c14a610de10b6451716da820023ff86e8a0406443781101461edce2112c237e0800840147ff0c66817948dce46e7a1ba10d380d3b069f034dc0d700dc606ef01dd16e4e373705b3a307d6e8889470208a20dc080c8ffe6e57040047ff03ffc1e3e84a4428701048080c8a87054d214f9464e0af71f8d061147ff02f980fb88f1f461f21438464e0a0e07e322fe815ee307a15ee07dc488d8fc686939c1487ff0126009320b6745f30f1f8308a177861f426bd0934499a0800a69444bd234190950d9966d0c18461ffc370b0ee904004328a32996d0a8c6f063b032e80d0229f708fda20fc4bd41001164e8ffe1b78a24d809340b3a467fa1a010d028d064637818e418ec0c7b07d52323c19bc0ccb068b8329818f40bbe1332010196d321e0a6dd2a6644328a329918de0c76065d01a058c9c3ff81f548bbe03c12d97c6d68097b54fba33fd0d0086814683231bc0c720c76063d8323c19bc0ccb068b831e8080084695b4c881a1080c85100433328d820022c9d1ffe0936024d02ce919fe8d064637831ec197406700339031e812f48406441f82a690a7c85620563b574860ba18315ff21f726d32101a164e8cba465da197918de0639063b031b819940cff068b031f80c920cdf059d2100108d28ffe1b4c8101910cc0a7a020b211010fb88438044d88df830821ff8095012824437828b8088089af44d5213300bb28c4f0a530400454d229e8080c84a80941221bcb474319c61f42c9d0ca28ca64637831d819740672034082ce953ee2c3d12f7086a090904624230a100108d28b2742260225c4db808df459d2a7dc08a809361397897b8637831d808700c6e03200192591646e08203432ed6ca88639024d014f1b18c1945194c8c6f063b032e80d0229f74d29069e06cda7ac863781945332410011974b1a521e1046a42480247847b4286c14b60a5e61a929f712f50c9b464fa31bc0c780cff065f0a7dda44410a037c410a03b3411a96c7c18465800d87e176e0c3e4378a7f490d3809164aeb06ca46cb234f80d4006e91074a177161dc31f820b410946c2885944365234f81af4b04a16ee15a6131f2c800da2ac148308aadd436443ff9563431bc0c780d270349290a8adf811a90c22b605450b814301d1c0f476c25059443642b2b06cb41248bc2c136876dc12480b2885344364236590d3806a0036f01ba417948bae02d3217703d3411a90b2886115ae9a16040b04075007bd8d7c4163e8db646dd21a700d4006de037482f29175c2c9f0b4d04da1dcf0574199da1248593eb2f6080c845411bf05c2134309a3d18ec064903320199819be0d2a0e0a011a50c20a6cc060ba1831383e8a3b0517028bc11be90b6430c2219c134ca68e67248574632504694235210c410ce1552446fa2c3960bc14c9820c7ed00822842a02a28154514fc169a08d28b27430823ff81ffe35745ad4a2f7817b60b3a467fa1a0518de0c76066f033e81a3e0ca60695016194cc81c14030c223f8182e86290a5335a3465f2a3790c7806310349060c8200211a5164e897a44bdad61518de0c6e0328832d819fe0d271a44099901674a9ce14fe870500b58093a0258a1831083c06904230818e4192c06780567223e844fc100108d28ffe07ff8323c19f40d1f0306214a03828863206952161918ec047e08fda20e822042c9d6acc35094e0a218c41a4e8d2a546f031bc18ec097b467781a0453a02b2a08008b27430822f780be00bdb059d233fd0d028d064637831d818f60c8f032c032e819bc0cef068f832981a540c7a04bd225ed4cc81c14030c2d279182e86290201020e80a5284a044cd04408200211a5164e861043ff03ff81ffe057e057f02bfc0b00070c070d81cc41d3e0f5607bd03f3d0fd207ea03f623f6c0fdc046c046d018501f2e8636055d8d110092423651a3d0d3ed693405281a84a2f7816748cff43402341918de0639063d832e819de0d1f067b0347818f4097a44bda305d693c8bf7420f020fc2b742c9d0c188d1f434821a4918de0639031e033fc0cf00cbe059d22b290b5825ee164eb47a1a4d03cd90a0434df465d232ed197c8c6f031c818f0199c0cff064b019a80cf00692026f02ce917bc0aca42b3218310b580a7b044fa291c270c1001164e897a44bdad32518de0c6e065b019e819fe068e059d2a73817bc05ac0258a2b29083c083f033c215b80c72cdf608008fff06438323c0c940cef1a5d02b290acc882b1a462227d10740499021a0440820022c9d17bc05f0059d21a011a0c8639063d833d818f4349e441b81008083c083f041d0227c0adc044243f0a40741f4e88bf105222c581a7c0d5b21eb04005a460101908282b2e0800b48404bd225ed0954348846378192819de348c056522b2d0be00414113f04004593a20ac0b586e16164e8c6e067f8cd8459d42c9d19748cbb4637818e419fe0678059d22f7814ee2b2a68e08cbe431e01a4868e485f81a28a17c19a843cd90a04d1ba12f484a967290400465d232ed18de06390326019e80cf0346003f0a2fbc15bc8adb441f08b68200a2bd8117e20a4469f01a781ab608ce4467a1128105e0acb4208a20dc0a78401a0bf0095604bd232e9197c8c6f031e0333819ae069204dd8305d0a4013ba164e848e19f2a2f780be033f3059d2732c6864895604bd232e9197c8c6f031e04335193e044c08c504005a02231bc0c98067a1a080d08812f4897b44ab84019116e044c041581185584c2b2e08008cbe465fa18f018f60c9f06750118508c488b742b2020f854d4c64920948dbf481fa34f80d62b7ca164e8bef056f222b815b6900645b70113012f48462465f218f064fc1001164e8c9b065d0118508c4897a4226016d816dc09570203218e10c720c9a067b02b6c45bc100119fe8d064637831ec19360cba063d0118508c4844c02032107846ca25ea0b8433c7079b2cf790bf0095618eab35099af0cd4167ac8c6f064d832e808c289db12f50b274637033fc1674b361465da32f90c72063c033c0327c0acc84614226011588034275c6768338804bda32e919768cbe4637818e40c78068e033c0327c0d2405664230acd4108982c9117ef0b2759d5a31bc0cf433a645f782b6d66a08b6e63ab0b27465d0347c12f485b666a104004593a19301994339119a8218310b6c0b6b0290025e9197c863c064f81185116e841c04d783e9d177c1e026676c64a0d248d26431e031ec197c065004bd2118512ae22de164eb37519be02ce90b580aca4677a19e118de0639034701a419bb433fd0d008c6f031c8347c1a3c0bf766a10b2759b682ce919feac904637811301936118a164e85ac049d02b2919de86784637818e4200c864e045704618312052999a984008593a16a163541001164e8d1f4349231bc0c780c6e067f832f816749ccb04bd225ed0954a7260c148c164e641ccb864da1941583e8c6f063d833fc1a4e0d260e6587051800c323d0c928c6f063b0349c0d22c3be38288c6f1a4f059458cd8cb850b440b4602da0b200368a104e02ee3330828089ef87a5b32e84ff2c6b999622ee959cc1c2060820fa707d782c9d0c20b315429289991194c8ca7463b031ec0d020696059d2b0ed38f03246561b22f680c3085f663cf3310427c8b0ed13fc2c140ec50afa0308a2edc187c86f1434e01b20177407d95982b1e798008c1783b821df965f42c141978a1d890a2805c2133789a3d520ca29265d085050503818c40bec076243c627e84520c305e5828053443b12286d634c157856f425e912f684a8024d040682828281c0a04076243cc217080bf2b0c60c22b2da453501d2063340c3e45dd8f6e8200a16510c22b22a4537814e00a72070503d103de80f8c081a059f0bbd4187c86f143792379d0d380d3b035101b001b3e0dce037501aa81b0e06d206ed01ac817948baf05d383b7909b40afa03e42cac41ede905645df32ac848d0149415ec0f7648ab87b98234a11a9651084f9028f0148409f809fb079723c5915ec0f76430002f9c651808f6447b82c38144c045105552275908620498026823319198e8c6f031c819440c901a0311bf0a36045d0c8ed129c27be64568b2743dcac9c9090a0b1a02ad210d8216cb1d4063b01a040d221c78193a8497864768b3a42902c248891a17e412b4499608d2846a4308221e810ee08f642ad223dc161c05880555210c464aa08df432923299194eb246431c831d818f60bdb034d01a040d2c061857fc87050145e315e145c043802202323d0c928c6f063b0195819940cff134781225135e9c78022c91238328a3299194e8c6f063b031ec1a3e0681034b071e13d3c7f5046fc12141634055a421b026bd216c8cca4665a31d818de0639031d01908191e065211878440857b0f768308ac8910e8c319a061f22eec7a5c10050b288611457d0c7cc21ee0c3e4378a1bc96334869c069d824b8125e0e9f03ac03ad91b9c0d870aa622f29136c09fe02e102e9c1cfca6861347a41614cc80c761366019240cc2066403330337c1a541c14060ba2fa8383e8514051d828a83f760e8743a1214004f5c189817760fa707d781c201d2e07d94da28c1040fa4b1d718f331e5857b0fa684ff31d698e901d890b84061043b829a3d18ec0d2a030c2705017b6060c5366017783bf426d863a41d8a52d01a4a4d1e8c76216d046a42ca218453378165802828263d6384a2ac05d7016995bb2862e036f2c68d0d38c2de0b288bca46e72373d0d380d3b036701b780da0055202d3216515bfeaac455a9a2d98161c155212ae29fe15350c9b464fa31bc0c780c6e067f832f853ee097b54e7097a8637821bd3f2411a90b28909d16f78169911ec8bae10091076964a2dca82ca21bc51bcc869c069f037381b7eb2a253ee25ee6226314b427c814c014ac1ecd469f01a941ab60d7e036202a380802846a443d0c5f062ee888f022401020102e042c08cd0401440d810380e1085dc61f12d1d07d783e9c62e08a6a03a40413966043d2c1ede046a42ca21845141c0e97166022ee816ec0bb705bb8ace4187c86f14fe921a701b6c0592459322c5c09140b0718a801d890fb285c203bf21f491f4c87984577289d8280026f827c4165116ec05f418353148438281ca582fcc5111bde0e3702492d579898216d00c228bb7061f21bc50d3806c806db017700e10072c0235212483fa48592448b014d157fe0a1b57f905944308ac1191a7c0dbf02d322eb817948dce4374a1a700d4006f106cb036e8187c84926237040142352217c08602aae0c228592462f814d114362da6438201ca08124100508d4896f18782223c089004920282a2258308a1b791b7e869c069f0c0fcd3541845176e0c3e4378a37990d380d3e06e720e98308a2f2917760bae15680c3e82ca218453d9a8d3e06df81699175c27a61795050561dd1c140c1530ec183030e78200a1651092c0def182e95ab82490100508d485944f66a34f81b7e2602442f810c056bc05a645d702f291b9e8d3b036802aad16ccaace0a54b29a084a30b5453501c100e5007480da28c10408d485944308ab1e93378050504c7a8ab058282c0b05e522eb855a005a656eca30f90dbc862e034e042750d8a0470144f040142352c295103c081f044781120368a30aa428281249854c10a071d41651131e88cb45bbadc08200a11a95fae3062427c814900a3c052118432206c081c085f021806d1409241ecd4214034f80df28d5b15aea1321131e9ecb4234213f03c1689cb06ff2128812d4b76660ba307f02490b4740850154c1829acc0820021e880850084e021301d81080c849202642263d18dc8638431d240900930094e0637818e418ec0baf05e5233181996066105d383b79133c84d0577b04ca981c2c1790e0a04925a3d305060b70d7757d99dc982140c1591cf684920ee4b03c98208b3010bb80bb703b121414ee04100510360428037ca12480a0a1ecd469f0ad7515dc1c2a09247b360d380d3e06af8b7c9052429780a60bdb20c228ddb558b0a2a1bfd040142ca21258125c131a08008428042701098080c8c6e431d231e918de0c76063d8347c1a540d0617f30c084602c8e1b074f83de80ec8850502491cdf8234a18410a100509050b01c040e8c07a203af26d140a0abeea5fea849205038c0013d9a9dc9069f0356c1bbc154c02342c0105fbaa086060fa83a5139c04c80ec11b8b0e0a044115ff2183209240a070ee4855300f720ec6438526b98593a184117b60bde5fcf2fe04dc5870500c188c1757f583ae90e840dfb078b2fe28593a1841593605ee150d0b3a838b01d600f8c076842490141535ccbf7509240a0e44370eb603e401c600ed484920282a60282ba0bf1909f2050517dd810a00ec80768020022138084c0406450702bd80ed48ec757bf8ec68234a18415f3485080284828580e02074603d106d145f7404280ebd04c844c7a1260129c2fb146e72be890d380d5f5be5061145e522ebc174e0bae076d2ab4009b40c3e44cf21778198c8ef64637833284d5c16511b9c8dcf56ffa1a701a76052a16532e1d97bc0bd3909b204da04db014901dbc0492075babdf8368a04c8424c037d80800884e02130101918dc8c6f03348b82c15ec22ac10c921dc50ee49b8b28f7040142ca212582b56874042ef10f78234a386c1d3e0f7a07ed811b011b41b45021401d915ed48a5e16f92b7956f7c132109300400457b02be8455807e143f823ed90f1c884e021306e2c1dcc89fb02f801438080c9006463ba31bc0c780669068f819a009c28c1642fc84de8200a16510c22887a17960bb0d092c092f06f781030167e04920214056ad43928d77435e243dd344e069c069d8177817760c5e0bfca1aa41ad406c106eb010f0122e8afa046302f9c27541c140f8c2ef405e522ebc174e0ede5791212485e42bc4e08501d8208008521052301438109e084e02130101915ec0afa126f83dd90f90947b0f730400457b02be81eec87c843dca2138084c1b8b0203251ed18dc8638428f013f018de063907972331819962ef5087b8263d0990894e0259012601df484d0443d89af85dd8f6f8200211a90c20861146e721ba10d380d3e06af836180de20d7a16f9030f90c4c04280427010980ec08406457b02be809908c6e431d23dd90f9087b94637831d837160d1f0695051ed0c309c14027e027ec17b60f2e478b218255d308a3704e382fa8144c04f6445d08f6820026d14151c084f021402138084c04064637218e918f48c6f063b031ec0ca80669068f834b8194c0d2a0683099905cba0768037c8124815ec0afa160383b1d0ed48ec64a3da70500a4204fc04fd83aed1d74ae8916f2816515d2e5c2e5bf01846164e86104308a2d38175c0b3a45e522fbc1b9c8609434e02f6c0de217b60c3104694235218410c22852a1653028985b800eb75738237390d380d5f0378823d9187c8485045d0189811be88cb430c2161010ce044a11ff046a42ca2184517948bae02d3236f91b7e8d3b069f0361c0d620de6047b230f91174062c0465a139027b4100508d48594430821845131e84c8424c0b82c5c60885f02180203c09240af6057d0b01c1c2e87184385251ed38280521027e027ec1bfc8dfb44b5012880b4caad0036f230f90d38062603660367c1b9c061842a082f2917b60aaa45d382c1c312c16515c4e2de516f78b7c85bfe0bca45bb82eb96ecc165114360a5e02950b2985c328dce46e7a1a701a7606de036801699175cb7460b28861145e522eb80b4caad0036f230f90d38062e0362836d820ec22ac144f0b274308217980bd00716161e2124845580f264777227ec0a1c13860c228dce4374a1a700d4006f106cb291886e721ba50d3806a0037883658c36c11a9123e049111ed05944308a357d0d64869c0351037381bce0bca45d716078308a1b791b7e869c069f01b201bcc0c3e462f018b80a68891f213b05944308aab400b4c8c3e436f21a700d908a5608d4859442642ad4d16cc090704830aae8200a11a91ffe081e040f839590e6c0e760238811d16dcc16510d588d5b434e034f80dbc06e8595105944308ab6b417948bae02d3236fd1a7c06b106f3030f9177641a20c228dce434e01bc4187c8bbb0e59058c20d10401423523ffc5ace2d520200ab66d1036040e07130b5dd5fec16510c22ad9442d201694186c2d7759af040142ca2b5b85ae8ad7d16baa1f0808140b3e0ee487b351a7c0ede46ad81ae409b42d5f4212810a00ec084c842342272c253410050b2884960755077242b5689b602142d5f8adfacc087ff83e5c1f3e074a03d201ed968e43ffc15760f9707cf81d280f4807b659df0fff05cf01c481cd6075403e083fbc5a4a3e6e1ffe2d5646f7838dc0e948eaa03ac82aec5a3a3a5e0802846a47ff8b535111e0448072b21cd95aac29f854f410050b28861147ff8b4f9081c0e0e4713038b815761ecd469f036fc0b4c8bae55510fff16950b4bc5a6c2d34455d83e5c1f3eb3be179607ee5a490fff169683e5c0f9c0f9f4efb0f7a03e32d24966021fa80ff0b46a1ffe07a203d223d6c0f640abb59810fff168d21ed90f840f8e055d83dbd4af618461ffe07ce4efb2cef455d856fc5980acd756898b44967642df968741f6159ea200f45770fbf83ec2b3d4401e89fe5a110c7614580c1785df03bbd0f0ca6795343012a418ec266404bd232ac0cc80cdf0695032e938280c6f0294a31b8385e3efe1bb68dde434e034f81abe06dc59890fff03e701f41545416510c228abb0adf8b3010bd42cd7566e230791bb68dde434e034f81abe06dc166207d887fda1f61177c0eef566b078695c207699269827f84ce8a6861483031d84cc80cdf06950b1e138280cff4294a31bc145c0cba085b2269c878c11a9164c85924483ac0582ca24090207eb2a208d485944308a3ff81ffe058102c101d401ef607e847eb83f7c0f988abb02c8a36d91b74869c035001b780dd205a645d70bca82ca216800b4205a205a3016d0593c85dc0fa92c0342ba0b25d5bf471e038280bdf04fd860c95af0b251649c1a706c3417703964affd643c1368773422b88034100119fe8d064637831ec19360c7a0230a22b820343ffc4d748abb0da28b00058f8896f58230611434f234f81bcc581a0bb82c7958dd04281d7f04280ec50b2743082732c38280b3a43062305d0a528bda0314861896140b0451e96b1a615f41ed216ae25ee1edc0e570707ac65857d0e7785dd0b0ed13fc05c2074b03ebc0ee0877e5343099d14cc80c76066f834a8382805294517028bc216ca8de04d3897a857d075a857d0fce820022c9d4cc886514653231bc18ec0cba033901a0458780b3a54fb847ed12f4897b441f816b054d42be87fd42be83ecc326d52d48c6f067fa9f7829409991182e865146378d1f83e923ebc51bc10f144bda100122080798560b078c826d026d875bc19e10c72193a17bc183208c2846244558225c46fc326d0ca08c6f063d833fc1a4e0d260e65a90a824288f6849bac06858b88f682ca2596016ee263e0b2885dc05bb81d89131e99bc2cb122ac1209a596042c8263e44d88ffe0954101a163423da15f41fe656fcabff15ff217707d5c17707d3cad795fe4afcc37cc413857f285dc1d2d2bf615f9217707d7c17707a5c26b918ec199a56d8ac360802846a47ff8ae6057d2888f02240ad5072b4136838f43ffc57ca070603952a8a8235216510c228abb10522ade40bb80bb705bb02ddc17740d3e061f21a781ab606c4159c81bc53fa4869c0242811c00d8a0db60513a1649164c84e0024502c5c160e09ef15e1877003b14100108d2abb8422281c891cee8e3e4397227d81454094f21f904014467a23390894082f0208a20dc57548e2f46fba1bf91c2c85c202fca65883eca11a513fc05c208fda31d8194c0cab066f834a84cc808df4e0a023fd0a528867076b228a83b64109456b60bb7021403ffc570a8611455d882911a7c0c3e46ad81bc51bce869c0351036d80d642b830b25076155a6ab0d8235211a1119e848139cb09360ee90ffe02ee0faa82bb2acb87ff013683ba416514072861146eda1a700de2581a1ffc096a04b381e710f0484fc051505298235216511ffe2b5b15a6a38391c5c0472055d87b3556a60d3e06df816990bb81c220e30a08641d30401423523ffc111e0448072b239d8157688960b2885b002510289d17949fb20d8d0fff159d83e5c1f360f9f03e801c180e54aa3608008fff14b60118908c2882a0457014f9080ca72d0ce10abb159ba5fc826c8136876b416510c2285a1030c8ac700802846a4ef9078c90b248a2604e58128408d086ac435721a700d400d3706af8372c1af60411447b2263d12cc86a609b43bbe08d49df20f19259610b248a2604e5834dd0d3c869c069f01ab00d621ce5119d1c2f4f0b05944308a3ff81ffe2ad942f482f5c1c5c0e7607f521f411576040142352aba555d404c542110623d0d3806c00362836d80b248b2644838289d09d4882f0208a1a791a7c06b1047b22c683ec4606c6bbc11a909908d7746bd235ed0d380d3e03500357c0db806ae02c922c99120e08f6424508cf87ff03ffc55660e1f073383e691ffc0faa42ae1d5c82ca237991a7c0dbf36972a86187d09f7210f045208230611553e8aa1906ac2bb83ee418b060f4100520201b4505e52131509908dce46e7a10880d380d3b0208a1b380da0082e020c01548555c18451ffe2a9d470722aec3b921ecd4262a34f81b7e2a9e05e5237390dd2869c035001bc41b740c3e42c92163038446d302ca4100508d4aa94455d877243d9a84c5469f0aa24db643ffc1f2e0f9b07cf81c180e540e5603a481e901ed629c04efb088f02240356c46741bc51bcc869c069f01a7953f459611bcc8d3e0d3d165854690ddb46efa1bc10d3806a00351034dc1af60d5e0b2c0233d547a11a2183c8bfe4d410611469ba1a790d380d3e03640376c1bcc05344b770c1e82ca218452cb02a34434e01b780dd82a4e46ada1ab91abc8d3e035001a880d940d7b0378014d1131e8c1e44f30316c0b78180a0b2886114467a11a154788b3b151ea35e91af68d3e035001b281bbe0534460f2279c18b6180a3bce1006080285945507816990990898f420d025ac208c10050d580d773bd306f146f321a701a7c0d77034f1d5a8200a1651167605fe1507830791bb686f0434e01a881a6e0d5e0b2c011a1099088cf420d2a1385f58618835621ab90d3806a0069b835eccb1422f8208c126026242bb83e54144046fc16510c228d7746bda1a700d4006de03788377c0b4c8c1e42fe0c3e87ff825bc53ec857414e0286e84158406820022c9d126e049c02032255c59d49d70593c3ffc539007d154e22286c14b6052e052f093801ffe29c007ff8a1b952cc07c9476fa9a184d1e8c7603320337c1a5427854234a18451ffe0bbe05dd83bed145c08df461f21bc50d380dce05e522e9c3ec23b7e0b582cea10562a6a08008b274254812a01674893a080d0fff03e4a2ae815f4a1ba3f320fff14df0a6fd15741f26531ea1ba08d2861047ff8137053448efb476fa23580a200867134309a3d4d980c760324819900ccc0cdf0695042d938280c1743062707d145e09a6030c218884cfc11a51ffe04dc077da3b7d4d9826861347a237d18ec0a2e51470610464da194118de0c7b06938349838289fe61ffe049214c181f251ffe213c434e01b200a68851405df0a2a077dc2c9d1ffe0af60503814081f2c87ca478ba3cbd0bf205f0060b2347d0d248c6f031e033fc197c097a44bda25593f0c3ffc52cca1be216088ab08c30c9b53650c9f831e032f84bd411a50c20861147ff8a2bc524a8a1b13c08a4c80ec2a93c43e4a163016340c3e46f3a1a880d64106c447b828981dbe8f17534309a3d093208df463b025ed0cc20664066f834a8197c9c14031e014a50d2405180fdda18310c44186208d4861147ff81f2517760c3e4378a1a700db20db6524f1026436f236fd0d380d3e036c836d81bcc29284e700611823521645120e2c3e1ffe27800308a3ffc51fe0761481321b791b7e869c069f01b201bcc0534462f0c3e863b06918593a349d1a548c6f063b019a4199e0681026f02ce9127613863828305e0a688dbb43510d978593a347d0d248c6f031e033fc197c99c20c22a8d1546fa163016340c3e4378a379d0d3806a2036401ac80a68906c428a023dc08d28fff05d782ef81df68edf534309a3d11be8c76021c019240ccc0cdf06950a0344d743ffc3e4c2c9d0c208cba465f231bc0c780cff069381a4816749c14030c22f68306418451ffe07ca43e4a6a1108d4859447ff81bc51bcc869c069f01b000db20db606df81645161ea7fa02410169916bc0b5b04eb02ef81dbe8f17477da9a3d4d9805f0063b018311a5470521ffe091a057b0a23c7cb4245d13de843a096d0edf534309a3d4d980c7603248199819be0d2a0e0a0707c60bc17e4129e265844bd254350be00cbb429e02278159e86390cf10fff133482bd87cb4444c3e543ffc09f2287103b0a409913740b96036f236fd0fa2869c069f013f013f606c8036c836d80d620de60797a3c5d4f5e0611461f218b8146e0591429a22898587c3ffc13fc0afa0fa30fff142f213e44f5aa81e03b0a27f80fa2a83f424901b791b7e869c069f036d81bcc9f8e50ae28590249285a8209041193cfa77d82990297d3bec3ffc16f427ea140f01d85136c28214246099910ca28ca64637831d8197406811422213701df6a6941dbf0fff1419aa0f0507e28220fa3059445c702e182d341b791b7e869c069f036d80d620de602c927f1c593416511ffe282303e8a2e38170c05a6436f236fd0d380d3e0364036d81bcc053453d8059287ff89a1876fc3ffc4fee280f0fa3102644dd01b791b7e869c069f01b201b6c06b106f309ebc0b248b264fe389ec029a426d80924a02a08809c140266052987ff81f250c228fff13fea1630187c8bbe077da3b7d4d0c268f53c327208308a164944e236da0b7016520c3085f6182f059447ff82e38170c05a6436f236fd0d380d3e06db01ac41bcc27af4fc70fff029809df91ffe277f44db27e08637040682c9241e43e4c127059d43ffc0a0427d51e5f0469534309a3d0a1c08df463b0219c089c9eda0c228fff13e6016491b6c869c0378830f917761f2608d2861147ff81f2516340b1602c603e59187c8de7435101ac820d88bbe047b83bed129e0a2a076fa43f14d0c045911bf0cab11ff059445cd216991b8e869c0dbd1fc80c23091f0248906c8249277d8200a2a790aa08418021504118e0a060c86e721ba50d3806a00378836e820e4164a1ffe26c605e523b7d174e04da13c203ffc0a0a076145070281c0fa28f17534309a3d4cc80c7603308199019be0d2a0e0a1fc1857782268231431d8657c7050294c3ffc0a0a04280ec30fff026d0edf82828761850707d18308a3ffc4d7626cf1362016511ffe26b903b0a26d81dbe8428139881f454ed084dc0f66a2f291a7c0dde084b203d8593a3ffc1df6a75a533221945194c8c6f063b032e80d02269445bf0170459d418454eaa869c0378886a061f42c9d0c228fff06db0376c0b248c1e460fa2fa818b405ec061f21bc91bcc8baf1371834ec1a7c0f9646ed080f50c048b4e05f30275c1e2e850e024c881a0391e097b459d232e9095205420637920f934309991396432e9080c8c6f18dd061147ff89c2d09b80efb476fa9a184d1e8c76065781f2535088469423521bc51bce869c035101ab01b6c06b202c922c990b100b1a0836223dc090408df4467228b8087008a70913046a42ca218451ffe1ecd45e5234f80d840dbf02d3216c016be0edf534309a3d18ec066103320337c1a541c140fe103c5d0f928bbb061f21bc51bce869c0351036d80d640592459322c6820d88907024109d68343231bc339418450c5c0b16061f217890de48d3b0dcd0400467fa1a051a0c8c6f063b031ec19360c7a0230a101908380454216d0fff135889ae43b0c347d0d248c6f031e033fc197c9a520c228fff06e721ba50d3806a00378836e8187c859242c607c987ff817703e4c100513741ecd4ee48778c1a7c165806ad9de98308a3ffc13fc09fa04fb01f451e2e8f2f535122ff8183c90ba46eda1a700de273824d40a2231bbd05944308a3079183e8bfb05f31a4985f305a682290468860f2307d17cc0bfe0b4d0b2744bda25e9126c04a916750400431d019780d0226744e65825ed12f4849a4cf504004328a32994cdea6614637831d80b7c049a065d018e812f48957080d065e0340899d1399604a912f50b27432f01a04399613d316750b2746532998518ec093603408b3a848d0999122268ca648a71ccb8234a24681236237e0ca28ca64637831d8197406810e65897b866783369328427d81454094f04bd232e918de0cce066b826ec27741b081bae0be709d10c6f1975059443ff098450b4805a50715838b80f6407ee07fda3fdd0ed29b8b0e3c22dec16fe09ba067fa1a010d0286824683277c818de0639063b018f018f605924647819280ca8065806630337819de0cfa03440347c0c820cb70665819b819ec0d17034d032980cc20d2a0677031e839ce0fbf43ec22bb838260b16123907e683ff097e04bf626011302098184c100e2712fc87fc92c5898092ffc1c004bf23daa10b425f90e3121c04bf9071112fc87fa837c01da9371695b2137473921c0e07c84dc5a5ed83ff0283c0e02074603d101ea81eb60f5f43af21e21137496320ffc25be038a01d580f600f8703f603f681fdc07fc43c923b3d38f08cff4340a341918de0c76063d8323c0ca80cc6066f032981a540c7a0e0a03eb94b7e8db646dba77c90d380d3b0297026dc1a6e0d5f06b381e110eec96580dfc01e7909f823010fbd20df0c23046a4308a95b11374258b12d9211e80e040f4707af018684b043daa4b580794438c01f200fe207fa4b191c78467fa1a010d0286824683231bc0c720c76031e031ec191e064a032a0331819bc0cef067d0332c19ec0ca60695033b818f42589470d837d938280708438522bb838268f5a3b928ab21d1c0eaa470d046a4308a960108f40f4707af018683b828aee47a1061152ba23dec0f840f6f45dd830f90de29fd2434e02c681b6c164a43801df202c9277d11f7687d6457702c59238c8d941d7c0e7b076501d800df20eba43b5271e13f588b7b05bf833fd0d00868143412341914ae052e026e031bc0c720c76031e031ec0eb88eb74647819280ca8065806630337819de0cfa03440347c0c820cb70665819b819ec0d17034d032980cc20d2a0677031e8382807624763293d015dc1c1312088ec78593a16510ffc096f126988d9449c085c203ca21ff11c5e0718075b01ed01ed407c803f881fe8402c0b7e02e0810a0207e0b3a43bc233fd0d00868143412341918de0639063b018f018f60c8f032501950198c0cde0677833e80d1006410665833d8194c0d2a0677031e80fb29a86452b814b809b80f0e43f0293d01f9c8aea118408c290a4204ba463d0401423522c580b24975906db21b710d380d3e06af835a81b4e0dab06ad823d9157e08bb02b9243d5108e245e1ffe93521ffe0574057b02be84528247112692933912de24d3122187e643e8c17087fdc1ff81ffe0ff712218f9e87ff8927c1f2e070603d201f450f948f9645bd82dfc38f09b8b0e09833fd0d00868143412341918de0639063b018f018f60c8f0325019500cb00cc6066f033bc19f40688068f81904196e0ccb0337033d81a2e069a0653019841a540cee063d0705048223b7e48028e2b03d901fb81ff68fbf43f322dec16fe1c784dc58704c19fe86804340a1a091a0c8c6f031c831d80c780c7b0647819280ca8065806630337819de0cfa03440347c0c820cb70665819b819ec0d17034d032980cc20d2a0677031e8382824111ddf071107ad81fa80ff48fbb43f22170816f60b7f0e3c26e2c38260cff434021a050d048d064637818e418ec063c063d8323c0c940654032c0331819bc0cef067d01a201a3e0641065b8332c0cdc0cf6068b81a68194c06610695033b818f41c1412088eeb83ff090041c4e0f5f03f601ff10fbc8fca42e102dec16fe1c784dc58704c19fe86804340a1a091a0c8c6f031c831d80c780c7b0647819280ca8065806630337819de0cfa03440347c0c820cb70665819b819ec0d17034d032980cc20d2a0677031e8382824110eed0dce4eb006e88234a1841389604ca11ae014a546c8861205ed818290bf2051944af02438464e9790088123d011fb08fe84758885a070d88fdc38c4381c1ef407c84dc5a3f4838081e891d6471e119fe86804340a1a091a0c8c6f031c831d80c780c7b0647819280ca80cc6066f033bc19f40ccb067b032981a540cee063d0705047aa870a43842704c1bec9c4b3d9d23ac43dca704c1dbc9c4b20ad0a0f038003d581ed48edb47a7a704c38f09b8b067fa1a010d0286824683231bc0c720c76031e031ec191e064a032a0331819bc0cef067d0332c19ec0ca60695033b818f41c140e2581e99177c3bde470c237d06fd01e200f1c0f1a43ca26e2c38261c78467fa1a010d0286824683231bc0c720c76031e031ec191e064a032a0331819bc0cef067d0332c19ec0ca60695033b818f41c1403c623b5d177c1c4b0ef3040142ca212580ea00eb642e1056ad21ee8bbb1d2f046a42ca2184546d8858102c101fc50b2295a60fcda36d91b7489ba034e01a801a6e06de393f22f544b788d940b840e2f03da010a11a8c73103f8411a50c2087fe07ff81861175405180859899f8234a18410ffc0a3b0288814400c3088df42fb016240bb4315e164e87e047e722df80b820b3a467fa1a010d0286824683231bc0c720c76031e031ec191e064a032a0331819bc0cef067d01a200c820ccb067b032980cc20d2a0677031e80fb2a32b03bc28cb146108c2a177c3c3a0a4204ba04bb01de108008469518f01328099c886704330237d444c101a08008469430821ff81ffe230f0220213410870086f05d52311811be8406444d88ff8200211a510ce08660b4888df8e25a291d03441001093404b90203221bc150c168e250504694235270bc0a528510046fa1214087008f6422021144161c5d3a45a089ba026e01d900ebc06f8076321da90eb88eb74dc5871e138260cff434021a050d048d064637818e418ec063c063d8323c0c94065406630337819de0cfa0665833d8194c0d2a0677031e83828712e368a22ac03b201d780df00ec643b526e2c38f09c13067fa1a010d0286824683231bc0c720c76031e031ec191e064a032a0331819bc0cef067d0332c19ec0ca60695033b818f41c14075ba712c82a410050b2886114cde075712cb004a202508263d0822896b0212016990dbc8dbf434e034f80d5806c806f30232d187c89cb062f053483ff01bd00e4a07310737a396d0e789b8b0e3c2704c19fe86804340a1a091a0c8c6f031c831d80c780c7b0647819280ca80cc6066f033bc19f40ccb067b032981a540cee063d0705044de1cb20d3806f13509071e45df0712c71fc1001080284694235218410ffc0fff027008889103c081f04478112011dc08ef037a01c941cac8731039b039bd1cec222542ba02bd815f40e5e472da1cf1371609fb02e1017c038f08e3a467fa1a010d0286824683226e818de0639063b018f018f61b4503348347c0c820ca60695019a018f41c140305217d80bf20618426f0287c09c284e2424c02278089c04c542032237d129c086e2d1f08ce46ada34f8f66c18451ffe200910a5886482b7e213403ff03ffc442207cc07cf21d281e9407b603b0a87f43e8c16510c22a20747a383dec167c07c850d4030f937f886620802846a43ff087f110360478023c81be50e28871844dd205490e4810050b28861143ff087200f600fda0767a1ff1207e21a5459d887610d380d3706af81ae80de21658080ba30f90db89df2469f026dc1ab60d7a06ef0233d183c8c1f45fd816c8131c842412dd046a4308a1ab01b6c0ddb02c92307918b40c3e46f327f491a7c048a034f05960467c74c473dc8659438021ba475f226e83be405924f028b268235218450b020eca4593226e8ef9416510c22903f102a21370434a8b3b10d4030f90de286f24fe921a701a760db60373016491634178a0c22862e031610ba82ca218450b4ca198434e0357c0de21017461f21b710bf80d3e06ef0c1e83750376d01543da80fe2076a44dd1e328200a16510c2287fe07ff82be80ff88718075b03da80f9007f103fd03fec0fa2876a44dd066f03ab89b450b2c0263d42c80bca45bb82eb80b4c86de46df236fd0d380d3b069f01ab01ade0d7606f301299187c880e020d017780c5c096e4465a22e884ec100508d4859446e72373d0dd0869c069d834f80dbc0d5603680356c429805a644a302eb816cc041142120232d114c848005870aae85bb859483ff027e842708afa03fe238bc0f680f6a03f881fe81ff607d9509d237390d3806f10d42061183bc2143905c418451ffe15bf1098a30dc0c3820d40fa107fe1094a381c1f0e8ede42870126440d0415a08d2861043ff08461422a8a0f0284037fc0e8c07aa07afa1ed11db4a054424c8137040d03bda1ffe07a41021207d9021011a90c2287fe107e8839d142e050c038003a380f608f6707b523b6d09322068077ba13700a6886ca46cb234f80d4006e941d3046a4308a1ff80b020e1a03a803f691fbe07f14773a2c99093206dc46dd234f80d4006e91074a137040d01e0617948bae407b061143ff083504178071403fe23eb941b80592458d0163100bc18451b6c86dc434e034f80de20dde08ec8c1e8200a11a90b28861142f5038b81ff6a00f485d2376d0ddc8dde437821a701a760d3e03510357c1aac06dc06af02c99161c209311ed20861053838bc0ef084990593a2df80b822068059d23c3919fe8681426e031bc18ec0bca466301984174e04ca133d208e1051234f80d6206dc207304014235218451aae0d5b06ef03079411e0c3e4378a7f490d38047006db01649091408ce4467a20bc453418b0308c10051036085a06fb28151093204dc103406fc8308a37390dd086e9481221a701a7c06a01037071883ff03ffc0f9807ce07cf21f400e0c074a07a501f451dbe8499102a2137040d03bee0de20dde06dd030790b248c5a187d04004593a2df80b820428059d233fd1a0c8c6f063d8323c19740cc6063d025dd0950040644330110109a2133a0b289ecd469f03778183ea04c05e522d7d01ec11a91b9e86e9501c234ec0d4006c606dd0289d120e2c9a1ffe0a1e050f81438405c3b7e0b288dbf06ef0169916ec307a0c228dce4374a1a700d4006f106cb036e80a689fc80b250ee706fb03b6c2b7e80a60be8307e08d28b274308218451dde0ee6037d02df80b820b3a4340a31d8194c0d2a046fa1861090a06260fe90c3e8374240911a7c0dde401f0dba45e521a80374c16510c2285e9060f8ffb83ff0776834e0ddb83ff027ec3a541f8c100181708767c7f2909b805c203b201d780df00eb743ae214383ff09cad194d04694fc3228bc14540a2e046fa219c0c208ffe07ff87f543fc006184693a34a918de0c76032a019a419f40ccf047fa137821fa16160bdc1fdc047fa16107634195119568c6f063b0333819ac04de09c5044e1d8d0438135f1fb108d1046a4378a379d0d3806a206db01ac8fdb42c3847b47e843f347ebe18be30fa08d486114483830f9163641b2174e0fff0fdf2143876fc3ffc0a528edf4234a1264133c84d04fd684ca847b22c385934215c14fe15461a76373e0854085708231f994fcd9fac851710b382ca217081d9c0ebe03b481be41cf6103f081202f29175c5c2e0ae80af60e78a17c03f1a1cc43f2f05c21d9505c20ec10fff02e107618200211a50c2085c205bd82dfc38f08ec7437c06e2cf27417083af411a50c20896f0fc1214200a120529466f231bc19fe71e208d287fe07ff87cfd1c0e070507a381ed91ef40f7b03e103e1d1f1c09ba0faf0409017948ba7076f2143838f09b8b067fa1a0518de0c76066303378194c0529482b228b811be90b64433826984cfc11a50c208574057b03dd90f729c7842f8033fd0d0286824637831d80c780669066f0347c194c0d2a0334018290bec05f9030c21378143e052942712113811be8a2e20ad04014234a11a90c2087fe07ff87afd1036085a042f810c008f0047907072386c1c4c071447170203c08e409ba0da287bfd0ae80af6070ba1c2916fe1c784dc5817c019fe86814683231bc18ec0c7b032a033180cd20cde03440347c1a5c0ca60330834a818f4060a42fb017e40e10861846ff2287c3bb885294f6ba12600b0804c5446fa12c8145c1bf20c209ecb458381c290be01ecd469f0355c1ab608a6023422339084a0b7f0e3c22bb819fe86814683231bc18ec0c7b032a0331819bc0688068f834b8194c0d2a063d018290e109ed7450f8186117dc05f606ff222fc70bc18410ffc0fff0294a18a40c30862545d5a70bc177c1bf20db81e0d0b2505944308a2c991b6c8db7434e034ec0dbc06f10368030f9364a155a0ffc0fff0e9887a441fee0e2703d801fb01fb40fee07cf27a643d469df244db81e110eec850e3d5708f6422e041183ff01f7916f61c784e2d033fd0a528c6f19bd046a4308a1ff80b248b26458703eb91634058c085188f68200211a50c2087fe02ba02bd81f949e530fbd05944308218451ffe09ba0f31078890ba40c3a061d81c440fd407ce47dda2f293c6485f006e721ba10ae80af6034e034f80fc88d3706bd071e12cb00cff4340a132118de0c76024c033180cd20cde03440347c1a5c0ca60330834a83bb8860a450f817d830c4100108d286104308a3ffc186e061c071581fb80fa09e3242ba02bd80fcc8fbf45bd82dfc38f09b8b02f8033fd0d00868143412341918de0639063b018f018f606580334833781a3e0641065b832981a540668063d018290bec05f9030c21378143e05294ebb9c8f8ef901649164c8b0e0f14234f80d3c0d7a0b2c0782c264411a90d620d8e0365023d9122c74160802846a4308a3ffc3b7c1df202c922c990b041e0507a5077243bc6165804c7a13213c1a8d3e06ad811a13bca233e0c228de639c1040142352355c1ab6046842411df58200a2c383be89785436421b250d949d62434e034ec1a7c0d3706ab0356c2cb00468420d08a68308a18b8ee0410051b6c86dc434e034f81a6e0d5b06bd0596008d088cf44c7a13210834042408230611469ba1a790d380d3e06db03798ee1411a5164e861043ff03ffc0a5289c64e47a28ac14540516046fa13280c3088fa023e01895099c0b4f1757061146bba35e90d380d3e037881b7039c0164a1e9e10f70cde1ce2830823ffc0ae80af60e57076890be005ee07a783edc1f6c07ca430c271e1368a19bc067fa596018de098f466f076980a52850e0ee30516051781e6509643bfa3aae1d9f38f10a2b11bf04004234a2c9d1ffe0cff434021a050d048d064637818e418ec063c063d819600cd20cde068f81904196e0ca60334031e80a52860a45b507565093005a90eb105e143ad81d5c07cb81c180f948f964dc5817e409bc04e2444f01138080c893e446fa1160150c086e0e2d02578210411a90c22858102c101f892b4c05f90262a3cdd096456760d9086ca434e034f81a6e0d7a3ab51b450cde059602644723d09d813860c208ffe07ff82878143e050e0e3c233fd0d048c6f031e0321c191e0cef067d0347c19dc060a4e9f018610b0c05f6070b02af83a6e1f6a08d2861047ff82bf80b00070c07db2159937160aca444f02a580868221a0802846a42ca218450ffc0fff024b1d188200a11a90b28861143ff03ffc0a400a4703030303c39ea1d010e7f225bc3a081d03424b037bc1d1c074a43a803aa80eac87590ad5a26e80d788d7a487ba689c1a760d3e062f05fe50d8c06ca02380289c29a43de8e57c73c91c3672be0e02074603d11cf28e7b873e439e486f9470d9cf0873da3a7ce7843de839e01d8208d2846e046f1caf8e6d9ced82e10ec68e0a2732d229c34aa38f08681463b034a81e9c0fb6382907b203f71c14824508f68cde06d1436d81658131f062e187d057e07ab06d1436d8263e39b08f5b03f51caf8234a184139841c78467fa732118de050a03af219a409c284991db5086f135f0b2742df0170059d41a0518ec0d2a0e0a217083b24453c695472fd0f6407ee395f046a42ca2184538c889ba0e59272ad0b02058202c8a36d90db89ca51b750fff07cb81e9038288d2a463b01a04e3c4165139369785436421b291b2c869c069f01a801a6e06de06bd01ba42cb0098f4da60bca8cde06d142cb004c844c7a1260129c1b6c457b0720439101c78467fa1a0918de063c0334819a009bc138608d2861042850138538f0866946378cff8234a184138f2850a02772138519ae8c6f0cd31c770e2e0b278200233fd0d0086814683231bc0c720c76063d819a40cd80d2a063d0271909e09c14444f01f8508b4101a164e87fe07af81fb038288d2a463b01a0416f60b7f16750b2745bf86e2c16748cff4340a341918de0c76063d81950198c0ca60695031e8e17c100108d2861047ff03ffc385e05294e0f814400a2208df430c2161808700442422021528152c0866026601019113e09aa44d722b2d083c062a02b80abe8200211a50c208a2e051d828bc216c88df430c221bc134c0584043381019099c841411ff04694308214a50a200511046fa1861087006280220213304d744b6830841ff809f209fe0292014940a4c051e0290827fc09f809fb03040303836881c000713839b81d566eda1a7c1ac61ffc1bed0dfd9be786bba1a70378c18d837c889ba3793046a46af81bc4202e86dc469f0356c119e8468445d0114447b43ffc37d08abb038301ca8ddbc3ff81c3c0e6603a89bb68df0221681bd40dee376d046a4308a6f450b020582039901d401ef60eca478f23cdd0924059146db2679436e4124837948726074703d1c1d7c99f01e571bc6073d01be00e386eda1ffe1bba444381c680e408722472781ca91cd407390da2866f0cb143ffc3758070603a486e2cda54165132c484c844c7a1a850944096a035101b842d34100508d49b94440f0207c111e0448071b01cd81cec0e464390a6d14373a8425369505944465a1321131e86ac4251025a80d3806de0b4d1b6b0daca6e3d1c0e0e8f37171b8d0dab1b81871583abc08008b2745bd82dfc084c084e059d210191a0c8c7b18f504004234a2c9d368a19bc0da382dec16fe0426042702a5c16748cff4683231bc18f60c8f063d0101910b6042e08831b4e0b29040142ca21845092c092f075501d641d0e95ab4d13835dd21ee9412434e028dc0c5808ba06c304f682ca26d55168e19ec1e771b5347479b4a8da8a3abcda5466f0368a1b473695104d481f82eb816ee169a151c0b7b05bf9b238743265883a0c6cb42ca416510ffc0ffe07ff829a80e08072803a403d181ed687bc03df21f001f0c87c5075fa1e590f148abb031b026e83378196246bba35e921ee869c069f01b780dd00bca45d702edc2d342c9d0c2287fe07ff03ffc16748cff434021a050d048d064637818e418ec063c063d818f8191e064a032c0331819de0cfa069703268195c0cb70665833d80d340ca60695033b818f417e60cc90667035361ac507fb81c501cde075607af81ec01f0e0fda07f703f9d1f3c8ecf43cf21e4909240fae4d6786ba50c6869c20c22998342c602c6821780469423521ff81acc0d770364065890d3c8d3e0358823d911ee0a26022882c3811be853442422146808621a030f09040043ff02998136e198343c221dd90b100b160d2b8fca87ff06af913740532053303b2d0df26a0e0c228ffe0d572319c0c6c0fe607f50387c1cce075203d603df80fd00ecb478fa69c03ce43ff81ffe1a9907f303fa81c3e0e6703a901eb01efc07e807cd23b2d1e3e879c4cde03ea932c48bbb21ef04694c6d06108200a11a90b28861147ff86a151036040e023c011e40df28e0e4713038b8137404920384264d90b18693e34d22f2a09246a0e177630fa08d4861147ff864d90b0405880d3381f380fa00e5603a503d280f6c07614797a3c5d137407c942c6067cd0d380d770cb121a791a7c0de6187d0bae02ee05a68200269141d7c0760076701da41cf6075e03b122c580b180ec74d28a13701d6e875c4c86a10e008808489443301160203416510c2299f3434e0373817948bae02ee030f90b4c8de6469f0dbf8200a11a90c2289ba0d1386879103e088f0224023b80e6c0e760204011c40e58858c085e021e81a9e06ac03660367c1b9c08ce45e522c78175c0aaf02a0821ac555410050b288611424b03a381d5407590ad5a18b887bc100108029a02079d83cfc1e5c0f2b0787a66f02cb00798458b016300f3490f702642263d0942094e0208a1db1106e161744b3010190ef48866021c04408d0021e88cf9467c91ede8b1607bb22ebc20ac8bbe076f264350870048944d7a1160258442ec308c67b033c287894bc2a1b2133ca1b2a0b28861142e901e4517948dce437421a701a7c0d3706bd19628235216510c2299cf46bba1af10d380d3b06af81bc40d82062e061f217a417ae0f2743ec22c68cd5c1001080299a80cdd066f02cb0196204c7a3c6d129c04b4025905885082287794209010e0080c8458091305944cb406118235216510c2285e905eb83c9d0fb09962458d034dd0d3c869c069f01b000d6208f6451301144274c2bd8162c07d802ca24135207e0bae02d3225a8098a898f4b08965883ff03ff81ccc8e6e4afa01cb9092406360c9b22c5872bc66250ffc0fff0cc603e79156e3eba1ffe0aba055d87c983ff03ff81ffe0fe747cd215707d5416510c2287fe07ff03ffc326c0fe607f3a3fa81c3e0e66073381d481eae07ac07bf03f3c0fd00f9a4765a3c7d0f3889ba0cac222fc32c21962434f21a8520208d3e035102eb8b04c5960ca6435dd1af6869c0350034dc316286ae0b2c01144465c652d0d380d370c58a596008a2194c46bda1a800d5c06d8057d84688b2d840182ca21ab01aee0daf06e702bec17948bae0c9ea1a852c2206a20262a1b84b34410052cb004684467a13210834045e0823046943ff03ffc31de18df07fb81c501cde075607af81ec01f0e07ec07ed03fb81f3c8ecf43cf21e4931e40fca4c86064210a5c09b703c221dd92eb218b1434e036d80b228b070c86a235808700442422022a5810cc089f159f176408010d774a0921a701ad45cde0802965d42002100508d287fe0242828d811741737446fa586c1ad6972e48b2034ec080c8d3a06df021bc0822949c0f090af60c36260702c94100108d288870222022381bd4071a038e21c891c9e15f402b321cb9160e186c4c0e05918234a18412b7e18d90c6422bf8bc7c11a90c228fff050b814300e040e8e07a523af9137405344bf10365d0f5286a2057b036ec2c943ffc315c89ba0297013700ec00761476501be41c740e7b03af03aed1d74875c4bac862c50d380d7706db0164915ec177b1d8f046a46af835a8bbe411a50c208ffe07ff86280311c870103a301e9111ae0c270bf101618157c5e2e08d4861147ff816040e1c073203a803dec0f988eca479ba16452fc40db643f121a7030d88d372cb10fff0c3501f401c1c0e5603a501ed80ec28f2f478ba61f50d380d7706db0164915ec177b1f2d061147ff834dc1abe0d6a0378859602e6e106c4513061b01f2c970946bd234f80d94107b187d0af6045f90d88200a16510c22984f440d810381c5c1854434e01b780de20c3e45db81699175c0bca437421ba51a7c06a006bd036e8c29435dc1b6c0592457b05dec70bc16510c22984142d2817a817ac0f3f4bf101f9915ec08bf05732164921a636ae0b2886114c1781d801c740e7b075da3ae92e9a0ec7457b016492048103f06db22f290d380bae2da30401423521651301084740c068608d125c0e87445d028d823c25cde2fc4181a03cd22bd811760592486c236d92cea59620b2888ba051b05cdd1ad48d6b434e034ec1b9c0dbe05e522eb82cd0478608028594429c014e42f6a3cba080285944bfc85f882fe88538029d01ca41eec8f2e4be322bd8117e069c06d585728200a1651092c0e370a0915ab8200a11a92fd4888f022405f881cbc8af602c92435846745048214016580b4684c88200211a510b6042e088104014235216512f56177b429c014e40e5207a207a383de81ef60f8e079723c592f6a17c6434e0357c11ec90764513036ed2eb206a2077d2365c0a3414d208d486104308a36d81b9c107602c8a2f2911ec8b0705d381ac90c4a06a2030c2379c0c4c30fa08d284850b9ba237d1adc972e4350010d81b4c055a1edf04694235218410c228d7746bd256990d380d3e02c082c1c161c0d5f06b501bc40d9406e805e522e9c0c4a17850bc785e21142c1031476d2267910cc24fe08d2861042c0011b00acc8aca429e089f8308218610c4c5e0608d48611450b8143029a411a90c228c3e473b03cfd2e6e23da08008fff0b8483af80ec28764076501da40df20e3a037c01d781d768eba424905d350a5c04dc075ba1d712eb217614242857b5216c883a0961046a4308a23d90d6486a206f3830f917761d8a08d288f70228841d9161c08df46dba10e01a76044046b3810c4242411a90b28972d0b9b21a701abe0d6a0b9b823d908a210764513036dd1b748d3b035001b041bac06e904eb22f2916be2f9e2e4a11a608008db60b8ba1645127e84140583814f0567c5c7c234c11a509301717434e0357c1ad406de0b8d2121411740a36048ba237d086c0442422022a5808fc047c159f046a4b8685c5847b45b4075bc41d91b6e8dba469d81a800d7006e905e522eb8252c1651128e05a642ee07628200a11a90c2289ba0b2a8599c2dd416c142240112411dc08ef037a01c940e620e46424905bb4098a8498038f25b410d380d860378827a913dc8c5b187d094e025905b7071fc11a910b40478023c81c041c360dfe46fda12482db204c544a7012c80df895ed421c02ebc4d7c16510c2284980251037d92da0869c036f01bc4b03c11a50c208db606e70164517948b0705d382ebc0c4a04d0430c2219c18ae858911bf046a42ca218451ffe16ac42c081f311e6e849202c8a36d91b74869c0350034dc0dbc06e90b2c02f29131e8bae2cd104014235216511ffe168d026421315084404920b132596121bc08e6069ba1a85202090a0034e01a881e5e8f17436001b8412d40a2604eb22d7c2d3410e0080c8a86022c042082ca23ffc0924168042148263d0968096b0797a3cac1e1e909d025105a68200a11a90c229674450b814300f128534425081b210822869c1a6f040142ca23ffc2c2216240b2c010451e1e8f1744c7a2518213a096a0b4d04014308a3ffc186e061c0717039d80fa08f27479fa42802cb004c844c7a1284ac84100508520856082304014235216510c228fff023a023a811d604760242811c0123e162f42f502f5c0fa08f27479fa586c11740a36027b236191b0e869c069d835181b6c0dce069d0164517948411455302a9c10ac04a1022908368200a586c2c4c96110b120104510ac098f44a71621826422158b02c10052c2204a108230f0f46fd01e200f1c04b20af68779841b810a40960098f44b3012d00ef486fe079503cd8af6c16510c22869e4350a40411a7c06a202d8037980dc205a645db8c3e8200a1651099084c54214810451a6e86a1480821a700d4406d906db01b840b228b77083e0b0f8200211a508880445044702b7d0a902b3a0800846942ca218411ffc08df447b84a08080c88b60209014f00864089b022022219082c8acf421b02ad80a9404980583816100ae0861842c4018982a8895bf0adea16900b4a0e2e073b016841fd48769431b05698092409ba026421645098a84292b25059445d306118200a16511ffe15780ac6218d82b4c15ab0ad1a14e00a720705039483d1c0f6c8f6f47bd842182ad410050b28892e073da26e8262c35e91a7c06dc20fb159d0ac8a1c080e4c07a64acc8ebe838701cc81d9487d444dd01321092404c54214817700b2290d321c704922b1f04b40823061142c8a42f06db4100508d48ffe070f8399c0ea407ac07bf01fa01d9688f644dd0357d0d62869c069f035dc0d3c04c8485484c5823523ff808e808ea0ab301d481efc0ecb43ce22478117409ba051b04591122e842906b524e982644100510f40636048f816451b6c8db7436e21a701a760d3e069b835a80d5006d006bd021ac2a9815520aa504118200a16511ffe0a6f029c82aa83db439ed137441c608b80917451b0295c1d7684290991046a43ff03ff81fee0714073781d580f600f8707ed03fb81fce8ecf43cf21248214808f6445d028d8122e916446b5210a40968069c06bb898e820021005164e9392084e84280082284120a09054012816150d45bd82dfc167486804340a34190c720c76063d8190418f404064543021bc0840845808ab92828200211a528f604064543021bc2a08891a046b14928593a455c24bc14572505040043ff01e112938147b020322a1829ee891a22270400423521ff8293e0fae4a5c850741d9e94ce420f0255c0954079e4a6ba2fa829b008f64587041d910d4045006db236dd0d380d3b035f036181ace09eb4242228984df452c4308c2c9d284e0b3a45ef029dc182c8a9a4349218f033a42c9d0ffc10f1465d232f9197e8c6f031e031ec19fe0686068b01a4819d40a9a453b82ce917de0b6f460ba18c45db411a508d4861144a7052b411be88f7047b21ac90d440de702f08c3e8593a19450ca48ca64637818e418ec0672068701a0415348a77059d22ebc90f411a511ac14742925059443ff02de80b8414184767a259c10ac09b7085304c88200251ec080c8a86022c021b8084086404320a1909190c8c6f031c831d80c780c8f033901a0028a8867c022122a690b1240ae0c208c6e431d2441118de0c7602fb13ad820022538283014690203218e12208863902fc82fbc196e12c60800859443ff02a181074041e0a2da16d012ae05a64767a251810ac09b709890b274a1da17d828a88c76067381a0488b411a50c208fff03228192419be0d2a0221211010c308434431902f6c0a22060c4294a347d0d2484880637818f00cf40cff033a040ac54d42c9d0ffc0fff0932a31d80c8a0649022023eb90868941d0767a509c1674893605ef025ed182c8cbe431e0692867fa1a0118de063903390347c19ec0a9a460b2158856fc165110ac09b702622178085341ff816f405c20767a2158136e263e08d48d7746bd21a701a7c0d5f036e10778200211a5164e861047ff84ef9123408d60517010e027d48b7b05bf82ce919fe86804340a341918de0639063b031ec190e0c8f066f032b81a540c7a0220210190868841e09e10489820022c9d1ffe13d20203231b90c708c7a4882231bc0c720c7b02fc82fbc190e0c8f065d032dc1a0c0440425822ce90868893612f70400430823ffc095804a8020f0448d18ec06450324832bc19be0d2a02202122508688589030c218c80a2214a60800915709cf84edc220813a544ad84068200218410bf205f609d48101918dc863a4637831d81a3e0d2a030c218c88f141ff80950086f224d069c1aef040043ff0441024ca8406463b1393820022c9d0ffc0b7b05bf82ce90d028d06463b031ec18f40406443791248200211a5164e861043ff0121422ae12d94453822e8118e079e42fc84d2d16f405c205bd82dfc1d9e8b3a467fa1a010d0286824683231bc0c720c76031e031ec0ca80cde068f832dc0cd80cf6033f032981a540668063d0237d26a0894e09ad228a8095809de4203226ed0864089b050f023fd0a52858420f107fe07ff01e1112be89b705430263d0ae090f74313058a82782277d0a4009bb42f8060a8234a18410ffc1104097104c080f08932002782277d14760520028b0305d1a3e86904349231bc0c72063c0328833381a4e0caa032c819a80cf00d2f065f0237d137686184878811380be005840312a2b3d138c88ff44cd814f014ee24fa0800840142ca21ff8129c130942da02558095c0ecf4203226dc08240411469ba1a850d3806a206bb81b840988898f45af05a683ff0499518ec0c8e089221001107410e6080084014234a18410c228a2a0278212b012b4040648dd04995082408df463b010450864089b0655834a81a6e869e434e034f81b6c0de602c8a2c1c11fe8c3e42890189830c4184119ae866c4637818e41a3e0694060ba18c483a41ff82534894e094f03eb9232407844967a2fbc220849e6164e859443ff04ad421e012624878831d81d9e8ce7033c81a0424ca8b3a42fc82d3817bc0a7703cf22a6912d40ad602d322b290dbc8b07222904004200a2c9d0b288611421b021bc122e8d6b469d834e81b7c06f20208a1048187c8406463d231ec1a0c0b3a45df82d382d34100108d28b2743ff12948200211a5164e87fe090704a0516f60b7f059d233fd0d028d064637831d818f60c8f0653031e811be9164020323eb9232407844437926283ff03eb92466079e42fc8441024f211920f0904004234a49bd0a84125e4920221bc18ec0406432491948200211a5237408df4932a31d80c92126248b2021bc20342c9d0d020691236707fe0330819980d1843a208d28b27430821ff81ffe0b2a02a102fbc24808c760324832980cc206660345034a80d3010b602202237d09920bab023f023ec09ac89aa42ec014800c308bdb0c4b061047ff0339c19ee0d0f034882a6916de8c17460b217600c64056221a504004593a1ff8175e11e1048ba10d80eec90b6463b018e819ce0681068781a44243a0406454302a6914ee0b3a45f78b6f8200a2c9d0824053c0208a2a691a748542069d82ce91b0e0bde04f7a2fa860b41a185b7c11a50ffc118b07d7246f00f3c8baf08c901e1123b084a8025484784122e843608fda31d8194c11f311bf04004593a18e80cbc06810203225ed12742cea080086104324819840ccc0d2a085b045900992040644d7231b90a400a2f0637818611a3e0bdb0c19061146b5a1ad91a760d3e037901b1013de862c187d04694593a1ff81ffe1123463b032980cc80cdf03450237d0eec90b644338144009a209a704cfa13390a528b5603190baa8308a35dd21ee869c0316036184f7c17e4220846ca164e86514653231bc18ec0d1f03408441460b41001080284694593a16510c2287fe08c901e110958095a0203210480822869e4350a34f80d440de60370830f9177e05a645a702ce919fe86814637831d8191e0ca608b208df8308a21d80bc2091746b5a34ec0de430fa080084694593a1ff81ffc05c205bd82dfc16748cff434021a051a0c8c6f031c831d818f60c8f066f032dc19ec067e0653031e811be915b03cf217e422c80406420f02a18107405704220223ec0b148631028b05298200a1048086404114220234e9086c0d3b06b5891784eb825790960886f229b04694593a246c222688df45bd82dfc194c8b3a463b06818200211a5164e86104893a2dec16fe0b3a467fa1a010d028c6f031c831d8191e0cde0677832dc19ec0ca6069501109088084b0446fa2a580a94047e047d811f0083c0acf430202f6c181e0570430c23158294c1ff822468c76085b07768200218e80cb80ce70340844640960840642a1014f054d42c9d150c095b054d229dc59d41a7083d411a5164e891b02940237d0ca28ca64637831d81a3e0681060ba183117de0bde16750c6e4848231bc0c620d1f182f08ff4433877682f804e282fc843c509e090731975042909890611485e0d77846724378467c1551214a36de0b8425ea0ffc0cba432f231bc18ec0660066503458216c04c904d521359145e176608028d37035d0104510ac12da0802882f0232010450b2490d31a6f05924467a1b711a7c356e0b24869c1b6d0adb430c216290d2886390cfd04004593a31b8199c0cd7067f8101913760b3a422b017e04efc18450af40592485d236d917f4069c03788c3e82c9230790db88d3e1bbd04694324832988594219c46fc237d10ce110208008469423121185112e044c0457102f821104118208a10e848bc25182d3434ec368418450d6486a206f38c3e8235234dd21341a7a08d486de46dfa1a701a7c0db60358907785af8c1f8295028dc137e273e11be8c6f0ca306104637218e918de0c76068f834a8182c8bdb0c3108af08c3046a4368a1b490d380d3b06db01ac083bc2d780b72169a09241646175c169a146e14d21b6c164620e418460c62186211ec8491058705918319061886378cd782c60c3e8200a1651092c092e028284c5823523ffc1c1c0e5611ed105f08d5046a482c040991b7e8d3e03588379820b807a6038401cb047b4184517760bbe077b8c3e83a022ef874bc3dbd177c3bea0eb88bbe0ec5040043ff03aac1f0c101a0bb83dba2048103f08130bca82ca22e3c170e169a0ffc0fff04dd03b690ebc899f4267224d85d541b791b7e869c069f036d80d620de6202f04004234a3ff80ea20f5703df03f3c817c2e9c133e3b6a11be84064653231d831d42c9d151e0a7702b822fbc59d416510b88401e1b9c86e9434e01a801abe06f106dd101782ba02bd80fc28fb642b722a3c565c11a90c228592459322c38187c8b1b11ed0594469ba1a850d3806a206e701b84179485b802e405a68200211a518dc0651020321e841eee237e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21408 25503 == neg 8 ||| neg 32 ||| neg 36 ||| pos 39 ||| neg 76 ||| pos 86 ||| neg 96 ||| pos 106 ||| neg 119 ||| pos 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 36 ||| pos 39 ||| neg 76 ||| pos 86 ||| neg 96 ||| pos 106 ||| neg 119 ||| pos 126) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21408 25503 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 23, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 63, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 63, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 4 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 36 ||| pos 39 ||| neg 76 ||| pos 86 ||| neg 96 ||| pos 106 ||| neg 119 ||| pos 126)) (b8 : f 8 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b39 : f 39 = false) (b76 : f 76 = true) (b86 : f 86 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b119 : f 119 = true) (b126 : f 126 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 73, 78, 153, 172, 193, 212, 239, 252] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 36 ||| pos 39 ||| neg 76 ||| pos 86 ||| neg 96 ||| pos 106 ||| neg 119 ||| pos 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 239/2=119 by decide, show 239%2=1 by decide] at ek; simp [b119] at ek
  · rw [show 252/2=126 by decide, show 252%2=0 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b119 : CertH5.Sinz.extAssign p w 119 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (119 : Nat) = CertH5.slot 54 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b126 : CertH5.Sinz.extAssign p w 126 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, false, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b39 b76 b86 b96 b106 b119 b126
