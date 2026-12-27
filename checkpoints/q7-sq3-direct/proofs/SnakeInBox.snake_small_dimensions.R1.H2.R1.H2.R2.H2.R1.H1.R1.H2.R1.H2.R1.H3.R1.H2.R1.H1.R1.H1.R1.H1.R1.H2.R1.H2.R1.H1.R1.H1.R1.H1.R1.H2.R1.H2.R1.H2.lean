import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 20342374506501))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 21442020368391) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806)))) (.fork (.fork (leaf 118482109776551452888604804) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 42332338626565)) (.fork (leaf 42333143965709) (.fork (leaf 42333143932933) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))))) (.fork (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))) (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 44531361898505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44533509398537) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 83418980840616371454885892))) (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 118208171532423) (leaf 118209782210711))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))))) (.fork (.fork (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 121506572230805)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910161))) (.fork (leaf 106113677893777) (.fork (leaf 125736550106432867944038544) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127548389367904913555996806)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 31338833174537))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131404458746027))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622121) (.fork (leaf 35737416622097) (leaf 35737416572945)))) (.fork (.fork (leaf 106114751783085) (leaf 132504104607919)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834789) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (leaf 33538661720085) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702591025317)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 34638307581975))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 101717107859607) (.fork (leaf 135802505322675) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 136902151184567) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 132990990575935767857922200) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 8657575997) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 117111747289221) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 119310502125765)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (leaf 128107132035269) (.fork (leaf 114912455598217) (leaf 119310502109321))))) (.fork (.fork (.fork (leaf 128106595131529) (leaf 128107132035209)) (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132458688525) (.fork (leaf 59928820162629) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104534031)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364644899552838074382)) (.fork (leaf 131406606508239) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))))) (.fork (.fork (.fork (leaf 53331750412365) (leaf 53331750412305)) (.fork (leaf 53331750395921) (.fork (leaf 114912858317001) (leaf 132505178595533)))) (.fork (.fork (leaf 132505178595529) (.fork (leaf 132505178595473) (leaf 132505178579145))) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 102158438020456222074355730))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 1744981)) (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704470319301) (leaf 117112149942421))))) (.fork (.fork (.fork (leaf 134705007239381) (leaf 121510599237781)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65427317907539) (leaf 103367511432038939215151174)))))) (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 135804653084887)) (.fork (leaf 135804250415303) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 136903762026697) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))))) (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))) (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153))))) (.fork (.fork (.fork (leaf 53332690018385) (leaf 70925010313297)) (.fork (leaf 70925010280529) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 59930430972003)))))) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500754985)))) (.fork (.fork (leaf 66527500738601) (leaf 108807751488355205487820872)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404873))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136905372803273)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 110016382146554406048989228) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 110620845065368920025317422)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 132507192107241) (leaf 141303419363565)))) (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869))) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554745))) (.fork (leaf 136905775456441) (.fork (leaf 136905641238713) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615675) (.fork (leaf 8523833403) (leaf 8255332459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 935920755438411884356153589818) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (leaf 16980598971)) (.fork (leaf 16846315739) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245)))))) (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)) (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023611969)) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 154751987681179281534091488))))) (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4292943) (.fork (leaf 4211027) (leaf 4276563))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4227433) (.fork (leaf 4309353) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4407683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4456847) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424097) (leaf 4522401)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4407723) (leaf 4440491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4555183))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4440499)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191)))))) (.fork (.fork (.fork (.fork (leaf 4424121) (leaf 4473273)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4538831) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4538839)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4473319)))) (.fork (.fork (leaf 4424169) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))))) (.fork (.fork (.fork (leaf 4424193) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 12080021523) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 112161863598126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 11677818926)) (.fork (leaf 131953073193006) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116561923440716) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2b02a16681ffe55882c5d225bc0e580e96076d81db81ddc077a03be21df81dd4d8690ee50fff2ac4162b11cdc075603b881ee00f740f9f07d303ea91f5c0f9b6c348f9687ff95620b13c8511039a03a9c1dbc0f7f03e101f111f1c07be6baa15cf87bbc3ffcb13207fc03f903fbec3d55620ac48588e45eb01d040ec00ef607c301fe41facd8691f7755882c42230680e8c0765077f03e3c0ff40fda6c348fbfaac4161e90e7c0ebb077781f001fbe07f403f4b61a43ee5581509680a1b07ff95620adcc5868443d01ca41cae0e67073d81d001d0c8745073ba1ce1aea95cd6af5a58652c3257be87ffd7bb87ff95620aea85859078da3c5c0e5c0786078d03a68ae6a1e2a14ac8fff2ac415815198c4de927c215f581d0e0ec603e283f980ff007ec47ada2cd8afb007e645478271c74d6cfb8043782bbc9eb039900242a12190f348a9a023c8237c146e57f203d121390b012d81d4310160b90d800def2b2b0ab6852b231e9ab105605466315d501afe0709071f02cad16ce064945f585dbd0a680539053b39f9820022439ab1056054663132a598b0066c033f01a540d4c25ea0298224e80922a895447b011e8106e041972830a5645bf231e9ac0a8630066315d509e4e8def437c21b000d8407090387038f80e4c0e0e1d248e1800c928528211b2316c5cf41001ab105605466309c59489485e405e3835591aae86ac4f4a019a419ac066c0341035380d4a067e12f50557151140402041b81064511ee506ac0a8cc69be35605431803318ac4857d042b0d23dabe28243d14ac8c7a44e395f190a2a0f7b47932273ab3155dc2bcf4243d14acd754024c81d081cec935aac15073907ff95ee11dbe07782bb00efa83c423ffc1f7cd60546630271c9f70086f03de01f78aee0e0f216fc8c7a6ac4018400c22061207edb5b941f9e87e0454783c79ac0a8cc60437d233ab02b5e2c0b3455882b02a3318aea856e52bc933fd9af1a8aef74d755882baa03ed90eb4573e0fc557542b05078885bf231e9ab10560545ed83f5d0b3407de478d22959ab1056054663137a474d6886f27dc137080f328f5a45778e6409eb007e5451b82a3cacac753614acd6054270814e814cc09ce02728286c0f32560542cd15815198c5754279822bbe7b84100514ac8b7e6b02a12e812ec0977025e03bdc1dfe059a13ac4f1585bf23ffc0a7805ce039b03aac0ee007b903e803e9c0fa80fab47d781f6012d40a566515158150c600cc602cd15b9692655cd50ea407b803e081f1812d456252b02a331a7cec29590b7cd72e45c7039fc1d7c2517adc10a566b93a39e80eb807762b6222738797429590b7cd72042e401d101d8e2544ad8904006b02b5bc0ae305712440b812d014375b9aac0a84b4050d8396dac0a863077c70a566b02a18c0ad8884e1029d02998139c04e5050d825a87682560542cd15815198c30f26b79149250ac208662798215e423dcd605431815bd9178cc57eab105605466309c583c842bbc15f75942ac0a8630072b01d24291804b4050d958150c600cc6a9fb56e40e990561ac8f56252b02a18c0198cf06e0b7c863c6b02a18c0198c56c442e3019081f0c4e9403f222a3c15f64fa659d4a40a9179e3a2103872387d0d800d87036e01b881c8c06e003900fd3c3cc55815ad7c896a050d958150c60ed06121c863c6b02a3318ad52859e059f03f9c12d4059a05bba35390d5086690336019a01aac0d0e035b15815198d54aa0b7c863c6b39a306c0c1c0f8f2b4603f3912d44e9302bd01e39ac0a8cc602cd05cf11ad486b646b7a19a40cd80cde0334033e80d50067c099e15815198c5be6ac0a8cc6054782bec12d433a845e301e39143409c70319235a91adc8d6f43348336c19bc06680687819f0290404d14268358150b349546aca28561057d959a8ac0a84b402cd0286c0f0d582aac0a8a1a04b50243d18f4d655428a8271cab10560543180331861b6086f1cc813ee09eb00f2645f506515178d3e7aab10560546630166a820415f2b25d58150c600cc6274313ccc3c4c25a8ac4a564303c4b58150c600cc602bd4e86ab02a33181434562a26e102959ab1056054318033181ef6086f26f493e10787489c703d4a29b80a720a761cc802a68166c0486446fba6aab1403dee92a55815198c4f849cbf059aac0b0c7a459d819201cf60eba077701de01efe0f9f03e881fc00fe20fea07f5825a8ac0a859a050d926f01f74d605431803318ac140fc742bd4eacaac415815198c0561057dd04087ff812d09d1c4e782746152c09cd60a5647ff956209cc6850c2aed01ff01ff40762076303be80f8a0faa07d581fc81fde07f803f623fed98c68b3a2732a19800a72264f4332838f90e4086c006c381c701c3e451f04378271c8a9139ba14acd58827c7157290e940edf03b883bbc1dec0ef7077f01e051dd68ee6459d09d626d742959ab10555b2748139d09f1e4e73274893a349ce44fa8652d81f68ab12086f04e381e7198c689ce2ac915620ab623c3b43f424abe33842a3c17d40afb2acfa2cb861c8902a49fda1c391c3e972243600361c0db806e2072301b800e40504eab3889d7145a4134852b23d7d9f188a37081522f3c0e1ca5c24360039192ffc19807442454807afa15f061c84ae44957a2a3e7c6539c03f0c16040b320fff2aa8a1980198c052c052d014b814bc0a5f273c13a30a9604e8e2ab621d281dbe0771077781de01dec0ef7077d23bf81dfe276026d4076987ff9556caad0ce721fdf0fff2aaf01ff01ff40762076301f141f540fab07f35559a748139cc9d1b555a1ffe4db40ff10fff2aab01fca7345296c9ce81376078fa5209536424390c78d5434289028981ccc0752076d81ee00f8207c62aa2225aa7cb425aa747424390c788fff2a9421678167c0e7a03ae01dd81dde0f9e07ef01fc91fce096a273a22ddd1a9c86a84334819b00cd00d56068701ad81e2c952b9b615526452dce9384b5010011ffe551b440b0205c0e940ebe03b133a410c613b460b7c863c47ff94920aa0e8b8f02e4031fc0e880efe02e0817100ff8ce734b9e235a90cd2066803c725208f20c3ffca9ee896f072b01db80ef2077a03be33a310c604ed04577829590af40ee76743d22e87ff951389cf054b02a5d83b181df407c507d503eac1fcc0fef03fc03feda9c48aef22c3085ec1ffe15fc228eb85d87ff83ef9743a8a5647ff81178a9b28a1f25e20f5baa693147d1c3e8d8703900993c0b392b8208028a5642ce02a6895a4a64f4332838f91c7e8720436001b081b0e0def038501c101c3e12b9455b2160008421130631e1406aa5aa3b7c0ee20778077b152cea3d53a449cd352ca15ef52be98c6857ca95f0e5798bf54792a40139c89b684c5f252d93a349f1e07da078fb528ca8d01fa214accc6358690271ca93aba20a939549b0a83544f852b22f18179e102a43872387d0d800d8703710379c0dc05488429b021bc0f389e7d05f50134570245c8a14ac886f22a401e713cfa0f5f451b92bf55c64395c0ee20ef6077b829594eb13e2e9c941dd214ac8a6f2a392395c0ee20ef6077bcf8ba739136d098be4a5b274693e3c0fb4546703f423c7d138f3a3ea8a68bc62a3103d7d9789159a14ac850e078fa3dbd0fc28bcf04e3821bc3cfa04d043ce2261c17d40f4745ff9e258a8303c7d0fc289c70437c55282df218f11ffe06302936a171817ac05ec073f81d040ec00ef607c303e9c0fe00fef674a01f9114ac878c528b94c54a6e288660f3e857e83ccc0fbb5d3bb453c15f64e9802bc8271ca62e150627818a0749f9653f603d62186008e84acf463321e610cf2867a467b2188017d40669066b019b00cd00d17068d81a54a81e8a2f0298213c513ee13a60800840169fd88b2d1c5c8e2f436001b081b8c29930417a213808580857040d32d7c12f60f6b4279227e826742df920208e3e4360038b8bc54100514ac89d729e9a29b820208e3e471fa1b000d840dd70717038d81c4c53db0417a153808580856082322fe8a33c9fe14bc4215d90ad205917571040142a40758c107e4f8c027c2590c153477760802a2cb4717238bd0e3286c0036101b140dd00712071f01c980da406ec071b8391c1bd653ac063321880a76253b6440d815203ac6083f027c2590c15354b360802882f42a7010b03fc2411a14ac8c7a451d019250bfc989208028a56463d2309ca7308a3a028e019255eb005fe131221970a73a082f442b453285bf215203ac609ee4a9889d68200a2959a7148a6729c7820bd0a901d63041f84f88200a153810ac079845f51c478200a243d14ac8c7a453bb4dd813ac04f644f5a211c08f0882f42490251c0a9c085608328d2640aec8cbe0c930a56463d229380c928be74d850fbb4200a295916fcba7768a782bec0af209c704379498c3cfa15fa0f3314c5c2a0c4f032917a16381534121902ae22a180a90316305cf220bd17f4084e299001eb1a67a8a6e0333040411c7c8e3f439021b000d840d87036e0375c1c5c0e36071301ba82f108c3e194282fa813ac789a14aca2cb4717238bd0d8006c2037401c481b7406ec194283dad13ac53284613948f0a54a85310533827ada190130608008c66529d01880103485e244c30132a9374186008e84acf529b816381534121902ae22a182c2ce8843d434b2e14ac8538029c814c814d4040147ddae9dda29e0afb0f5093a600af209c704379498c3cfa15fa0f3314ae1a59622cb6781838b91c5e871867e581b000d840d87036c8381c0e120712071f01c981b8c0e47037881600a5b40c66431014b880a20879845f50a64c105e842c042b971b8200a4aa8153452cd42160215c10ac1d7816550c27030c01eb10802890f463d24aa8153452cd442b075cc4d5a26be0c9311304e70320285e3040a90c6884d143872387d0c30523c04bd01b001b0e07ac58b4097f90dc406e00334819c892421e6214acd28c430c148f00f58850e07b5b4a95178c0bcf08152bd7d18ce8e1e45ff818800d8425a9472726e082002100516fca2cb5d7793c0c1c5c86c00373016381534121902ae22a180a90316305cf220bd17f4084e0b92020690f4288e70b6f319182002100516fc8634463322f180c4022cb5d7793c0c1c5c86c0037301c480b1c0a9a090c815714a820a8602a4094e8173c882f45fd021380bc49724040d226183c9c1e86a4a48aef2934aef8c72dd4954a194078603b483ffca4b23c6e1a748d3b434f219a40cd80cdb033c819f819b4217b2be50f1a08f7015e8a3b61e261fff494214ac89cf9cfb0fff2927aed047d5549341cb73aae77c7432a1eec0f9a457bd22ea7b84f3c85bf23ffc17360c1a03a281df81f5c07f907fd336bda1943c7a08bd39660cd08cd74334819b00cf2067e02432a1180b042dde166c09c71cc802a6a6f7514d4200c10010b7cd1db4206012e00972072c074b01dc01ddc0a1b03b933a60a29e5209290aa2f180ed0902a438721b001bde086f17b222a3e793c54180ed0952a1d4ea21bc0d0a8d0f43348336c19f40cf708f351fa843301da12a541cb94342a343d0cd20cdb067d033dc1adc51f845e305418974a0eea6744328197b222a3c67528bcf08152e8841556055a0387238791c3e86c003610361c1b2e06dc0371037bc1bf607060717039181b340701072701b800df807201fa7cfe2a8eca286e76ac100516fcd1ab453f815041cde0eae03e881040104e0ade07cba286ca36488660787b37a4a36c8f4f43ca21b250d948d9667c622fa80d8006c206c382f181c7c06fe038c144c815aea6f92d414de9021d23d3d4c1a1e52a35e27f549f6d1ac85e303c3da2573e8a5fd29fd61436504042c09453110cc511628d001ce40f108ade04e3b83ca8ceb432839742fe981bd466da1943a6a9d30513245e302df99e0650ca0f33057e8a3204dcb09144f6b82df22df90bb0063127b5a17480ba20b9e45fd02a6ca2f6cacf423a0d44c0cf2867a4334833581a2e0d1b027484f28783b4568a2da863c519f13d9c466e8c86433d2169019ac0b77469f82c7858341005a2b0078468b1943a5109c113043c12108417d53f4a0cd08cd7466d219a40cd80cdb069f01ae80d3d3a86188c078443c12295917d40a370bc4238b939c086c003893285836333aa51b1d3746a2884f36439c81e216302057904e385209c1e544a1178c512b279ca16f9a264a17b4230019a119ae866e53b6019a40cd80cde06b501ae81ab53db23ccc1e680633a18d13cb88615030c26d098c08271c2904d9fe0802890f45bf33c8da22e84410443012689e0611e305bf22e799fa28bfa05f382bad24a25e22a22ad0ca1e2f15062754942a0080285be45bf342f4a194057927819437c45968e2e436001c480b1c0a9a02ae22a180a900b9e4417a2eb817f43285042701e11a1d28668466ba33690cdc866903360336c19bc0d3e06b501ae80d3c0d5a19a2a48649d3e172a0800a17b040d2797111ce0c2e0243294e90cf2c16324330401452b22df90a6806660808238f91c7e86c00361038b81b9c0a9a02ae21520173c990d0417a5e212e480beaa0ff318126ed50c785f519b5899e079982be486794334835580d70244a26f7879a0f2e41005121e8a56446d011b81d34b18126ed137a426780e9f4f33057c90cf2874e433487414146e0d56027b29129312c29590a7205320535141eda13c8e9a58c084cf0138eca0e08028b7e456f13c0c45968e2e4717a1b000d840dbe037301c001c7c0726072382a682554055c42a402e79105e8bfa0b920269ca0fea29b5f74b410415ac09e70653bb7f89cc81e0963021482628b5043278184a3d23d48401463d21520154e082f68278305da0c0870e470f21c415eac86c0036101b14196e0cbb037801c280e0a051042c0012002cb42df9173c91ec42ef02efc1c7c8e3f439021b000d840d870378037780dd4051042750120028442df91c5c871843600361c0e1c06f105cf21441132c0480062f971b874d337a474fc15a8de3c243d18f4cff6459f816800b4205a2073f01d78092807ea47dd22a3c16fc8b3628113409d24e6918106bfa1b190d800d8e06f781c44a8dd40789d5a86fe436101be1ff554060a03c12e645f51959881521c391e5e86c005f5037ec56bc1005a018902a438721c450d800d8e06f7837ec0d8c0ab76302207a8200a295923cc8b3606f7a1be14592280a036001b081afe0709038701bf88c08082f454f84bc10b28a283442d829d8467d3f240e5c078843c522a3c9f4eb3a8481522f3c7442070e470fa1b001b0e06dc0371039180dc007201fa78782852b2319d0c688620061393f5d17ce25d646030cfed0a52434e2d4085a9177eabc702c54227e3ab23c1e16fccf030c8682e7915360aeb438031be4380d3f1d9f493cce2a0c4fc1039c8271c9f704fb770790ade27dc8bee81d6e09c704378e6409eb13eda5f741cf20af33cce9eb0520a121c8a5666f481215090c87aa43cb22fa8146e1a62428701ed15d56a88d72854a5b0fdd0a8f276bb3ca081542f180af209c727ac05208732037c54bf9090e431e21448144c0e66076d93a391436078544e384b0d498624834a560d27a52d8ecf85bf22e6e6d7c2fa8eacc100516fc84ba04bb025dc09780eff9e2b4dca27bda91291aac8d5a4334833780cf2066e98754f79099e3c1483342335d0cdc86690336033781ad406ba06ad4dcd82bd015e41e5e4f6123dd4def0b9505be47ff817292b2c179a0d708d764334833780cf20cfe6ccf0a1a27ac052081e548f2b479b936c54e828bc66291090e42df218f10cd0866a466ba19b963020669066b019b019bc0d2706a701ac81ad406a5035d035684894276c031a2319d0b94bc1a1d9f018844aac30de9d468630279983c789e644e860f134f32450d93b2478d4286a764c286c9e5ecec923dd4f14676493aac0f10878a481522a3c9e4a1c3a15340b36156f06c0059b13f78200a2df99d764f1444b7812e812ec0977025e01d281dbe0771077781de09b541da608028b7e677e214f014fe054003b803dd80fa007d1278413a187cd42bdc1f2e855c46f7b3acc37cc1c391c3e86c006c3838b80e40101045974ef6475301db80f7407c027648786a77822cec1d740eee07cf93b2478bd3bb40fb80f969da94ed6276fa1dd81e2ca4f946a721aa10cd2066c06ab034380d6c086f0a95aeb3820033b71102d3b469d784ed8077513b243c553b42755c54188f343aa8753e3c3a1d5e0772276487889e0d874c8200216f9097004b903b4221bc5e30ea76138e4e96262ea19a119ae866e4334819b019bc0d4e035d0356848953a8a166d36e20800890e42048102810f6043e048f9312c72dc1b001b0e0e3e038c0404015ee9b7e5f322b5e9d0c3f1e5ece2f4d9d5116098a4d217b0af9257e85e8a925016f74a5b0f394c3d0c694e9f4312921982df218f19b968c2e02e88311820a42c1a6884ba219b830d6a4a562fc084b53aa3850d81432731d296c3e55296c767536ce493c3ffe73dd296c3ecc3ffc12de077c652d87809198890e84e7076aa740816389ce2874c450d3c1b82002243910f6043e989d4ddd48c0c4d6876f01f1194b61f2608028fff020a136c8743d296c3fb5296c3ff5296c7fb4331a72fc2bf89bb81e721eb68c3b231e063a83bc03f9994b63fba1ff6ce6542ce385da570216065eb43ffc0ed20f1b652d8f1f83180166808bc4df1672cb37083b4d395d9b843a6a14acce4d4272937082c420f0644b50f0f85df2217b8c0b0a1b025a138e2724c15ea348d246c9c8ccdc20f0d4e3b43ef215e8787c350242be02a685df20bc61a7b89541291538e49b8538869b841cba121e8c7a42d0016840b440fba42bd0f0f842f630e644e311a447686048543d021fa90af80a9a023c82ffc166c0594651805748200a18f12c420f1e078781e217618aef90b428bc8c42f6469105e3015f0502834f703c522ded9bf68b7a54340f0f5166c27f645a302d386a3210e848082cc3919560e3e4427031990d80082f461381c18b15418f116f68b7a5434016982cd490e84334832ac0d64bc0a1ffe4dc21e3716830c7904864242a237c08f21fe316353b3c499e219a119ae866e4334819b019bc0d6a035d03568489537429b9cc64a95e0102a89ad063c433f233f90cd80cde2654aa08998a28d762d03071120550c675d9f0634a307902a8633af06831a4f1082df419f919fc866c066f01ab05044cca946bb3c1a84b54c9d98d327a842054870e4388a1b001b1c0d9b03633f4d89fa215f02cfccbe30e314a5b1fef3c3e29054a5b0e9114f714ad148260694a5b1ffd0781629512f748a3d30f29b504c2c9b290a564330033180a580a5a0297029780f0293760773217a49b2e4c3c450f0287c1db4cb2a0ed90b3a0775a4cf153642959994485340537014e48a549010450d038f91c7e86c003610375c1b9c0dde26aa135f44f4aaaba13f823b5d50468c27992305be66b7218800a0a0eda4623018909a924d4f269ca17290c2827e7431a2597099e4243998b04ca82654a19b00cfc069a034e0351c1af4250742bc132f5157c4cde05bba16b80b620491667ca19a41ad40c6646138185813d61db209c40ed6476ba9d15180e9c161aac8d5a4334833780cdc133c4bfd244a45e3835591aae8d5a43348335819bc0679035a019b826783c010242a18a111ed34229a48cd3002df334502678244a1ea289b404fce172a0cd08cd758c0819a40cd80d270351035380cfc06ba1283a15e12c2d347d0cd2066813b8a4cf13f3c18f10d0a0d4e06b502ddd19560c86435d219b019ae133c6069063c46ab21ab1697286690336015e00d440d4e033f01ae899607632121ca44a45e38355d0d588d5a466b019b019bc06b4033f019b80c508491499e288d8200216f90cd00cef06ab04cf048943d450633a35ad1adc8d6f5aaf8335819b60cde06830343c0cf804864242a11f90852099f4b5c21850174e486a080085be431e22dbc192e0c9a0633235a91ad68d6e46b7a19a419ac0cdb066f019a01aac0cee06ad8343c0cf8133c12250963d090c88370ba7010700bac099f42e522ed80bb815c60c788c8642d802ddd9960244a0633a35a91ade8669066f019a00cf932aa1aac8d5a4334833780cf2066e099e26f683564c53835c21ae90cd2066c06b501ab262942b781dcccc9b450d09e950af43c3e98bb078142f48143099284c3c459d13040775c2959143e4bc40ed9063c499e221b80cd0866a466ba19b963020669066b019b019bc0676033c81a080d0a0d4e06b501ad00d740d5a12250319d0c403b3e26308f0680ed88eda6637032190c5086140262825fc4cf424390c788cab1016a2ddd145e093e04f5a23ac1baec54509090fff262d8fbe82df3316831e43ffc98983a1a138e1482609d4a5b0fc3062406233c1686a721aa10cd2066c06ab01ad84894319e0b7c86ac18b6a822872da286a625d296c747c271c118c8ce74675233ad0cd2066c066d835580d7006b6141121aa448943a2918cf063026174c39899e36678200a2df912d44a5b4417012e812ee0e5a040f83b99980930ae12d44a5b42be0ee6852b23b59983e8bea24b1afba51c5e8a37028f01b088c708e37187f0c7a454d051148abc8a97437b237b90d8006c2071f038bc1c74064943062194463bc295910de09c70b038d3108a904927076b21db10ee88a3705f53ee9859b9300412d5296e08028b7e44b7812e809780e5703a503b780ee20eef077b03bf812d4451e052b2425c4eb00769476b32f840ed88a1607733258c0ee889c704379131d516885ba92570d87037c92bc852b230ec78a68a3751210a56428482878143e0769476d32f143b6429591ffe4a5b074301d880ef80faa07d592c55165e4bc2428482878143e0f1b43db23d6d965409c70437c4c7a5b0843e4215ab040038e238e90d8006c2036a01ba00ddc07090387038f81b5e06ec07ff83ef997360f5b450b92e8d10cc0f1b44e39131d0b74467003f322a3c15ecce9e1ffe12b9457783c6d138e086f222e319c228ec3ffc1876079a4200a243d14ac8a372362820bd153e4b7325c012e1013ac04f64477024d911fc0b2b459522c3c96e4842c88db0b7e424012db1132c2e7a121e8a5645bf2299c96ec09364250013d913acba2a173d090f447f0256c595c41d05bf4243d96d809d6027b223b80b6824da121e8a56463d2949d0a4c0a4e049b2192516ac2c555d4d96a385e312d709a341ba00ddc04ea141d0a5647ff92cb01eb68a1f061d8271c0a1804014487a29591ffe4add07df21e698a3ecb19051b81c391c3e871043600361c0d8a0dd7038e039181b560dd6031ca31688c7889d612ff827ad4d6e87e644bd0130011dc057a0a48220bd126c8446022282138094c407e13ae0a17964b052c052d0297826ec133c5bf509c7020032c6d95ba052c052d016e85314137609a6c519a56e92bc49a341b1921988d8e0388c51fa57112b9915de0a5647ff92be470ba8f1b428612b9d138e057a03f332bf118763041451b9147d0e1c86c0038e039180c72a5ff8c79097a09a30fff07adaa2d2263c29591ffe0509050f83c6d1eb6bd4e08f10271e28041c391c3e871143600361c1b1c0d9b06d581b1a13843ffc3cd43ffc1e36850c04e3b0fd87ff821bc78dc3ffc0fd8859995b9086f268d0a5647ff92b490a120a1f078da3d6d10de160704e3c54887ff92a8c959a3c6e08e80a17090d050c07ff83ef99582086f04e38581c8a9030fd47ada2bbc2ba71592178c451f4387238791c3e8710436001b081b0e06c506eb81c700e14072006eb01c140b000a5647ff821bc138e16070f3e9152009a28f5b43cd225e8146e0a9a95030a5647ff8219894f48bc607df24d198a3e8aab028601c391c3c8e1f43882581c3cfa06c003610361c0d8a0dd7038e01c280e400dd6038281600138e45480268a3d6d0f34897a051b929f918d40c5a2a930c7a431ca2c9d1874a71e1ffe0f1b47ff814302c0e0fbe422f03ffc138e492722a40c3f50fcc8f5b45778574c08028b7e581f22a68215e8548038e22e79226086c0062b8215c1c0e070902c00b2a8200a295916fc8cce2513214f014fe0540039b03aac0ee007b907bb01f400fa20fa703ea03ebc0fb004100413928bc94544a4242be0f978787a295994624a3242848287c1e9e8f9742ce02ad90df28d87038c0183192562fe41f35455f1f2f05e91f2f16230e050aef07cba17a414acca2944e7079482bd01e517c3e3e6a14ac8b7e463d32749172c0bd605ed817b817bc0bdf064781d000e840ebf03b081de80f840fa607ef81fe80c884a0a4537829a8143e07de42f491470304d28210bd21f7a940c859c0fbd0a5649af018251c5c8e2f438c21b000d840d8706bf81c000dfc0e37037c838ec93a6886624f001f7993d20f1a43f2a1430138e46702348915201faebc531eb50afb078d21430138e30fd43cca166480c0bc531faf0401452b22bbc0af407de43f2a1e6580c08a3704eb8756539c085544ba712bc0fbd090f463d3192d0bd24985459d816800b440648073d839f81d74075e077703dfc1f3e07f007f503fac931e49bc02be49bb98248a56a2a9a1664936e886f1e2f0401452b2bdd893468f1742860271c8a9049270797a3d5d1f8e8a3705f505da53a9a9ce047172155010ac489214ac8f1742860271c8a9049270797a3d5d1f8e8a3724b1a2fa892129d4d471722a9c0d80070003870411c2ba429590a120a1e050f83c5d1ed48f5744e3821bc8efb152216fc8c7a648d230680c200611030901d141d1c076403b301df81f1c0fae03fa01fe4926a4961452b215e81f9ec96842848287c1e3c8f5e44e3821bc516915220c708e3b46c381c601e6e8a5644e71769a4a603f3d0b380c6f438e238e90e3c86c0036101b141afe0e0e037d124a81fb6c58617a6885ec223e0f1e44e3afa7852b2bbe45e46493e0637a18e116740509050f83f6d1e3c8f5e45a384cf2395429591c768d87038c085ec8c0a0f46479ba13909d0c2cb818de871c438f21b000d8a0709037d0166492523f6e10df1d7615f714ea0af8045e8067057a21718ce415df211e222b88464852b22fa8146e09af49b829361ea84f0f90bdc31e90b1c059c2478214441cce0e6a075301d500edc07ba03e003e181f1e06452484221bc3c348b24bb4c1e190a1809c7052b23c99139c48fd247ba2bf8450412738a930a56450f0287c0f6287a663bec4c78bb385da41ef6857a233811a348d8c3dfa14acc6ac643b2138414cc0a6f04e701394139e303b2455a2bbc25788866183c03a6c9182076a072f815e81e5c040042df2143091a28a7a053d814f814fc075603e9489483a703cd80f3004014795a2a687cf6303e5874815200f2c91304b03810b08a9045420f2304004487221ec087c087e02030245c0e6084614286015e819ce8cea439d219a40cd83e7b067781a2819ec04854815847e872f81d3874de466a074d8397891448561079748898797014304a30489b477d895317cf63b9e080085be6446a29e814f6053e053f01f58080a080f02e1017140f98be7b692f0f360795a2bec6170c3f60a18076a128c03cd81e4e4691233801e59219845480856a1e450e3895d30360037d80e00056002be45478200216f990ae840c025c039580e580749074b03b6c0eec0779077d82e180a18485a1ea3054a810de254c4efbaf9ec0b3206690773a3ba90d7011e279510aef2403815e8773d21351cd60eaa03ab01ee00a18468104e38d2bd7cf6f1220800890e452b31ca10a120532050f0287c901e846902350235811ae091a048d812380e540ebe07638201c101c091603a8320200eb2c681074da24190cf2867a467b233dd0cd20cd603360336c0ce40d1e034c035580d6206b806bd834181a360d2f069b0359819d406a8068784ce023c4057a04e381191118e84565488a16641d6c95af7a0546811d3791dd89000873e075d83f1915f624bf22930c2fd08028a9a1d5c2108585741001121cc7b1457791fa510f6043e02030245c0e62873a585c0271c08c28ce746752c3a40cd2066c073ba33bc19ec0474227705be431e31edd497e4526185c11f6118360c1f063f81eb98ef00fda423a094f5138e0a5a8a2f04014487b1f4d088004427d4905be63e2a1d800b800b8703d623dad617e96cf04e388675435e066851820fd6822f0271c8aca3f90074f81e45617ea2cb634c82fa81c5c9722036001c4982bc3f380fc807a944e3900910b74a2d28f10479323d483f380fc807e243d4a16657b2c16f90c788afb185c11e6d18360c1f03d723f6908e80486529ea271c14b4ba960b7c89c723c121700170e07ac47b5a5cd114541001121c887b0398a39dd0b3204740243233d90cd809c72ce1477823c2b1ddc39d51e0d8eee1f92138f1e06138f1dee8ef607a947b3b00910a580a5a5bf50afb185c11595a5e43f3915f6c3a60b7c863c42b091dad18360c1e060f81d180eca05c1227387aea3ad11d6c8ea0857a1e6411d840e640e9f03d6119c1e52d1d750e8207600a34879884e3919c204a41cfa381c16048ea08f564a36811d0090c8cf6433601aa02c4493e60800890e63a2221ec0e628e77423a01664090c8cf644e3815e8855d1cf40f5487ac05a3816642bf416073d314739039e03adc28d21e5a0b7c8b472395a1700170e0f6b42cc879f408e80486433ca19a40cd009c7433b057a02cc8581d79a4c0ec8cca471b443d01ca80e68073e03a081d181cecc66a02bd01432342d1c6108d214691d37063c6382231fc0c80064103a201d941f9cc53b02860271c10de057a02be0a3fc1fb4859905a3857e88a4a2dee8e028ebb0a348f2e828611bc10e520ea703b001d6910de057a8deb06c00361038b81c7e59fe78b230b0075ba57e8168f19e60b7c863c629d8e9bc8db88bd705ed01f91138e086f02bd015f0607ca0d6054303f590b3210ba42960296915941005138e086f236181ce88d908aef1138a8a081534303e4210820bd085828ff03f1216642c0e454822a107a9954101f890af8a3fe11de04c0617d04004487215e88d62887b021f0118919ce8ceb43348336c0d7006a908f111ac9168e059916f73d321cef469123380f2a08a9046a10f55076803a601e381e1c0f1603c281e308d40850908f7056892ba68a4a14ac8e5b234ab1a5023da0789457d82df90bfc0bfa17ab0b9ea334a158423dc0e9a8d1105991791885ec8ce00b4702cc82ded5e462ef969ef468042bd11a0408bc46701e2baf181857c21989fa519e00f148b471e28058842bf015fa0b038b7b852b319d10a70454f8ce7453b0b108f140795086610331014b014b40a5e14c52eb6843312bc852b247b41d3446648cc50afb498b078945f50782852b218251c5c8e2f438c21b000d840d8706bf81c000e1c0712071f038dc1c8e06f9071d842bd14d40a1f03c4a1cb815f6c1ae8bb046064597116a41d5e0758052b3189d0a120a1f07df83e580e70078843de463185bf231e918ae062a2a3d0c7a471721c610d800d87071f038ecb13c271c0ee40fbb07bb81f700f50886f204a214b014b4e0ae0f7807e007dd01e210e720fb747df83e580ee40fbb07bb81f700e700b2f02861185810deb1be1c7c872043600361c0e380e1f14c210ad83872387d0e2286c006c3836381b360dab03632f7aa301078884e3286282a5011282b643eec1eee0fba03b9117a00f780f96039c81f700e700eaf07df916a410de09c702860e0f149e604644463a22a8114e29154334819e42e68553615de07bc039c81d600e700eaf07cb01f800fb80fbf22d4815e8138e0fb64286021bdb3f41f808b508bc614c22387d1b0e072007bb83efc1f740eaf039c03eec8b9289c70f11078842cc81f708b82850907cb01dc810ded50e1f2c07bc03ac01ce40ee445a922d611618290445af4296029680a5c298a1637ae0f10b5c2f458b4d2f8f0463abe8a2d5415e410de050c70792eb714ad0a56575bc5a59c2a040083ee116551f7e0f9603de01ce40ee40fbb07bb81ce01d5e07884286021bc138e057970790fbf02cc83abc0e700fbb22c583e580f780f7717a6c58487bb916181f2c078843b9133c866ba94297b3c10010f10873903b90271c8aee852c052d014b823c4937614c5115b1c1e4bd9c5f1e08c74232315c460343eda168e121d022282ded4c64f28a118e8d7644538337810348cfe4a2713461e3f052e8a4b22514947a1b000df492d68a43059c063d22ad91bde86f9437d21b001b0e06c5071f01c600e3c89a25f3a1faa0b1c2fba192c87ee85bf22bf87f7c20c81fd81141060bcc0ec95e4275e28042df9209f01aa0d80047903770a0e85bf2574c215e8b9e438e2315c17f453ea15fca2d6251c84014547868b42a642c6a1576855e42a712128200a31e91afe0700071f020bd0c92854e4c1d0a5647ff83be9199c1e0615f692c60cc2066202960296981cc1c381c7c895674082dfa0bd23b9a15ec1f9a1c5e86c21c2d87998268a58c8268429591ffe4500429e039b80eac077103dd03e7c1f4c0faa47d70d2bd165c148a47cb233380bd23e7b8a050b9e462bbd3c852b242b9e23c29590b7c863c47ff9131d18340c1b030703078183e074603b283bf81f1e0faf07f501fe80b8207fc62669133c0ffc8cce07dfa167089b20fda42cc811d0090c867a466b0346c1a5e0d3f0279216150b08897b3f29057c2269a2a3e26acd0fc52b43cd9486e295a14acb3a7581f229bdd77c16682d6c5cf2178c0fbf42f481ff90b3416b618cf0b7e47ff8f51482680ffa074383b181df407c507d583f980ff00ffb47df308b5165c0599059781fb186f88aef222e22f180bd0055902ab02e790e1c8e1e470fa1c410e2286c003610361c0d8a0d8e06c781c701bbc0dab0390037580d8c264f0275108d50d0a86864687a19a419ac0cdb03cd2345c0d700d1b067b9122915ec38100fcd04014487a29590c788c7a47ff81ed909d20a1e062d0a60c0c72850646138187008f20480047f81925120c882f449b2195011be089a0643210990a32097a09e10b7e6231842b54c9e8e3e439021b001b0e0def070f94fe85bf21c710e3c86c0036281c380df453fa16fc863c47ff82b7815ec0a9a03f32f26c85c60c86432a01e698818871c436001c380e240e3e132782e79175c0c57221eae04059309e51425f01339130c098721a01075852b216f91ffe07b6450f110908852442a03d12a18919ce866903440355809a405ca5af8a93440ba24c520c0256a61ffe0a3f052385b7109921e8a121c8fff0342a1a191a1c8669066b019b019f4069903588359c1a6c06b0067502afc189e3ca40463a4e9c2cc2049145fb812a4efec2df918f4c40121e9236191b0e07201327819250c38107418df04004487229590b7c8c7a47ff838791c3e86c206c3837380e40264f0324abde10c380a6f02990287818de87b643100e0400a442c9856fd30ee40a301e51425f01744099c898602630261c262807a24463a119108a2044502702407d10348bef02550f1003354295916fc8fff21da042b50a640a1e03db2e0400a442c9856fd30ee43ca284be05cf21339858a898604c3838fd0f4486c203008389883ac16f928dc898e05d7817621d1c295914dc053a1327a19941c7c8e3f436001b080db806e206f781c540e140e2621c610e5c55d413b013fc8d1e468fa1a410cd20cd603360339c19f60d7e0b3086588200a2df9173c85f6062b8a64c105e8857021602cad0ae4178a08028b7e454302ab80a920b9e42fb020bd09840bae042704c5008c893a70443826bca55c100514ac8b7e614f90d850a72264f471f238fd0e4086c003610361c1bde071c0385036181c3e2064454d0ce9d0a920b9e4417a315c10ae385e0c750fff03cd2100516fc8fff219fa1c710e3c86c00362835fc1bec0700038701be840c88ade054d0ce9d150c0a8f02a481f990ac00b9e4417a15e8175c084e042b04c5015d693a7030087a2852b23ffc215a8532050f01ed986648d8646c381c80866643230fcd0a8f82790a9a215a90cb90ac30c3e16fc8fff03f322a3c82ba33a75c25037bd593086c02162970685bf231e91534430f46bfa1b050d8c86c00361036381bde070a03888ce9d173c8c570637a1870161c385c0c93430d42bd3810964c30b1416fc863c42bd0f26c85a886202171832190a440b9e4200210050e1c8e1e470fa1b000d840d8706f781c040df833a7455da15800842082f44270215827d68aea45f782d6c3bfa8658433481af919ce0cd60232219a9c0041001121c86b8435d235d90cd2066c066f0339c19ae0cfe0463a487408c8b80109230b7e431e231e91ffe0c6f430e02e790c928e1e432a01b08190c8e4e09aa108d83d1431e9175c0c570f28a31bd097c061c026721925130c060005b3841d5197e8e2746c38e4f8200a2df91c7c8e3f439021b000d840d8706f781c281b0c0e1f103222a68674e84210417a2e7910ae0c57059522c38637c295916fc8fff05e3017a0173c870e470f2387d0e208711436001b081b0e06c506c7037ec0e380e46036f037781c9c0dab0390037580d8c264f0275108d50d0a8d0e4334819b00ce406b8067501a540f34c26d03f3215e8274e381003d121ed90a4a0a1e84790a564273049cdea241584151e0a56463d23ffc84ba8532050f018d80f6cb84a5ab1015e40f44bd50211b424087ff90960709407b654c1c23c831e231e91ffe05792124a28fc5306053043db214646ac40c8643d12195082de5cbe18f48fff211e01ed96ac407a25ea8108f50c54064945f5816a42b7508e463d431e918b4297d431ca18700c9286022c4d0a5647ff8b26009a087b644c3028785306a2aa08008a5642df22df91ffe25a20b678f5380f34bea62103a2f180bd035f10268ab26009a08b9e43d1212f812f607b644c3038790e2085ca450f014940d8406c504c7837781bac081a4275019a10a0886696a070a5647ff907710a680539029d0993d0cca0e3e471fa1c810d8006c206c3837bc1c6c071c06e7036181c3e37f403f32167008028b7e47ff8d2f10af2128f48f202ad9151e054803f6220bd173c8c3f20b4821580858063a43d121778270429591ffe045e1a5e215e80af207e660b401fb108e815fa0243219e50cf48cf64334833580cd806680339033e80d020d17066f8346c0d6006bc0675105a40f4484e420dc01ed9143c052502ce41a282002243983528a57028c0146409229665047b098bd117c0452040d225ec6382107a121c863c47ff89b792afa25ef02913d5585bf306651c7c872043600361c0e380e1f11248c7685bf2f58482fc854820c78f809173c871c4316013257c4c1c391c3e871143600361c1b1c06dc0371038d80e380dab03630130818eebd5004d7a2fac61fc31e982dc870e436001b240dc40def038e02ad90abc8c7642a7010e918ac299345f586499f0121c790d8a06fa08f20ab6a08b35f1859d02a3c82c48a564299303e83348d3a852b23ffc607c8a1e03db2243d16fc8fff1ab101e89674e8a9a06f7a1be10d8006c2036a01c000e1c0e3e039301bf882864145049b222e80b68057643008b9e82d5022782b742df918f48beb0324a2e790c5406002c4d0b7e46bfa1b190d800d8e06f781c4423c62ada14acc0e1429d0299814de04e504e7104ad0af83caa1e548ed6209381e52093417a43ce43cdc0f32079c6081096882d9e0f26079781e41625431141af8a3cad822c0796459d30e982df211d0090c8679433d2bd350cd20cd61ab1019a00d10068a068b81ac41a3604d202748f82512f62e1b3c630b2e0793024390c78c0e2056f03cad0af43c9b1e322339d0ce88669066b033e80d100699035c034d80d600abf06432f2900922852403c821348607c9e06526882a180bf24c521e5ec2e2121e8a56463d302510a2a0a2e073501d501dbe0f7607c381f20124e064503e5233380f7885e902be102f81ef68f264bb4a2fa81c5c8e2f438c21b000d840d870387036e81b8c06f91eeb89ab852b2158481663d4e1f138fc201efc8b3a1480a28786a321ec608028a56459701664165e0f7e5480a14e0143c07b1454d1025c0af43810164c302690d800def038a838b815768ab643062108426de2fba16fc870e03892bfb85bf283207f7c4bc614ac8b7e463d3016d172c0b9702e602f6c0bdc0bde05ef81d080ec2064407fba33380fbc85e90304a38b91c5e8718436001b081b0e0d7f038001bf81c6e06f9071d815f080ccc06d1ea70f89c7e100fd7459d406a8597016641fae8401454d0ce9d28a44af20fca8a5643ccae16d14d4059c0200a31dd187e8a8f0d1693f5852b22df918f4c02445cd02e6c0c2006110309019181d1c0766064383ff9199c07e042f4815f00b380c6f438e238e91c76871e436001b081b0e06c506bf81b500e12071606cf01c600df4060c6015100b50b320fdb4200ace9d25788a9a02a48501889843cdd2ed237f41f9f16f409398bde4119e84685ea08bee8487a295918f4bfa9459f816800b4205a2073f01d780ef007d1049703fb9199c0fba42f4815f07fe40f2f422f016700802bffb03f5211d0090caf4d42bd03f1d2ed28bea071728b255f3086c0041f01c002260854e042b0aea852b2a405143c0f6a5a8c83f1d151e3fea49b59769852b22cb80b3207ea5480a14e0143c3fc97fc504014947268b42260883f041f02c5d328c15b208028b7e454d0ff410d800def071702aed156c8c17421082fe822608b9e442b0387915d486c20e03040146d381c000e120aea42ca2216c240c2df941900c175fdf0fee11bde86c0038482e79177c0c5725e1070e4388a1b001b1c06c60939a17685bf22e797a688bbe062b81b05164e86c20e150e3e439021b001b0e0def06c30387de9a429597f2090104667038f90e40878103ed01d200d800d87036e037bc1c5c0e1f03f0ae8840af830e41d9da4abd0f388bea1eeb854899d341001121c85be45bf2fce9178c3f4c42f482f3c0f0207da076781d20173c870e470fa1c450d800d8706c70366c0db806e206f7839181b5606e0039001b187eba25a20b678134509a084be04bd81729131e081a43342335d0cd2066c033c819f8090c84854238813b80922894f4dbd0b2e02cc84aed7eae07e8457dbf5482b08f0f52302bdea0fd08a8f054d02add0f388bea0a099e2588c0a327852b23e5c0e720ee61c1e21f850eb02984470fa361c0e40352b45978b1bd0a640a6a050f0b2bc7b34100516fcbd9b5f60a20b80974097604bb839681d2e081f041303b997e0c16cf1ea70d31015bc059c0487216387e1685611f6483bad08e81e380afd0c870090c8679433d233d90cd20cd60336033e81a7406710675012452432323d476b2115017d427221daf07745f8083bad168e3e375e690b2e02cc83bad7d92057c063d22a68288a3ed45f798fbd91b0e07180390018317d9419261b2c06f9021d12bc863d29f281dae8520076b2b7e9145e3ee80324a17d02ee21832121e8e3e471fa1c850e4486c0036101b141b1c06e206f781c041bf406d604d524af10ac00896023289be849b429591db49342050f0425c18ec860c438e21b002d5885f41dad0a56476b25da51c5e90974361029a81b8c4dc20802890f5f4ca10540880044102210faa1615e87395f548295978c0a446429c023391b3686d04360036380e1c0e3e038d040a072fc2bf9e3041ce57d4a8aef697937f4073b2541845968e2e4717a1b000d84070e06dd0f75c5ff2397e0802890f5f1b2105811b408db046f020780824092603ac231e97cf48b2e18582f9ec0af80a9a0a27a18707cfe86c00383038b80b188ca60c190b7e438481c3820e82caa15f6c2e22d9e3d4e1f1c2158415f615061f212f9481d6e84740afd012190cf2867a43348335819f40681068b8346c0d6006bc03a725da51c5c8e2f438c21b000d840d870387038f81b740dc606cb0f5847bae16fd021d01670947c2959167421544947229a80e9c97694717a1c610d840d8706dd037181b2c043a426116fd852b25c140b3824c54299028780ea2a1d457a68c3a475bcdfd03ad4f72831e4100516fcbe18453f815000a84041004138f88c1f348f975f130a1000f9c8b475083057851730b2e02cc8a0fc3e7415841f2e8afb03ca260342ed2871846c3836580df2043a4feb3dff056f0f8347078be0f4597016640f2cbca51e5734bc42bd0f2b857b8ebbc7078b4426895040042df22069114c04c4130ea2ebd402c2959143c224a18ed090f452b22df918f4bd9d14060f6717b783dd55c290541817d417694717238bd0d8006c2037301c381c7c072606dd037187bae3de14298814781476064954a109368200a2df96bda89af45ff82278089c264d0417a5c905cf410057acc2dfa75de218e4717a1b081bdc059c0200a4af115340ab642108a97823a078e02bf40b47024322ddd0cf28669067d0a1850c320c864b32a2d7990e42959167428a245350f6c10802950605f504a39151e1a2d130b37b08200aebbc6cdc218e5460a38b90e3086c006c3837d80e00070e071d8158043220a9a19d3a2bad0a9251420af80ade7079078103ed03b3c0e9007e142be0100516fcb0e40b678eced255e857a02bc87a842a0c24b11165a38b91c5e86c0036101c381c7c0dba06e30f5380f388bea17dd01fb92bf404740243219e50cf48cf64334833580cd80672067d01a041a2e0d1b035801af019d43d611af6a13607aa009af45cf21309153605480210055c8487229590c788c7a47ff828bc0a3c26de4324a97bc2afa06540248a2f98244e0c86430c921a8200adbdc487c1ae10d748d764334819b019bc0679066ba8ab857f319282cd3b3c8b7a011a1119e84014487a1124112c1049105f13910637a1c710e3c86c00362835fc0df40afe093992b982002243914acbcc81e542205808d408d6046b8201c101c09160483219e50cf48cf6467ba1d310cd20cd603360336c138e0672068f01a601aac06b1035c035ec1a0c0d1b0697834d81acc0cea03540343c2b5e04644463a3a6d7a04045642be04ce052028a1e0ea105be431e2a44511563cf302de216c015be0c8642b223258193605f10278825fcef2429590c788c7a45a3016980ac40ac705b7032190ca83cd90324a38f90d80071c1e298ad8d1d3c8a1e0ac2a1d4114ae3c4f04ffa15302cd042fe14ac861c02fa01478194e8e474361038bc1c7406095e29831bd17de0e9e4310077f514ae56160800890e443d021ec087c087f0403011891cb6867446752271c19ac066c0adf234bc1a6c0d0e02f8056bc0aca8b46052b215f0153429014306229a81c5e944f436101870967cf180794a94690ed5241a79270b4e02233c468200224392cc2049142de2114826b8353a0c788c7b02d301464792a121d5dc506744efc3c919e47251a49ccc16980a32157e5da504014487a295916fc857c140e8ebbc502827f64a3482a68674ea90142a4814e00a64144f4417a19280c3808560637a188018ae0b9e470f2387d27d686c206c382fbc17fe06da038081bf04d5a0560049b22ba9126e0b5b1e318a1883c84339d0cd21e080f2104014207010444fec843a4364a90606cb4425c2ea8440a76862f2317c52271c3974295918760a1f18ef08662757063c42de21698190c85f803130148832c439b828d23c9e0b7c8fff0567248782b2c31990ba0319e0cb08cd60d7d057a5e473c3b47ef3b399d520f0780e5c15420b108396c0e98078943c703c7d7618af23177c8ed0c178c057c10bd8ebbc502807825a7b8bc1d431c8b7a5434048091c5c8b5b09f9126f9df18f03173f4086f75a105be431e21888188e0c86430a05ca9a6b235590d588d5a4334819b019bc067977f709c704378ef8915de12af4958015e80af20f2b473b03f39dfccdf11489486ac46ad219b019bc067e033736678200a2cd815343be710c724fd175de281419d3a38b92e108549036002fe8105e8df60380021589f2c2f184e2c0f3f45ffbb598aa53a6c852b2eced165c154b58660271c74e43bcc4957214780af80a9a0a34a40a91c3c8e1f43610361c0e0206fc039001581dbfc243d777015415dd0a23b811de057c054d0c39120548e1e470fa9a4c0d840d870380836ac0df8093642b026fa84eb8ecfd2054870e470f2387d255c86c003610361c0db806e2038081b800df8072002b0010050af80a9a0a1105c8917feed0214ac95415dbe214380af80a9a187222f182054870e470f2387d0e2086c003610361c0d8a0dd7072301c040df8072006eb0158013ac3b7f43250187813de897a0a4821345088c2c93255d0c7a4324a6434a0a4ecc50af80a9a1872240a9179e070e470f2387d0d8006c206c38365c0dc40dd70717039180e0206e0037e01c800ac012ae4487a50884b84af1a460b2187809440bff027c2269c09800450135d102a45e781c391c3c8e1f4388a4fad2e449708036001b081b0e0d8e045d017d01bde0d9a0380839380df80720036333fb833cabca067b4ea887874269dc2c415f186cc16f94d7818f24b44d826138e312875f10e7a07f383c592a5607f64b110522c754a93e6080084015d8322f18205487115d7ca363812f406c61d8ca552873f412b00aa12552d138e086f0a4821118088a12ae4a740130148b4ec45255e9621456f021bc0af409c707e73ab79d86221bc2ca62f1804e384d1872d81d300f12878e078fabc8dd4a4100516fcbaf142be01538153628140417a152475de055e421002e7975ee295a5d4aea9a0e1c8e1f438821b001b0e06c575573aed02be3a9386f7a4fc8902c15f075ae8a56463d21c391c3e871043600361c0d8a06dc06eb8379c1c5c072006eb029dd182e860c5d4d2197829febd5e75928de746f5a1b000d8a0e3e038c967f82002243908d40ec7076721219138ee64208028b7e5147a361c0dd40dda037c8389c156c854905cf244c10858144f45fd018784bf0178a2a0c2ada14ac8bc608152df140e1c8e1f4388213450d800d870362825e81bae0de7039003758753429de2cb4bef610dee7420fc8857a74ef0e6b07550522810de09c7695f086f04e384ce826a2ee3852b231e909f089ea430f076d44eb485eda814295918f4a178055da305d0c188def437c21be52a0c06c003610361c0e1c0e3e06dd01bb01c1c071606f5040a014eeaf03032f013e10c928ca6148f84c1873f83af80f188ff642cd3a6b83a203b1c725c1ffa1ccc07854437b9d284e3b1288437ba2b852b219800a6839061cfc8e84c3b68096a1d0b03ffc744c3a0303fe03a180ec4077c03e203ea80fe40fef07fdae908745a0fff055da37bd0df086c0036101c241c1c0f1b5d15a3ffc138e057a1cc801f99090a8a8f74630fff1d170e8957456857a03f322a3c156e8def437c2271c0d8006c21cc801c241c1c04855c33811e470c8e6a21ffe0aef078da271d87341201c30c18f116f690dd16f5086f74470fff1d100f1b9d0e2e875181e0604030302f3cf12c3ffc78dc3ffc1e369010471f21b001bde4a4674060fff02cd0ffb85bf2993d18760e3e439021b001b0e0dd7038e01ba81c3e04f644eb231680c7485e8173d1010471f21c810d800d8706f78387c2054057c242d059a1d9d040145bf2219812d439c94808238f91c7e87204390a1b000d840d8703628375c1bde0dde038081c280dd40e1f06fd040a873a68a8f02a482ab80ac00b9e4417a215c10ac386104eb013d9161c0b2a42ef0aeb82be0ab683c2a271d2784bc601a9c86a84334819b01aac06b660690c7a47ff81ff01d0c076203be01f101f5407f207f783c6d0a1809c71c8e8e5e50c3c0c3b07fda1668725c8aef02bd01f9972a4079a5cc80121508f239a8432d032d8730a39a213d50c7a42db01925199e8e3e4360072885bf231e90cb238644384a1c291c2e86c00361036381bde06e9070f0377c156c89d645cf22eec507c19e519ee867c4d34219a419b60cde06ab0343c1ade244a69af090f46eba37690d800d87036a01c000e1206d802bb2e1912f0c412e121e8c7a47ff8e4e04c9e0ffb42cd0e4b915de057902bd01f990f34b952027c2375d0dd88dda46eda1b000d840d8706c701b500db20dbb037301be00db00708055b25e1870ce0bc6049b219254e2c065a1bdc07a2820021005121c897a0210069a03bd4082f4242a1219109c081a420c811c07282aeab447b1e4284872cc39129c04a804a78118551408ce7433486848200a38f90d800dd7027c213d90840082f442b810b1c96c1669873416d81c7c8e3f439021b000d840d87038301ca01bbc070a03750e19c70c809d655608ccf8200a3ffc151e054902ac01f99105e857a0427058690b340ffb5327a30ec1c7c872043600361c1bae071c0375013d970aa18ea16fc8c7a47ff835fd0d828d86436221b190d8006c206c381b141b1c0dd706f781c181bbc07010385036ac0df8072006eb01c442020264f03fe03a180ec4077c03e203ea80fe40fef07fda12d01436059a1c648e1900c928c9f1c33a13e109ec8a8f04bd027590fcc8b9e462f8283d130c04c903d123c6d09c4057a1795094304894267a18f48fff023c8e23471648c27030f01925196c06590593a2c3815748bc6031a23c6d1ad48d6f4334833780cd0067c099e04858487a2df918f48fff027b2275909f208ff049b2e25870ce0b1b5c3aa2add1574864942d50353915de0bc6032a01f990cd216850633a2e791ace0bae0c510fff054781f990af4250c179183c6d4894133c6a05090f47ff82198090a8679467b219f10cd2066c066f033e81aac06b80354035bc70d604f644eb223fc126cb875454781f990af4943e18f4b867058da1925168c05aa032d02ded0ac00aef28290fff0613818d148943c6e18f48c9f03280b1b863d232d80cb22cae18be98fa0c3c05a916370b0e16550fff1f7d0b67164f040146dd03718135c89ab442304c2862d09d68463a944ca9ec1b511b5686d643600361c1b1c0e2e070f9e998342a1a191a1ca95f0334833580cd8134d46a301aa00a30051902d4059942de43e5c0eb007e007dd0dfb01f6c8a565bf801f85199c38264330819880a580a5a14c5015e975b42959143c0a1f07b32b7e83d4429596ffeb59b450f0287c165e0f6643d422df90af43810164c22f185d728e3f439021b081b0e0e26070fabfb85ff825e8bb541001121c868546872a57c0cd2066c09a6a19a019f40cea028c0124508c888c742290111440d4dfd1165c0b2f1637a38f90e4086c006c381c701c3e2984215f057a0b2d0ba945df255360c600cc602bd058d1873429590ac20af71bd4219800a680a6e053b03338202087e1471f238fd0e408722436001b081b0e0d8e06d7038b80db406de06e7036180dac0f2a4200a243d17d437cb45e305489bd64d9fc1f6eb7af079f22ffc6f7a548a4afe986269aca6b41a92835590c6886690342b52a8487a58d06a4a07a84c1022df9117405b40270212c54d5a0bbb047f899a94c9882f8200a243d09b02680444f011386f2a24da14acb67e4318033186dc637704517814d81e548bea051b828ec0a3c07a85bc9a38f90d800e2e0c868c168417a9a2d356c243d0c788c7a47ff819252d40865402ff038b90d8006d4038001c98126c8b6b065faddc81e7cb7735225217901aac86ac52e9219a40cd80d5f06bb81ae817cc0c8645a7952d8b1a2741845d09a052db43ca917d436861ba5a2f186d10367f1b44a38b91c5e86c00361035fc0db20dbe037301c380e4c0dc6037f0dd4c2c6827161b0e03cf90f508bff0e7025c90b724295916fc85381b77a2ffc4cf204e045dd96e48200a243d14aca8141165a38b91c5e86c0036101b641b760dbe037301c381c7c072606d7836e81b8c06fe175cadb990a7036ef426c02ffc4cf204e044c30dc0c4894367f026823edd5d5886854687a63c40cd20cdb067d01ae01adc371a049b222782f0c89af442384c28200a243916fc8c7a4253012450a30134d5b85019254b6c8b6b042f81408197e85e11335063c4325016a4190cb499432b0309c31941005121e8d5646aba19a419ac0ce7034283398099c897a04d7a221c113c044e0230a24d9105e84a6042704568200a243d134e09ae444f01138126c882f445ba6ad8b1a0d870501e645e121c890f452b228fc0a620532053383ca917d436861b5688b2d1c5c8e2f436001b081b7c0e3e06d7836e81b8c0dee037f0391c6d7609a704d722278126c84a61b1fa1a15269a8669067d035580922a44a028c0d9fcc30c295918f48bff0294099350c92889e128b29a7032c40ca744d7a2a590c3c130a14ac8c7a45e30d9fc1f6eb6881b44a38b91c5e86c00361036f81b5e0dba06e301bf81c8e369244d3a2ffc0a50264d4324a22782f0ca51642c52f1c8487a295918f489ae49b822278089c09364c0f04c29b408b7e85bf2da0c71f42df90da8a81d4360038b8182c8bba2dc905983f9f07e1531483ca917d426161b2a21a151a1e8669066d819a019f40cf71b330d9b86cceb1be1c7c872043600361c1c5c0e1f14c2218e8597aee7852b214c814d40a1e050f83d990f5096cf42cc82cbc1f6eaf8414c208b2d1c5c86c0071f0b4b575cc29596c6a8e2e4717a1b000d840d7f037301c381c7c0726037f0d8dd0a700532053502878143e0f6643d42d5e5af6c29590a4c0a4f07b323cf9134e0987095093709b160d8c03d442959431c8c165b14a1478c86c38f858de8b2f1a76b61c852b228dc6c408bc614c2213451c3e972244bd0361c17fe177926e122cb471721b001c7cb99613ae16cf12d10d8240fc2a6d607952295917d435d207b32d8216bf40bff0292829dd182c8a3b028f2f6192253525852b23cf96be28bc6122508b2d0fc28e2e530b01b006bda8531051d8147931ec295914ce05361af183cf96be28bc61165a9859af6c16f909a284d0425f26408717238bd0d8006c206df036e8134e137044d72113826142ffc182c8e2e4717a1b000d840d7f036a01b980e000e3e06e305c48135e897a0e5c0b9943f0c100114acac9845e309128503a28141165ad2ed0fc28e2e4717a9b584c2c06c00361036ec0dcc0700071f01c980da40daf06dd037b80dfc0e471637abb950cf2866903340d5881e7c8bff1ad32299c0a6c171204d7a25e8099c84c617dc881a852b2d6890a62172f57bb090f452b229dd14760936445d099a0270429590a70053205350d4f46ac209c71a620d559503a2814122501f85143e0a1e03d423d992d9e35645165a38b91c5e86c0036101b980e1c0e3e0393037180dfc2ea3479522fa86ac684004200a243d17fe2679027022618099c897a04bd826bd113c044e049b220bd094c084e042f820694b6c864a270135191f6d0f3e42902ce385e30271daab424391ad48d6f4334833780cd00cfa033e0d4b4242c100114ac85be5aa181f856a4a07a8428703d994cb804d142682d2c9098c098e06b5217290cd2097e27450a56450f828780f508f664b67ac988487229591aac86ac46ad296880cd2066c066f01ea10cf2067e033701438090a8f66447b0a234248c15e5574416f909a284d045d509c05a59416f90c7896b612d10319d0c688c2f030b01729176e06210b4b8c8682bd0bc8c5df22f345a7b8bcb10ea416f90c3004740633212190c480625033ca19e93cb88669066b017441a740d3f0bab8585833c9df9831e215e85e462ef90b428d3dc16f48b7b54340319d195643a208008d4f4354248ec2bf40cd603360bd1419dc0cf65df706600663014b014b40a5e08f12581c5de628b403f0a4dd80d708fb743d42b1c1166e0c3b0334838f94bfc86c005e3107f9a5904d082df218f14d6806344633a311c0c4405ca430a032190d7086ba46bb219a40cd80cde033c8335d77442bbc697eaf2302be01dc98244d2f11dce8afb0ee5165a6091165a1752b03386ab21ab10cd2066c06a7019f80d74941e0b7c863457568c678200216f90a780a7a053d814f814fc05c9073701d580ee207ba07cf03e7c0fa40fa603eb03eb8080a080f02e101715a4bc2f9c2a02182214acb43103eca333868d291e2435c235d90cd20cde033c833f8090c8485446f8d21915de447e121c8a5647cb217a468de049144a7023d80f64859c050f03168516a303b063b21c71672006c003e6235fc0e1c0712182bb0bf98b1811c41f368f4e459d0d185864443781f2cb45442f48117868b807cc5a300f27918c8f0e852b227382ed2a4bf689305a602bd02ded2b5c2ea506a7212192e6a121614ac8f9642f48d0dc1f36b44003e62d108215c24bf1165a38b90d80070e038902a680b38305715770a5644e7b3a485a3b43e84e7b19287ff815e821748b7b42f92353d19ac1ac21674343303e6215e88c6c2a3c6196ce9e14ac863006630ce8c1f3690ae19d722f1821bc0f96481522f3c1e1c870e470f2387d0e2286c003610361c1b1c06e206f7838b81b3407010727036ac0dc006fc039001b182020090e4487a295915bc33e812efa19a419f404914253024d9166c0a9a19fda28f867f807cc42bd056b85d4a44e24b8e3c9e08028a56463d29709321a06494eb9a50510ac0856905f502add24e60856045da14a04dc09ff2462f2006849b8243d14ac8c7a481521c391c3c8e1f436001b081b0e0e460380839381b5606fc0390024d92020058e054d016d06780b3c5432501468321a064942bb214a44dc088ba031001e794ddc319e18f4b3bc07a7280354d744bf60f9885600575211459c8418f108e205180243219e519ec867c4334819b019bc06b8034a835bc4054321a1f2c857c08c6a15e80f988a8f0a8302cd8934c40414cfc9d166368295a62c6332f19b0a12981f2cb37b02be0ce686314ce62178c1fcf1e1d090f452b2a074126cb38e19c80cde914763c9e0af42ef9118f090e44a7012a40954048558ca819e919ec867c466b019b019bc0692034a835bc0a60b379031a2186051b422a90074cc643e6424391ffe094e0254812a808a8048558ca819e50cf48cf64334833580cd806b10349034fc0d2a0bf70298277f50c620585423a0a36848721245661c8cfa467da33f90cd20cd6066f0339c0cf20d2706a701ab81ad40ce60352835d8090ab34545e30c6d466140f9642be014c163140a2f6683063c431a2319d0c2a53f21ffe31b5199aa2f181f2c85e642be0c69008ac08c742bd0ccc83e6418d118ce8c464de731a4022b0cc647cb42439663c0491467d233ed0cd20cd6069f035380d42332149280489d0c442c7e160c8b77430aa631847b8819916be0679486c05908487218f10b1c32f859850cc390a48094f04ab01215632a48f6121c8491467d2778467dc24390a4205220248a489c19f48cfb467f219a419ac0cde033c834f81a9c06a506bb012154de62c1a121c8a9a140a0a07465e20491595e8cfa8487a1298126cb2c41165a38b91c5e8719436001b080d8a0e3e0393036bc1bd632db433d233d919ac066c0338833a995942959090c8485446f811d011ec0f4e43d921438659e32cb444f0f27852b231e9271c8b573b6b0a564252aca7514ce05fe05b38317865fc295914ec1010471f21b001b5c32ba4334819c019cecaca19f432b146a7a1aa519ac0cdb0338833ac111e11866550046144438cab14a9e19ea090ca846046f856ac5bbc19d119d4a98a466b019b00d240cf602432a11808e83195146d0a56594ba29d8202084a5592d0e3e8200a2df918f4a2cb57ab038b91c5e86c0036101c481c7c06fe0324a94590a900b9e4417a2fe818be09960bc50e9614078ecf8200224390b7cb2594fe7a2f1c0bc81e5c425c810102a4e86854343234391a1eaf864334833580cd80cdb02bd033e80d020d3a035c01a481a5e06a8067b815182432048654230c58c632a04740248a97bc146c4d360d8036ba121c87800afd079f43c7031b5054d0a074643832280248ac8d50cf2867a467b2ba950cd20cd60336015e81a740671067504864647a845407a3a2ffd900c10010b7c84614447a20d80834253a4abb1e31848721219090a95f25423011d0129e066849bb22ddd0cd205a403488a368200233e90cfc86690336019e40d040cd702432121511ce04742ab7090e42df218f10910047202d28bd19090c8b77433ca19e919ec8b664657819a419ac066c063d834e81acc0695090c814c162c6851802ea0c3682a41ddd8487a19a019f40681069d01ae062d030484af924864452a12af433d233d919ac066c0338834fc0d2a31bb060ba38b91c5e86c0036101c001c7c0e4718f0224dc126c85b4045d05768200224390c78849152f7814c1145e31d105bba12a82484846143260223d106c2c1a0800863c463d22d180b480c86432a0192517ce0ca746138c70108a4081a529d27b7c0a8a78c60800846158b602069106c94ea20208e3e4360038b82a448bea0f3905795ed531a6429a029b80a720a76080825bb80e40872246c3836381b0c06d60939af7992588c3091a6c243909228cfa467da19a419ac0679034101a140cf004864242a11f908e809872a6f05a4030a844105bbca0514384243919f40d17068f0124509d008f626710a564270814e814cc04e504e7025a83b68312862e305be431e219a119ae866e4334819b019bc0d6a035d03568489406344633a30b80c2a9abe61f4076a07970c5903c1430b82e5411e8248404854903262f8673a33a90cd2066c2be90f2762bf047202d2812194a6e2c1e10de313342b08c50862a68cc603e503fb81fec07fe18948581c3f743cbc0f3885be456f01e6062908f8f02e08171062521e5c1fb53145459b03c99874c1e590f20a80e4e8304004487211a81d4c0eba075f03b1c1d9c84865894833180cf28eb64334835597db4c4bd1d9c8759466330eb8795a15e82c3e2ea50b2d2f8a94378790859b31168200224390812040a043d810f81cfe07440747a396d198c086f0230a339d19d486690336035597dc4c4441e4ec41e0af208ab127988c78200216f909720edb03b4221bc2a4eaf1842bd0c3a4773cc3f01d9c0ff603ff01f241e3e8f4744378a1bc61d21fa22e68c122198c30f843c2a21bd2784c3cd0e98886f18748c3ac3accc3a41e56857a1875a21bc0f18078e1791a17b82bd03a6d87342a3c15343046156d165a1752b035852b22cb8619a30da186d8c3750a74c36661a294036171059a0f95059a1fdd30d002cd01f281fdc30d30a34879c852b227383ce451a4957416680f940fee6171059a1d9f059a0e910a56525fa29bd82042959143e0c3b1480a31dd14d6bcba14ac89cf12589273985d84018ae9842bd1876bcba1576855e454f9212984422a6861188a8f02a40c2b9615e308042cc8eb782cc873c8200a243d14ac8b7e5165a931527e88e2e4717a1c610a640a6a050f0287c0d8006c206c3836ec0dcc070e0389036e81b8c0d9605cf2130817f4107542160265d087496fd1334a110935442959607c8ab64537a4bf852b250151bde86f9525fa1b001b0e0a6660850a564533029ac14de09ce08660c1d95f08c0f21ccc24f00f0b040145bf24bb1607c854802aa020bd173c842c05fd0315cad34100516fc8c7a5164ac16045a411e4055b21520105e8b9e442b010b017f40aeb42f1215a018d6062926ab0a8f2b55040145bf22a68156c8548089822e7908580bfa20eb2f8817c30bf00606c866c606909ce1e5f111f1752af8a86f7a1be50d800d87038712b38547b03e86f7a4fc893e42a6860762ada0b321e5a1bde93f2256f224811a12318854d8aeb833f10fd850daf8a850d2eb38487a2df918f4b01a428a81458145c0edf07bb03e3c0f9007bc457d8be941efc8a8f054d02cd8156c8def437ca1b001b0e070e038c12f1857b82df918f4b00a4308018440fc0b00b438c2361c1c762f8a450d814240c703ffa2ed23cde08028b7e57fb212e812ee0778077f03b995ff8af8f0775a2cd8151e0a9a5fd50464444383b5917d404d64ba297698200a2df95fc68a7f02a001f441f5e0f9757f3abe3c0f9c8b36055b237bd5e641be608c888870d7b22fa83ca4243d18f4afd357df22cfc0b440fea17ce2be2914362f8f0284814301fdc87ea459d28bf87dd08b2d1c5c8e2f436001b080ddc0e3e03760bf1c0e722fbc5f8504014487a236811b6046e5f6b078842862ea386b52440035b4beec3b68be2a5f4e1e3a5f4c9316166c50120830130a1a1c06b65d67244a3f9f0a56463d2be290a120a1b050b814281d9e8e9f43a8a9adc0c928a4e062b050682862f8a8284af8a97c78231d08a2be862bd8bdaa5f2c2f9207bda4e9c79dc2ce9480c1191110e2f9845f50f2f830624eec56dc1191110e0f2645f518cb85ff826fd2c40305e19ce8ceb43348336c0d525cfa2b5c55360d805b721aac96580d59068548800d0e863d21c391c3c8e1f436001b081b0e0e46072701c8157242be9199c15f9193c31e9166e423a0a5c160703f5214b814bc11e2545a01ae10cd20b37033c869ad45442ded16f485b05ec10cd74808a52f823a2f4e83c021da1198c789221a898f60b62489e0b7c8b8e03c623dad0f429e7d027129408cbb040193688401863d21c391c3e86c006c3838b80e4010430c190486433ca33d90cd2066c035c01aa023c45cfa5e7c781e19f48cfe4334833781a9c0d7608f10b7a8487219e50cf48669066b033e81a740d3f0248a2bfd29b42ded2e0aa2de0d800d87071f01c6136fc38e925a813e216f4a8ba0cf306854687219a40cd80cfa035c01aa1287c19a119ae86690336035380cfc06ba4a1f0a56451f12a3852b228e8968c1001121c868546872343d0cd2066c066d833e80d500cf7127c8bc1d5e1084864235112b97830b7a85bda93e4198c0ece2c3f061e17dd05be4633a31992e7805d0186f05a905f3950c8ba905d1040d4339d19d68669066d833e80d70a10a0a580a5a02970297823c49376035c235d90cd20cde033c833f8090aae6f090d050a047d8485847704a5848721191118e95291764212a409228cfa467da19a419ac0d4e035282ded0b788b2f16cd090e4673a33ad53148669066d833e80d52049144ab05bc8200224390a6093760693a1a550cd2066c067d033d80922894e0229024190832206a14acaea344e70f2a823224874088a55c60b7ca44a0aaf2a08918ce84d045d5263f8c8b8f2a8200291284cb804d14268220dcad1c19e5220033da0c78ae6a03f0a58d0198c17051736a19a419de0cfa06ab01ae048941fcf1743219e919ec867c466b019b019bc0d46034a81aa01ade0b7b52878319d4dfe18d20800848542432b9bc5cfa081a441b8b9d94cb8557a0800890e423d010a4092284d0449d939482002243908040837023f25579095095360800ae64121d25fe4b7da64e1225429590c602e6207b3228780b1cb1be40cc201d092304004487229590c788c7a42c70b1c10a640a6a050f81ea15b962dfa452d014600a320f2a5715a19a40cd00cfa035c035ec2cca04914643223d80ca8064942fa0b8ed0d50866c067b03438120c88e6027704d9840d416f116f48b460597016641f6e861c0653a391d0d840e2f071d0182518de8bef031006588200216f90cf20685068d035385930ae1a0483211f011ec1380040d225ec099c95883bef05d009e50400431e231e908e808e60277027681f6e84ce459b813181034866a466ba5c1527008cd60336012081a3e06ba04ffa32190c40065402d9019250b78861c02fa02d1858a431be0800a98e49a684dd85bca8669033c834681a4e2dd242982239823c4881a435ca131819ac04ce4b182347c13b6910e08008d1e035c047884dbc8530434a21a5519ac066c068d833d85ba488e6024102069098c04ce44ed84fe82002241908f8081a44bd8133909f8277e121c863c452b814b00a440521029003cf95a922db30248a11c45b6c04864b7da33d90cd2066c035c01aa02094321a165c059916cd0fb78200216f919f48cfb433f219a419ac066c033c81a141a340d1f066b81a305930957d0f28a77dd0bb205d804bd8206908f8090644ed850082002243d18f489370238824d95b062d6d4387238790d8006c20723039382b342d314324a1ae10c94293f033484e005ae23eda0800863c463d238b91c5e86c0036101c981c8e159a0324a1928527e0c8649c003ed90d708669033c833fc120c96bf2dbf05be45bf218f118f4ad4e4334835580d700c86432502d3c0c92862a05ff02da80c128cbf42f801c990d80071c0637a309c173c8c9e45d7035e90b94866c025f01a384f342df90cf2090644fd848a0b1841001121c8daa46d5a1b081b0e0e4e070f8b3fc092284711698a1ae10d7486690336019e41a340d27066b81a30120c9594423e2192831e231e9190c864a53190aef04872b3d114ae052c0291014840a400f3e545da38b91c5e86c0036101c380e4c0e47167f8124508e22ae707dba16643c7015fa091385b3c090c8b77433ca19e919ec8b664334833580cd8057803408345c1a7406b8068d834bc1a7e0695057faa0d85bf233e90cfc8669033601a141a34068c164c255f42450794616fcace3079f2a2ed1c5c8e2f436001b080e1c071203930391c55ce0fb742cc85b3c57f6b262121c863c44c38b215596e2cba42dc016e859a804ce4342a4d350cd20518028cac7b8200216f9097c097b0f28a1760175e2cc0428c0146409dc04ec0f042910d0cd20d1f433c83358120c866a2dbf040049bb014c110348d27423e19bb945a0a21d0a309b7a0b320474145a012194dbc8679428c019a543dc2f1853088c6e0387238790d8006c2072303938593086854b67a19a40b3206b807dba478855ce295f14c723ca90a300519592705be4268a1341432c84be52bb063c463d21a151a1c8669033601ae02cca06a80643216f10ca80b4609ce06498487218f10a40098714c7213410a3005190342a19a419f406880345034780d70049142690321911ec04da46550501828602959138e2b62451f814c414ce2bca14c20b1810da892f4436002cdc1c5c2b541f6f2c1a1628237a91bd68d870362838ec0e3210af459b8ad4c7dbc2cdc16ac10af4653a540071d42df9173c8bae16172aac41f6e8b370857a1c711c7486c0036101c480e4c0e470200216f958660f3e54e32339d19d486690336019a01aac0d0e02e52b0c93f54a4f07954a71919d4866c06872bfa961583edd166ea4060b3215fa0f3e8a9d92cfe8a5a071725c1416f68b7a4360016900b4a16654389019a457f497fa15de2b524717238bd0e308719438d21b000d840d870362836381afe06c806df01b980da40daf06e3037b80dfc0d96071d837ac0da010af459702cdc1f6e9e7d15f90f2a85cf216f9175c0c5705fd015443ca285e242e912a08200a243d57a4291702bd03ed917d42bdd04d3826ad135c897a044f01138099c89364417a26182730095f02a904328487a295918f48a4f0294024d90c928b57134e06615152c77da579a89a744dd041092db2233a517c2333546a1fe08387238791c3e86c003610361c0dc40de7071701c701c8c0de60380839381b5606e0037e0ae2115de2ba50487a31e9454c860c460ba19780c928be70328815800c708c5a02c90164415d48bff04af852a85e302f38121e8a5642bd03ed9571e8685433481a200d140f2a426902fa84b8e1e25449b22fbc17fe0526079f294507b34134512f40f2a45f5078951356a93d134f2b7145e30ae081f6e85990afd2ad0859b8a60c1ecc8f2a549e03cf9130e04d04342a34390cd2066c099f233a8114c0454148a84648baa03edd18f4aab102cc857e80c188c17488f819780c928b7b45f382d1c7db44cbc857cad450da88dab43600361c1c5c0e1f14c204bd1166e0fb7425a0143010de2b521558967f8577967f955ca2f18179c29844387238791c3e87104388a1b000d840d870362836381b2e06dc03710375c1bce071c072301b781b9c0dde0380839380dc006fc06eb01b1812d4086f157183edd166e0a5642860aca414ee8a2f537704014487a295918f485360b7a0ab9c562aa97c461d826990c72862a062d0192513ac05f4135ba27ad4d3ca5a60f50aaf6430283038121e8c7a457b8a62c1f6c85600324a19280c38269e031ca24d918b404a604ad825681ecc93800577286590aa40d0e44cd019b009c00cea14310f3e87952100518f4a98b0324a1870527e05f4134f0789517fe09a704d724d949b7c56b8c50c31e90af40fb6549fa98c852b216f90b32050c0afd079f409a284d044bd026185580853615682ab380f5084ea12d1012f82d8e172a223e11c616f5090f463d22bbc0af40fb654c5819254bac25ca12df224d913ac84ac062d0a0f852b229dd145e29bc03d42a6614cdc2ffc26f4a7381f6e896a152d221bc0a182aab4577816642bf42a76452d02ded168ea71608028c7a55358aa092cfe8e2e4717a1c610e3286c003610361c0d8a06e8039301b480dd80e47071d837ac0af40fb6554404aa85316064952e5030e80c708c5a062b827584b6289eb44238478852b22df918f48536051d0408d48ec10010b3215fa153b2296816f68b7a4b8285ce10cd2253b129a081a831e2a9b016f68b7a42d205ce1248406690913a349c880c14b0b02431e90e1c95d3436002cb81c5c060c460ba57e854b8111f05bda2d1c0bfc10431f6d057a11658fb6863d21ea1142c29e14597011d010de25a20f3e8a2d02bf40486433ca19e919ec8669066b019b00cd00cfa034081a200d140d17069d01ae01a360d2f069f833a80d2a0aff07952a8b8545a870e4360038b81c6c071c0306217d00c928c3f4b830aef49e3040144872243d14acaa041502a38bd0e3286c20362837181bdc06fe06f5829dd452a24f447db22fa8541a8518028c812452cca04a605bba24d9168c04a10a86226bd084a2a5a121c85304abe897bc3c62849144bd81694914c40a079541001121e8a5642df231e9145e05360298255f40b949e3144bd83ca909a4081a4814228ec0a3c098f071721c65126c8649426821b000d8a062a05b502ebc1b7606e8037701c981bd6290e197f29df54ed22a68857a38ed1b0e07180b3fa2bbc10de0599023a057e8223e0b7b45bd212190b4805a509031665859b8425c265e10af438e21b000e4ca71216ce192650c40af71f6d0b7e463d23ca9173c8c5714a4a17d0208e1826146e3caa178c134645e70a6110a18070e470f2387d0e2086c003610361c0d8a0d97036e01b881bae0de7038e039180dbc0dde0727036ac0dc0072006eb0a6680f50a99814cda13894c84a5214c84a4a4134ea5f209d4298f079f2a5f40a403d9a08028420041f09af879f2a4c479544d3426ec865a0c92862a4dc10ce74675a19a419b606b8034b134788828b7e852b231e9149c0c5a0324a187031cc316937f4243d14ac8c7a461d818e50c540c5a0324a27584d740a3a135ba27ad14ee84a0047785bd008a01339098308ef04bd024d9105e84d14a4821298109c06854334a9158291014854acc19b9131c0cde06ad05ca848721a151a1c86690336033e80d480cea035401245118e8464424f0a4550b7888a716cd26e00c93040049bb04d3409a284d044bda34382ff0972c5cf4261c268416a40c387f422f00295a121e8a56463d2a4c50a620528052781925126c861c02fa12a38487a295918f48a77451d81478126c959a0c930a56463d230ec52440a77548ea28e8a37c243d14ac85312a89148904778b1b8487a295918f48a77428e028e8b5e49700200c7f9440d41001121c8668067d229c831e22ded2ce22dea14ac8c7a4315017f00cbc0bfe053ba3cf9146e04e2128a013a84dfc3d9a08bc28bf4487a31e912d409c704378a34916760b3f02d1039ec1d740eee07bf83e7c0fe00f2f47dd2a3a01f8e8bea0bb4a2a3c4df038be51c886c009b20a31c60bc38b80e380c17463b22fbc51ba286251ab0ce7433481a200d1404d2062d03da94a280bff0f410401441f16e5906b2a3250d80070e082421c650d8a0db706f591d886db0379c8ec42df90e12070e05cf21778177c4bc20abc85494ff50f1751790bea022618cb83c320d685ff8c178334966a8998a940c1a9ca6da0d5128a914ad052c052d0478926ec06b846bb219a419bc0679067f16af862d050584e7a4418487a31e9167e05a107aba30ed29342959139c8d6e0c789df40230a2ddd0ce88ceb466b0336c1a8c069612c805a88200223ad10348cee423d2543896a89eb84c381481443c1001090c96e0090b090e433c8349cb73c100150f68669033b019e40d0a0d270243213390a6084ee041b88eb8487233e81a2e0d1e0248a23d8267084e84b6789ae109d8133a24e6a08250d686a9466d833ad4314a1940af413544a1f0b7b45bd21698921433e90cd20ce702bd13a79423219e50cf48669066b034e80d700d06069f81af0509e1757058321611150e0544023a025fcf18c24390c788b5e05af832190922921a423902b182c342439090c8485423911278354a50f8afd1e98859d0295918f4857c055b237bd0df086f9437d21b000d840d870362838f81c1c0716038c01c78504e8a6f04e7031dd0c38064945f71e27863d21831182e9530208b057a502506ac035b2810940a0a07450048cce0da88dab436b21b001b0e0d8e07170387c0e4459fe1b0c9608222116850b208912831a47f3d178e05e43cb90d864b04167a86cda36790d800d8706bfa0c087ff813654fe226da1b3686d04360036381afe0e3e038d040412ccc10051576929042a71002859b13f48200a2df914fe05400ab90a470bf5096a13f6291290af459063f9e27c84f7704d14268225f91a1c9f751ad48d6e46b7a19a419b60cde03340343c0cf897f214ac85be431a2319d184e0baa06178188009a29a6803b629970090c8485476d2237c08f2050e0d3509ee85ff89c153da410010b7c857a11c185a142cb414d7440d218d1088c0baa0a77053d0463c16f93fa825660268215e82d0a16414acf277d445b077d50dcc8dce46e7a1b000d840d8e0717037dc1c0c13a142b002aac575c1dd1138e096a13ad29d804eea276d076b22fa84e440ed742df25209086804360334219a919ae866e4334833580cd80cde03380339c1a9c0d6a0673034580cfc0689035d0356818ce84d202e52176827c88bb7045f89b6845b077d50dcc8dce436001b081b360daa3b65244a46ad233780cdc520a0b7c863c46ab01ae1357c52090c788668466ba19a40cd80d270351035381ad406ba031a29d7c633c9d6052b41850185c0c8652c2832ac5bbc29594eae89ce1dad0ed645f509c881dae84e213a2825a814aca74145e3091290c188e2f43610371813568a3712d1076c852b229b8202097831357040042df218f13f5427240fea0959809a284d04262813100b948d5646ad219a419bc0cff0359035a80cdc0634440d225ec106e041a061ba1930192e093f4ba50400538985be852b22ffc4e0a0c164717238bd0d8006c203730371809bc85311357040042df29c354afe04d1426822ea812fc04c43c1505be4fea0959809a084c502e5235594b449c0214ac853408082548026f435590cd27a32192e96160802850542832217c266416d0575416a43e741b080dfc2b5e121c84864af9253c8487218f1190c8c97130f0b77831e235a90d6ca6ac5353219a40cd80a47052301a900d7006a805b309aec643417f8b1348aa863d414c126ec0d27434aa19a40cd80cfa067b16af86f5a96910d8a0bce038ca2cb821004c182df218f116fe06210643280350d7086ba46bb219a40cd80cde033c8335cafec243d14ac853102930329d16ae24da0c2c9ac2169e2dde14ac8be74c2f05204d2f0a56451d030e827b435bd4d628cde0cf9206640530c2f0643218842e5423f8829c1ad94d4c866c04b3927085ff822d8b7bc24391ad486b64334819b019f4069508611096852b24e38a384100511360b570252a1090a86414c126ec0695495121d48200a243d1c3e871146c3836381b5606c64d0704014487a1c810e448d8706c7036180dac082f445b8936859305768808299ed0e4289a7436286e1852b229b8bc2c1005121e8b7e463d222e808b809364417a2278135e842505cf22b694a2c0ae7090e0649845b1d838200a243d14ac8c7a451d81478126c864952db22dac4b96085f2c4b063c4342a343d0cd20cdb035c035b80c688c67462301890190c86143d290a5652fd0c7a8487a295918f48a4f0294024d90da886d64360036381c5c07220a7f8c16826285ca85db85ca84cb0a0f8487a31e90da80e3e131ba96c849b431e91c7c07260324a3158f51453bc6a7424394c5618f2121c8cfa03408255c248c2d7816be43920da8a593436002f3918d4309c31a4243d14ac8531028e032fd16d624da09502d9a08008668034502069098826da3fa8959a14745dae0dc48dc6436001b080e1c0e2f082322fe860b417f82bb42fa808980ada46fda1bf91bfe86c00361036380da80dbe036701b942de897d217d65dae0cf20685026829544268c1994198e192614ac8a77427b228184eb4295908980a3704d725e7846742439129e04a904ab0962c5bbc1001121c863c44a7812451276047005bba2069195e08fa16cd06790342835a84bb084864268a277831a419d80cf254ce16fc8c7a45f3951e842b0aeb8487235590d58866903360349c0cfc425a16d64bee17ce0c3a05ab8ca785f502278135c9e2545ff89a78c869e2583150638821e2206c43bc2df9173c9e254387264350d800c3a06eb89eb863d21b641c7c04b145b586498b8404119182c870e4c86a1b0018740dd709ed0b7e463d22e793c4a950b1c3f0de74360176c86ab21ab11ab486690336033780cf2067e033716af88242305d0e1c906903600366d199c36ad1b0e0e1f208d064e0a61090e424325abc2be45cda121c863c45b7816940b48139b0923090e431e232190b508656049f05308487218f10d0a868646872343d0cd20cd603360336c0d700d46034a81aa01adc06344633a1850190c8cab032b02ddd0a60893e0b511e5d0b95090e431e21a151a1c8d0f4f4a219a40cd80cdb0f56a1a900d2a0d6e063d818d14038064c064b814c116ee895616cd247908010b5b16f50cd60338888f89c98b7a8a9e21a151a1c86690336033e80d7006a849eb09ce1e6d0cd6033d0485929b211c81a7e933f090d228b090d093b0b51251c080108e7024321615216619ea0b4a04720b0904004673819e4118e884f090b0668466ba19a40cd80d4e035d02ded4a122dea21d85c6e18ee858c471d21b0870742df918f485ee05ef059f924a215d219ce067902322106424342959139c1e6217ce0b570add05204073090e42322231d08888d12121c863c48f116388356259050cd851aa121c90c60c7911e205bda4788224c2dea121c8668466ba19a40cd80d4e033f02ded16f48b4e2549090e431e21678167c2dda23c4174716f70ce749d2177888a60b7a8487218f109200511028902898144e0514039a01d481d4e0edb03dc03dfc0f8207c203e303e380914048c031f031f84896850c49af04d8134f0a56525d2930c0f928cce122624cd826202298118e939209b30f77457d892fc498c8b2e02cc850103df487ac0b3810a3497d0cc61225214c126ba355a2a1237be0b3822a60857a4d04f4bc295948ea248303e4a333843d60f77457d89291257c1b19202a8c82489a24aa46ab219a41a4e92460b7c8b7e42e522eb80f2497072ed30a56524fa19a40cd0244c492d0a564342834682af2079243d2a273817d4059c454b248e0268a34390cd806950298289200b388aa208008a56425f025f80f4a881a43c9228dc109c0bea0e7017698663014c11a4e86954334819b01aac0d0e035b09124aaf41215090c8429041b881a85970913414ac859a0597816640f928f7743df2333848d20afb43e70a5642df22878143e07b043d2a8740432c86854343219a419ac0d1e06ab0359c1a360d66122922dfc097c0c4e04efa12084ffc16f90b94861a04c709108278c2959139c1e4a487e3dea264816fa0b7c9e7545d50634859b8425c265e448243ac16fa090413fa44e2a28224e7057a028601638486c8b2e07bba29590f2489ce28d30a5642df23ddd475a23ac51fc8905547028ce7433481a281a3c0d5602e522f1c0bb20baf02ec01f2509b409fe02ce087ac1e7487b042728316818ec871c471da1b001b0e070e451f040042df290101034844502322339d19d486690336033bc1aac0cf606870172928dc8837227705be4335219b919ac0cde068f835680b9485d902ec027f8ef1c10010b7c85d205cf817400bc805d103e4a167043d623b311ed81191088a081a4334219a919b48669066b0336c0cec06790342834681a7c0678034f055e424328d7a08008401452b22df919ce86744675219a419ac066c0334033bc1a6c0cf60687020690f2484ce420c01114139c09860567a2d1c0f7c932f087c81215173c90af4417a11f90aa00c57038e2261c0d800f3a438902fec2f14100147028cea433603438470a133a0cc05566471c239b0232211144702040042df220690cd0866e4334833780d0a0d5a026821729131c778e0b7c8ce74675219a40cd80cef06ab033d81a1c05ca426822638131e5ab60800a37811c18206947028cea43360343809a084280214933484bf01114a4842959118e8792422882298139c0f3a45ff815f11ab410010b7c86684335233690cd20cd6066d8339c0cec06790342834681a7c0678034f01191118e84d04268a55e424320445021402ea81756235c45a38b068475913b9153080e0182e902849d6938a85bf24e851c5c86c006fb01c000e1c056008f18aeb8f5088c9d1b3686d04360036380e1c0e3e038d11ec845504918262081a82ce01fb90f0007fe2c09090e43342335d0cd2066c033c819f9198c1001090c8485447392008200a8cb4487c1219090a88f7023904918b7a011a1119e8458022d04380417c1005121e96f408f4811a1119e9ea4126d0d7f46c321b001b0e0e2e039011ec871722cb84bd1df78200224394564a30f1181211a812360ebe0763a285848722959123c0e7f03a2039dd1d1e91e2450f81ae10e628669023a16dd8487218f145f48a27076d81f040f8c21f40f93228e052b216f945da85c005c383fd91fac8a1e050f83dad0f18a2e10f590a5642df28b09143c0a1f1144a8b710b8205c407ed21e390f5c84740b6781219433a935b0cf3137608f121ae11aec8669066f019e419fc21d40af907aa85bf231e917ce0b9e461f819250c5231be182ea03b0c19040145bf238b90e3086c006c3835fd15cc1ff826ec11e2435c235d90cd20cde033c833f905b41c380df2055e455da1520173c8550105f22a803f721f241d1e0ece03c001ff81fec5812182e90440c1922791149289bc63d418311c5c8718486901b001b0e1722071f038ed12ac5d4c40d429592ed28bea051b838bd244a26ba168e057a0b308b768857a38ed1b0e071822050779077d84d34a9e45638278c5b3d0cec1e911edc07b4423a047892478121a44e42dfa16fc8d7f436321b001b1c0e2e038e01c4420e2305e0a220e67075301db81f0c0f8f0b020f7e88380c17863d2898d0e1c8e1f43600361c1c5c071c03900305d0c188c77463b21944839c2df944b68e3b438f2361c0d8a0718037d10d7863b241c844ae936b182f0b7e51260abb85bf231e918eea24b18ed0b7e46f781c7015768c7642f00b9e861d10a485bf218b05cf429591ffe0581111181ff01d0c076203be01f101f540fef07fda478926ec0b3a035c235d90cd20cde033c833f842f6222f450f85abc7adc3ffc239496af02bd03d6d0fcc8c3b0547831dd0e3c86c5037d12699101a39ac1d5407b803dd03e7c0fa407d603eca4789167406b846bb219a419bc0679067f03c3910de090e452b28825143c0a1f03d9286787a7480e0231a8c174306215e840761f32121c863c50dfa1444144e0e6603a903b6c1efe07c103e301f25167421c010f9a87ac3c2c80e0182e938a438e21b000e1c0e3e08140792852b216f9143c0a1f03d821e9543a021d4433ca19e919ee8669066b0336c1a3c0d56068d8343c2af2219642e5217600bb227fa080084864242a2398b6fc16f90cd0866a4337219a419ac0cde0342834681a3e0d5a0abc81729131c04d042ec09fe8437878582df28631171c0e7f03a083af80ec00f8603f801700170e0ff6459d086bc42f0218e0f31090e452b221980f18a0d6450f0287c1ed687ac4b67886750cd08cd74334819b00cf2067e108d848687ff886590bca86ae46af219a419b65b2a080084d04268a131812f6206a16fc939108380c6f860ba80f030641001121ca1824235023581d8e11e2435c219a40cf2121242da886610bc83a3c0f0007fe09bb0100110ce85ba16744eae1c5c95184189040146cd837bc119e855e455da152410bc20be10d6206a0802890f452b2850911b408de0497812600e520e9603b2824981d9e91e249bb02ce80d708d764334833780cf20cfe10aa2287c2d5e3a7e18f485b6101c0305d0c18938a438e238e90d8006c20387038f81c1c0e1a08f604e440b188ca616b505be431e283a90b900c1b03070307c0e880f8f07f5017040b8807fe459d084610cf2867a4334833580cd00cfa068f0346c42442038060ba4e290e3886c00387038f820503cda14ac8a1e050f83db90f5c89ff4ab204f18242a11c411ec12460f1c8400448721215090ca0fc1081219a10cd20670067381a083bee8837107781eb908e2049144a70472908c2857a2e930a564b5781eb9143e203810770c17820023ffc19f4867e4334819b00d0a06ae0efba335c0bca08370acd881a84eb897f852b25abc0f5c8a1f41a9090f48f124d3426ec06b846bb219a419bc0ce7033b019e419fc20cd443d012640934072c03a422ce841a62038060ba83409c542959143e16af0e65071c436001c3882441001121ca0be443d810f8230c38b90d800d7f0939838b90e3086c006c381c380df2819214aca08b505c23bb81fdc8a1f408720aa03c001001121c8a564b5781215090c8f5f428703dbd08f808f60b77881a852b22878143e0b3a0a9e080fc2220209602002100541208a8f0907868b4105e8418040d25abc090a847c0f49070e4360038b8182e860c501d85abc090a848643d4a15e88854243940948488102d081e10e1c86c0071701c70182e860c503da2ce827148c7743b7204083e52079854f882f901da0638200a81780f940780103082cd840ce871846c381be440c68a8f0d1685abc090c882f420c08eb90328c17847b848590312063890484018957961f8907a03e86bfa1b001c5c412216741048438c2361c9afc3bb81fdc8b3a09b20305d40901072438f21b140df4203e07e3a81090b7215714ba708c78487280e8248c1c390d80071c063ba30ec2d5e3d5e1e2e857a2bd70c3b0b5787a685bf22a3cd04c17d0c86c2f9cc86c54f101ac261c26d441f825f490d22e450400448721215090c8470024e02069109e11860c78869406b587f4429841001121c8d6a46b7a19a419bc0668067d019f0092284864242a11c0900416f90c7886854687a19a419b60d56035c035b8190c86344633a1850188e172a0af25dee0c788c86435c219a40d640d6a061b863485bf231e93fec06494f4ba2ff81c3c8e1f460ba1b081b0e0bbb036f037380dc016f81335072046c38387c2054584217fc1e964360038b8182e902a470f2387d0d840d8706e701b80134c7f92109c20be17fc137a0e0c934016550bfa0bc5040145bf235fc1bec07000387020bd0ac00b9e422c02a9817f42bae0b7c8d4e4f3786a8832b0c6785f38ca78200216f90c789f360fd522e3c18360c1e03a203b1c0b8205c40b9e27a501ad48d6b435b2134509a08669066b019b00cd00cfa0338834181a7e0cea034a81aa03db89edf02d282d1c1034888f021404618200224390b7c9f93440b811a808d808070fc4a35ad1adc8cd6066d834181a5e0d3f0687813453f14058542c222eac168e151a0800890e4fc3a21ec087c08060fc4a1ad90cd8793e185c57520c688c2e3e0505be4f9107df90cd2068506b50134118ce8bb73da3063c4334033e81a740d56035c07d483ee806344f9c16808200216f91ad686b646b7233580cd80cdb0338834fc19d406a8068782ddd09a284d04fad02069131e04280f5e81729185c0bab02c325d24230c10010c788837041d02c1d0b0c8aff430a90668200224390b7c863c42d28169009228c86429207ce11ad686b646b7233580cd80cdb034901a541a1e05304268a1341146c84be04bd879d82e54319d0c427b460c788efb0a9e21a150d0c8d0e4687a19a419ac066c066d81ae00d2406950354035b818ce8634430a81860f72c1001121c85be431e229e814fc07d60202817083e048d6a46b5a1ad91adc8669066b019b019b60cfa035c034181a7e069506878134512fe861802c2a2c19127604ee02d21ebf831e2319d0c688615030c07bc012fe04d14342a1a191a1c8669066b019b00d700692034a81aa0f72c18f10d048d064683a19a419ac066c035c01a501a9e0d260643219581956053045bba169451b41001106e083a0b0b0400448722ddd0b088b06420e025fd11d404ee0248a2558298424390b7c863c431a27aed185c0615030c016940b948d564356219a40cd806910693819f80d74563209229589190d0b470f33016f90c788c67431a230b80c2a05ca46ab21ab10cd2066c06a701ae821b82dde0c7886854687a19a419b606b806b7032190c42319e089408ae105f05fe197f06d4486a036ad0dac8d8706c70387c0e447a5e0e4447b20af42dee205447b21b7c06e62a0f05be4342a343d0cd20cdb06ab035b82e78172a080085be433c81a142d3c9e600242a121909a285ca4214820dc1ab4881a466f066e8342a343d0cd20cdb0334033e819ee57ca131e206a0b7c87c103e304b0d1a4e86954334819b01aac0d0e035b017293cba1342185c063446b5235bd0cd20cde0334033e8f00416f91ad4169e45db8c6782df279050cd2067906b505cf00b9486ac46ad219b019bc79120b7c8fff2b310cea08c3090e43352335d19ac066c068b019f809228454052304dc833f019b8af9464e0248c16f90cd00cfa06ab057c90b94867c4b9e233786b7c1a910d4a8669066b019e40cd40cfb2be505be4efba19a40cd00cfa06ab057c90b948cf74bc4946e82ff0608826089eb8b930b7e8200216f9097004b9076d81dd80ef20efb03c023ba9133e868546872343d0cd2066c066d81aa019ee0d6e0243218d108e4061502c1059945bbc20692cb818d23bfe243a08e4121a121c8cfa034501245148c0454136f067c2be50cfa084a818f10d700d7b032c0c86823c8485866b068087ff959f8eae090f85ff89be835421aa50cd80cdb0687033ac099c946e0230a1150264419a10cdc8669066f01a141ab472e228dc172a0cd0866a4334833580cf206782d5b0401440f0207c2856060c4717a1b080dfc1db10200a295918f4942b0306238b91c5e8718438ca1b000d840d87036281ba00e1c0e3e0376038680df20deb0eb181571107c083f0a86227a909f089d64e1ea1948271c8a4e0c93050c050d8f1f8b7a08cf8200a243d14ac8539029901438143e060c4717238bd0e3086c003610361c1afe0dbb06df01b980dd00700038701c481b7406ec037f038681c6e0d96037c826983b0088da02370207808240926054d1d8b885d8b7782ae22ad908749d8202b7211943af0899745ff89bf8e1e813044f7c100513ac1d72454f81571156c842c042b02df9173c8bfa02f1216442bb417f8eb4c1005105e9d684eb62226c387a757e18f4950c43290c3e85b385768200a2df93ac609ef441f9d608200a2df908401bc7173d040142b7220f88f5411e1128c09472a190401452b22df9139c0a370ea6a12e812ee0778077b83bfc367426ae121e8c7a4e15070e83a888b3f02d101f441fd6654e08028b7e4e6c074b50a80054103ec0104035ec844c044f074d50d800e3e08081bf5852b216d81bf6070c071702b5d2ed286660b5904014487a740d11b4046e03b302078124c1d050e9026c7508980a9a37ef0a56427b2745d0d800e2e071b05da5199c0666187d0b7e4387038f8173c90100bb4a483c1c5e871843610361c0dfc0e1a06cb070f40adc8a9b02261bf086eba6ce03764100514ac8b7e463d273802ed28cce029c84aec28568c1a0308030980efc0fae03fc83ff938f61cec46eba71d10d80044e29f704014e72227ad0980082f423c235fd0d801b4616fc8c7a43080309827b410051c5c8e2f436001b081afe0dc60b8a882f8200a295908240827040d872dd0a700539029905da51c5c8e2f438c21b000d840d87036a01b641b7c06e606e301be43980889e353d090f449b210050a9c055c442b82158829c54a8a9e4271caaf4295938da17694305233380a680a760333072a020208e3e4360037bc0a9c19b9156d0b7e463d230680c200c2603bf03eb80ff20fdb47ff2166038f6096a0e4b237f938fc0d8706ed04f68200a243d0b6c1c8046eba1bb11bb486c003610361c0da806d9037c0386c126c85ac056ba1538116e0ae602ae2215c258c3c79143471da1bfc8d8706d30478844f071d014360f1e425a0271c10de71c61bae9a8d43600dbe827b227ad11be097a34e5090f45bf231e91c5c8e2f438c21c650d8006c206c381b141afe06d4037401c000e1c0e3e036901bb00dfc0e1a037c837ac389e86100613013d908f0889e04a3856e8200a295920201c414533815380ab888560487a411c31408576444f0256c49b4295914ee997e02a71975863d216d80ca416b216fc8c7a42db02f7817be0c8e0322059f91c5e86c206e301bf81c3409ae456ba22782d641005121e8b7e463d21604381c8b9702f702f7817be0c8e03b0859f91c5c8e2f436001b081afe06d4038003718135c844e044f020bd126c854e045b8aeb8200a2df9369e844c02270227836a21bef42a001f60104e1c0046f7a652c37cc1571225886c0071f040402ed2871846c38365821d429590a721769438c2361c1b2c06f9021d055c8200a243d14ac8b7e463d26ee10a700539029905da51c5c8e2f438c21b000d840d8706bf81b500db2070e0389038f81c8e0d96037c85dac379e8611030901d98105e9a71126d040145bf231e90c928b9e4de32104808740a9b0ab904014487a20bd126c8401463d217f00aa0055c442b82158085804b1432e05e2852b22df918f49b81460d018400c220612061301d980efc0fae03fc825a837348cce07ff2166814361b9b43600375c09ec89eb446f825e81e3c89c704379a7286bf9a7c8200a5da51c5c8e2f438c23c790d8006c206c38271c0a18086f06bf81bb00df20e3b0417a13d913d686380d16a237c12f40ffe45971a728200a243d18f49b554717238bd0e3286c0036101b141afe06d406dd81c000e1c0712071f0391c1b6e0deb080805dac0c929b660417a24d93486657a0802890f45bf216d80824049505cf217f012dc0a56463d229dd2a260cba05270265c1536178a2ed2860a4808241a039041f441fd66566121e8a56463d26d15167e075e03e883fac2eb2853934c504014487a6bd8360688da023701d98103c04120d8e86cd10dc48dc6436001b081c7c0e2f328f1b2d43600375c1c5c04f6430521878c86c2df91b7c070e071f066e8173c9010030525d69241e0e2f436102a6c0dd80ab642c404f6852b22df90a7005390bb4a38b91c5e8718438d21b000d840d8706c7036f80e1c0dc606cb01be40da009ae44d3a2e791536055c421d222d84674100514ac9ad10d77a14e42ed28e2e4717a1b000d840d7f06e305c94417c100516fc854103ec05e692a3293ec1bf704014d72026bd0980082f46bfa36190d800d87071701b80d05c100516fc8c7a4371237191b8e86c003610361c1afe0e3e071783768105e97694477813002020861009f10401441386ac4357a142b0bb4a38bd244a0a56471721b000da80dbe038001c381c7c072608080686514ce68f614ac8539029905da52cf40e2e4717a1b000d840dbe038703718d254295916fc8c7a43080309835348539029905da51c5c8e2f438c21b000d840d8706df01b981b8c06f904d721538134e95170ab91a880d4521b001b7c1a8d027b2682d1b8c86e54361036380df00dff34fd0dda4d05a361c6e3c375c350013da1c5e871843610361c0dd806fe037c869f827b437bc1bf61a2d42c4856e8200a243d089c089e0417a69c4126c86d44360037bcd17469a024342cd8153e08fe0d16a2ca9268037be11be121a1bae94f5141d0679467ba19a419b60d560687955e852b2656434548a76053385da52cf40e2e4717a1c610d8006c206c381b501b7c07000387038f80e4c0dc6037c869040f549a490cdd18d48200a243d089c089e0417a24d912b4095b347f0a8f0d189a3d8823815382bb4243d16fc8c7a44d725d69134e85a902d501925126c8bff0c338b9e8200a1138105e8b360200a4a3910b42ada08029a0803d522a3c342a17694b3d038b90e3086c006c3838f80df21a194227020bd166c4ee618f4975a4c1b016a4324c40411c7c872043600361c1bde0e2e070f81829166c682a2f2c26ba16fc90d5156d19b90cf822a3c28560401463d25da52cf40e2e4717a1c610d8006c206c3838f81c8e06f90bb584a39156c8649442d060d9089c20be08028a564a1585da52cf40e2e4717a1c610e3286c003610361c0d8a06d406df01ba01c0e07090387038f80da40daf06e301bb01c340e47037c837ac0b000a774ce6a65ad32fc8548041f855e8487a6720126c9985423b19848200a243d14ac8b7e49cc012c0149e09a704d721138173c882f42a80594833492ff8cdb8b7e8caf050accdac26b92066269e0802890f452b22df92ed2967a0717238bd0e308719436001b081b0e06c5036401b500dd00700070381c240e1c0e3e0369036bc1b8c06ec037f038681c8e06f906f58160014ee997c455382abc0a900b9e4417a65f833081985049b212c02730095f02cb2178421942278252c31e908f0889e04d7a60d809e84d5632c4047832d711ea4200a2aa832ea99620cb5a20fc23c41005121e950c422702278105e89364823822dc096015da121e8a56463d216d832c4093642d6214980ca4520618f4889e05ab860d8324c243d14ac8c7a4a1586134bb4c243d18f48b3f02d101fa9151e0ad746fda1bf90d8006c20387038bc208e182a0d800d87071f01c6020205da62a2837fa121e8c7a4517039a80ea80edf07bb03e1c0f900f7e47bda2a3c15f664de20221ab216fc992f4371237190d8006c20387038bcbc541005135c844e0c92018291c5c871843600361c1afe06f93235040145bf22fe8173c870e4388a1b001b1c0def0363020bd0a9c0b36156d0a564c67214240a7005390299029a82c68177a03de190985bf231e90bfc0bfa2a3d05be439c83e581eee073803ee03abc1f7e077207dd83e5c1dcc07de03f003ee81f6e875803d423ed90f10896a04378271c315084014487a31e915de060c4b3d038b91c5e86c0036101b500db20dbe0380038f81b8c0e470bb5819250bfc18d4422702278105e893645b5822dc096284300aed040144d7226bd314089a7426017138bd001ef00e726326135c97450c190a564c0e03b981f2e075807db22fa831808a370f510a5643ef0618509640a670b1a016f91f2c0f77039c01f701d5e0fbf03b903eec0f1087e007dd03edd0f508a1a04e3821bc311a15ae0c50a1790178e05ca46ab25c0c35644680b804100516fc86094717238bd0d8006c206bf836f80dcc070e06e3026b9135e89a7426001381173c84ca105f0b7e463d22bbc0c18967a0717238bd0e3286c0036101b141b7c06e6038001c381c7c072606e301bf81c8e0db70bb5819250bfc0b9e4200a243d0b6c186704b7212880942056e44d7226bd084a09a74b92082f8487a2df912b4095b02bb2178065fc1668121e8a56463d23ddc0e7007dc075781e210fc00fba07dba1ea1143409c704b5021bc307a8aef0306238b91c5e8719436001b080d8a06d4071f0391c1bd6176b053ba19250a521836444f09368ad701191110e1836063d26084306219262a2617a64361036fc1b8c5bc216fc976b47232391d0e4a86c0036101b141b7c070e071781b90173c860944d722fec4d3c5df871f424d911dc5e1a0a52176b0c930401452b22df9301a1805425d025dc0ee8876c45f5011300afc0a37030625d144d54100516fc8a7f02a083e6917d4044c02bf1519852b25f390a6c07de0bfaa2fa81f9e0fc703ad05bd10da88dab43600361c1c5c0e1f224104014beea20780824075a4226015f80c188e2e4717a1c610e3486c003610361c1b1c0dbe06e3036580da009ae443b0269d116c119a1f6c890f463d211300afc060c4717238bd0d8006c2036a01bf82de88b3f02d10adb8200a243d14ac8fb645f5011300afc060c4717238bd0e32871a436001b080d8a0d8e06bf81b501b7c0dc606f581b4008d088ce442b05ead146e0a3b074f83d5c1eb409364417a116408405b2214ac87de04d7229dd1374269e14ac8c7a437a038bc14ee865e0c1307de0bbd179d845b09a787db23e5c1dcc5e5608028b7e453f8150456d454884d3c1ef00fc00b7e4bc121b001c5c0fba080821c811b0e0e1f0bc40b9e866d8d0f857b82fe830542278a85426b9202090b10dc50e3e07dd101084d5a26ec53bc1b001c5c0af70c191778118f0bea1f6d06e0134f0ce74675a19a419b60cfa03548477c5bd438bd244a26ae0b52061e0a8b12d18b830b7e82d492d184d389ab85f502bec306431e91c5c8718438ca1b001b0e06c5071f038ec1b6e0deb063b2476083b42bec151e0bea277b05be431e2307857fc2cdc997c1110248c1001090c974e020c8462848721219090a847004a70491848721270447c33a80d5043ea244a38be0800890e4243212152d5e084f2a8d0b7b4b9c0b7a82df218f11836060e18cd05a502d21665849d88eb8a77910a83342335d0cd2066c033f11ca8487a295918f485310527814a0126c864942d510b08b910b9e826009af822e0132827041c391c3e86c006c3838b80e401010182d0a56437401bb8141e8508428704ea8260011384d7c1170417c1005121e844e044f020bd126c845c04ad815d90862138216fc96331c5d070e173d0668466ba19a40cd8067e2df711c6089c24ee05bd4113017d426be0cf20d4e0b430b7b84d3136a86df01b98134c26fe121e8a5644b5812d849b4269c4d7411c0248c29591b368d9f436001b141c7c0deb2d6f0530449d0486821009aa85bf217a9173c93f20e290470023e081a8334819e424341ba00ddc04ea0a0b04014487a2959107c0896043b224d908580a4f08060a778342a343d0cd20cdb0334033e819ee5abe134e135a14ac89860262826381e7c8f66462d01494282c1460169c088e127f09364324a18a816d432fe2d321002202029de1ad48d6f4334833780cd00cfa033e012192ac8121608fc121614ac8c7a471f01c982020064942ff02d9c149c32fe14ac851c047704f8863d240409dbc10010cf20682034281219133e883712ff0400435c21ae91aec86690336033780cf2068203428335c19fc04864242a267d106e156412ff112b16f50d6a4b3786b68633a18d10c420615190d101020910b7e463d22f6c0bdc182a1afe8d86436321b001b0e0d8e071701c800e2240a20b4c42ee19d411920cd2066c035402ded16f48b4e02d31665831e23ffc19542fda121c863c467d01ae08624243908c888c74223012a8248c19a10cd235aa0cd08cd74334819b019ce0d4e033f10fb8200224390810087b021f0201809120e8f42312286c0ce88cea466b019b019dc0cf62a670c7a43288c3e8487218f11aac86ac4334819b01a9c067e035d02ded16f48b4e02d310c482cd07e189f90b9e84bd851f440d43ffc0d0a06ae026721341097c17960802883f02108b1b883b0c6f85b38cbf865fa281c4cd4361c70b415e87e3415e83c4c53e07174331814bc07c903ff03fd89e6410012b5c04644222820690cd08cd74334819b00cfc468a16fc8e3e439021b001b0e0e2e070f903486c324e08808414b014b40a5e08f124dd80d708d764334833780cf20cfe2be50b4705bda35392bee1aa20b321e2a0cd2066c0334033e819ec0400448721219090a847204739560845515238aed219840cc4052c052d014b823c486b846bb219a419bc0ce7033c833f808c895390223157185bda35392b9a92ce4334811489dac18604bfc1c391c3e86c006c381c700e40521a121c8d4e4354a1aa90cd20cdb066f033e819d60d2e02322111809228785428612c382002243910f6087f072da1ce908c886744675233580cd80d2f069b034380acc95860b7d0ceb49d00336c9c0c2d18252c15f0934c2959143c04c9063b241d52b401c72098c206a0a180a171e0f06c00e2506850357051b80bca13460852134216d40bfe24e905ca42f2a35590cd21aba0a30047102982241913be89f609d3067a466b0d1b8248a3219146c05240a6105d0027e04f28aa40a8e8278a55d42af2061a42d3016f115be159208e24eb2097c15794267213e8274c16f9097c04f042e804d182df22a39175605d409e104004487218f1190c9376035c235d910348669066f0339c19fc14fd118f040044872239808e2081a423d049182df252b4268c1001103484292a6f075203dc04b0d1a4e8695434b219a40cd80cdb0334033d819d6048648e7848582cd07e882cd0e8f84eb09eb85d581744268c1189093823ae0a4a0a4f2a81059a1e3f059a1ebf093644eb023b827b4229c40d410010b7c84b92a4f04004403913882df21341099c85d212ff08eb090d083f105f062e173d0c7a46530194458b418580a32327a138e3c5a138e1da2118e88a7283d040042df212e0099c1da2114e4f2a17fe0af70c150dce43610e3f8324a2e7926861c82173c8a9e156d13bc15b506c01aff0bff282f0724458da361c707c295917fc05280304a29dd0e3286c51bd70af70add0be7270705aa094b06c00387120f84d304de86f7a1b000e1c0e3e0808120f89680e2f83610e4782fa0649890f8aba8229049186230c8686bf882f836001c482f141b0037341394139c1e420d801bba121c9480422901a150922866919f50ce74675219a40cd8147c4687148e8487219a119ae866903360339c0d220d2706a7019f8118e84914255012a40b78853042d30a368200216f908c88ce7433a233a90cd20cd60336019a00d320d56069b035981a1c06b6055f852bd297c05ca45e381341131e081a44bd94bc82df22e9c9b3c10010b7c863c44bf020e80b948bc7026822edc0c648c37464b01698567c16f92920946e291b135b29050401452b23ffc0e9c0e5f03c821e590f32079a479b83cbc1e4c057c054d02ffc09ca13f4481521c390e2293eb43600363808b80def03630481c55bc119126ae13460bc813460bc8172a0b341e020b341fda0b341f6608028424021284f8863d231dd18ec8c3a20ed1276080109d609ed0400421a013390850231e0800890e42df219a019f40d56040d212450b94843402290263c9acc28f8653c2ff8324c51b02df416643f4c13450bb2133a0d74478a0802857c054d04fd1287c85f40a27a4041180e0e3e471fa1c810e4286c003610361c0d8a0def0380836181bf40ab642b00108415d68856105f0b7e463d251140c928e3e439021b001b0e0e2e070f92f182ff0305d1c5c86c006fb01c000ac0505208028b7e4a15818311c5c871843600361c1afe0df6038001c380df20560055b21084105e885608278aeb85bf240411c7c872043600361c1c5c0e1f0827860a863d230180be814140c930400448721191118e84450223022a880a4100510ac042c09c10b670ae90401452b231e917fe05fe04d3819250b52051e099ca4b441356883e09850857165512bb45479269852b23338202092bb471f22a3c0d800def24d305e9081524aed27e21c3a1bde0a9a156f13be105f12bc49f693ab8360070e854782a680d800def156f0def48589010870f2387d0d840d87038081bf00ac02bae0c788b7b45bd2449827ba85b2086f93d08487218f109228b4f049f01278190c88c64657032bc08ac84da44cd93768487212200954088f118d052e088c91e28200224391a9c86a943348336c0cd00cfa0675820690922844408c9044e15b5056e430621bf90d8438be153e2ada25441aa20c9285fe182d0400433401ae0103491e2022282ded251a119221621c72088c24fe244492bc438721b006f7c1191118e844526410669035c11e28334081a85ff92fe8675a49a019b606a916f505f4194f095742920c8684e387828487a29590958095e14ef0b7b48590d0e8828068a85bf231e90c38408e121e8a5642510129053bc31e918ee8c76483921870196e0e1f4324a361c39041aa45bdc24390c788cd74336019f80d7404914643214600a440668466ba19a40cd80d27035d134785f509ab86cb81b700dc40450269d11ef0e31040144dfa10b826f42eac2b341318267421184d5c38b90e3086c006c381c381c7642be139c1e660cd2349e103486690cd109ce1cbf08c74267233a90cd8343a194e19260d70928b43348111419ce1320118f04c2135506854687219a40cd806b8034a8478829843ffc1e3685e90f110d871c3f0c5a1db513231c7706c00e130cd60cf50688034512fc8200221a810dc206a266c295a130e052009fd05f4028f09ae8437812152262231e16f485b126450c7a43872387d211686c006c381c700e400c76463ba18a8836c17909694361c38c42ded22062dea0800890e422a0229810348668466ba19a40cd80ce7033f04c00232410010b7c8ce7433a233a90cd20cd60336019a00d320d56069b0343810348abf02e52111412fc056645cf84d182230491868f050182be0c17832a0649826904d983148cbf871721c610d800d87071f038ec854c1b510d80071c215f104f182f090f463d216800b422c9e14ac89ce029d029bc1cbe12db25af0401454784a390df086c2036601bf81c1c056c458ba108844fc15f00b340fee495b928f879312d38362871e871d21b0837644a7c95fc2f1c2e541878653c1b081c8e329e08008d4e4354a19a419b60668067582319118e8445021a081a8487218f10a240a260a6112b4095da4adc0af848820b3405990fdd0b7e490f8abb837d21b140e3c42be25004aba1c7c0726038c12ad82cd015e83f4416683ce42df92554104f0c110b7e463d22f9c173c864945b3921c82d8849185ab0ca783360cf684bd04ce84c304ce8200a243d16fc88db046f016681d9e90af438e21b000e120b9e462b82a78595415f055dc15f025022dfa15f6479619d68cdb0d530400435c21ae90cd2066c06738335c118c84644453127588f18abb8200a43d00af8120946f7a1be90d8006c5071f01c78854c10d0086c206a0c5432fe08028439021c082f834a8530893101e25151e0b3608f70483c15342ada19ce8cea4334819b019f40cf622570a5645a381e29166c0a9a08f68100516fc9205055b21084105e8b9e442b02fe8182e857649118e2e8487218f10b4805a5092101245244e8cfa4655819a40cf20d6a024321608633424390c7884a802d901215190c90b60cf304004487235390d5086a94334819b019b60668067d033d819d604854243212a009228470024e11c882a30b0785d70b9e84872484431e41b086e342ba90d801c020af81205054d0abb854f0b9e85d305f282230464862d817f065fc146864f410010b7c8a7e15ff0b3602af21005166c48220a9020be0b4805a521c90def437ca1b001b0e0e3e038c11ec82af2436c0a9220be0cd219e60df28d87038c104888ff847ec3c4c23e840d42d1c0f148a9a059b0abb8200a2a680ab88a8f02a401e29105e85a504270286c203288e7090d0d870df30a5644e7078283062413860bc2a682ae42959096c089708d10b360547855e85bf22a6c5cf418f10cc20662190d0ce74675a19a419b606b80354844985bdc243d14ac8c7a42db014540a2c0927024b025b853bc100108c888c7420c8213c40d4339c0cf2444a1034884f08c5040042df21430138e11a008d1219a40cd011b1467b233dd0cd80cdb06750343c118e84644268213450850041a231d04004487216f9090c8485489c212a019d484914336011c01a1c04d0425c810a440d4339c0cf244e2080085be467d219f90cd2066c0673819e40d0a0cd70463a1191090c84854268213450854083b025c881a8200216f90b920e6b075501f480fac04050407817080968111f22fb04014815210e40870400a22e80b7a46a721aa10d52866903360336c19f444fa22888cfa467da19a419ac06700673819e40d04068506938353819cc0678035282ded1e1c890e42860271c090c84854463a1191127604a808aba16c021d0223e08ac91544875088f831e22d9908fc8caf04c3814c1099c84ee12ff113505bda1aa10d52866c066d833d819d644e2226c0b7b435421aa50cd80cdb067b033ac22703c3a120e84864285047e82860271c88943c390a1809c70895a43dd215433da0802882f46bfa1b000d9210ea121c84864242a24ec09501246121c863c42d8816c009228b4f190d0afa2091063c4330819880a5c0a5e064321ae11aec8669066f0339c0cf20cfe024324428242c35fd0d8c86c006c7038b80e224122121c88c742322253809381246179c2e7a216a2c1a0b6043a20af84122195e14c20cd2066c067d033a80d500b7b487b8b7a83632405487a42439118e90ee08c90d7f46c321b001b0e071c039010a9825501278248c1b000e3831da16be0b5e0487218f1169c05a60248a321919fc8cde1aed0448126d05a6190d057c1f2d0c9706558c8685bf22aed0aa02e7a0cd21a8215768c1745df0b9e83600e2e85b58cbf871721c610d800d870387038ec839435fd0d8c86c006c701c700e2242be0b4a05a40248a16c86434243912cc09670923063c469b81ae00ae085b0190d0b4705bda159120a2353e0cd21ae21a7e8cd61a9f0cd61a7f066c0d5106c01c7d061c194f109c16fd09ce1e4f10a3084d90a98232219b067542df918f48c77463b2187020d4192616fc8e3e439021b001b0e071c070f841d063b431e90e1c86c0038e108e884a0c7a829822918248c38b90e3086c006c3838f81c760c77463b2187083b431e90e1c8e1f43600361c1c5c071c03900182518ee8c76430e1073838e0c77863d238b90e3086c006c381c381c7c0e3b20df062a0c930c570bc50c57173d0cb70c930b7e463b217785cf431dd20d806510c930b7e463b218a45cf436ad1b0e0e1f208f0b5e190d090f452b231e90bfc0bff0324a2f9c0c188e2e438ca1b000d8a06d40379037ac126c852a051f0a7782da04b182d20c86866b0d3683348ce785fd0b9e85bf231e917ce408e095c24da169e2dee115c24da182e8bfa05cf0b7e82ff064982ff02f9c324c100520648d8706c30387c206a871a46c701b40119e8468445781124417c2df9182e8bfb173d090f46cf036ac119e8468422c8225849b41388810c2df9179e2e7a16fc8c7a43062305d0be80b9e42fe064982900261c26cc1001121c8fff03e203ea80fe440520800890e478703c5880a43638388c206909228cd74336067e852b231e90cc806660c93090f452b231e91476051e0298824d90c92845905ff04e08417a1c451b1c1b1a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18635 22730 == neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107 ||| pos 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107 ||| pos 114) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18635 22730 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [27, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107 ||| pos 114)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b103 : f 103 = true) (b107 : f 107 = true) (b114 : f 114 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 44, 65, 72, 97, 152, 168, 207, 215, 228] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107 ||| pos 114).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 228/2=114 by decide, show 228%2=0 by decide] at ek; simp [b114] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b114 : CertH5.Sinz.extAssign p w 114 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, false, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b32 b36 b48 b76 b84 b103 b107 b114
