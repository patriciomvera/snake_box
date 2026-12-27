import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348900355))) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 13087334531))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 37935634358277) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 84122371432583)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261243017) (leaf 118480929112868742923075716))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))))) (.fork (.fork (.fork (.fork (leaf 119691183188135269272494218) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 87420906365063) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))) (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059465) (.fork (leaf 114909770817673) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 29139004465157))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 30238650327047)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48929945346057))) (.fork (leaf 48932092846101) (.fork (leaf 84626873552489231146975240) (leaf 88520954929301)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 88520954929289) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 1946378251)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579283)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 55528894275589) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 1400875) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130303739125925)))))) (.fork (.fork (.fork (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 130304812884133))) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 61026049810471))))) (.fork (.fork (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458746023) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622121) (.fork (leaf 35737416622097) (leaf 35737416605737)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 132504104607919))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 64325524299813) (leaf 64324987297813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 34638307581975))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015642742935) (leaf 135802505322647)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))))) (.fork (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))))) (.fork (.fork (.fork (.fork (leaf 4362575921) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 56630151028807)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 114912455614661) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 114912455614601) (.fork (leaf 114912455598217) (leaf 128106595131529))) (.fork (leaf 128107132035209) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))) (.fork (leaf 130306155323589) (.fork (leaf 130306960662733) (leaf 121510062301325))))) (.fork (.fork (.fork (leaf 130306155323533) (.fork (leaf 130306960629901) (leaf 139034586759936223286427788))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 52232104534087) (leaf 61029271330891)))) (.fork (.fork (leaf 52232104534031) (.fork (leaf 52232104501263) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (leaf 140243660158007591654981776) (.fork (leaf 140244250521373594038632592) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327403610181))))) (.fork (.fork (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 64327135043605))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134704470319301)))) (.fork (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 134705007206597))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 134704470204565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 48934106488855) (leaf 65426915254295))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038389123694614) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 135804116164759))) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287348821)))))) (.fork (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (leaf 103972048106303450790821912) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470702081848601379020))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144474900589715786290544798)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 70925010329689) (leaf 70925010313305)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 65427854647335) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 108807751488355205487820872))))) (.fork (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 141303419363565)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 132507192107185) (leaf 141303419363561))) (.fork (leaf 141303419363537) (.fork (leaf 132507191877809) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306044981) (.fork (leaf 68727329300533) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513)))))) (.fork (.fork (.fork (.fork (leaf 66528306077785) (leaf 113643749955258445950943288)) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615707))))) (.fork (.fork (.fork (leaf 8523833459) (.fork (leaf 8255332459) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 141304224768221))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 154751987681179281534091488))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4325663))))) (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4211007))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (.fork (leaf 4260169) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4292943) (.fork (leaf 4309327) (leaf 4276567))))) (.fork (.fork (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))))) (.fork (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223))) (.fork (leaf 4424073) (.fork (leaf 4505993) (leaf 4424077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4538769) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4506021))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4555191) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137)))))) (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4489681))))) (.fork (.fork (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4440531))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4522453) (leaf 4538837))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4473319))) (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))))) (.fork (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4522495) (.fork (leaf 4424193) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670)))))) (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 116558433779736) (leaf 117657945423896))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331)))))) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 117659958689846))))) (.fork (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))) (.fork (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 117661971955796) (leaf 14227824724))) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828))))) (.fork (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))))) (.fork (.fork (.fork (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15c10f9485a7275330b6711688556c14123c99845d8212259330c010ba98728416c214e104208256c3ab6175b05b4854142ab60b5b0fad822ec3e0e0a870f6385a9c3b4e177b0be38529c2b761f671c548f064643220a90e994c8662ea609d3120c4f0662b8621811410820ba483316490eae8568c149a14f5047a8e7a42f121e710eb887f243d2a179d0fea82eb4142a16931e104e7a62c921d5d05048242413121fc9157482cf42d262ce89574c75743f7a1e2d0f0e89f0259d31d5d059e8270c3c061fe504ec85a543fa93f698600859242ea60c5d13388a8a42cce1e6704b38759c2ab60b5b0fad82b6c12b61ebb05b385b9c3f7609c70fa385aec108220a90e998e2a44d521ca10f3082d8416821741046082e7c2f120b690436829b418be1f9f0f89828247ae21fc90ad1825342e1a14a9061687554115a17729354c592410920c490538855c43f921f9f050487eb418bd38a98b2485da411d21fc89054c2ccc5e513f29853887f225e530a4905a982da4120a17110486871ac14d617f3040587e2c2d36088b0b7587b4c3fa208f30ace875447c42095c9514c30043aba17530ea98554c6ec20ab30fde874cc167a0b670fb38300c2926155b0fad8317c3f0e175b043687eb410820b9f0fcf82d8463931eb50afa48726180216490ba9872047b121769047485f543f921ebb04dd856ec1776155b05ad87d6c15b608bb0fc38769c2cce15db0b1d85f1c2c4e15270a738812464221d5d062e851b42cda096d15108317c3f3e0b9f0530859d43f1215f50b5a82734167a09ad0ed685a4c10b920498b518768c471209df04b68a884173e0a611e4848e26552217529ec4c2da4180217531a98872843f420a610f10824842c420b9f0436825b414da0c5f04ef87e7c2be62cf114f888c242d4630898ed385e9c2ab61f5b05b38259c76131d530aa98cc262dc62db09184c75742ea60c5d0ae18a084105e0a23061182cf413c61d530b338799c12ce1d670aad82d6c3eb60adb0f2382d9c10760b47057387d1c2f4e16bb0bfa874cc3b46178904a6879c43e3a09b505d982a34102a0b9094f8c5d4c3c4e15270aad87d6c3b4e16670fb385a8c3aa615530b7188a4259e31753133888dc42b863d7114108789c2a4e082f0aad87d6c144616670fb3891c246e338710ad14f5c63aba15c31410820bc18462181059e82d9c13c6155b0b338754a4ce317530ed385e9c2ab61f5b0f1382d9c12ce22109238cb0443aa538718ba9831746b621e270a938556c3eb617470b3387d9c129a155305618b6c63e261d329ad8c75742ea628b115588556c114e0b670e998230c167a3ab18a498780a55631d5d062e85d1c2cce094d0aa98530c71631493059e4a2c63aba0c5d0f898dd842cce09670aad87d6c114e1f470f018253429860b3c9a98c30042ea625a11528853c42a4216090f04820242e42156f062f851b43f5a099d04ef87e7c2be6335105c685e342b860b510417883442d4622d110e8874cc2d2a08050afd877ec2ab60b5b0b338249c6ec121d18b7185b0c3aa616670aad873ec2bf61f390bfc48b462c920b670a738556c15b608bb05dd8c48261a31e710fe4483462c921da70bd38556c3eb61ebb0e5d8c48266a30b530ab5875ac16d617f304058282c15d61e9b0fb585cb43a261ed30a798747412b92a518ba982124117614bb0e5d82aec2d76155b05ad87d6c29b60adb04ed828ec3d760bc70f1382d9c2dce083b0fdd87a9c3d0e1f470bd38291c3ace2e011f0885a8c792209df1548c554c4a2222918b39874ca792316490eae851b42cda096d062f87e7c173e1e4d0b3a857d42d6a0b3d040185ff4184614a105d6871a42da125118eae8754c2aa60ae31088c5ff416793e118ba98248c68221e4d05cf825b4642309df1108c754c782337611608c2acc3a6534118b24875742ea60c5d13b087f246dc21d330561856cc156608c304a687f543aa60b3d0a34829a413be1e750a50851b414060bad062f4db863aba1e951bb08277c28da166d04b68317c3f3e0b9f0b3a85e742bea17730b5a85a4c1679376196b0875724ec31d5d0ba9881843a66296104ef8b5863aa615530fde8e5862e260b3c94b0c75742ea6146d0b36825b418be1f9f05cf859d4149a15f50b5a82cf4138616931c30c7f94175a0b730fea481862ea60c150561826cc156616c30fc88754c295209df0f38859b43f3d25a197108b80451420849045d872ec2ab61f5b0f1385e9c3b4615a30aa18570c4302082f0b8882d44688128a18600859243c1208090f908317c10da1fad05cf87e7c3bea1f8705238556c29b61ebb055d8c4863f921e7106244f886163a08c89710c2d9c2ab608bb0fc38b08254431e090a368317a444317f305754f08639860b3c9610cf7042f5a08489210c2c44119138218405829aa50430b510b02820c43f1a30410f854df062fe61f0a93e0c5c442c1a2bc18618829ac4783080b04454f70618021e090f908317c6382086d05cf4c7062f5a1df490e0c556c11753ec18bf9871aa5d831f5104644db063aba17530a6182b0c6e0132c186008592416ce14e70aad82b6c3c760bbb0498854c42a423a4097a0c30042c920b670fb38539c2ab61f5b056d878ec1176175b05dd824c42a6208410a60872443b1217a90fe44e90611a21d890e9487f2244831da310c08568a588308d10fe44d106121a1f8d1820871aa50830c090fe44c1062fe6156a9020c210418921ec105fa4de06157627818a6d8291a770316bb04244ae062ce21fc899c0c7574167a087d05fa827d439da15749cc0c2a4c2aa529818f0a8316413f121818eae85d4c18460a23059e8230c3a652a818e72830642f712281861182cf279030a051d804b2063aba16830a4182cf271031d5d0ba98768c2b461cc30b618dc06167a08230e994ec063c2a0c590e7c4cc0610020a490fff8527c11be167f14804e40615b60b269480c520411920c0b05058312a5c0317530b79827cc3a653a018600875743a7215390b8c87c6416b21759059e8a00610823001859382b6c39b5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15c9057487f52549b17530ea989754782216a29626c5bb47519344d8aae82d4c29ba1cdd0f694c136183217849026c300410821ce104ad8556c17b53b8d9bb282e2a571b0a4905a9876742b3a08c90b8e87b4a4b1b0a83044182cf2531b0c01164082d8450013e8d8aa88ba363a2208c89b46c76741191268d85a6830b2751b1cdb1c808ca3612b6175b0aad87d6c2cce1f6713b24e2362a4e22f50fad856ec71513f0d8aad8599c2aa5370d860087aec2b76155b0fad822ec2eb62d0d86248d4362ae208409286c292416a60b1d0e8e8843611921ed305258542c3b35260d8e8e87b4a741b380d042489bd410121ebb11688556c2cce27649c06c22ec2d76155b056d82d9c3ace27649bfac30043aba37b504508536447eb2ae50afa4f7d6149a1eb50afa8a7d4295a0b4c94fac5d4c18ba36f890fac75743bea0bf50f3a8ab924deb1649042483124101230d0917ac30042c921e270a9382c9c2ab61f5b056d822ec2b761cdb0424831243ce2157119bac7f24101208409ebac56cc14292d758eae87dec3b4e22749cbac30043c4e0b270aad82b6c11761f7b0e6d831243a7216c10420489d63b4615a31bda874e428fa0803059e4a1d6180208bb0fbd821242e4237b58f82854e24f6b155b0fad822ec3f0e15bb0efa8e2a43e42084892dac77d417ea15a30ed187ff410fa0b3c975ac30043b4e17a70aad87d6c12b61ebb0e5d8311c7c6934b586008789c2a4e0b270aad87d6c15b608bb0fc3856ec39b63e34959ac300416ce1f670a738556c3eb60adb045d87e1c2eb60bbb1f1ac2fd4108238a9181a498d62ab61da69d1ac30042cce15670eb38556c29b60adb04ad8291c2d762040981ac7b04189120358600872ec188e37d5842487c843be93bd58ed385e9c2ab61f5b0f1382d9c12ce238892eac256c2eb61cdb0aad87d6c15b616670fb382c9c47113ad584ad85d6c39b6155b0fad82b6c2cce1f6705938b15251ab08c905ce87b4a41ab0a4904b4855a41191375585a9855ac2d360b8d19aac56743da52355850487f227aab0c010b248769c2f4e155b0fad8256c3d761cbb1f8a4b9562c061dac9b2ac5d4c2ce615730ad64a95614d2085c992ac26543fa92255850587baa78ab1f5b0add4b1563aba35e50ba9491561802164905b387d9c29ce155b0fad82b6c1176175b05dd8fc52672b0c010b248599c3ace155b056d8256c3d7616bb1f8a486563aba1d530aa987c4c29263b15059e4aa56180216490f138549c164e155b0fad82b6c117615bb0e6d8fc5610920c490420828247e513b158eae85d4c38fa0ae30e9982d9c2ab608bb0fc3821242d5a15f4908ac5eb454293e158aad82d9a5c2b1e090b3a821246f021df4950ac859416d20c050e82820bc16a21711167287f42502b0adb0f048ee02402b166904d6875546fcb16cd05d949f963d2a179d0b344af962dc60bb299f2c75743aa6155304f18e2c26bcb1d530aa987c4c29261d33057182cf27dcb2165060287414105e0b6919724ab962d6a0b3c9972c2d442e2208311672c7c2c111617f30405855ac14d6178d052e878325ecb0c311bb2c282c291527658eae85d4c3aa615530b718278c5acb39610e994d5962ea616e304d9878b252cb30890ba94c59614c227a490b2c300443923ba50af985f545c0209df05b387d9c28da166d04b68556c3eb60c5f0fcf82e7c1176175b1aac89e9616c208409dd2c30042ea62aa50f138549c164e155b0fad82b6c117616670add87d9c39b638a904208cc944d512aa5860085d4c7c723a850e5089e14715231250b518769c2f4e155b0fad8256c16ce096704208cc9616c20b9f0436825b414da0c5f04ef8ec243f3d31258600875742ea615c312e28556c12b60b67042082d843e8208c105cf825b414da0b6914108277c3f3e082f11c48288c18461e670e9982cf416b60be30f93879f24b8b0c01045d825ec150e1ec70b938769c2cce1da3186287e7c2cda0a6d04ef82e7c47120b610fb38e964108130c58600859243aba175317828277c39e6146d04b68317c173e0b610a70853d410820b69141085d6c6972082f0fad8308c3ece0b3d0e9982f8c3cfa28450fe4879c4293a1e2c9422c2824152a17890fea875c4102a159893c2c30043d7615bb05dd8556c3eb60adb0ed38599c2eb614e70b518210447120b611b42c277c12da0b9e9d42cac142d462105062f851b43f5a09df0fcf8bc142cce2b791042c556c3d7638a89782c75743aa6155304f188442560b0c010ed385e9c2ab61f5b04ad87aec397608411c5489aa2420b0c010ba9831742b862af904748e2a43d7615bb05dd8556c3eb60adb045d87e1c3d8e08270ed38599c2eb614e70ed182104471209df0b36825b43f3e0b9f0ab8829343d6a1f890afa852b46df30c2d0b1685acc2d392af986008c5e43f3e166d04ef8ade447120b670fb38539c2ab61f5b056d822ec2eb60bbb14bc4ade6180216670eb38556c15b6095b0f5d85aec52f326a904204c5e6180216490eae85d4c75323559045d852ec39760abb0b5d8556c16b61f5b0a6d82b6c12b61ebb04d38271c3d0e0a470eb3821044712157104ef873cc12da0b9f0f5a82da42bea0a75059e8d2e43a6616231d5cc2f8c3c5a149d0ed987f24152a1fd49a5cc29242ea60a230eb9820bc3faa160505a8853943f1a156b0eb585fcc10161f0b05558212c3fa209a505888c4e62aaa21398e8a823227c7317530aa18fda413be146d0b36825b418be1f9f05cf8b264415236d904918d76471523a991aac874cc11760abb04118556c29b60b8705238ce026bb31ebb04dd8556c16b61f870bc3877d414ea33809b6cc300418ba2a591aac823a471521ebb0add8556c3eb61f870f638209c3b4e175b0ad182104149a15710f5a85a743f1215f50a56830b26ab30c010b248212418920a090f38855c45cb31fc90420856ec74b31f5b0bad4a966180216490eae83174117614bb0e5d82aec2ab60b5b0fad8536c12b61edb04e38309c2f4e0a4704208568c2ae21eb50526857d414ea0b3d0fde851f43c5a) (ReplayFast.packedGroup 6 0xb5119ae8ce743fa21f0b04458722c2fe6080b0f0587a2c16960a2b0be582eac14d6179b04f58d8f414ba1d9d0ace823243da61ee50fa185ee44c5a1d0d15a9c286429693353845782b5c2eee159f04ef85dfc139e16ff05ff82afc123a171119ae88b3470a53a53970a87e1c148e155b0a6d8256c3d760abb1f8a4e14e14920b5305a88ce7449261fd097c9c759c502a339493c9c292416a60b6912f18e04c17263e130f7b8203c3dae15f7047b873dc141e090f0bf385fdc2e22091d05a88cd74673a1fd111668924e3e16088b0e4585fcc10161e0b0f4582d2c14561e4b0bcd827ac6c7a1d9d0ace823243da61ee50b1487d0c422714cd04594f84e3cda1ea50e9f87e3c2c5e1f9f0ecb85adc2e7e14bf050f8b18a48270a4d17f14e04e40261d6d0f3682afa402717f70b368743a5fc71d5d05fa877d4156a252c95f1c7e1c148e155b0a6d82d9c2ace2c5492f1c5d345d463ee294f1c74cc17c621e38f8e82eca7dc70a4905a98c58c3dee080f0f6b857dc11ee1cf705078243c2fce1d0f05a8873cc673a171119ae8caf26ec7363d052e876742b3a08c90f6987b942c521f430bdc8aa041432147098b1c75b43d4a08af056b85ddc2b3e09df0bbf8273c2dfe0bff1631c2e8416a2083119ce87c2c11161c8b0bf98202c3c160a2b0f8d85a6c14b61e4b0be582c6c2f3609ab04f58a68e459a31a38524890747c86368c9751c29242aba0b5305c98ca3440ba33e51e168599c114617230aad82d9c2dce242305f685fb43fda164f0b2f821fc12fe080f049785c4417420b51169687c2c111617f30405855ac3bd60a6b042685e343c1a150d0fbe82af417b934238a4e82eca48470a490aae82d4c418622c30f32825943aca0a8f0ef782c7c153e17cf05a885c443fa21f0b044585fcc10160a2b0ef585f2c39f20bb904dc859642d7a0bdc9161c2004149233430af0877843cae1f571e4187f4241870b6d0e7b8bd0e39d60b510b888282c29161fd099a1c200414921ea5182182cc42e620ba114a1cb4b462873b8d0b444850e3f2214a89f21c52442aba0b530f7282c742aaa1629058a826c43da61f43045985ee4137a14e29821c20042aba1fff05d08aa0c13ba15dd0bae873743e5e2d2d0f858522c2fe60a0b05f98c60e2d961e1b0f81878e412720a591d41c286429012a839841874bc5a5a3c838f858722c2fe61e0b0b4d827ac4805308385248557416a60b51041887c2c11161c8b0bf98202c3c161f8b0ab585a6c2f9609eb190187674435a08c90fc18290c74071ee50e8882ee2640724031101c557416a60843062182132480722cd18364e00e180216490eae822c429620ab10e6487b2445fa09d70eb6879b43eee1eb7102e89f7467ca16670f338556c16b60bc7179685ad4167a1493053a876b245fb1d5d0ba983174189208bb0a5d82aec2d76155b05ad8536c15b60bc705138271c184e0a470eb3886543eee166d0f5b89f7453ea16b5059e829d4135a1dad0f398217254fb0c010b248bef4116215b70fd6871b428da1eb704eb87ddc701a0c4897dec292416a6203d0e79851b42cda1d6d0bcb826dc137e1e1f0b5f82efc18be0c4f0f1782da42e22335d05a88ce74657b1fd10f858222c391617f304058782c3d160b4b051585a2c3c9617cb0535827ac6c7a0a5d0ece8567411921ed30f72858a43e8617b91540874342a8214709b1ec292416a6095d0e8e82c743da608c9058a85f0c13f215a914c0829642fe1203d85b48d7743c3e16bf1f4e49f76149a3acc9deec20041336335d050582444181614809aeec7eb438da3a5d172e8fa7263bb08010524855443ca230dd0bf982fcc3f161481046485684163a2d2d04ae8e37639161e0b04f54c37610020a490f8582bac1862095d0ad082c745201335d840085a6c133617f3050587c2c18161fd106188794443393e5d912e830025cbb1ef70acf8c3b4143d3a5d8407874fc61da177e912ec7e1c148e155b0a6d8256c3d760abb182ec9bd45a19205d8fc38291c2ab614db05b38559c4ec92b9d85e182f72673b08010fc58312c2fe60a0b0f858302c1062319d8b50886762b4214809f4ec292416a633ed0bcb826dc137e0bbf062f878bc2e220b510fe887c2c11161c8b0bf98202c3c161f8b051587c6c2d360a5b0f2585f2c17560a6b04f588b34483a0a5d0ece8567411921ed30af2858a43e8617b90e86855042c32341d8466852d2483b155d05a9825743a3a1ed30be182c5413f229810a39873f4162533ed8fd6871b4133a31ed177685bfc141e30ed0b9f4c7b617fe14bf18768243a5ddb0a4905a98fdb459da30ed0b178765c2d6e2b6c9676c292416a608af056b85ddc56d930ed99468e03450d93f6d852482d4c3dae1cf70bf38adb616a217110fe887c2c391617f30f0587e2c1696156b0b4d8296c13d622cd04ae87474163a1ed3046485f0c162a0c4d0a3982cb42b51286d9e568300260db0b530ba98cf942cce1e670aad82d6c16ce16e70573886b412ba1e1d0e8e87b4c2f662be50e99486b616a617530f4e856743da60b330e998cab63e2617729156c9e042acd3cad9d068b432595b0c010ab085184108138ad98b283002515b38a91856c9bd46ab120ad8eae8a4b478592f2d84e38309c53e9272d8e9c87c6416792b2d853e82cf2665b0a03059e48cb66f6a3b4d0e9c4b4b62e2209050618494b614ea0b3c9c96c2c441861292d86238591c3eb60adb0bd3853ec44e9262d8ea18258c11652a2d8b498208c2ee5222d8af2822ca785b176d05fa830042eda3bcc9c16c542c1495282d8fc38311c2ab61f5b05b385e9c7b9927cd85fa8ef3643ea2bcd8f5a82102679b17f30ac548f363eb60c469ee6c768c6d8215a29ae6c55743e8608b30a86858342ac61ebd0448852d26d9b14e904c8854c2759b1cb505fa4ab36167a1c99042048b3616a608f30a7987b4a699b16490fbd823ec2ab614db0f5d82aec71521fc9050482122769b0c010eae87c642e323d4d859e853641081354d860085d842cc2084094a6c59242ea60c5d05b285d942d92))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ef0f4f8be6a574f2f050ad14ce9e18ba16b504f18754c2cce1e670aad82d6c298e09c7061382d346d4f169d041649a9e2f3216789d53cc29c3f0e205d0aad8e1ec75761ebb1d6d87e5c28da16d69853cc09c17ce0a170a4b85a5c29ae2f9a9d93c757416ce36270aad87e242cce15530ea98278c3f9a0b3d0601857d27c4f16b50aba857d26c4f1d5d05b385d9c2ab60b5b0b3387cec2aa61d530f848e09e13c61c93059e4c09e5f7626fb04448981c75760c011c238556c11761ec7041389d1c3cd238a90474856ec3eb6175b05638db6c10821dc11663851b42b3e0bff04ce8b3b2598f09b70fdf8787c177e0c5f062782d4472161cf319ce8d91a4e8f230704db87efc3c3e0bbf062f8313c408e0b6905a88e42c39e6370d19ce877046c8f3c47052e856743b3a30eb1dee8da6a788f3d0b1623c5fcc3e1624478b8887f42708f1ebb1c5488c1c408f09b70fdf8787c177e0c5f062782da416a2390b0e7982694673a2e87052e856743b3a30eb19ae8da6a5d0f0a490b248f42c12ba17f30f0e82c746f561f0b0555823242aaa1fd10e54853942c221fc90f3883124295214bb05ad87eea460f146d0acf82da47d39350786008599c3ace155b056d8256c3d7616bb1c548c1724c0f328d1c068ffec4eca16670aad87aec700e38a914364e01e180216490458852c43f113ffb8600859243aba0b670a738556c15b6166705dd8554c3aa609e3059e8300c2bea1fcd062487e24296238a8937dc2da470f60b9319bd871b43dee090f04ce8fdb249f717530b5185b0c3a6617130bb94fdee3b4e17a70aad87d6c16ce096713b24cdee136e1ff70f0f82efc18be0c4f0f528b18a52f71f0b04458722c2fe6080b0f05828ac3e36169b052d8792c2f960b1b0bcd826ac5345387b903d87fdc3ada1fbe903dc71b428da1d0e97ddc30043aba21f505fa877d42d6a1eb5059e87ff42b461da70bd38556c3eb6095b05b38259c108227651d5dc56dc28da1f76995dc7aec1776155b056d8599c29ce2c549c5dc757417ea1df50b3a829d45d6a0b3d043e8768a76770a4d14168904a66770b3f0fd687afa7a771fad048f4b4ee29ce27649a9dc757417ea1df50b5a894b2627737c10fe8484ee2c4616a29f1dc7aec6e1a363b8aad8782479313a3b86008757471521769047487aec137615bb0aad82d6c3eb608bb0f638209c2bb6163b0be385d6c158e16d11b6d821043c1216750a5087e242bea09cd0b5a8ccb43b5936db8ab88f7d43f113adb9c548f97255b716490ba983074143a1eac966dc30143a0a170504428775417aa17550e6a87b5452b609e105f38285c292e1697052b8555c29ae2f9b048b4e56e13b21e0294adc896c3bda0c5705db8793c2a3e1e5f0e3f875fc5f36152e912dcefac2cca08970a9b85a3c2fde1d1f0f8f87a7c3f9e2f9b85b489e6a6f3714db0ab349e6e2e223b9b99ae88b346d35339b8f5282694394a09f70ecf8966e155e399b8ef1875c463371d5304a28fa6e3cce2e9b85ad8581a6d370a490aae82d4c16a2390b0fe88ce743e16088b0bf98202c16960a2b0fd5855ac14b61e4b0be582eac14d6179b150d829742b3a1d9d1a7587b4c119216290fa1822cc2f721d0d0a6687af456a52a1b852482d4c12ba0b1d0e8e8deac11921ed30ad485f0c28e609f90626874b42dfa22ea9df5ca9f4125a380313c9822245f26219515198e8cc2e9a3e5d1d4c8f8cc11463baa9b75c5f0c28e609f906268584c45d70a590e3a4f3ae2a060bdc9675c23e42aa934eb852482d4c3dca09e510864c3ae10020a490aae82d4c29220891046487e2c10960c4b052585fcc10160a0b0a85876ac38d60b9b050d8302c2fd61d9b0a4087b4c14b209e50fa18d7341166262d0b4687a342f2608530f7e82f725f5717e305d94deae3a2a0b1512864eeae16d23dab04578bd0c16d93dab8e79826944b5535ab8f72855524b57080105248992c3c2e1fd70be7824bc105e0b0f0e9787cbc2e223bcb1e55c25443aa2352b186e85fcc17e61f8b04e585204119217390ad0828643dca332b969688cae1372088b1695c202c2f95352b840082d4c14ba159d0ec685634131a342b0f698dd54133617f3050587c2c1816219d16964d0ae13ca1f430a86871ac12d617f30a858272c185627cb8b9c82ee277970a4919ce8e42c3fa21f0b04458722c2fe6080b0f0582d2c1396169b0be582eac14d6179b04d585ce451961d9d15998232414321ee504dc4a32e14920b530ba9825743c3a0b1d0e8e823243da617b30b8a874cc2b5215550a788739410921dcf0a5d85f8c16b60ae705d94992e14920b5305a88812c63160bed0bf68215c3b6e164f0b2f8e42c12b9204b8aae82d4c3f060843052185c443fa21f0b044585fcc10160a2b0be587be42b2a0bb898c5c20041492155d110582c042bc217e10ba487d5c2c0209010fe887c2c111617f3040587eac2ad6169b05d5829ac2f362b331585c21342f1a1f7d0e3a4f42e3d160b4b051585a6c6c79390b840082bac13d617f30f0582fcc39161fd10418854442d4214809105c3004149216490eae85c443fa21f0b04458722c2fe6080b0f0587a2c3f160b4b051587eac2ad6169b052d85a2c3c9617cb05d5829ac2f3609ab04f58dacc656609771b3987a7414ba1d9d0464820a43dca16290aaa85ac43c2a0c490f77822ec1212155b051d87aec28f615070fe4859a415a21d210b3a854942bea099315724d9ce149216490eae825743c3a0b1d0464872a43a2a15a90aaa853c439ca08490e37822ec29761d710aad82d6c3d76083b0fdd8271c3f9214a90fc887ad42bea1e2d053a87f8c167936b3852482d4c3cca09650aaa4cace10020b53149987c043c0215011599825743a3a1ed3058a85f0c28e60c4d0b09871d256670b53052e856743da609e50fa1898b4296a1d0c9499c29246ec60b529099c586417b93e33970a8f0b46ab2263390e08256a74670b6916194a8ce1802164905268e94c48252c33852482d4c66a61cf30b36874fc3f1e162f0fcf8765c2d6e173f0a5f8287c2e22) (ReplayFast.packedGroup 6 0x155319f289d9c4eca1e630ef18278c2e2e17671d938d89c3a2e0b3d0f9282d6c2b2e1f890501877ec2f4216b10efc8245c39ca0c19062c8311418722e7f85958202c1595267f8eae85d4c587e35071c5487aec2b760bbb0aad87d6c15b61da70a938539c4eca16430f2185a8a777f1fff0aff85d5c393e14ff1a838a6fc767e38bf1c544a6fe180217530bea82bcc3de61d3305b387d9c29ce155b0fad82b6c1176175b05dd8c172717f15bb05dd87d6c15b61527169d4bcfe3c4e39750aad8a1d2767f22f518764acfe2c92084906248582418121e711b8687f22727f1f59046c8ab32627f0a650fd2859ba7c7f1f5b0a934b8fe391e0a930527498fe4b1e09669d1fc218410812a3f8b2485d4c16ca1f6512cd4b0fe3aba17530a318543c6a0e1d52981fc583c3dfe0aef1a838e6026fbf080105248557416a60bf30b8587a2c3f160b4b0515855ac3bd61f1b0b4d8296c553e16eb04058792c2f960a6b058d85e6c673e265f046487b942c52255f0f6985674162a17c30a398313413f214fd041082f74290217431f374957e2aba1f430bdc8743411661d850ade8733429c5265f84008557416a61d9d0e8a884bc4f3e1ed304f287d0c2f721d0d04a0856f429021fc114c749e7e2aba17c31b4f851ca673f0a490aae82d4c3a3a0b1d1bd58ae343da608c90be1851cc425e369f8626827e4165a36ae954fc292416a6271f1a0f8267412ba1d1d058e8deac3da608c90be1851cc3a5a212e938fc292416a6091d04ae876742b3a08c90f698d3ac3e86221f0f05879ac3a1a08cd0fa6858a411661d4b0a858316a443f154b042d8844c2c51341f84008292416a6241d0ece85674571a08c90f698d3ac3e863e6f0a40829644dde156d04d0821d4475e0c21040582fc42d562eef8f92878542aa926ef9dd78d8bc4ede0a6b0b35879ac12d6080b05058782c2a1616ab0b8d8552c10b60c2b1d5749dbe2aba1d0d0a86891bc2d1a08b3061087af4291214b50b1485eac1416094a9f37c2004143217b90415830ac3c16150b0aa5825ac2c521e410e86491be2aba1f9b042d8282c3c1617ab0415852d42b7a17b89dd7c8ebc16da080b0a7548ebe2d161e4b0be5829ac2f3616290bdc87434116615410ec2851c26d5f0ac5057e82c4a755f0b1d1f2187b94151216289e57c200414921f0b0475820c43fa20b6d0e448544416220aa10a4087fcc1816080b050585d2c1896292f0464494be459a2c470b4d4a4be3b3a1d150ad4484be3b3a15a89f17cf23c53ce0b6c9b17c20043d421da10a404a8be10020a4918c785cc43e620b5119278a93c2eee09a50eb687b5c4f9e388d15e749f3e2faa3a9917004af3e3ada1ed714a78d4ec74763e3b1d4c8a2b41176155b05bd8541c178e16e710a78b11c16a61753051587cac3f56156b0b4d8296c4a9e1ed30599874743a66095d0f4e88d3c2c6e090916a748d3e18b21e150b624b53e3d261c951b474953e2b3a0b151b754a53e3f0e20851f2e4853e13d61e0b0e458911a6c9f1d331327c5b0c102a15789527c57cc589d324f8fb9873cc2eee2c4f94278af8c496d244f916685c4466b9284f8ba98789c2a4e29f10aad87d6c2cce1f670aa98754c3e262c109ec7c2c0c79d52d8f85ad852ea6b1f1cbb12c7c7d6c2f4d398f848485492531f28d705a94c63e651e3c9690c7c7a543a121e931b47ca8b4175a15250b3a85762651f1cf30eb68f23e16a2390b19ce8d91c2d4208310f858222c2fe6080b0f4582d2c1456169b13cb85a2c3c9617cb052e876742b3a30eb14994c43e172633e50b338799c12ce15670eb38556c16b61f5b0a6d82b6c12b609db0f5d873ec3ff6148705e38289c114e09a705b3855ec13f616070f5382b9c2cf61e870bd38291c2d76353b0f268d79c5c6e3cf7117b854dc2fde3c96917bcd3dc2ea53cf78ba987a7c69ef23b70e9987c4c10020c010aae892dc576e2607045c8ef5c2e7a16b50afa85ed42cea084106208b9dc186a16350afb82e8465c92e778400855743ffe3c970e6e8243c16a21ea505d0820c43e16148b0bf98282c17e616cb0f0d852043e060a590f1c4aede2d2e14d713cd48ede3aba175304e982ccc2dc637d7059e825f414ea14930afa82cd43d6a3cb705f385a5c29ae33369e5bc30042c920c5d1e1b492de10020a49059885cc417ce260705a887b5c3d4a0ba118a1820c2666f0b5305a88e42c673a39170b50820c43e1617f30b4d8cd544f2d2e378b24831743b921cc90f648e01c15d238029e1bc21046b2e1fc9042e83054293a0bad05d985c8412463ab09bebc75742fba20d69debc30042c921d5d059e829d4104615f50f0185a8c3d6a09c304208d65c2e421ed90fe4876b42d0a36570ff287b34139a0945049489a9a71af09990ea24a35e6aae260d1bab4835e2ea609d30461884ea6eaf155d1aab88b3412ba0aeb0bf9855ac3bd62e569aabc55743d36099b04058282c3ad617eb172bcae7418993657860085d4c48ae1d3304118780c2d4617211c308270a48af1753062e8274c182a085d0fea82eb41612099493cbc2d2c14561fab0ab585a6c14b622cd150d4d65e2c921d5d0ba985424175a0ba90e34829a42f3a14a10fea874cc100615b30b514f25e16a2390b19ce8a79c16da1ea505d08a5ec10613f178400829242aa21e510a4082fcc181617f3050587c2c189625179210830c2722f08010aae82d4c16a2390b19ce8a79c16da0ba1041887c2c111617f3040582fcc14561deb0f8d85a6c14b60a6b0a4082f74459a241d0a88829742b3a1d0d0ea187b4a6bcf0bb70f2f875fc4f3529e78524823ac39d617f30505828ac3e36169b052d8522c459a241d0fe887674484124e786008769c2f4e155b0fad8256c188e31c9042049d9e3aba15531c138754a66cf306719338e99c62ce396705b48f99a72cf0a1f0fd68787a62cf1f8f0fd68313a7ccf366704db89e6a6ccf1fad0b5b89e6a74cf0bbf1533c7eb4297d3267862f87eb43f3d3c679e1085a8a58cf0c0106248212414e2160904204c19e2e9a3aa70b32854dc2d1e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4f0b8f82d7c28fe0aff0fee828f43fa635070ea98554c16d21e630ef1821bcfa6216a30602874142e0a1f050baa87354165e1ce5060c87294b2617d318ed385e9c2ab61f5b0f5d8719c397628ad159f8764ab2630c010b2490f4415de303f159f822ec2976155b05ad8256c3d760b7b0ffd8541c298e1edb0fdd855ec138e0a8505a687664cfa250310420857642ae20a25060487f2490620ac10f94830b2906315c10ee6852a2a0631dc10b048ef74144a22cd042c94f44187217a1061f59f4639960acb0bf98202c3c560b2b0e4285e12a7a31d7531e8c5c446d3543d1840087854d40216a10ad08ef74290222cd05f985554b3a317f305555a746180216490eae85d4c767e09e10ff08204418220a1105f38285c292e1697052b8555c29ae0a8104c082b2413924be10b8b9c04440ba380d1fbd8212418921d710e8b85c94f02227650b338799c12ce15670aad82d6c3eb614db0b9d82dec2bf60bc705138229c2dce157b04fd82d1c138e1f270573824ec3d0e1f47047d87c24125a649104e982ccc2dc6485122288541416d24691059e8524cd4a21d05048b82764d4021e030bd0829d42b2d6a51840085a8c2a861ce5060c85c44d80217b90b5085684179614813228c5fcc17e544518ba987c142d4615b32ee0521463aba1753062e8570cdb221f050e9c8ded43c62264f040182f643f3221810afc859f43b461fd50ed982a34105a094d2ec8c52b42be96d918eae831742a0a0b69234882cf42ffa1ffd061182174122e0b510f568a604139a0a2b0afa85fcc2b2e1f0b0bd0820c28d2308c3314885c1439aa159905d982f343cf9629193278566439ca1e7d2a0085ad42b2e17a116965924616a617530e9985ecc3e2653110ae18288c122e1e150a8282da416a229810515858ac2fe6080b055587a6c459a1ed30b7285552a6231d5d0ba983174dc221f050e9c8ded43c6216a30ad1851f4167a1f990b0187b0c38f21fd505b987ab4129a09cd0afa5b8462a0a0b6929089e84413b216950ffc5e8462ff2091714ff8565c2f426a00a908c75743a0a1755048b827642ee66a01055685e843c0623f50acb5e04616ce36270aad8599c67c970118ba98789c124e15270aad82d6c3eb608bb0b3387cec3ece08490ea98554c66121f08a5f0c5d4ca64255e10f138556c2cce5de18ea98554c2dc675e18449874caabc31d5d0ba98317440ba380d1fbd89d9c10920c490b338799c12ce15670484875c42ab60b5b0fad8536c3f2e1d1705bd87fec2a0e14c705138229c2dce157b04fd8221c3b0e09c70f9382b9c3d0e1f47047d82a14169a64610602874142e0a1f05044285d5439aa09170acc8729418320b692d309b9842c4a08590aec8580cd2c208a33ab0981043a657561862e85b8c17661f1d05e6857d4129969618efa8565c16a217a130b0c20c418727e618a458282c2d956e618eae85d4c11261c930e9982cf411867260ad30c75742a4672213930c75742ea60b3d0aec8278c2c4a1e7d044982f3417661d32b230c75742ea60b69245095a843a6616e31327824142e2245a12dd0874e46f6a1f990b3e82094105a1db30fea56e863aba15992ed082cf411861e7d0b5a821b42b2d5da186118245c66ba0b5111668c4ec6fbd45a18eae85d4c2d4615a30ad9826cc11861fd5041682cf4184a082505da85dd43c0556a18ba98317413a61c95044987f542c4a0a152c5091284c08142a18b758202c2f355ca18b4d8cd742fe615110f858fc5c106144a185118208c2bb158a18eae823644e5948a18eae85d4c18ba4d210e998725411261f9d0fea858942ee60a1504018db0414460b3d0aec87c6412f1532185b387d9c2ab61f5b0b338549c4ecd4d218eae85b8c15861f1d0ea98a7c42cce1e671c068fdec2ab60b5b062485a8c3ff6150705a382b9c3ae20a8d05d982a14136a1d55059e9c886100617fd0b1258886180216490f34873a43eaa0ad50eea85da411d2267f04f087f8410220c1105f38285c292e1697052b8555c3aae14d70e6b82a04130272c0a3e0c75743aa6155313b28278c16ce0b3d0aad8280c3ef637b4aee0c5d4c2cce1e670ab38556c16b614db0ffd82d9c2af609fb047d85a143a661d391ccd8993c11861f98a760c3174ed83094d0ad155b06188a1d2b059585fcc1016169b0b558e7fae58317530bec85414a6821e2704938549c53e2155b05ad87d6c12f61efb0fc385a9c2cce1dfb0fb38754c2aa61de304f185b8c3a2e40010e998270c394a089313ee873942e2e4e010acb54d062ea60c5d102e8e0347ef626ff0b338799c12ce155b05ad87d6c16f615fb0ffd8541c170e14c705e38289c16ce16e70abd827ec3b0e09c7061387a9c15ce1f47324085c5ca70209d304499010412121e8905a69c1042d3a2f2d05168778c13c64001398082ed2e0830c5d37c0981063f3a1772a020c7e243c4a1d7105425be063aba0a23041182cf42bb209e304da85494d70309090f4482d342c5953818ba9874cc2dc67401062e85c44ed0215970bd08b4b41116080b0be59c6049303094d0ed15c6062ea615430461826cc55020bb50e8b875c43c597681862e875d410ba6a810ffc8ee6c122d6a81ae4082a4c6a760909049187e246fca15acae40dd20418463367048b5d2063aba3e27059e592062ea60b450f9285a1473361d172000873949c02159713ee85c44e6021d330599950043fa20b513d80c245c3ff21df92580c308c3bb173018eae85d4c13a6750119d382cf4da0309c32680c208c2d45750184968d4ec3e2649010b518288c53fe0916a480c757413860923043e8278c43fe17730f96857d29c0317530bd09b0043a666a01048b8288c3ff16a01862c878544ffd72018eae85a8c10460b3d04f1826d43cf96c018599950045a59740185618878aa8030b530f858722c2fe61e0b0b4d826ac459a1ed30a8a8555280031d5d0b3c855e428fa179893ffc739418320c3919ffc732c2d9617f3050585a6c3d5639ff91668555253ff1d7513ee8c43a43ff1d5d062e8530c10fa36a6937fc75743aa6) (ReplayFast.packedGroup 6 0x38a920cc5c666182a0bb2a8ccde4642ea561998511874ca83330c010b248212418920a090f0487f2414e20840a34cc5d4c3aa6155305718b6c29533166710428be4aa53308010aae984643e16148b0bf98282c17e61deb0b658520417ba1e19344cd94642ab948998528877e2e133159d0626542663e16088b0bf98202c139617cb2a8c53c6639ca6718bb8cc73942e226719aa0087f428e33155d0fff82e841062148b050585b2c3c360939061c85df43e056d198b888ccaa9a331d3f0f368203aaa33173904dc594661272177d061c5e4662ce615730f565a46638ca1d3911c48de6c11f56119840082924186208310a8882c443aa22900ab0cc300414421e2104025e86611920b1d0588825743fa2155d05a985674131a1ed30f06854342bca0abd1a0e858a28833155b0f135e066108216750b7a5a0667c2a1666a40cc556c3f0d70198618820c42a223f16a00cc2fcc29017fe98b8a87b4abfd30bb30516830542fca08f0abf4c20042aba1f0b044585fcc10161deb053582f742c6a1e0ca1f4c30643f5d7de9860c871babbd316490ed487ea43fa975e9912a85b2aabd337c10515597a6c8a21f0aa2f4c75742ea609e30b718dc0293d316493f74878b416521e290fea5fba62c921529045487f529dd317530ea98554c5e0a16e30b398549c3a664ae98fad87d9ae5d316232974c5d4c2ae6167305d65f3a613a267692c74933a62cce15670aad8536c12b61e2727d4563a63aba17530aa98bc142ce617fd0f138249c2ab60b5b0fbd8569c74021622b3b4d0da43c4e155b04bd87dec2cce1d390ea98778cf35143698eae831745e0a09670ab387d6c29b61f470bd3823ec148e1d391bda8dfd410060b3d0a3e92602fcd3155d05a985e8c3f4608630f9787bbc38de1e150b92873943d8a17852934c7cac2fe61d2aa134c7e2c11917c69852482d4c18160a0b06258266c11921ed3057285454db5168698b24823c429920b290f148c95280d316490ba982074143a082ca7d4c23ec465977a98ea08222c10160b0aa3d4c29243f160b4b35d4c84bc11914ba984e1851f43a7153a98e45950043c1614f304d585552db530bf3060585fcc14160aab22d4c266c73fd79a984f187e62b3531ca52df8825bced127a0933649b2a43fea14b906008739487a21fcf22248556c12b615fb2e545aaa618020927059382d6c15b61dfb0e6d972a6df120840b654c3004941278a936148210460026bc8bc54c7574c2522f050f338559c16b614db0abd87c9c148e27dd060f85e84a65215990e7298224167a09e304da8530c3cf953298aae900043d8616110f3c830c4103217990f858522c2e7a17f30505877ac2d960bdd04ac830e2c2531e270a938556c3eb61fdb04bd8751c2cce09470ea98278c2f9a1fcd0bcc988a43d861e78b114c2e442fea0a8d049187232d8531d5d062e9af243c4e09270aad82d6c3f0e17470b538769c2cce4a4905338754c2aa609e30fe685ff43b2609c30ed1825342cea15f4b5e4c75745e0a1e6704b382d6c3eb6157b0f939d9243e8e17a70acc873942e226089059e8278cdd9215432f848aa042b4217cb11e08b4b2dd930c5d0ed1879f42d6a094cb364c3004f3121dc137a4993245e0a16670eb38556c15b615fb0b5d87e242a4217210efc96822c9931d5d0f138249c2ab60b5b045d8599c14ce1f890aa9878242ffa1d92b7a4c20042aba42490f138249c2ab60b5b045d8599c3bf60a670fc48554cdf1214f10f048284c3f9e1d930f0a8316412fa1dc50f95822ac2fe6080b0e6587fcc17d6148105ee856842a320c38bb24c20ec2af609fb31245192613c61cc30ea9898fc2d454a498fed825ec3df662498bc890002849314b90e729412487a21fcf37c4857ec2ab644498b538769c2cce16a30ea98278c13855049abc48556c2bf66f89204457e26479a17a6b7c4c30043ff21d2105fc55e26180208bb0f638769c2cce1f890b518568c67ca1521058685c34185a43d105a687f3c398e1ff905ad877eaf3130c0104208256c3ab61cdb0aad82d6c15b608bb0b3387cec164e6808bb44c30043aba1c810620855c4d8127a092c848550ca6127f090a5c87394f112155b0f1382cf4c11243d1244487f3af11316db04bd85a9c86e14889851d857ec39a21ff8b044c308c811343d10fe75fc262c225f0984008306455020bcb0be585fcc10160bf30565852042d421e59061c54c263aba09e30eda8530c28fa1cc30ea98799c16b61edb041d821442b8159098eae85a8cb81217dd04f18754c2cce155b051d82dec2bf609a70eec873443bf21622bd04c7414b4131fcf3504c739487a14a098f7d827ec2ab60b5b0f138799c5e095c098e729c022d8131da70bd38556c3eb6173b0f13872ec12ce680999f287c243f1170098eae85a8c87a21fcf061182cf4124e0b5b0b1d85dec3bf61cd10eec877e2b7e31d5d05a2996c43baa41710ab8933c44ece16670f338259c3ace155b05ad87d6c15b615070a6387b6c2af609fb04e38309c3d4e17a70b5d87e2412120b4d2cb890bc42d4652f1059e8724c10061624a978c278c3b6a6b80a178db3c486e209e310ff5b3c6e6e20c00a678c30043c4e1d270aad8536c2db608bb04bd87bec3f0e17470f638209c2d4e1da70b3385b1c3f121d5304848278c169a597136b890dc4e6e316790f618270453e943718ecc8270c2b6a15c0b6b8c31743b4615791b6d876642b8215b504a6565c618020ac106168a7d43e1a148d0ed1505c6180248710f138249c164e155b05ad82b6c11761f870b338741c39b61d5304208798c2c121f89051287f3410b208a10afa8307c2f421ce5060c99f44187148718600875744ece16670f338259c2ab60b5b0fad8256c2a0e14c704d38271c184e17a70420858243c4a0a25050182a4c39b20b3d05a68278c43fe213ab2d8c3004836227670b338759c2ab60adb04ad85aeccd6141b186008789c164e155b056d822ec39b666b18424831242c12350cad58d8884e5621cd7161f5cac63aba175334e885e0c2c861e4304ab8755c28ee)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62a58aae9b1e412717ca58f858222cd94b17f304058272c2f9664a58b9c856e2894b17e70eb682b5ab14b0a4905a98ae34163a1d1d046487b4c2e2a1cf10ad45bc962b7a14bd049c5dc96180217530f1094214ac317b25844a82a54e6496b258e5287a9415ed73258fe494c962d0a177104a250c9612a21480be92c20042aba09e93b1253496134a1ea50e87554962ea609b30559820b2f24b0a4905a98799412ca159f0e79825742aaa15eb0a85856aadc4b083104a898462ec4b08010aae87ba4187146258b2487e943ae21fd50bc482f9446a952258464820c418627c258b28970962a221480b612cf8fc3ecd4c258aad8256ae84b0b412a12c5e242c420840a212c5fd415197825860085d4c3c420a212b0c877e414461f39040a874cabf8b1e210510877e29f8b16cd05465df1638c20840abe2c5d4c3d760b671c548a2b43a661cbb0b4a94f163eb61e870fea50f1615b614e6bee2db71445015dc58f6187ce2db8b17530a6185a8c144629e2b2e2c25d49c0945c58b24855c4fd8a0a090fe487644113a14a8b0e2c556c3c4e282cbf62c7e2413aa0b88b762c2e9412121f88bb62c7ad42ae215f505fa82e24fe8a3df50a56858b4185a149d040950b16100a0bf90e6887ce414121cc33c82553162c921d5d05fc87fe414061cd10e3482824175950c5b27c87764818b1f3905fc5fd162c921d5d0ab882e24295a29f50b16830b414fa1f2924185ad16180227cf2bfc830042c921d5d0ba98256c3d760b6704208e2a4515a1eb50ab88f55429761cbb0afa82d6c3eb60a7504e387a1c167a533905118eae43a656645854a87f228c8b1753062e822ec2d4e1da7238287e24515a08490b518270c139a09bb0bb48274c16b617c70b1382174135968458eae85d4c3f0e084705239d6642ab60b5b0a6d827542baa0b550a6a82e9412b60a3b0f5d851ec16f61cfb0afd82f1c3c4e1c6705b385b9c3db60ae7055d97a142cea1e093482853449c0a27e5059e874cc11865b98af42c30042c9208410f5a855c417120a090e6887f24c50a1f393202856442b8162858efc92c0491117c8593ee87e1ceb32155b0aea8789c767564858a329d662890b1f870aad8789c16ce2e0114165c21639ca50d8a842c77ec17f60b5b0fad85d9c394e5604a782c2d6c15cd770586008e2346fea4ef8a382c5d4c11761da7145687e242d4609bb05dd827342d860b5b056d85f1c29ce66050ed65941629ce0adb05dd5e4162d46358f05c45a4162c921f8705238556c29b61ebb055d87f243ce20b88a702c5b6418464338ab02c780ccc0b16930e99518162aba0b5304a8820c43e1617f30ab5877ac2d360bdd0f69851d42b3a1dc30626550162d861d32b202c75742ea61e99059e829d4184624e70b5185b0c3f721d3324449bfe62f3a2a2ca7fcc7f0c189977f985f1874caaff3155b045d87b1c104e28ad1aac856ec11d21f5b0bad82b1c6db60840aefcc30042c921d5d049a854d43d2e085f0afa87e1c148e155b0a6d87aec157638a93f7cc312410921e7111aa53be6108276f984ad85d6c2ab61f5b045d856ec51596af98b8887394a1321fd0a97cc7dec11f634cd0aad8536c11d2095b0f5d82aec833164f98eae8256c2eb61cdb0aad87d6c15b61da70fb382c9c5c023c66afbcc2a1414496f798b8c821029ef3165104645dde612a20830abbcc2d4c2b2a16e50ee28784c3da56b7984ad8210296f309a53f3c5cde63aa20c4ca9bcc732c119217f30fc55f5e63c325d7984008557416a6151904a082f742a061e390e7e8314c39c617330e8e87432c2f370b90524505e687720800bf3cdbee49a715e798aae830c43e16148b0bf98282c17e61deb0b65931e4f8f2091905ee8540c2ab21e38be3cc557496726c79b44c9df6298f308010a4094a643c320b03259c5e1e610020a4904a88754429025299046487864116a1db10ea05bee62aba0b530bd18218c38de7de90b8887394a13217851696874acc8a26958a1dcc5444162252b932dc82544290265e9308c596e610020a4905a98e42c673a0831046487c2c3b3a17f304ae82fcc1696156b0b4d830343a3a1481042685e343da61fc10439884baa5730a490aae85a84d2b215d10ff98e42c673a080b0464821ac3ad61d9d04ae83034561570b98ad09a56417e60c0b0bf98282c3e16164b0ed5871ac15d60c4b04cd87f443aa27a18a59cc30c4fcc20938a99cc5a8c11862a58a19cc5284100a1ddb0fad82fea9a73080105248557416a61711356c8e42c673a1fd10f858222c29161c8b0bf98202c14161e0b05f987a2c1396156b0ef585a6c1616168b0be585b2c135669590b9c90f643da6159d04ae82c741192171523d48555439ca08712bec82d142fe21fc10be0831343c721dc33becc2c0c17b957d9840085574dbb214af0ee187bc417ba1481045a858643a8143d98fa18279417715dd984e6876b2dbb30b53356c8e42c3fa21f0b044585fcc101609cb0ab585a6c14b617cb0b9c87b4c2b3a084d04ae8203455020bb90a57856543c261472b56cc200479560a48b96cc59bc2eee0bff0af787394a8021711169687f44d2b21d513e345136610020a490b98830dc18327258b86cdf7a4c8b150d9840087c2ca13217f30e8c90062deb30b5112978f2bcaeb317f31bef59d66139e1d6d047b5ed662efe1d6d04075ad6613be4b598eb6857dae6b308010aae827a42bd216f90b889c562dab30c010f60827043a89555985a88812acab317530ea98554c3dc62db0b4accc674100149598b4282512e2b355e90fe85456618320baeb0acc30643b9d4159860c85abafcb3095d05a88e42adcb308010524877843c2e2981058b519661002155d061a858d42e221e0cb92cc200414920b310f9887f5c186e163711a787394a4d20b84b22cc7cbcfcd20c590f7756166100216a1061c9c16617820830a82cc20041492155d05f987e2c3bd61481046482f742d4216510aac98582b73316490ba9874cc2b260be305d9852743f920a0905c485b343b5975998fc38291c2ab614db04ad87aec1576) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91921c6876f41596080b040d58136dd1a1e0528465fe361002155d05a98732c15d6095d0e8e87b4c13360a0b060585fac29020bdd0f2c90e362e0609190b1c576361002155d05a982fcc3bd6169b0a4082f743da608750b8185cd43a3a08b305ba85e6c1016146ab746c59243aba17530f138249c2ab60b5b0bdd87b1c3b4e16670f9d85dec2f8e35650ad1874ccbdca0a310f8985324295208050b2985c24159a2e550eec542363aba17532d86874cc11860ab31ab282cf4138e149305ad8799c2ca55b0d8aae8757416a617b30f89938342ab616670b298798c3f7a0b3d04be9b034941a22cd0f69829742dca08b305cd85e6c2fe6080b0ef582b2cc9694e0d8eae82dec39f616e70bb987a74941a097d2d4a5283616a66c0d116687b4c3a3a095d111092ad2d81b155d0b4d9b2d41335540daffa82c9416aa1c65043285e94ac32204d057b85bdc2a0a0c413bda57fd618ba29651427914d467c957f58b24875742ea60c5d044496ad416ce17670fb38539c2ab60b5b0fad82b6c117617bb050382a1c2e8e1ec7041385a9c3b4e14670b33877ec2eb6080705638549c177638a9335a9edd42be60a650aa9917543f7a0ab32cca82cf4138609230e498524c2d0a0b4d207a8727418261de50fea82a543f9216710a54829e42c8940f5860085924c36a08410ba0823042f1229f50a649e042f6eb0b69333a858fc173e0b8f041f8207c132e1cb70bef824fc39e6166d0a829b8943e16088b0a4585fcc10160a0b05f98272c3bd617cb053582c6c2d961c9b0b9c91252cceb0c010436825b43f7e177f0bbb8277c139e0ad70acf82ffc2dfe15052bda823542daa15d50f119586410820c410fa085d042f1209090b42857bc2c8a1f250b379ded62e225f08abdac55743aba4ec10ae18308c167a6e250b9e87c2c111617110bf98202c1396156b0ef585a6c2f96173905ee88b3487b21fb51a269ab64e13161b58600859242c4256190bc482a5461a176b5860087584ef8966b5860087e843cc20840ad5acb80413a244b4a55ac55743bd6169b05ee88b34f06a75e904ae5b2d62fe60a0b0e6585facc96b783505ee512d616d279d50436825b414da40b50bbf82b5cae6940b5853292cd4430258350ecb8a13c2f2d5735ac1a90cd4b66a0a65259a56cd62eee159f209a52cd618ba26710ad19e4d4d2694335862e87e3c139e0c4f05328a594509e2c55229ac568cf26b09670fad96152d26b0c5d322a8789c2ab6174704a6504d613be0bff0b7f85414b4694e358f858222c2fe6080b04e585f2c4f955a3584009b8943e16088b0bf98202c17e609cb0be585ce42e221db921ec82864812944358e81878e2f06b170339d2560d62ea60a2310c0874cc3c4e15b305598556c140e166722ea8273c2b3e16ff055f8b4b4120a17110f858222c2fe6080b04e585f2c2e721db905dc8206439ca40d50b375175614ca1d52bceac5d4c2c7e0b9f05c7820fc103e09970e5b85f7cbeaa0a2310c0874cc3c4e15b305598556c140e2d2d048285c443e16088b358a85fcc10161f8b04e585a6c2f9617391166876e41772271f040c873943bbe09af206ac7e943ae21d44afaadc5542b461da705d385e9c3f4e155b05ad87d6c29b61ebb0ffd8789c2c0e1cbb04b38261c71526455049f873cc2cda146d0a8292de43bbe545505ef5c55618ba78550fad872ec100e1e070a938259cc8aa093f0e79859b428da1ddf05ef825342e8e08c70aad8536c3d7609871c548541496f254558fd298152c8ab1753053288842f0ab0c5d2c2ac7d1c129968558eae8730c3fca7115059e581562ea61d71231287554112a16950b42874cc15660944a3cac5d4c144621810e998789c124e1527055985b0c2ab60b5b0fad8599c3bf60afb0ea987ce416aa1df8accac757416ce1f670aad87d6c3b4e152711408568abd2b175b374ad2ba45c014e9584458e0842a1956958b3387d9c164e7a958e328a932b52b0b3d0eec8730c81897295861885444162249a4a14ac200412ba1d0d0a8695054131a08b504a091c62892b080104d298a9428da41792f3c975e487b240958b0c9fc568c0a1480af8ac789c2a4e155b0fad8599c3ece6558a38ac7ef416797b159c568299475a96b1584008292415d609eb0bf98782c17e61f8b0e45830c41062151105888754412a208c90547877bc290171158b2487f2453ea6ff905a65f85610020a490af085f841862088b0a458202c14160bab053585b2ca82a090ca90ac30042ea61e210510958642ff216952a0287ce2a82b52650aae59056fa4a16cb05058522c90c96815840087ffc3ada1c6d0f81871d410421e38aff2db8943e1617f30fc5855accfcb08c90ea88767444055be58400829243bd617eb0ff585fcc1416150b0f858312c12160831046485944290145e58ece8754412ba38dd05e852796116a1d40b8f2c29243f1652a523d450796178e7ee58aad8599abdcb0c010f13923942ab617410e9d823c28dcb17510e7891ea2b5cb1fff3e7285fcce5cb1ccb0b0d9a2643e060938be72c29242aba170b0fc5877ac11920bdd0ba8873c428ea15590610523962c9217530f138249c2a4e1d270aad82d6c3eb614db0f638209c3dce15bb0fb385b1c53ea1fc90e9982d34152a7d658bce8288c65596d6585ee87c0c3bd617f30b0d5959615ca09b10aaa85a24170a1f450e425c59639ca15b8a8b2c29242aba0b5d045a871d43a821f110464876741552095d3d32c30342f195a658a8c876e2d4cb0c010fa085d04c4c95265b792852d2c4cb0c5d04328778c3aa61e6705ad8581c138e0c270ea28d594b0cb1e2d05f285a7290cb0c31041882c44c0cb0a49371287544a6f27d24b7d2c29243e16088b0bf98202c3f160a6b0464824341452160cb9d2c2464127153a585058522c5a5943a58e8e9ffa411915da5848c91694187217450e425569638ca2c4d1aa6516962aba09190bc2822f4127149a584008292416a61ed336d485a6c3b3614810bf98542c3e160a4b27bc820c2f54b08010524856c4136214812952c73c41191) (ReplayFast.packedGroup 6 0x4fbd8b7694c82ef7b080105248578417c20bb8bddec55742d36099b0bf98282c399617eb2f5e878e412721e1726dec5964426575bd85bd82f1c2dce59bca2dec24e42c3269bcacdec5e74431d69bd84008557412721e39050c8596414b248bcaf5ec302c2d9617eb049c85864a17966bd8eae8568c13460bbd04e15aaf6292243d8a55ec200418020819050c8551429021f71365ec770410814cbd84008557412721e39050c8586412b21e59245ed28f417b970bd851182fe2a17b155d351e82f72817b097b050382e643a896f3db99e8b8029e7b0a6114c65dcf66b5608c8ab9ec74543ab1673d96c78581a8e7b0ac305d95ecf63c325c3d05ee5acf62d2208d104205ccf616ce1f670aad87d6c1176175b335a8cb045e81753d969582b2aaa7b1ebb131a856ec17761f5b056d8549c29ce413ca89ec5c449d2a2d2ca09ecb2047b997e3d8e7d857ec81896e3d84b8821029c7b095b0e6d8556c15b61da705938b2043b456a3db11e82002947b1feb0a408542c1215623d849c878e414325c3d8aac85202d87b155d0fff9b592e87b162b0b7c550f699ba1d5cb21ec29243f160a2b0464874542aa21ef8b81ec2d4c2d360a5b0a3987b4affbb15cf0fbb8e2b2dfbb1ea50ffb53f763ffe72e4bbeec2fcc121617f30a858732c3fd67ddcb5eec72543a654bdd8eae85d4c28c6166304a250f762a0a7d24beeec5414c5495ddd859e87ff42de94ddd860089f74124216f4b2eec75742af21d79045c85a64450149dd8fb387d6c2eb638ad101a8acd2fdbb2035175a57b762d321e78b76ec2d4410614edd8a4a87f22edbb0867056d854eacdbb1621057051b7618121e24bd6ec769c2f4e155b0fad8256c3d761cbb3b5a8c2b2f9bb1f1d17d5573763eda284eb66ec784411914cdd859e9d3763c4e15270aad87d6c3b4e1f6717008268a91bb1ffb0a83854943a4a1da505425fd767c7e0b3cafaec59243d7666453baec300412b61cfb0afd9ed7610821f3937c45ad7639f615fb0f9c87fe2a6bb16490fb4853a43f917d5d8f5d876ec2ab614db0f7d85bec11721578a2aec7d042cf1795d85248592417321ce50f7282bdc11921de32fce9b132bcbb405d06005b97610d21772a72ec5bc42901765dbaf085892acbb1e05060c9a2628cbb08590b2c82564145e0b6f0549822542c49625d857282c743e221628ae2ec7f243a661f130bce85dcaa8bb2e010fea5917616f615070aec85492b0bb17f30ef55a176390a0b84a42ec30043c4a0925044a901763c4215d8bfcec758c3da55f9d85f285dc43a894f9d84248b19c5081579d8eae85d4c2c861e430f5156e76180209611d1f52e7612b6175b0e6d8556c3eb60adb0ed387d9c164e3880bacec2c743a3a599cb2cec2d4c3ffe1fb30fe15667614920b530fc585a6c51a9519d8524830c410620b1104d482322dd3b2d2d0b88938d2ed3b1e270a938556c3eb60a870add9aa7671521fd4a54ec2d9c29ce155b056d822ec17765c9d9c5485e22d93b57f52c4e912742ada096d0e8751276127e1d6d05fb56276180216490eae85d4c18ba0b930af99007412b61d5b0bad8236c39b6155b05ad87d6c29b60adb05ed85eec3d8e08270ed38519c2cce1f3b0bbd877ec2f8e16270f73856ec15f61f670b6382c9c43022a4d3d4a8568ca42a09d505aa8535410ca17a5286285b843dc217dd0ba08230416820a31040287fe42c060a030f9c8594c2d8624fb0609874cce22a14c90a5487e742e120acd0ed650076df5a163f05cf82e3c107e081f04cb872dc2fbe0bf70eb4879b438da1ddf05ef830043d4a4d6d30f6826bc10ca284f19f28599c2ab61cfb0afd82d9ca42a084104609a992c3db5f6d0a8291bb2fddb17a539768a13c67ca0a850b338556c3ff546eda3b682464b9da6aed8bf987c2c5a5972ed8bd285894509e33e53e76dfb942a0d5ced84e5878ac2d36173911669fdb410160acb0b5587394e2ca15550fe5976941416172abfb6c5f2ce2c95f6d8a8287394183268990e659b2941595476d8aae82f743bd617f30f8587814dc49536d8fff8732c2c360c390f1c824643e054d6d84008300414921d5d062e8288c124644ad05b385d9c11ce59950aad82d6c29b6173d0fde8730c11861ec704138599c3bf616fb0ea987ce416aa08650bd287814c95a09af05b78210439ca0c1906209dcb42d3a08292d728520418166da9050582454189608c8b7d6c55743aba156d0436829b43fee17e70407823dc3dee090f0507857dc3dae17f723968570c14460923225682d9cb32a155b0b9e87ef42cce1d530b2982c9410ca17a5050982bdc2dee1e05060c87394855a0bdd0ef585fac2fe60a0b05e58572cc94942ad8e8187ed4d13209590e6587bf42fe60c1ab256d7f14180144ad860085d4c43021d330f13826cc1566155b0f639dcb410821e21051091e52ee5b0c010ba0823043c59472d8600875742ea64fcd0afd877ec2ff6155b05ad8536c3d8e1667049385d9c13ce2765059282d5410ca17a5057b85bdcf45a0b3d0a498594c1566662d042083104f19a522cb316c300412427724bd16c75742ea61fbd04618b6c42ca5522d8600875742ea60c410ba0823046aca1d330bd987c4c2ee616530f4e8798c3f7a0b3d04be9283412aa08552ec685fccff194fcd860085d4ca81a56cd14b28a13c67ca15a3195d8599c3cce09670518858c42ab60b5b0fad873ec298e0b670b738271c184e1e87290a821042e8208c11ab2874cc2d2a1fd50ffc9a1543e7156cd860082c9413aa0b550a6a8719410ca17a52b0c82bdc2dee0841062085d0411820b413c6698134ca0a474cbc66c20042aba1e55106a87e2c189617f305058732c181617eb3c1a8520417ba1e59221a51d361492155d302682d9c2ece155b05ad85eec3b4e16670bbd8568c14620805042c8776412fa14930b298798c889a0bdd0ef585fac2fe60a0b057582e6c1896099b11669c93412ba1d9d0ace8232415ca4c4cb926c29242c921e1d058e852a411926c4d8e5487f22989b0b533fc687b4c14ba08b2a226c5c0c2e6a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15c70ee38556c16b614db056d87fec29761e670ebd8241c2f121e5305cc855143f8a1684a4c9c5facdb465ebca8c9c73942aa961938f7982bcc3a657e938fea825142f8a1684a749c2d4c3da608e30a8a99f428d270a4905a997af48b7a7a1305058732c159667d10fe585fcc101617330bdc878ac16560c29342e5e24e2c921ebb0ffd8541c3f920a85236e5824e1492771336d197af48b7a0a0b33095dc4e14921deb0bf585fcc14160aab06258c4e296270b5304f287b4c13367bbd3e89c282c2fd66da2b689c59242ea60c5d0454876cc153945138fad82bec3e7159138bbd8741cbcba0a24b889c785418b2155519ff878e415566e13ac2e9b68a9c2745bd0e728cffaac27151d0b145984e1896213919ff5e84e14920b532f5e9eef414161ed3062587aac162a773cae09c2454ae796c138b8a856a2982708c90f5485aa418416413859282694e0261776ac09d07942aa56813840582cac170970138f92872942c6e0c373ff1c30042c9209ed0ef1875c4751a1d530b338799c3ace155b05ad82b6c3d7614c70b038271c2d7638a90bc483024121216090fe482d3410820be536ac858b2e3c7167d05da5478e509e33e50fad8259afdc73f0d246e57b8e3aa60a2d0f3382d6c138d56e3b071874bacdc7776305888af02f5c70a652c7156b8e18327164b571c292417e60c0b0bf98282c3e160c4b06188fa3410614ce38ed385e9c2ab61f5b05b38259cb1c70aed162a5a38e14920c31041887844f98560e3b80c8812c7e2e15510f9a9be929ec733ff049c5dd8e16220b1d0a8659d8e14920b530b328799412ca1d650a4b824dc3a6e0a8f0ef78547c163e171f054f85a7cb54565638af69b98c715a095b0bad8736c2ab61f5b056d8599c3ece0b273f415b98ec7066d82a731c2004d4c614813161824442f9623c106185a98e14b21e510418957a439f1626384009b68c3bd61feb0bf98542c3e160bcb0485820c4c5867da2ac31de1f4ee8615a33f618f732a0c715ed3a515818e3dda38ad05fa5fe8ec38a1f86afd1c736c720268c2a7d1c20043a0a17cf2f5e916f414161ccb0a4587f2c2fe60831316182fccfb471e510a405768e7b1e155cb6d1d7b0c2ab94da3b24185572eb47155d0e79875b42aaa1ef7055585aac3d561fa505d285fcc10160a0b0e57879bc17e61deb059585b2c8b4a3ceb3c4156a8e92460b250f92826943d4a1ca50f378567c3dee1caf0af991c8ae94738ad29215528e2c920a93048482bb42aa6166704b38759c2ab61f5b056d87aec3d0e16bb1c5485e243faa1671276e51c8e2f5a7923040f821b414da1e1f050f82a4c12121d710aa99b48e2cce1d670aad82b6cca471ebb0b5d97272f24769233b618787ad2470a933ce15248ef04656233bbc8222c2916080b050585f2c2d966ac2bb11c29649ff156238400855745a5a1f0b04458722c2fe6080b0f0582fcc14d609ab0a40855542a2269c3045a879743e7a1d0cbc11dbf0c5a5a08010f858222c2fe6080b05f985f2cbf8762c30a405bf0e2aba77790f858522c391617f305058782c2ad61deb0b65826ac17ba15550aac859743c720b7d0abe82544189965c3850f8ea349d8579c38aa99ec54953169c38a8c85444967171c3bba19e1f42b4638813f61da0649dd15ec38b818740c17b94ec3ad6187bdaed8717ad1cb3871b43f5a50830f7b56b0e715a5ab0b561c55742c3209390f9e856e2c5870a190488826e2f9871d5104645730e14b21480b661c24442f714cc3860085924a6ba36cd0a98824c4d67a1fc8b461c256c2eb6155b0fad8769c3ece3dccbfa1cded4e8fa1d38b7a1c3004727e1d5cbba1d090c2ea557438ed18769c2f4e3bd50aad87d6ce9ba0b6704b39fa0ac6876cdd0a4050d0e186209110e8892692da871d4f0e678cffcfa495543b72187572ca871d5d04ad8736c9c7a155b056d8769c2cce0b270ad18754cec861552b721c568c3b4676438bfe91c52ac870c0104e0825c42c897a4386008ded43a720899045082102a487175324219090e3c4e15270aad87d6c3b4e16670fb39910e2b461da30ea98554c15662290a421c7574ed06155b05b399e0c12ce15670fad8536c2f4e0a4712da59e0e3aa6155311c492e0cbf1215a2a5c1c757417ea4a830efa58e0e18021e270a9389ed469696d8386009da0c2ab61ebb05b38e2a4fd0615670eb38e8d429b60adb052385aec6fa97e838eae85d4c3aa652830aa95da0e3aba1f870b3382fd43bea1d530aa992a0e38fa0c03059e54a0e2bc61ee316b250a0e2f621480be41c557418326a0127ee85ce43e7a7164b241c75f42efa1ec4bc41c20043c7209390f2c9c20e3c321480a841c29949c065ab0a041c30043ef61f870a9c82fd43bea08a115e659c0e12b61cdb0aad82b6c164e2d74a581c256c3c4e2f0511569a80a86071da726129d80aba071753062e9e1f42b461da327748599c3cce155b05ad8789c16ce09c706138f7348bd20a2d04d985a729c072c4d1c565d80e3b4e17a70aad87d6c3c4e0c473501c9f3418014a038b24875742ea615a30ed18bc142cce1e6704b38559c2ab60b5b0fad8536c3d761ffb0a838521c170e14c705e38289c134e0b67059d855ec2c0e09c70f53859ec3d0e0a47217e9d3f46a9a2cad1c568a5348bd2388110c087f24d3fa09d30eb98270c10fa49e8b4fec30043aba1753062e874cc10ba162304d98230c2ffa08030ffe9dcb410820b990b1097e74175a0a8505a68249498f942fd8eae877d443ea3c2d0ffe855d2e9fb1d5d0e5a8530cbbb944fd8b24875742ea62c4d3c3e8568c3b464ee90b338799c12ce15670aad82d6c3eb614db0f5d87fec290e14c705e38789c134e0b67059d855ec2c0e09c70f438291c3f92388110c0917a43a6616231beb856cc136617fd040187ff4bbd216f50efa87ad4ab4a38ad05cc9c9f43faa48dd05d4909f2e4fb16490a4a829a484fb168505d687914169a4c7db434828b2e8fb0c010eae8226429323d4cbc3ec99c47ef63bd53a6e521f62aba0c593500830e4290a1cbd0f62875f417b9) (ReplayFast.packedGroup 6 0x1c993e7482102c4d71d1d0fa1971aaf8d740d305b7571ae14921d0d04ae852446d19546b8600875742ea663ab27558556c3c4e47c10f338559c16b614db0abd8271c3d4e08fb0e9c9fd0c28fa09c30fcc85b8c136616c104e0878b2c7571753062e933a42d86155323e08789c2a4e155b0fad87dec150e17470add87d9c3a721d330e3c825cc3faa535d04a653aae2cce55b30b718754acd5708892d6151aaeeeba5f5d0eaa82254a6494aabbf19827442fb216490ba982da42a0a44732c85960ac3bda081d050e8587418ae0bb70f278547c3cbe1c7f0ebf8774c29724f2ab795c71b43d7d4f2bb91587f7c715a0c0f3695871b43d7e4b730ed18568cfee6155b0f6385a9cf6e609c2b695c3004396a762b0aad8789cfc560ba705ad820ec168e09c70e46830b416824152bf15c768c2b4674fd11568bc12ec570c010fc38751c3d8e4ddd0e46830b429820840b915c21b43d7e4b730ed18568c2a867f730aad8599c3aa61de30bd7872948995582ba0e5854dce38677432c319e1f440ba1da30ad185c445a5a15430ae193ba43e16088b0b338799c2fe6080b0aad82d6c145617cb05b38271c184e1ea71540886048bd20c370feb9ac2c16a279b314c09ff8c2c6d41cb8b2485d4ce7161d753ba58599416ca1f65044b85a3c2fde1d1f0f8f87a7c673669b304368a8fc123e4b730ed19d32e2a8644caaa65c30041682455ca265d264c39ca0c1905058522c2b961fcb0f558266c1062716511668b3ac2e71774b840082924ee86787d0ed18568c2a8615c3178294acc2cce155b05b388604b966784b3725857843bc20be10f0b85f443e16088b0bf98202c145617cb0f7c85654ef796e4bb3b1855b4a896684b048787cbc2e222d2d05a887c2c111617f30405828ac2f962981154087bbcffc61c6eaa25c557416a60c432b715e12e161e0b5139ac5a12e2e222d2d0f858222c291617f304058282c145617cb24c9876543f2a6e9d0bdc828643fb23f1704fc5ce2ecd1638ad05c78207c2c7e083f04cb82e7c2fbe0c1f3ba19e1f43b4615a30b888b4b45e0a1f0b0b3385fcc2ab6169b05b388b344302369b051759a2ea11671c33ba19618cf0fa205d0ed18568c5e0a16670f338556c16b60b6704e38309c3d4e45e935858207c2c7e083f04cb946caa11716490ae48307cf616155b0f139280c3f4e14db0f3d8261c52997b0b853d82a1c52996b0b8600859243aba1753062e95b4c299244fd04e98270c2d3a087d19d39dcb4f031790b8b3a82102b21771f335059ceccc26643b304448768c2b46774329219e6cc2a864ee92a198207c107e099727595a82e3aea420b0a9b9e6ccc41708892d585082ec81608973c3e8568c9dd235072a05c55b42fcd640bb3b1855b410da6bf30ffb8243c11ee0a0f0afb827dc101e284f25b99474c67ca1da30b338556c16ce218134595afce2c9217532d5882d942eca1f65047285a3c2fde1d1f0f8f87a7c2d9215c905e9830cc547e399b2cd45c7ce2ea61ded0a998315c176e1e4f0a8f8797c38fe1d7f0419915cc3fbe086d0f5f92dcc3b4615a30aa19fdcc2ab616670ea98554c3bc60a930bd7853bc394a0c1935009264c141615cb0fe585ce4e2c97f738eae82f1c3c4e33e50f3382d6c138e53733db9c75743f7a087d203452dce3b4e6a330bd354dce167a17fd0ffe8ab6afae71f0b0a4585fcc14160bf30ef585b2cc4654573860087574860615a325818556c3f0e16673b4182fd43bea1d530aa98249c3a4e1eb50ffe8778c16b614db04208741c2b4e0a670603822843e4216750b118764c150a08950512511ce18021ca10bd082e84e7661fdf060790c0c2b464b030aad822ec3f0e166705fa877d43aa61eb50fe6821043e427ec4b9d9d0ecca4865ab105fb50ece2c9217530bb287d942b920c332399556ce3aba1f7b0b5392ea2f3671cb70ab687b5ad36751b3060f855b413ed51b3bba19e1f43b4615a30aa193ba49d6716670aad82d9c430209052e5994acca96608f70ab682e3aa5670a4905a982fb43fda513cae59c20042aba0a350b1a8f062a96768b30ab6828bc2e221c6d37ac5a2ce39ee1711169682d443e16252f2bac5fcce3aba2f05059e8559c100614db047d854e28e670c010eae8307cc2664a030ad18789c124e155b05ad87e1c2cce1d07053382fd43bea15530f5a87ff410821675045087c848c656133bc3e9d80c183d7e3384ad8736c2ab60adb0ed38599c164e2ba6a319c28943b257a338f1d824ecd467155b0fad8789c12ce33e4b119c20042aba6da33c1a824e4f67a1e38ba19c5244c12554338b1f855b4121d44339eba85d4af06715b10a40560ce180216490e588275c73360a36b019c59242ea6081d050e85ebc3bc65ee2bbe9c59242ea60b650fb282abc3bc6319ab5e9c75742ea614630b31820f414de45d30ea99bb4c3bca1e6705cc82d6c2af545d38eae85d4c28c60a6f25ee8fa6c3aa551d38ad18a59414be787cbf69c30e429f21dd0b769c778c3aa63e9b0aa255b4eee863f7b250151b4e14ca5062bd69c5c2413595ad3856d85c1ad5a7175b374a92e72e5a72633350154b4e18022e590b2450b4e39720af8be69c27943e8608b2b669c24e43c7215192e615534e2aba0b530ef585a6c8aa558d38bf59768cbd7948d38e88877443ca208f92fe15034e180216250f1285c842bb14f538f38852a2eea768c32dce9cd4c2ab61e3b0ed39330cca0a3dccb9a9c7aec16ce4cc33b6e8f732faa71f4105cc5754e3ac66552b6a9c2b0c9f254d538bf287b8c1289555385f28a102caa70b6322a9c7b4c2c260bdcaca9c27043f316953bf749c66292a716490ba982dcc14d20994a0a9c59243a520b90af29c789c2a4e0b270aad87d6c15b61e3b0add8736cb73a4cc2a529d864c2ea5725384008292416621f31061b8306412722e7f05c25d14e2aba0b530fc18290c80a578538b2c82f72b0a71f410ea25a14e3db21524a429c29243f160b4b0ad48232280a71faf21f496b8cea7a0938a7c9c5f94f9b977938eb8857cc3bc609ed0b1687b1c138e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ea904645ab1e7152388d2f759bc1c117274470a7287554818e0a850a829c31cf68e0c4f05879b50c880e1e150a475c31e394a7a872203876ba818f0c010ef1875c48c4a178905a6858842c5a08c104205ed1e150a434704178317c2d5e44073500855ba868f65470ed78773c880e45bd0a578785467fd654785a99e91cc2b21e2f049c92ce4880e7bbd22658732c67fe09110e8882f3c2fe650590a8a82d0c3da57a47b12385e543c2a1d15060c91a4cc125624784009b6a467fe09390f1c87864b98574478fea85854e90e58870a829721cff0e578720ac85abc39ca1ca527b15fe1e1002155d04f487c3c394a27feabc3c59242ea60c5d32c387f243ce2178938fd82424293a089d04ca8270c3ae6094d04d15d61e8b7a4b1319ff5961e180216490ba987a5414120a690a4a851a43a661789059985b8c2ae208410490880542a866a873d43c7c94394a14aeb543d4a1c179e61fb0ee754a1e16a65ca1342585f0c3da55c8786278317c890e1e2eba43c778c3ae27e930f295121e3b5e78878e529384ab10f0c012a65821042f3216210f3c85e243d861e7125245bc1e2c921753398387f542d2a0a950e9987f24293a4b078f389c7eae60f0c010b2485d4c3aaa7825042085d0411821789208382d342c5a0c2d052985accfdd21d330fe48288cdcb941078b2485d4c9ab60a09048487ce43f921dd9060a9e81ee17a1d32ad03c7e7c3f1e17f70a9f87534715241990a829e01c8b7615af0e5283064c80f1711259c5101e12125912bc03c30042ea61fd50b0a9f7ecd7f608410ba087d042f120a090484826542d0a09d30f898591418261e52b5fdc30043c12092104d6876b415264952befdc59242ea61695054a822543a661fc90b4285dbc3e4a40db30fd856bae3f70c013a12852a2c3f71ce519ff932f2fdf70c5d307d8789c2a4e0b273ba18556c3eb60adb045d85d1c2cce15bb0e6d8754ca9f617f70a9f8e2a4833266b53f8d553ee509e29f10ef18313c18be15430ed7872942a0a44cab07dd2a6c92f6153f062787fdc18be4aab1fbd96ac4cd6a150521bd89d9412ce1f5b0fa383174fe35437b85b394c842ab61f6f0b3387c943aa62f050ef185a8ce9961daeb4bdd2cec1299497b995d9ad6c71524ce335ed920ec58aa16670f338259c3ace2f930aad82d6c3eb60adb335a9666c39f61ffb0f238531c178e09a70b73820ec3f76157b04fd8581c110e0b4704e387c9c15ce1e870fa385aec117217f53f5d9066c3f1e1d4d0b178541416a208310f858522c2fe60a0b0ef585b2cdb4645bb2a5185dbc3e4a0c590f1c516ee2c9217530eaa82f942fca625b0fe4874cc14123654bf5dc59243aba1753062e9d0ec9556094d3c9d92cec3aaa60bb0b51917a4e17672010e998588c3e3a0c150a4987ff4ee5a1fc905c882824151a1dad04e685e22e1770c010fa085662c1771d5d0ba9910cc2b66170d0a6182c343ce21d33059e85e24185a08ad151652cee2c9217530fea994ec3a661d730f4a85a8c3f92170d044693d4aca771f1d0b7191cf2f2771d5d0ba987b0c2d464e3b0fea879e4a9961d730bcc85f742c454e3b8b24875742ea608150ff2874cc3f921f130ab98208ce4020a09059e851e42cfa15ad27e285e22e8771f8f0b17856bc2a0a0b510e529f5cc1061483b85b385d9c2ab60b5b045d8599c2b4e41990ea98554ccd6a55430a4987c4c5562213ab5edc7574f3b60b670aad8599c3aa6155319f29666c29261f8f059e854142bc67f5abcedcb1542cce1e6704b38be4c2ab60b5b0fad99ad4b3360a3b0e7d857ec3ff61e470b73855ec2c0e0b470f9382b9c3d0e1f472bad87e3c2a0a7f5b0ba99936c3aaa7a5ab26dc59242ea61fd52a5185a54152a16850e9987f2481b7167126a95fd6e2b5e1ca524c993d6e1416148b371255d6e18ba4aab26ad825343e72685ab5adc5fdc955633e504b387d6c3e8e785abeadc59243d2a1c9539925356e2c92175328ad875542d2a0a950e9987f242dc616c31a115456e2c9217530fea87f94102a1fc93eb2874caecb717530ef19a96c3faa7a5bb12d85f94c3316a5b8b2487554f649725bb6ac87dc43c59625b8b2485d4c3faa0be50bf29717298b70c010e8482eb4c8ba0b2113f25e16e18ba09d13f8d5a16e18021d5d0ba992e6c124645e93ccd8308c14460b3d0e99826d42fca1f1d0f3e9109439821598a5cdc75742ea616a30a6182b0c167a1d330a4985a542ee66b5d37c485e7439a1799bbee287572b33708010aae830d4146a16350f1a8fb9283371de32312875c4ffc61d5524ac5da6e17e6090b0bf98542c39961feb36d1878e29537095b0bad8ea342ab61f5b0a9f8599c3ece2c54a64dc560c82360c5d398d85fdc95563a8d14278cf9412ce1f5b0fa392c6cfe371ff504a657c6e18021d5d0a9c874e42eb20b59156651c6e10020a4905f987e2cc6854b1bb3f59f9aae6371d5d2c8d9386c39d21f6117c994be42a721d39179f8754c2aa60a0315965646eee8632bb26718e2a42b4625d53a0d5046e2a7e1ff71d469dad4b5614e1bb90d8549c164e1f5b056d856ec39b638a93b5a8bcfae43732bb26718e2a4e836095b12ea8556c556216a2ba0dddad483322f93045d8f854b1c5581bbb5a8e2a4e561481b84008292413c215e10ef082f842fc21f49054b8795cf7d60996b3f5c5934bca67752bdf5c29b43b2e17ad0eae935ac15060883059e8789c124e152705938556c16b61f5b056d85d1c3d8e1da70be387d9c39b61ff50a8293dacddd55eebb35a8e232ddd70c5d0ab6821b42fce17971c4699ad4129a1fd10f858222c2fe6080b0515855ac2f960a6b33b58268c16a617530aa1824342a1a0b350e8e87b4c2f661d331ab2875c4b5c61516b7b5c2a4c3ca54f6b8b4d85fcc3e160bd0b3b5c2d4c2ea615c30fc6821342f6a159d0f6982ccc3a660a23297482424dcb14d6ba5558ea343fea456ab2b5c7b0c2d45456b8ab685f9cb56266b5062e8253410da1f4728f185e5afcd75b9d2a358300453e23f7b23e085a8c2cce7f330aad82d9cd232) (ReplayFast.packedGroup 6 0x27670bb38239c13c616a305b782d6c29b60b3d0aa1878543bf616fb0501828bcd93a5dc505fc50c3e180217530f138249c2a4e1d2714f88556c16b61f5b0a6d8550c2b6608bb0f8382a1c3d8e16670efd856ec15f61f670b63874cc2aa640c705a68224c135e0b6f3d4390adc3c2a0a2f364e9e0943d86170d05868210488660b7106165603e2ea6092d29eb8777c866e47b73b3b8539415aa1d553cdb9f7dc3c4e15272f8a8556c3eb614670b3387d9c3aa646990f598304afbef4ce3195d933dc2cce09670aad87d6c3ff615070a6382f1c16ce16e70f439a65c3a9a45bb05b7826bcf50e1505215b99bde3aba1e152de3828bca2b60c192b2e932f418726c3d042c85cf445027e3ca67bc30042c921d5d062e8754c2aa62c5537db9550c1526149305b385d9c3ece08e73d4382dbc167a155b05ad87d6c29b61fbd0e3e87f6c3a8e17470413877ec2eb61547368999ad42a0a41770f0a828bc129a442505a085ca410820b91043c992b282ef0c5d29d4830c42c22442504a65d9deccee5a773cdb599de3eaa38a93b4e8caeab4ef6c773b4e87f54150e1e870aad87d6c16ce0967162a5b1de2c2a67b72f8a8caecdf6e16670f338556c16b6095b0ffd8521c298e0bc70b0387534b86d6fb78eae8754c2aa615e31c5859edec76e09aea3dbc22ec2d76155b056d8789c16ce1d67162a58ede2a0a45b6a1dbddad412b6175b0e6d8556c3eb60adb0ed395a528b6f1ca528db5e6de5f2608490f048aa5448aa2c54a8dbc7394183242b719ff82dbc1272689904849b0f42f121f630b5895b02b56f1efb04fd8556c16b60b670f338b152856f08010e728306467fe6da929d4961642902091106185e2de10021e270a938556c3eb614670b3387d9c8d321d530aa98798c18260a93059982dbc39ca0c1919ff9b6a4ad8254012c2c90a0a866f0903394b8789c124e15270e9382c9c2ab60b5b0fad8536c15b608bb050382a1c3a0e1c870be387b9c2b761f67060385b1c39b638a90ea6906642a0a6fd70b0a87554b86e09af0e52900dab86f0c010b24960dc1082162135fd85e24152a2b80ac1bc30042e821f410bc48591412121684a01bc26bc39ca5fd7860c93d8adfaf769d0a729a65c8b767a8705b7826bc97ae5bc7265e52f5e67fe6da93c4154f5e2e9a7f1705b6823ac39d617f305058522c13a215050618820c49a2e0a2f0f28855448e3551d78eb882f94f5ae72970f138549c2ab61f5b045d82a1c2b764624bd6bc5924509e380d195d88d542f1152d7bb4e9ca5c67ca32bb04b38e2a4a7894cd786008592414da156d04369d25c10220c11050b85a5c14ae0a8104c082e5c3fce1f970f0285f6498ae72970f138249c2a4e1d270aad82d6c3eb614db05ed822ec140e0a870b3385dec3bf61d070fb38301ca4ae7597056a873a415c25e570e8b87294acad5e578ef1875c4128a6ec50b425595e3a2e0a8521cb856549c021717252bc2a4c12121e24a92bc58543aaa1f552f939d21cf50e4396a62bca13c67ca5ab11c068599c12ce15670aad87d6c29b60b7b0afd87fec2a0e1e870bed82b8439d275970b0a87554972e1d170e5290e5a972f1d711ccd85e24178a1684a1cbc745c93261ce5050587aac8b5175978fea85394d32e17170f929065cf60169978549824243c4a1789052282a12832f1e1538898316467fe22cd0f1c9f44c133566978f858722c2fe61e0b0b4d826ac73fd729792c687572a52f17530b338799c2ab60b5b05b3827ec6c9d7497852482d4cf0ce0bed0bf68593c2cbe1f530407874fc2d7e15053b8b5fc5e2b06284f1d468caecb03577178bec827449a2e7be70e5287c94175e08ef0ef182a4c12124ce70f2987d54da2f14953b335345e3aba5c1705418220c167a1e2704938549c3a4e0b271c468556c16b61f5b0a6d82b6c117617bb054387b1c39ce177b0efd87b9c2b760afb0fb385b1c39b638a937835705e509e33e526718caec2cce1e6704b38e2a42ab60b5b0fad828ec39f615fb0f2382d9c2dce157b05a387c9c15ce1e870fa395d6af7cf080104979f39c1206170336d18a13c67ca1deb0ff58e034657616670f338259c2fe6150b1c548556c16b61f5b0f85874ac15d61d1b048587fec2c0e1e870618820c412ba08e320cd8794418aa0baf0a408786414820c44be73d959c99ce526704775339e1526090935b38599c3cce09670eb392a642ab60b5b0fad82b6c12b61ebb0ffd8541c298e09c70f4385aec71521e25206382a12d6cf1d5d0f298554c13c60883059e8249c711a0b5b0bbd8741cbcba1524b2b3c75743eaa5267047785254152609093b3397c9c3ca615530fb38278c11067f5cbb33c59242cce1d670aad82b6c3d7616bb0fe4879c42f115267862c878e4ed3616cb05058522c98cf08010618820c43ca24467848885202f0cf1d5d264d9fbec12060a83044182cf43c4e09270a938749c164e155b05ad87d6c29b60adb0fed822ec2f76097b0f7d8281c150e17470f6385a9c3b4e14670b338739c38f6177b0efd8741c390e17c70f73856ec15f61f67060385b1c39b65a07356387fdc11ee15f70a829289cd44e08b90e7b9b49c2c2a5f270b7b831643c721ccb19ff85fcc3c561f2b205382bdc290a1de30f628284c3ca540a78b7282b94ce4d5f278ba98725415261d330b718794ace4f0a4905a985bdcd78e1ccb0bf987e2c2d3608c90f69872a42f660994b693de49c150a0af722939a8042ded452785499034af24f16490ba98778c3ca61f130549874cc2d0a6d530bf29354c3c8a1fd50f1487dc4a6ba1791132782e62d44f0b7921135289ed64a1f250ef19bdac2ded42278600859242ea67bc70ef19d96c3ca60ad50f8982a4c3a66168526a9879143c5260278fb8820643f920841049c92ce439521dc10e6585fcc8e357bc7b4e382bdab78f091536e35af1e2aba78830f1c9e0d4c78f090b04ac8542c3fd60bdcb6e3c732c2d9617f305058522c10620c3104a891c6ad38f0a490e7297af418320a0b049c8522c189615cb0fe58cffc2e7209b92363c74441062))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ce70bbd877ec3dce15bb057d8301c2d8e1cdb2c3f529fe14925ebd265e987ec141633ff04d78312c3dca1de33b2d9f56c11921ca904ca561fefb7e090305418220c977e0bf73b5f87db4be4e0b6f0b42852e4af7f42b704d78778c128a1e450fb882e62977f0aed239f90cdcde0e49cf05175f6feb9ba1ddf0f3682fdc15da5f153c5b826ba8b7f284f19f25e6fead7e1ebb0add8556c3eb616670a939ca5c65765ebfac719bafe3eda0bf73b5fc79b43bbd56bfa9ef8240c15060883394b8789c124e15270e9382c9c2ab60b5b0fad8536c15b61fdb045d825ec3df60a0705438599c39ce177b0e8382bec180e1cdb05b49ecfc3942673f1c5495c7ace7f571f239fc2bb483317b3fb3ef8777c3eda453f05fb97bac7152769d34cb9475c9a2e14e50b42826bcf50e603ea29fc7a94927e1fd50a72926ba927f0c010b2485d4c15aa723f3c938778c3e721e530f8982a4c3a6616850b619354c3c8a695330135c8fe135e0a853fef9b8942aba1f0b04458522ccd2e17f304058282c3c561deb059585b2c3c725da53def580fe145e412f31235ff7e18aa16e520bc92ce412324605294c59f7e2e9a6bdf29af5ef7e8cba0bdcadefc2a4c2a496bdf857690cda97bf0aed335a90662a7bf635f0eef82da4bdbe65df0e5095c7c15da4a9932ac5977efdbe1e6d05fb82bb4715258e323db9e6dc969e14e53efb5fb7e2f5a5f14af6fc26bc394a17ad0ba991edcf9be1e270aad82a1c28ce1667234c8754c18261eb325af5f37e58aa166704b38556c3eb61cfb0afd87fec2a0e16e70f439837c39424a992b8f5837e96be14e5056a95d7c145e6a0135af82dbaaebf515b0f9c9327cd6be66f705b75ad7ed32e535ea5afc7f54ccee535f8f3682fdac6bf174d0fb68ea3452ca284f19f292aac8f6e5ab70b338799c12ce155b05ad87d6c1476147b05bd873ec2bf61ffb0a838791c178e16e70abd8581c3b0e0b4704e387c9c3d4e0ae70f4387d1cce3e09af05428729416d24f1f3dcf87f54a6ba709f05bc95e7c2d46479f0aa19ad7418321ce505289f2941061579f862e9e66c1299479f862e907baf73f14e5056a82004180216490eae85d4c9e3e729f28ad87f94102a0a2f045c9aebc3f921d3331238cffcdb52179d0f898a8b42ee60b3d0491917a42e7a6c3d344c820643c321e7d04bc8520415826cbcb94fc7ce4e13e4c9f2d3782fdc515a66b52e0b5327e3aba33ff13ff97f5cacba0859361e82fe42e7a2280b84fc28bcd75e6a0113ff82dbc10b20a933f7653c7e3942620b2b8fc2e8417ed671f8ef194c7c963e0bf71c549066a963f1d6905d09747aa63f1ea50f9282fdcffc60b6eae8fdafbc2b2a17953c8f82b54d2de462505fb5e47e3aba1753062e87f54a6ba661f3f77967bc3a6608b9377782534167a1ec326805987e18020a490b2482d4c2ea67bef05179ab8c3c2a0b150e8a9319c16de1f0b0e4582a4c2fe61e0b0fc585a6c13d608c90f69820a42e3a0b330fe4825743a661da910d694ba42a4a08a122505efbe3aba0c5d2ef75afbe3aba0c5d37b782b54a6ba61ef2cf7977beebde0b3d36e282532ebdf0c2323559f8f43ee20ad924ac567be2ea60c5d3f77874cc144641eeb0f7d3bbc145d41efb2b582532fddf0c5d36a982532dddf1cc32f6e53bbe1492164905a985d4cd5c64c670f858722ccd2e17f30f058315413ca1ee50fc585a6c13d6599d046487b4c12ba1ca90bd9878743f921d3317d59c96c3fea49e9046182ed2dedf16490eae85d4c3faa765b312d8539417ca17e505178cffcdb521fc90e99916f42f3a1f13041182cf498b6173d0b429b0f4957a6898b4b7c59242ea65a6f3b2d82f942fca625b051787f243a661e150bce87c4c10464c5b05b7569be135e0a8535d782de4a2b61f39060c9b1bc2c9a685ab637c75742ea6586f0bee8308c2d4615b304e1561be3aba0b3d245785cf49fba6c3d0bf99a2641396169b056585ce4101617cb058d96b8c3e864e92b5d7c29242c920a2f2097878543a2a097d0a4982dbcfdda1e25042c87424a6da1fc90bf9820a484d149af84818560c15060883394b87a943c4e09270a938749c2ab60b5b0fad8536c3fb6097b0f7d8281c150e16670e7385dec3a0e1ee70add82bec3ece0c072857826bc915e1e052feb522be172a17952057542beecb608b93c93502be14920b5304d782a14825e0b79060c97af412720a0b0e6582b2c3d960c4b0ae587f2c3d56099b0bf98202c3c1617390f1582cac2f165ae332b282324122a171533e885ccc3da5412f85179149cb91d5e2f8ba982224b01e0bdf0fd68777c839e09030ac18220ce52e1e2704938549c3a4e0b271c46854142ab60b5b0fad8536c15b608bb0bdd8281c3e0e0a870f638599c39ce177b0efd8741c3dce15bb057d87d9c180e16c70e6d8e2a4169a6f07051797974939e769d206385394135e0a850e529891cf51e1e15040a9d97416dd49cf8b0a87554e90e788704d75073e18ba5ab11d4692aac876e66b50a829753cde9e16150faa9e33c2cce1e6704b38556c16b61f5b0f5d82d9c3f760ae70f4387d1c2f4e697abc67c5d4c3aa615530ef185b8c12e609af0e9987294a642538eb7a7dda74969e276505b38539c2ab60adb054382eecd5394b4f8b338259c2ab61f5b0f5d87a1cd5395d4f8a7282b543aaa430f1c068fdec9d1e584f3f278754c4ece1de305b79ea1c856e09aebf27c30042cce1e6704b38556c16b61f5b0f5d87fec2a0e14c704438271c3d0e40c705a69b23c135e0a850420872943c421621215b8289416dd584f8ba9831743bca081504d787294e71e166704b38556c3eb60b670fa3874cc129a1ec30b518288cc71e0a2eb9c7c9d9ca71f42b705b758e3e2ea60c5d0b338259c2ab61f5b05bd87fec2a0e0b670fa382a143a66094d05a887b0c106216a329d48208c2ce67c6aa747c3174b11e09670fad87d1cfe357a8f860087ce4d91e08413256878842c420a2f05129723e3c2a0b6eb647c30042e8208c10b16830b42dc67ee9050a5623e3aba27650ea98554c5e0a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4324c630c29242c9217530becbd6843baa17550f6a87414145e6ae3263387c2c29161c8b0bf98282c3c161f8b0515855ac3e36169b052d9634c13d622cd049fb0e84166609e50e9999a5c3a2a1e15046482dbc1052171d0449825743d3a17ad0aa98599c2ab61ebb0a3d82f1c2dce1fc90bb98208c133a4c5b05ef70e8614920b530f6982c54cd2e1ee50464966742aa2279f24297d6861002e4c105fba86842f2a0c5511668cffccd2e6da90ecd8542c1496b1a10618820c42c824324d8d0c30e41002dc21347185203434317ad7a60824fc28da166d70908732c159616cb0f6585fcc10160a0b0f0582fcc3f160b4b04e5878ac3f56156b0ef585a6c1616168b0be582cac10360b1b0bcd8522c3d561eeb054d9768d6a420801052482d4d61428921052e82c743a3a08c9043887b4c2e2ad1210ba1bc2842902175110978f42c3f8217390bc6830343b71f0a184489279361430a490aae82d4dee42095d0ece823242b3a0ae50f69898b43ac60bdd06298244ccfa1f7218400829242aba0b53052e82c743a3a08c90f6985c5506420a0166908557416a60b5d05b1822d438ea0c530ede87ecc101a0b8cc190c7ec55a420b630629821143c261c84d690c55759a430bdd2a698770ce079b521852482d4d92420919449082c743a3a08c90f699534c2e2a0c530ac2855539243f1214490d467412b9f1218e8e85865a24354d30e718314bc243080105a9a708554425da33152878e414329a210a4082fcc181617f30505876ac38d60aeb06258266ca82a095d0ace989ac3da59a218aae855644265aa218524877ac2fd617f3050587c2c15d60c4b04ae876744a2d82218f2c829643e29bc218bbc85ce3b843705904006708610020a5d6b60b9f041402f0215210878e4bb460b1d2df2690861002155d05e085f0410420a590aac884cc14920b530fffa7f03e0430801052482d4c3ffe0c39344c98a94178217c10410829653f830beb040585d2c3ad6151b062687f0c10e60b1d35d479f0610020a4978e0877ac17d617eb0ff585fcc10160a0b0a858742c15160bcb05558532c2cb615cb04cd8242c29020a19061c824e4d1321f93058eb570411925c1328c97570614920b53058e87474119208710f6985c5428e608910ea0828343b721f790b9c7c70610025da33152878e41432148105f985fcc3a36089b0b0c8557416a60bdd0e7e8314c3e660c190e7175b0610021f8b04258312c2fe6080b0505871ac3a36089b0eb58546c181617eb2ed198a943c72c2c10a4085904faf1c2c184008557417820821052c8556417ba09bd0629996741899f4c185c982994bc5dd4c18a4887b942c51e4c18444912741726e8c105b785e9438da98c1c84082f7bd183c8c10e3682f7b9183092d464082d5410ca09af4aa0873954183080125eb8cffcdb52db410bf98562c3a560aab76a0855542b6222cd0a4087a6c3cb2080b061c94db41156098526d176d0610021f2b0b4d88b342aaa16ab0f558202c14160b2b05c5bb5042b6214890a4087964187209850b627b506100216890b78852043c320c39046282e132a830a490aca85e542a2a09150f0a828bda702c941046485eb50c81c9418400855743f16084b062585fcc10160a0b0ac58732c3a5608ab0605824adb9025da5361e93f742efa1d7d0f0c852042de2168904c2857130c8308010b2485d4c105209b10fe4bb10550821e2704938556c16b616670f739f59563021d330b4d82ccc2fe67c695c207b10610020b530ba98769c2ab616e73eb2874cc16661ed33e3485a6c2fe6b8418ac58592d30831689312e939735083155d0eae82d4c2ea6ab810bf9877ac2d361ed3059985c743a661f13051185e742d4617730aa185b9c2ab616670b299e8b43cc60b3d0459825f43f360bdd0505824642e560c44d5c0c562c399616890e62830641871d3818400829243d7609bb0add8556c16b61f5b0ed38599c3dce15277b408232413621e6d0eef87db56302169b04cd85fcc1416158b0e9582aac1816092b0b44995942de27082d8c0c2d4c2ea61ed3059985c743a661f1305118594c2d4621ad0f318550c12ba42a111167da063aba0b530ba987e2c18960a4b0bf98282c2a161ccb0e95824ac3b36dc812ed287b4c2f5a1e6d361e82ccc3bbe097d0e9982cf43e2609e30b29772062aba09390f1c9e20c123263c6c640c5d4d21020a550f52872943e4a79bf05fb826bc16de1d55057682a4c392a54a30e999ca5c3dc61e276840dfb943ca590818a829e6fc2c2a1d550faa975fce52eaf01195d82bb4dd7daf01eb8087a1c3eb609672f5f8b153ae03155d788085cf546020a2f376e87c2c291666970bf98282c14561deb0b6582f748b7a68990b2c855f485a5a3018b2485d4c152a1695044a87f243a660b6f046182b8daa021ddf428094d7baa031f6d0a4e8b15417664f050f3361406b1c616670f338556c16b642b70ffd8581cc9b609aef880c7574167a097d25bf90dfc1492155d0f368777c3eda3a8d3d198b1542cce1e6704b38556c16b61f5b051d87fec290e08a70b73855ec2c0e09c7057387d1ce5fe5dff361e822f4397a47ff0517a600418721ccb056585b2c67fe17f304058282c18aa1f8b051587c6c2d360a5b0f2585f2c1636179b0f5587bac3dca2ec118d166006180216490ba98216418b20b6f0e4a852543a661fc90b7185274176609231d58825d410821ed13b96872443c6147ff840082254ecb60b6f04d7873944ffe6da92b6087964f0655dffbaff8225494fe0b6ebaffc28bc8b7a1ccb056585b2c67fe17f304058282c18aa1f8b051587c6c2d360a5b0f2585f2c1636179b0f5587bac13ca7a130fa88c68ae5ff08010aae9c3fc145e6edd0f858522c2fe60a0b05f9877ac2d960bdd366985574397a7f7eb87fc22549ab60b6f0b4295efafeff1753062e9bb7429160a0b0b65830e4129a0c59329d9af7416dd4b7fa1bf879b43bbe1f6d255550dfe17ee0aed2c07575fe3c4e09270a938749c164e155b05ad87d6c29b60adb045d85eec12f60a07054387b1c2cce) (ReplayFast.packedGroup 6 0x16a2c618c75742ea61fff0f04824242b1252d30b4283104ac86164504a28206413320a99044c85f8c2a0a87d10bc18590c3c86094304ab851dc169e171f05af851fc29fe0aff051e87bfc2d461dd90e7982e0c17f21d751e4782cbb0fa31d5d0ba982cf43e721d330b49bcf442f42a2d16b687cf462aba0b537f688208c545a1e9d045682ab4a98a0c2d04ec878743c0609031640a974413ba15dd0a6987d5c12ee8ed0d2e8f0745b3a289d17ce8c5ddc12da1cb6ece8c2004149215e1056b82694967189d19b42a4744171e096d04e76474616a696d10b69a038383a3159f04d29e493fda31fff04ff82d5c2cee08cf046f823fd2da18ed18fffa5b45e9a209feeb68c7fd453e996d18400ab34545a29ad1049f82695b5c277dd219266b463ffe0a7528cc857d4590254c50eff85cbc134a0b516d7068b463aba1fff0456852b4545a1773051f827f42be9acd18fff825b43bfef4d1951687fd4115a29f4ca68fd5442f120c490f0482824121215ef0f92a83443faa0a870b438556c16b6095b0f5d87fec2c0e8a50d068c30042ea616155da88556c17b60a070570960dc3e8208070ea287d6c2fc61f670e9985ecc2d2a08af25899065b76a30c010b2485d4c12b61ebb0ffd82d9c10821fc945288310410521e072df287d6cdb46087b38fd852743a6617b30b4a9d61c115df5518b2485d4c117614bb0e5d8556c16b61f5b04ad87aec3ff60bc70f1382d9c10761fbb0b038271c15ce1e870fa385e9c3faa8a514b2882514fab616850e99852543f9289610a4e85b0ce4b6ba60cb28c75742ea60c5d0bf187f8c3a660b3d04b982dcc3ae60bad0efe9db0314a30c010b248782414120909042087f242d0a15ef0620820a42c8a1f252df282064db466406c628c75742ea616430f218250c3fba1eff0f9fb7645812283910eb88778d97228051045d852ec2d76155b05ad82b6c3ff616070eb3b324300a30c010bc4831243c12f7910aad82f6c140e585305707de461802095b0ffd82104118258370b038241c16b60adb0f338771c3ca61cad0b1672e463eaa38a925a787aec2b76155b0fad8281c100ecc90c1c8c21bc394ad310dec8e0444d78ddd918a7282b543aaace91043787295e3220aef048482a4db32208bb0aad87fec2a0eb99185429295bb32317890f389e24c2ab60bdb0b33bca43e3234197408882cbdb902090336d185a8c3bd61da70bf98556c3e1615fb6308820c39d231d710ef18779529221ebb0add8f8ec2ab61f5b05ed822ec12f60a070b338201de5229d610b4285513e5230c01048482a4c567e17890f29855c42b9a0ae10490878843b5a15252d6987f1b99231d710ef18794c128ad491854985a13292316490a7282f943f920a090bc4872ec2d761f5b056d85e9c3ace16a30f298240c15260aef0f92bb4449979c091b6d1877ac2fd61feb0bf98282c2a161f0b0625a3c461216a760fb88c299499adb71185eda9c4579c19711845d91edd4e23155b0f139ca5b0e2308010ef585fac3fd617f305058542c3e160c4b0485acc47f6c20830e988c292439ca5ebd060c8282c12724b390a458312c8d8e33fef688d6f1c67fdad11860085b542faa2e0113e782d9c3ece4a9d0aad87d6c3c1208bb050385d6c100e583704206a446459a099b05059264be2230865053282bdba22309090bc4644462f4a086505b7a8304135d8111840082924399616cb2de385fcc141633ff05f987e2c29160ae5291265846725a0c310a8896f938c230a510ffc61846113a4b06fd08c557412721e39048c9e14bd423155d0e5e9ab0d78420c38f908c30043aba98110e9c854e46feaf4110aad8256c16f65f1b37a18210417b209c10b01857d3e82308bb0f638209c189238a9047485da42b7652d30fad82b1c6db598118fbd823ec2ab614db0f5d82aec71520c48e808dec5514c190118532a3d83c02315d5379e6804618721cf9055c872e4cd2e1dd0eff0ce04cceb27b5935ac912942e9a09054bf06df863b3e1d6d04fb65f869a4aeee10bbb8743c2dfe0bff0acf875a417428be0f5f0d6294f9ca09b10b1462f8741c2f3e18b888b4b43e16088b0a458722c2fe6080b05058782c17e61f8b05a58272c3f56156b0ef585a6dabc30b0b0be582c6c2f365ebd04f5be78610020a4905a98da6cd5b2173921ec87b4c2b3a095d058e9629411921481384285c54425e0a197ab085224a2c9eee18e79875b43dae0a0f048787bdc16d296e1dd70905e4791e6ad934ac997a43fa1bae1a7ad9634bb5c3a3612c6966b8610ca1de325558754c39aacd60f970c2fcc2c166da90bf98782c39961d2b27ee854acbb49bce185edba3842fb59ce1840082924166217310f98830dc2d121ce5060c9a04c3b15a4e185a891c6389c309d70f3687adbf1c31f1733b16e386141e1c6d04df66386d5c61f2ef470c556c29b61e270ab38cf93e1c3155b48708789c701990e18adb87eb43d6da0e185ffb598381c31d054070c557416a61f8304218290dcec1ef618f7689f735ec3d761040073d8617821480c7b0d1b4c2bda6542dbb0c2544b849d7618418b31841861e761d5b0874bb4ec30a490618aed845d19fb61b47190c9376c308010418830c42ca24466d5b0dab8c98ce1f0b044585fcc1016643d0be58e80b46c30a0b0a45820c306c30aed41307f5862ea61f6d1d84775862d626032ceb0df54c1801ed61855282294295dcd618f338ba6c3a89f5618aae82f7429c61d7d0abea15858ac31d1d3e696158616a61ed30ace9c0f3b2c31d1d0fa18758c1165a9618fa1827942b718961860a8d08be2c30c0104dd856ec3b760b5b0fad8536c3bf6175b0b7d9ed73bcc3152722899aaa3dcc30c3b043d8850b9cc31fe30bf18270becc30807058397de3acc308f30a7985e5418aa1655334b90d0bf4c3089532566e9863f22da618bb8852a334c317f70ab68777b54c30a6d29af7298618ba094cc530d1edcf36e0ad5333b74986164e388d056d8736ced69c2618ace8257304c347b73cdb7f1863e161c8b0bf98782cb33a09eb04ae731861222))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80c9840085574186a16350eee8725c2e6e1f5d056e82e8414920b530fff854145a5a17110f858222c29161c8b2bf485fcc10160a0b0f0587474163a1f8b0b4d829ac3c3609ab0f6982324121a1f030b8a92ce43d721554e6a4c29243f16156b62a482c74eb3a08c90ea885e338a930a4904ae87674a33a08c9058895fa3d293080147448257416220aeb0b75827acd62a17f304058782c10aa0bf30f258722c2c520bd10f5890c939c93080105a987ffc3da6250d0b4d87a6c13361d510bf98202c14161f0b0eb58546c18166e2505e8ab6242c0a1511060687f0c290214750bc66092610020a490aae87e2c16961deb0b4d823243aa217152c52aa4250ac214813d528770c2a220bdd05e8822d4163277a8f424c292416a6e6894744bc6242fe61f0b0ac5874acdc4a0b95042ab9e243fe60c0b04058282c3ad60c4b04cd823243da61d510fd9ab623cf13080105248557416a68d891286823243f66084b06258202c1416098b0eb585fad5b1209510a40856c42d121ff10a898531417ba0b1905c26b62617a20c0d04266362610020b530ea882f442a220c0d0a40873c4425e174b0fa58202c3c161e9b0bb587b4c3f66084cf8c4c29242aba0b530fc582d2c3f56156b0b4d823243da61d510fd996294189a14fd0e3a63a2612ba0aeb0bf982fcc3f16fa88f344c292416a61d9d0ace88433f51308010524823243b3a45e504ae85444d62a148105ca91b93a5130a490ace82574163a08c90ea89b04bf9136e2520bc87c2c1116148b334b85fcc10160a0b05f987e2c16961e2b0b4d82c2c3c960b2b0b6597694f0f2ebe1294c6a2262d62c8898aae9b8950e224179358a87c2c1116148b0bf98202c14160bf30f4587e2c169609cb0fd5855ac2d360b0b0be582eac14d60b1b0bcd82e2c2d96dd090b4482f75f3c21e390aacbcc231613c5610f697cc262aba0959047e82bf43fe21d9d39bc70c262aba5d5305a97f42670f6092d6ff07742610020a4905a9be4243da6159d04ae82c7411921d510b8a9c794290215196c847e4263a3a1d43214a76427f3c24b38cc84c7c5c1742edf0d484c29243f167cc323d47c4263ee608d56578b77c554120b694704704263ffe1e0f0ad2877fb7c1316837704778262d0614a37704c748c3e4614832a1e63826ceb27b5935ac912955fe2ea092692a30242a0a0ba105078243c3deed7f0f504c7ffdc5e1aa098eae9294c3bc60b670fb38556c3eb60a070b338201c2a4e1d4504a285a14152609530bde8720c16798c098600875745c0215f305b385d9c3ece155b05ad87d6c3f0e1dfb0a938b2042bea3c2d0b5a87ad416460b3d0420825f43b8267593dac9ad64894aedf157f8854151fe1aff18bbb875b43dad8ff1cbf88283c121ed7f1cb708743b2fe308010aae875b42dfe0bff1e4b905e4c2328711045787c2c11160bdd0b6c82fe42fe6080b059c82fcc2f9614812d3287cf4d385ddf1d6f8857cdbfc1edf18a8299d8b5be31fff0f07a3bc5abe21de35178757c63ffea5f12529a8bc34be30c0105b38556c140e1d4504a287d04108216210f108317416ce17670fb38556c16b61f5b0f638579c3a0e17c70403bd5c52ae216852def877cb1de31fff0e7a875b43bfe4a530ef182d9c3ece155b0fad8281c2cce080704a2b524412a5caf18fff85d6c3eb61f6717009294dc5e31e0f5178c75b43bfdc2f18fff82225fce280f104ad85d6c11b6155b0fad8536c11760a0705438599c3ece0c070bc4b05c412121f7317009294c2dde09ff05ab859dc119e149f046f859fc11fe1dff0a52adac301e30c010b2485d4c715a388d1f1d831246a0e3a99045d852ec3976155b05ad87d6c3ff6150705e387eec2c0e09c70f43b05c411aac5717ab8874cc14e61c734ab887ab43c120a090484821043f9216850b228251439820acd6d307d5c62ea614b30e59878b32ae317530539871cc1759c5718600875742ea616b50f5a82cf410821e0950b885a14128a17e30f66874cc14e609acd0b8c264cd0a5c171f5389d21d40e1fe71853ab39c4715a388d062499cf5f761ce718eae8256c39b676f90aad82b6c3eea08bb0f6382c9c2f120b3d0a5687f8c2c59ea71d638a1ac52d6238ad053082d8412b64e3d14c68556cbf466ad30fc385a9d9cc216f50b5a902f358e30c016ed88e234edf20c4914a78ea64590208bb0a5d872ec2bea155b05ad87d6c3d6a1ffb05e38289c2c0e1e87042087f543c12f7b0d038c7ffc13fe0b570b3b8233c293e08df0b3f823fc3bfe1cf37b587dec62c921753062ea2ec43a6617e33f498a9541759fbb186008757414ea1675059e821043fc638d6c5d8c5d4c16e6097305d674ec6180216490f048282410821fc9044e87645b4c1ddb18eae85d4c715a0a610a7082bd411ea095b0ead85d6c11b61cdb0aad82d6c3eb614db056d822ec140e0a870bbd8529c2b761f67060382c9c2f124625048485a14128a17e30ff1874cc167a16950eb9825cc72b5f6b184d2adac616d2d6b18a82a5b832d63388d3b7c8a53c59023c2cc358c5384f5bad2610ec19dbe4529e579d350172ac63cd21f550e7485da411d238a93b4e87aec137615bb0edd82eec2ab60b5b0fad8536c15b61fdb045d825ec3df60a070fc385d1c3d8e082705538769c2c76177b0efd8741c2f8e14a70ad387b9c2eb608070b7d8539d18621f890e508e2b4ed6af9d10a8287ffdae62e7310eff825b4147dd731856b825b4132de7318400830043abafa31051e85f746d0af53105c7820fc103e17df049f858fc134a8c61048182ff42bfa15250b428591410321f413bee92ce410821dc12e127d4c7aa62096d0b7f754c7ca62096d0acf794c62ea60c5d04b682ffc2efe09cf0ffab38c43a662a2d041187a74129a09a3358a9b8942a861f0b2d1a85fcc16a25ca1051587c6c14b6244f120e738c6180217e30ea287d053ac208410bc885b0cfaba65dd2b0c7e8c618021d5d5e1882cf43fc61d4504a287d042d32147d0bde85a1410821f390b51be984124272e8de18c75742ea616430f2187f741706) (ReplayFast.packedGroup 6 0x88b0a4599a5c2fe6080b0505831543dca09e50fc58272c1456156b0ef587c6c2d360a5b0be582c6c2f365ebd0f69966741192a9090ea889e7c2e72ca18f38cc56558e31a719852697e8b8e330801052485575ea322d2d0f858222c291617f304058282c17e6170b0fc58272c3bd617cb0b6597af5d422173905ee98b0c2efa0b7d710c85203ea331d15058a87855b432080105248557416a61f0b04458522c2fe6080b050582fcc2e161e8b0fc58272c3bd6169b0b458792c2f9616cb2f5e82325d4221ed34df48744417ba171d061c858a416fa0a190a38852043ca20c210fd682fc3b4336ae3610c668662f2a0c556a0c6a8663ae26032e50cff184123a17117ab0858643e7a1db8f10cd304cd57a4604e10cc20041492f4190e6582b2c2fe6080b0fc585f2c91a608c8fa0cf20648b79b419848ebf183a83322cd19ff9b6a42d361e9b3dde85fcc10160bcb0b15b5fa3d033096f5bf48f4eb903308010524855751fd214810f28829643ba20c390e8885864157208c9361e8212c2afa080b3a1e63fa6143209113f696dfa61526c368ebf4c20042abacbe90b2c8296410726c3d0a4087cf4d9859be98b2c85de4d5866c3ce5f4c200540220c390f288ea0ba7d31f412a1264fa718c2e3e985b387d9c2ab61f5b0b338549d79926fb70eefab7a63f5a0bdee6f4f59858bd18de9845d85aec2ab60adb0f1382d9c3ace7e82e2f4cb4b58c5217110f858722c2fe61e0b0fc5827ac4e3d89e99ccd87354ba05b1e98600859243aba17530a31829bc8baa16670eb38556c15b6095b0f5d85aec715a38a945b46dba7a0221dd562d465ba62e9a8ea8f374e3aa42b5da6e98fff857fc2eae1e770a678727c29be1e7f0a7f851bc3bfe0a3f0432b4ba62bdad4e97174c30042c9217d5252982d9c3ece14e70aad87d6c15b608bb0bad82eec715a8b68ea74e23a571d2b7695274c2c9dced284e9856d8736c7159b8e98fffb16a43b7ec8e90fd6822fb91d34e031ddf623a63eaa0ad50eea8e2a4ed3a4b4f05ddadda4878a7e82ffb4cb4b42e226d190a4599a5ca1320a0b0bbc85b2c1871b7698eae8720c3d060b3cf3b4c30042c921e270a9382c9c2ab61f5b056d822ec2b761cdb45b4c21241892167104b88cdd326d31ca56eb478da61306178ed1b4c57b570d1c369ce149295b06d35ae315409d0cc2e71dd69fe34b25a5a621ed698bca88b3467fe169b04cd8566cacba09390bf98282c3c166c3d05e5874ac12561dcb22d29f20c3909c969a4c99b68c14161feb0a458312c2a168f10d0b4c2d4cd40296690e6582b2c67fe17f30405854541396169b0be585ce552c21ed2cb34c20042abadc81061c959743cb26c3d0a4087cf4112217b905e585f2c3f9617f304058282c3c5616ab0b95976942aa9fc698e7283065a622f2e157b087c2c1116148b334b85fcc10160a0b0f1582cac2d96565d2ed29b0f370d31d5d0ba98590c3c860a770f7f857cc14cae0690551741a63a1e16ed0bfb781a63b4e17a70aad87d6c12b61ebb1c568e2a4fdb9efa98aea85f5493ba2e00c7d4c2925cf52155cdbd4c29242abac62973d4db894d62aaea90f858522c2fe60a0b0fc582d2c11960a2b0ab587c6c14b616cb0e75b26a416da099d04ae87474163a89c90464b4a2413e21d510af894a64673e0b5d048cb3aa3cb530b2f631498f438b537b1541b0616a674b238acfcd4c2cf418464644ecd4ce2a483329f290ec98554b93531fad44d4c24756351f1a98532b404363530a493712905e48bca1f0b044585fcc10161f8b0f25823241762cc28d754c59b5ed51cea98eac830e31d5315f328417daa628dac6a92ed192de4e0327e617d0871aa63bd617f30f859c06496f1daa98aae82d4c2f460863795472aa616568aa98e728c133e5537de90e7285e143a560b2b0bf98202c17e61f8b0445a9d83b9538ca9057f87bfc2cda146d4b70632a62aba0b5316408789c2a4e0b270aad87d6c15b608bb0add8736da62217a30fd18243c17fe0c531c548e2b53e52089b054d87bbc2fe61e0b05f987b2cf1059f298b2482e949f39af29849c878e410621e1967b06dca62aba0b536d9482f7416c6f0c90629825743c26260ced94c2d4d399209130ace9fe7418a58b29840085574186a0a350b1a8737c3eba0add449460ca6149a0c010e5a91714f2161ef4f694c2e7c12da086d05368277c3f3e0a65394b8220c124e1d271c4682d6c29b60c073a4b85d543a0a1ce53da3624a6d62a6aed66a46c4a61306d1298532884532253155d461485d7439ba1d6d4b14875d53c51de298f36852fb3c536e250fff8522c141616cb0f0d87c0cfbd20938cb14c55b42c7de6298b4d8cf359051c6298400829242d36099b0ecd85fcc1416150b0f858302c149608311c96830c4f84a08c8d114ccf94d84afd60c114c2c14595a9428de14d77842ea5dc298b12a70a6f9da1552f614c55b4187dac298a498ab6b98530ae52b09630a62adac428fa14c5d4c2bf60b673d03650a6a6ba15314214824c388531c6d6564610a618021649054887a4458820840f414c7934595a353ae414c200414921e9b04cd8766c10160a0b0a8585d2c18160a4b046482bc42d12212f0ad885d4429018fc98400829254f9295c9059885cc45285a7c984008292416a615e10ef085f842c02090105e887c2c1116148b0a8285fcc10160a0b0fd5855ac2d360bab053585b2ca82a1e0d0e8e87b4c2b3a084d0bc68770c38e995c984008557555921ee9046e90f742a0a47190b658282c2916392d30326272614bace48f8e4dac543e16088b0a4585fcc10160a0b05f987e2c169609cb0fd5855ac2d360b0b0be582eac14d60b1b0bcd85b2c16a641796e84b222429c614896944a2c23d5930a175564c5415e7c1cac9b712bf2243e160ae50b7285fccb33afc61742482fcd0492ce48de64c778c10ca1d52ce64c2d4c12ba1d1d0f698770c2a2615150a39753263aba0c5d0b338259c2ab61f5b05138789c16ce16e70bd382174167a0c23127d7c32616a60a5d0ace87b4c2dca17636064c750c1165)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86d0edf7c7e62bdae2e8d8fce47e43aeaa6e8c8fcc7ffc147e1fff053685eb410da08bf75cc876fc3ae21de30f92b63e42dddf6f98af985c458df1d6f98bd6bdc45e981e6f98bd7b9b643fbdc6f9d4bcaabe43aead4990b2a87e5562b20c30d57cc59242ea6b179517ca0be416ca1f65044fbcee345f3164950bc85d4b05f309d106188522c141617ad547c8755c14ee086f061f829b49326086d0f9f87c942b7e1d710ef182bbdb1f3090905499b48c3ca5a8f9f7bc828dc156eb7b905369264c10da72970f5b87c942b6e1e270ef1878dc1526d080f7bce4de414da49930436bdc443e4a1dd50e6a8728dd6f21d1705cb87e5c2e2e8de90eb8b4443d6f3bb5946f4b43643ae21de33ff1a01443edd93798600b5264135e15970f92978bc16de1dd50baa8728ca63e8de971f48777c3f5a0bdf41b09956412120a930b3385e24fdc6155b04b887884d6f1a979d35c827456772d17958bcc7fbdd871d1798b2485d4d5cf2a179840e8287414fe17af0fef829b5cdb217ad79cc6b9e62ea6ba7904998755c14ee0b2f061f8741414da17ad433cc21b518a215bedd3cc3005d7729fb9044182a0ce52e1e2704938549c3a4e155b05ad87d6c29b60bdb045d825ec140e177b0efd8741c2b760afb060385eb548f216810ac0a14e348f3cfb91c5487ce550f20a6d5d1c821b43a0a7866d43cc5925a9320a2f04d787c943a0ae76905b7be98415c2089504b89da74aaa61788cfdcc5eb56f72a7b967dcc245c2b2e1d05266b6dee6146e0ab75ecc82b553331a7b9cddc8773c135e1d050536821b4fdf59bb997b2b2b63d77316490ba982d943ecaf3b9f95c82abb677316490ba9875d4130615ed6a4c87e543e4a9eb946dcb96e42eca1f65151fbd2e31b7316490ba983074143ab6d90bd7796e78b721d575c34716e75372feb90e8b8245c3a0a57430aa19ba7353730c010b24822c439620ab10e64828dc106e1e3744f482255e7b1feb9c8089958c3a0a1dcecf5cc30043aba09350a9a87a5c296e1fef0aaf87d7d7bb21eaed35cc59242ea60b795a5c82d942eca1f650ff78227c155edcb9795cc307c14da17ad0b0f875c43bc62a3f04a29ca5c88320a06ee5cc75d4130615ed6a4c8a8fc3e4af4b9f40c8587b69731d5d0ba9a7ce4127a1e330eabb8765b172098351b4762e6187e0a6d04369ab8c1862335d0f858722c2fe61e0b0b8587a2c3f160a2b0f8dafce614b609eb77cc67ce62c921d5d0ba9ae0e4130608830541bb0e4167a1e2704938549c3a4e155b05ad87d6c29b60bdb045d825ec140e1ec70b3385dec3a0e15bb0fb38301d6a72081d050e85ebc3fbe0a6d0bd682cfc3ae21de305166d4e6180209d17c9c85a042b0217ad429cc2b84700df9398bd68300522720a810e8b8565c17320a6d266b82e5c39aadc38c89cce2a57472d49904d787c95ced20b6f4eb097975cc721ddf0fd682f7d19020a93048485d542a49e6398eb88778c2f121e530fe28551374730a6d75cc821b4f0ce1f250baa87355247214af5cc8876bb2473e7694eb097975b872176f0a9f82a4c731ddc398eb88778c3a89ec398f4b852dc2abe1eaf0bcf829b42f5a086d042fbd66414be0ad50eeab2e4370730c010b2482745c3b2cfd959ec82e042f920a8104c085eb5dfb215970436829b43f2e0b973105af38415c1efd98ebab18a46d35cfd98600859243f0208b10e5882ac417921cc9051b85eb57b3289e90faa82b553332d4990f92878dde7b3b7e948706cf6618021d5d60ec824d42a6a155f0f5785eb57bb317536cecbd66414dad4990bcf87c942dea1d6f0fc38291c2ab614db05b38559c2aa6c2990ea9767663eaa0ad50eea85da411d238a954cc87aec2f3e155b5a4c787662caaa9114d0c707662c9217537d6c83074143a17af736cb52643fbe1f250af6adb6629deaa19536c8ccebcdb317ad5ccc69b66152609092c09856b3f5b30b510ee88522c1416bb5932b1b2b662f5a8de94e6c87d5415aa1dd50bb4823a4ed3a4b4f2ba1aa665c7d26454ce6cc30052eb2d0d90fd6829b5a932e3e905ef87c94cab28c8141b082dbc2ace175505498242429b67ee30bc485f6c3c42097105707436618021ddf24c9821b499ae1f250a9f85d542ede0a930484a0d84be2a7ee30bc492a6c3c426e3ccbacc30042e9a3a8d35f9875c5a7d29ae0ddace4d64135e49930bd6821b414da7a87266b876bd06b215aec9acc57b56dd2e6e90fd6876bb06b31dd50baa82a4c121247b76cc87b5663ffe15df0fbf85b5c2cde1dff0ecf87bfc3eee17ff732cb5265f2b316550fcaa2563b2b317d52a9e8e2a3d2b31f43050c82fccfe298959969685c4562b3c6290f858222c2fe6080b05f98272c2f969e58df2ccb2049e7ae768cf2cc20042aba369b0b9c9ba74a13243d9316185af4fe29e6598eba85eb5d73216550f92857bc13a2086d053687efc157e09090eb8ab444953ac259056a877559561c2598bc4822ec29761cbb0aad82d6c3eb61ebb0a3d82f1c3d4e1f470bd3a21643a0a08af35719319c3e161c8b0bf98782c3f16169b04f5ac16310b30c5d3f8db3e6360b31d0504579ab8d4ec21f0b0bf985c2c3d160a2b0f8d8296ddf33171105a88d07b9f3316490ba987fd529a21d550bf282f943a6666bd0fe485e742ce6082305119316bd73353a524c96ae663ffe14cf0af98573be7337297059f8789c3bc61d710aad87b1c14598399ba4387554818dbd998600859242f021f810458852c51bd21788faccc30043aba09350e9a87a04187a7793042f616663bc61d7140286e66754320a6d059f66666b0660a6d0f5b6a6662c921d5d0ba987f24969e82993b4e82eec2aa61d535e6482b6c2bc614e732ac874cc2e26d699059e8297c3f5a085eeb4cc29b4109d96998bca83154459a33ff0b4d87a6c1336159b265e85fcc10160a0b0f0582f2c1156092b0bf58772db931a2998fd68293b85331ee33af060a662fca1ee325a791753b933148526d1921f4d87a17393561632677992b419042f6d2663f0e16f4ea4cf9c645a5a0a490aae82d4c3e16) (ReplayFast.packedGroup 6 0x17df6c32c265d894998658436855b5024abba5042b8295c2c9e1d1f0b2f821fc2afe1d3f040785afc125e17a1394ba5c443c4e1d270aad8536c17b60a070b338301de522cc9104779ea1ca4cdbba5e1d2b2e95574a17a145d26ae96292e9da4e5d2c27853b498ba5c9d2bce962aba16dd0f6eb0383274b9da5050b85a5dc049c3a5846b82b3c2d3e0adf0e7fa38933b4b0a49394b8789c124e1d270aad82d6c29b60bdb045d825ec140e16670e838301dfd4a1749044b8795c3b2e17e70bcb8785c2f42cc9179488545cf50e6a01058b7fa975d4a16650b4785fbc3e3e8e24d752c292416a617a16652baa943cca1d650547877bc163e0a1f0f0f93e8de522cc913d437aa97e54a1f9f0fc785cfd3209f2a5917aa7585b8720a8538639d14d794a9905769485abb794b0c4f058787c3c94ae6a010a47732962bee0a0f047b87bddbb09d4a58b029c063294bf0a5310579296be4e4ce6d252c7815c049c4a5860287b542e0a0885701282e8439420bf704f69afcde14b388d394b6c29614ca388ce852f829414da1e3ef052f34942b0672970f138549c164e155b0fad82b6c117615bb0fb38736d2e4a0a6d040f65c978c4ac724f392c2a4c121215ace392fec9414da1fdefd92e6895364a0a6d04cb66c97564a0a6d041f6ac962a0a0a6d0fd6aa984173e0c1f055b8565c171e17df05ef829947152473f0e50a32042e0a9904e692fd894180a1dd50f6a85c1414da0b9f060f82adc2b2e1fdf05c7820fc103e17df04cb872dc2c7ee0250e5082e8417ee836156f4684962f42f8e0e092c7294a32581258ef68315c176e1e4f0a8f8797c38fe1d7f4712c5e85c049f6258bd6a58936c4bb311040075896cd2e1fd0cb12e989414da17ded312f68958c4b0a6d0b1f6189614921749044b9206bb44bea254d12c29b4396dea25e5128299554c1ca25fe128728414da1fad55308307c156e15970fefa298417bdfc258536aa984173e0c1f055b8565c3fbe0b8f041f8207c132ed6f8ca12c2e5c2c3ed6f8d212c5d4c2dea1f8706238291c2ab61f5b0a6d82d9c2f4e156732217c09618021df505fa9e90cb2a5e0258fff85f65320abbc50e4f8767c13ee15f30f52855b5950a0c1f05578260c10ca1e6d6b308587c2f5a1c6d54449df4b778b1fff40e287dcc2daa15d505eaaae65078a1e0f0f52855b5548a1e6d0e36b2913078b17530af985bcc13e615df0fbf85b5c3a1e1eff0fbb85ffc9a4a1d330ab6b2a1416ce1f67049f859bc2ab61f5b050385d6c2a4e17ad0f36871b47026387b644485ac5f762f108c0e2f7b143a1ebec58ab6bf423bd8bef450592821942f4ad6c56462b6314125ae4c4eb62c292416a6156d54889264de22216f705058739418326a0106258572c3f961eab04cda0da42e72155504dc85454122a1ed3046485ccc18520c450e9582cac2fe6080b05f9877ac15966232f262c75d5a18aff450a57a5a643cdaaac8ec62fc315918a156d043687fdb918b09af654282fdbe18b1d756fa2b4317e22216f70e7283065e5c2bd0550b47fd1639cabd05489477d17950a1c6d0ed77bd16180216490eae85d4c3ffe8545040e828742cae1fb70aa78557c14fe1e7f05bf8303c3d4a156d654287f7c2f5e09830bd6879b4167e1de35e64980cc2cce1e670fb88556c16b6095b05e38789c138e0841041685ad4167a1e7556149bcab0a8b0c010b2487ffd2c8a17810458872c415621e770b408275c3d4a156d654282adc146e0983627085bb43bc66ed35e648799c16b6157b04e382e642d6a162ccb22c7ffc2f5aac450f0787a942ada1e6d0e36b5985948aaa458f42a44a3948b871178e4820c418621d5104a8824443a223300e122c20042aba689905be855f4143243250fc66b1163aba17534822b76142c861e430b0787a942ada1e6d6542bb0a43e7e086f04c1af32412ce1f5b0bd385a8c3a0ad66172d464116180216490eae85d4c2a7a1d3d0a318718c14c61cd70a878794c3d4a156d0f36871b5950a16670f33878fc397e17bf05378556c16b6098304ad87aec178e09c77ec287dc42ee208410fe4859d42a121dacfec2c58b43d6a6bd2eec2f5614120609835530a6985ba0aed0529d297af3ab0be9850a7b87a942ada1e6d0e36b2a154a0a16b16b30b2223d30bba855530a5a142ada086d0ff3877ddacc274970e82873dcd5c64c670f858722c2fe61e0b0b8587a2c3f160a2b0f8d85a6d7e71968585fb85e7c2b2e1ea56542a4fa4135dba858ebabe565290a1e6d0e36bca13950b1ce55e82a30a3e50b2d2d631485c45acc21f0b04458522c391617f304058282c3c160bf30fc582d2c13961fab0ab5877adabc194858ff3b2c142e9a8b056b309a2cc29ca15950e7287b9413ca2d2d631485c4416f28711356c82bddf8c21f0b04458522c673a1de35e64878742fe6080b05058599c3cce0b1b0bcd97af42ab60b5b7ab087aec2af6160704e385cf4e4b6795ce582f37a42fed8b0584009a2cc5a5a171105bc87c2ca1326e9d0bf985865d2b1bd05860cbb5a3ba0b14f74e82c55b42f1ded058f52877dc17ee729704368789cdfba155b0b339289b4a0b0c010eae82fa43fd2088f37698213b320b0c010eae87ffc11129369189fb081417d21fe90b0b85f5c131e154f0a678223c2b9eab995d0285e3dec0a09ed6b4c7d817d7321f256b4c821b43ae21de3171f855147d361e52dd02c75d42bda09836a4c87c94391ea2050427a8a656fd21d550baa9528b440b1d713769708163aba17530fffbb565fff2153d0a318718c146616330e6b82ddc2bfe0a6f0af9be0142bda098358f47e0163c7e17ad0536821b5d7321e530e5f85efc3e4a16670eb3875c413de155b056d82424ca45fff9860087ffdedf217570f3b8727c29be1e7f0a7f851bd63f216d505ea85f5494a60b670fb38539c2ab61f5b056d82f6c117617bb050385d1c2eb6080705ddbc7e4147ed5f9399e829b42f5a086d045f876fc3ae230ad2c1b99b742f11d5f98fff8317553f2154d053685eb410da08bf0edf875c5a7621788d4fcc7ffc97be)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1711060c90f44179615cb2a8c63cd72e22f53504f082f9c292e0a570aab8535d166afb358a82aecd6d2b20c0b05058266d566b22cd659ad05e4c2f18b358a82b18a4459acd3504449ac54dc4a41790f858522c2fe60a0b0fc5873ac4e3e0b6ce69ac7f9c3d4a82d4fa9ac20041492f1350e9882cc42e621d4905a4821dc12eed0110f6b87a9417421689696a8562be26b155d05a9a40d429a61cd3056987d5c3aee175d0e6e8234da022090f0f5285414174208010524859243ffe6e250f858522c391617f305058782c17e61f8b0e5587eac2ad6091b0b658786c13561f030f1c824e410321e6d340a852fd4452284f0f338caec16b61607541aaa91438de1de32fce87f24395208c9050c852043dca82210aaa6a0d610021fff0b2e82864290209513b11640d61492155d05a9bf7543fda08570bdb821fda022080f0a8287a9417422d2d295987c2c291617430bf98282c17e6156b0ef585b2cbd7ac24505ee6af56100283d5041862f5610020aeb04f58e42c2fe61e0b05f98722d07abb76106187f75783aab5d556ea8779c38eef5d4d6eaf40442fce0a0f7aeaf97552ba9b5d58e9bb40443ded95d58a5ca9293cbab1ca150eab40442fce1ef70a829a56417e60c0b0bf98282c2e221f0b04cd87f44459a0b51356c68756700e09d6e0eac7a942aba0b534c84b5b543f060c430f2b854141742f6d5b37197f941491d6d58a8282e8535a9e6d58bca83154459a6da9334b8766c705ab624cd6ac20041492c2d50af08778417a21f0b696ac5fcc2d3622cd0f36a3f2385ab1e6d794260b57b9aa1e6d75646f3562e9a5ab0ee6ac23cc29e61795062a82554cd2e7294fa6ac30042c921753685285eb5cbcab81551aa822c429620ab10ee482f2416ee16810ac087324156e1eb70436855b42b6e09d70532a5c45712a38070bc48274415aab71105708560c8b7e4b732e818599c3cce09670aad82d6c3eb60bc704e382b9c3e8eca61329d874cc6caa16a3058685c341859a355ed2a82c942f4a0a650432950cd5caaee5542aa6b5561002169b04cdb98a42fe60a0b04d88562c2c960c0b4c206155722aa150505c7820fc103e17df05fb826bc17428c290bca83155222191558ab68203c141e08f70f7bbc4442dee15050bd0b1a53dcab540b04cb6b956173e156d0afb639563c0a0b530e72b049418322eef0622854542e721ed30b9996b8bb4ab16490ba9b61542cca17650fb28225c2d1e17ef0e8f87c7c3d3e099f060f821b42ada091f04fb85e842a0aebb90e52be154120672975ec88249c12de0b5b0e839295bf0abb7e9634a825bbb0ab1d5d0ba9a8e54174614630e318598c146608d70e6b82b3c2d3e0adf0abf873fc2c7a1e3f0e5f8794c10da156d0b338799c2f7e150f0aad82d6c9532095b05bd8541c2c0e1ca13b5a85415874ace95053787295c72ac69504f764e570e226da2f1cac242490b9a3958b2485d4d652a1ded060e8287418ae1e4f0a8f8797c38fe1d7f0fef82cfc10da156d0f5f8303ded2a0903394b8789c124e1d270aad82d6c29b60a070be38301c2f4215054092b9c9429de1f2505a285a157b2217af0ef1b3a563bca1d7104a27da574db214ef0f9285e842a0ae6f9634ae0445b9026da35d4ac77ac2fe61f0b4b087aa5618020c490424855c43c120840d94ac5f65792a09e10a4b8555c29ae15970bd09335b792b80954d30950cde12a0b9f05c7820fc103e17df04cb82fdc38da1ea505efae254174298c0dc4ac2d9c3ece155b0fad8599c2a4e729751147c25610da156d0bf38203c141e1ef70bd09e19b012b155d05a9b0c5413ba15dd0bd18218c39a60ad30fab858fc297e086d04e8bd054177e17a14b889345c2a0a1f2f4c709319c1116080b0595a8c5438de85990eaa9475b462b1ca5455470c57ea2a0b9f0eef82e3c107e081f0bef8265d294a1ca17a607d45610daf41504e88292416a617a1620aa5c45b82a4d170a82b48543cca09650eb287c5c151e1def058fa84942f9e6263394b8789c2a4e1d2705938e2349cc6155b0fad8536c15b60bf3050382a1c3d8e16670add87d9c180e16c70e6d85fcd0732e4a50e65872bcf50edc810f37748562aba0b535e0a85b743dba16d30f2ba0383782b86257b88770563f3e1d970fc785cfc3a7e0a1f4a127d0563eaa0ad53b4e9ca5cccee6f4f0a9f710563c3e179704dfbdc43702b1d3105f3854dc176e15770e5b85adc10da156d04db87b5c14ca7f174b88b7f9413a24d1777f277f963eaa0ad5296b7bf9727ca72970f138549c3a4e0b271c468556c3eb614db056d8281c150e1ec70b33856ec3ece0c070b638736dc94a83993d439136327cba22932098a13c2cce1e6704b38caec2ab60b5b0fad87fec2c0e1e8720cd9136499ce0909368b7979610020a490602877542eaa1cd50f6a85c143e0a1d050442a6b942e021f010e9882cc43e620be70a9b82edc10ee09770abb872dc2d6e086d0ab685e84136e1ed74b88a1664186e1ce50e5283064170a72533709874ab35cb155d05a9b639413ba15dd05d185e8c10c61cd3056987d5c29ae1d770f4f875fc2c7e14bf0f97821b42ada17a105df8243cd5c697112633a166411161c6f0405872959551d8e5f132aad943bda0857052b85edc2c9e1d1f0b2f821fc2afe17df0e9f824bc10da156d0bd085afc101ea2294b888599d0b32155b05d787fec394a0a8524c9adfa4141608ef0a4583164ed364c66d5b2ff594173e0c1f0f1f82adc2b2e1fdf0eef82e3c107e081f6c327f59610020a490436855b5024aa1257932b0e9522ca09e10af08778417c208970ecb85f9c2f2e17a14b88877450b32088b0a8b8202c39ca0c190be5826e322cb17a179d2aa995994ac6654c828285c3f1e0c4f5114a5c442cce85990aad87c3c3ff615070e5282a157949c665840085574186a0a350b1a878d42d2e2114d532c5a3c2fde990504fb7c9963bce0bd7045b871dd1c49e26584818220c15068c650ef382f5c3a6e08b70bdb871dd1c4a0ab6c632e6194173e0c1f0f1f8565c3fbe1ddf05c7820fc103e) (ReplayFast.packedGroup 6 0xc0561fa9a56418160a0b04cd88b342e22dbf4f366c72850d9a0c0561fa61b362d461da70aad8256c715a66b53b5a830fc2a0a0a6d433c6cb37e9aa1d7504c1b0d343bda0c5705db8793c2a3e1e5f0e3f875fd2e9a0c0f0532857b5f199b4cd852485c443fa231dd0aa882975a98208c8fc66f23343f5ad8cd8a8285c4587eaebf534ac72336167ed74d0f42872942a0a90cdd4da9a565419b0bf30ff98302c2fe6080b0505a7d363e1608eb057585d2c3ad60c4b04cda5033ae9baa190bd765d37969a1e6d059f85bb438da1ea50a8282e85cdaacac96eb0b2223969b0b250bd28219429de17af0a8282e85db6aaa44e1a6c75742ea69f8d05d18518c38c60a630b198235c39ae157705bb82b3c2d3e0adf0abf873fc107a163d0ae985f4dd299994d85d0b0fd3d29b17ad0b298599c3cce09670ab38556c16b61f5b0a6d8256c178e0a2704d3855ec138e0c270bd3823ec148ec04d0bdfb81342a1e1e6d0e5fa6934164a08650537b69361742feb4cd26c592418ba1ff55a26be1343e0a354d0e9cb713410ba08690a64876b42d3a1775041677136180215ad0f5687c842eea08410b60858b3689bf84d0f828d5343a7215a37812a21342c45f84d8f52854141742dcd56564b22242d62fd84c426c30046a9a1d390a9c82d64def1e04d85328e2b49531c04d8e3687eb42a1e1cbf053299aab3f1bcff563c6874c417ce153704db85eb438da1fad0f6ba3aa42d6dc78df9c6827843bce08970bcb871b42fce15ed4b7487eb43b2df38deec68295c2f6e1d1f0b5f871b4101e15ed4b7487eb43a7ddd8df2c685994292e1d370f0fa64243dee0a650af687eb4cb85e58de4c68285c17ae168f0627a663438da08f6ccc6c22242bda96e918b3726362aba0b537c86b5435c31a16dd50da786362c9217530bec854158d1a0b650fb285fbc3d3e091f04fb829942bda1fad0b0f8ce6c7336a9b5151f71a37da1aaff555468535c3aee14bf4b748243b551b0c01052485925911aa30d0ff0830442d2e1f970ff382e5c14cacdf5358a9b894133ac6290b8287c2c459a17f304ae87e2c16960b1d0e8ea2724119217b36944857c4a52e850d0b8b7223614921649045b87b2413ae15b70f5bab43414cac629358a9b894133a1705116687c2c12ba17f3058e8747513921f8b05a5828ac2ad61f1b052d85ecda51208c9745a874b43aa215f1381e8ce7c3c6e15c36186820db461bdd0d61fa70c369f7a08952324b53257851dd0d8afba5ba43f3ded0d8ba6a34335a1b08b77012734362caadcd4c686ed4343f5a0bbeda86cc99d87e9d50d8444871b571c20c5f05dfa57530a1b4fbd5e147e436394208010aaebf834186a0a350b1a878d42d2e08b70bf78757c39be0c5f0e36b44a42bedfe0ddb06875dc3d3e0bbf0e368243c14ca15ed5e6a8a99b6c1b150505d09a56417e61ff3060585fcc10160a0b0f85823ac15d6174b0eb58312c133617ad410682c942f4a0a650507a22d3041b164956068772413ae38077870822eb581bb00d4a068555c3e3e0a0f4a5285cfb281b0a4905a988b3416da099d04ae87474163a1ed30464b4a243aa2152d3d3287f43601b1fad04dfaacd3201b0bf30ff98302c2fe6080b0505871ac3ad60c4b3bb199f935feb15ed683473fd6125a14ed41fa85994112e15370b4785fbc3a3e1f1f0f4fbecd52ba9dbf5862587bac4e3debf585f98302c2fe60a0b047582bac1896099b05b688b344e3dc3f58a5cb809307ebd8750602877543daa17050e82a5c452be9cdf5850b85a5c14ae15570a6ba64132beba6f504f082f9c142e14970b4b8295c2aae14d7048bb809439420ba10b509a5643fce3bdd05f98302c18920849116685fcc141616b1048482f2c3a560aab0ae585c5c59b61f252f8ab62d34deb0c010b24b8bd43a6208b10a588779c17ae1d37045b85edc38ee1d77701285e2592e9e2f58400829258b52f8b564baaddd5d6ea1d010580857843bc20be10fab8580412021e4904a485f9c3c2e0c310f5287c2c1116148b0bf98202c14161e8b0515878ac2d1617cb059582c6c17163c810e4287fc42d121e6d3f0a871c487b217430471a8c536eeb0801052482cc42e621ed70feb87a942d120b8b05058522cddb9eb7585248557416a6de75295982fb42fda164f0b2f821fc12fe080f049785d0c3d4a2d2d0f858522c391617f305058782c14561deb0b6597af413d60bdd04ae9a2642efa157d0bca85ae415f1c975840082e842d4215a10afb823dc3dae17e70e7b8520417e60b511623779d71cea15f7047b8243c141ea4a4c73ac20042aba1fff0f52be1d594eaf27504ee85d7439ba1f2f4c708b4b429160a0b18c1729d62aba16dd60707c9d61002155d0fffb0b54186a16350fae82b74105e2d2d0b888222c291657e904058282c6f560a6b0b658786ccd2e090d0f8187ae41271f875be929f9845a59d875840085575af6a08810f748205c142e15d705eb82a3c2c9e1d4f0e6782375e35208f70f528541417424fdd0f3685fcc2d3622cd4ae475ed7a76a1697045b877bc2cbe1d5f0e6fbc6a42bee1ea505d08541501921795062a99a5c5a59d3b5c79a82c942f4a0a650432b76d43dae0ba14e70776d7696af8b566da7b6d62f2a0c555060736d62aba0b5362da8734c3eae175d0e6e854153c51c5b5cd5ab7ad5936a89b578888283c2a0aa9b5ee6aadea3936b1e5753e4626d7a36a1faf6e6aaab23a36bfeb50aae82d4d436b1f83062185415eda9feb58a82b73551851deb5852482d4c17da17ed042b821fc101e150545ea8257418aa515929598b4b42e221743527094263356b174d268ca32d5e56ade2904877cad7796a173f0bfb85dbc2b5e82b5615ac5415185182b58bcaab5544599bcb5f65aab2d43cda0a0ef65ac79b5e221acb5ee6a8541513518cb58bf3879b43b2db4b5f25a82e842fcd94b5bfd189f73c96bb8b57c5aa22d417420a0efc5ae64243dedb8b585d08203bb16b1717472a8745bd16b0a4905a982c74874988b58a8282e84d2b2090f788885bdc17e60c0b0e7285fcc1416)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d5d0ba9829d42eea0b3d28628248c144677f90f3e60e7618021c810b3a878242bea9e9d0f138249dbcc2155b05ad8308c144608bb0be38299c2b265dd93f626e67618021d5d1c46a5ac50fda6b45045d872042cea1e090aad857d53d3a16b50eaa82cf41846775cef4ec57544f9d9e9d8b2487575e35268450afa85ad4167a0c230b6cb2a7416aa65c578b09f8f429a2155b0fe4822ec3ce27ec4e54ee1fb48c8a1cbb0aad87d6caf8a5f5d0a4e879c5dcc1829d8eae85f5413aa1ce91c548e234529e96b10f5d8e8ecd68a155b0b3a878242bea16b57cd46127614920b5305f685fb410ae1db70b278597c10fe097f0bbf85414175e08ef0e798257415d61eeb0bf98282c17e6c81cf78ec24dc151e1def0acfbb7c439e669591b599674417e5a71d852482d4c17da17ed042b876dc2c9e165f0bbf85414125e1cf305b49f963a63bb0a50f139206418021e270e9382c9c2ab614db056d85b6c117617bb0f638209c28ce16c70e6d9db141081a51dde96bf8738a3b0b4f4c8e614763ffe1dff05328a6fdced9991dd48eba4762a0a4b78d48ef16b43dfdc91d8e6582b2c2fe6080b0f9585a6c165615c52bbc85e4c2f09fe1d8a82aecd4dc49de1d857585bac3dd617f304058282c3bd6169b0bcdbbfb5a039e61d8565a08741016179b6cb07e876180216490eae87824141208410fe487ad42ae21c910ae08766414fa17bd2ec8858b3043b0b530e6585b2c67fe17f3050587e2c2d361eeb0f69ba2d584c1d41d8e74b8044eb32e5ad16408e2eb083bc5ad0b6b7e077eada388d14a78b205df522fbad40ef16b42ffdc81db4ac85b2c2fd65da33c41740762fd61c9b2ed18314b403b15cf55cca7db5ffdb9bed75f6b8da3bfdb1fff5df6828fbdfdb155d05a9b0c2412261e1305ee87b4c3a3a16e5606469fb63ffedbed05ab61fb611da3e3b6b966efb78b5a093eedf6f16b415ad9bed85c9bcfb3d7db086d05368293d8dda084ef9f6c30043aba0b6962d685ba417d217e90ff48305c2c2e1dd70beb87a3c3b1e094f0ba785b3db3da14f77cf6821b414da0a4f61768213bf3dbc9ed0496b6333b3db1e6d0e368213d2dda0a4ee4f6c30043aba0b690a82b16b42dd20be90ff48305c3bae1e8f0ec78253c2e9e16cf052787eb4109ea205044787295219996ed8fb6b1bb54ddb0b6962d671bb618021d5d0b7482fa42fd21fe9060b8585c3bae17d70f478763c129e174f0b6782da585dbaced04c1b77342f1dbced8aad82d6c3d7614bb6b966b3b791da0c050baa87415d1da170f0f92a57543c2a994d34ac853dcdb52a2050e728223bd1db2e3f6e148723b91db95d50e50b43b4174214f6e876ee0b47532fd610b338759c2ab60adb0f5d85aedae599f6d859285e9414ca08650e47853dc111e9d050ebab0db3cedb1fff62d682d5c2cee08cf046f8537d6ada1dbf5eb682c942f4a0a65043285bbc3c1e146f0ab6b0db7dcda150505d0a30a37adbcd6d76b6bd5b4777ded6d8fffb0f343c1dcd6d8481a15b5eadb1ca14aea6d5b63ffe1c6d04368783c147e0a654036615b63ffed16d0a37821942a0af16d0fffa01b5bb9a0a3ef8b6c7ffd329a1e0ee8b6c7ffc3d0a1ca55b3685e9414ca16ef0f07855b5c0daee6d8bca8315412aa6da91b17a83036cdb150573369dbe594d9e66d840087ffc3c1ee06d05d085e5418aa669736d48cffd5e51ca6d8fffa01b46a0eb0a5051f875743ffe15050bd0aa4457b2216ef0549824243ca609e3059e82ff5c8da1f551c548f155ecc1e46d9d4c97c9c3ffee06d0532a01b5d52a0a3f045d854142f42155b5ec887fec2a0eb9910b77781b63ffe1e0f05d0a7eb300dbc8e95bb482c9d09d2388ccfd6c54152251efad8f138549c164e155b0fad82b6c3c7615bb0e6da08a34f5b1fff045faeeb43cda1e0eddd6c7ffc14cafdad5ed687d5415aa38a925a79da7417760adb0a73a0eb4f5c69dacc1d6c7ffdab59fdad8eeaaf6b7db5a1fff4ed6c7eb43b7dedad8fffa56b56dd2b7690593a13a5cb59d5addbb4a56b614da0a3ef2d6c789c6c762a94e2d6c30043aba15f347e6820d4126a15350e9a82a5c3e6e14b70ac782fbc3fde095f0aaf85d7c3ebe16df0f6f87a043b029cad0602877543daa1d050617a653587ea1df70e5085e84d2b216a10bd685e7c17e60c0b1dee8260c2bea17f3050588b34148e1f0b0b258312c29b60abb062485ac569999cadc416abf343fea17ad5b968297c133a086d0e36877dd015a842d0a829b8958c526b150fd68257410be1e1d0e8e82c75139217b34716a32643d5e1ca547d4602b6111269590a8282fcc3fe60c0b0bf98202c14161fad4fa66dcb6125a972ceb96dfbe42c91972d84e8bb4b411120a656d968217c14dad8cced96c31742e9ab32d04a6875d4bbf21ca141966ccb62e8e1f470aad87d6c16ce09677eb060cb62a0a6e255e96c522c16da0a0b0e757b4b63bee1e6d042f82e85085aa52d059282195856a1eaed296c592418bafa2d74a4878743a3ace490bd9a38b42aa6bcc97eb082a4c16ce17670aad82d6c3a761ec70f9d85f1c2c4e0c2d04788532410ba7ad2c716c5d4c2cce1e670aad82d6c16ce09c70e9985b8c1059fa2d8ba987a75a85a16670f338259c2ab60b5b0fad85cec178e0b67059d8271c15ce1e8704d687ab43e260a930e9985c24aa4a16e32ff4876ccbbd1d42d8aa9af32415261eaf76b0b6933085b165504aab9b53705b1f55056a8e2a4969e0bbb21e2bf583105bafcd601682c9414ca08650efbb69343d5dc02defe6877dd9f9a15ed521277f37df9a17ad52127bf362ada179ed7e6c260d9f9bddcd0bcf63f363aba17535966878f42f0616430f21878cc126609570eab851dc14ee0b4f0b8f82d7c28fe0aff051e87f4d079a0a650b07b0f363c0a994cc1e6e773413060c3f6ee6c5e852ba99dcd8bd6aa7342c1ef5cd0602a6533eb9b16a30bd387d6c12ce15530e36879b42b7e1f3f0549af325dac2da4d04376a7361112e6cd5e6a87cfddd9a16a30ed385e9c2ab61f5b04ad87aec38ce1cbb04b3b66a3dd9b) (ReplayFast.packedGroup 6 0x84f55cc85e3c29ee1eed5a7e66ff62e9a17ad0b3687eb414da1e6d76feaf7f547fabcfd537668ff63ffe08cf0a4f823fd9bf9bdfd8acf85bfc139ecdfcf6fec305c16d2a7ece6fec20042aba1fff50fe820d4186a0a350b1a878d42d2e1737045b8763c2fde165f0f2f82d7c11be1cdf056f8277c2beeb12905cf687f63ffebafd0aff85d5c3cee14cf0e4f8537c3cfe14ff0eff828fc3c1e1dbf0532aeeb42faa4a530fb3a16a56fb9bafdde7ebabf416d2b6bcf57ec2da5217ae0bd62d68e04d817a1795062a8595412aa22cd36d49a5658c51bcfd84c78553c3e9e1ecf0ae7aae642f1e14f75a7ec260c14ca9becca7ec795c10eec37cd27ec7fd5def9c4fdb4aca575309fb0c1753f67e3f6715ab8fd8e6da3df415b6ba3cf47ec75743a7aa81ce47ec7e95387aa4e9675e8a53ce5a590fdd61eae2f3c1fb0a4d2242bbd8381fb092d576e603f61112b9dcffbec75b428da6b590507ad1f3defb0b25052aad5f39efb14654ebe63df6bd2aa718fbbec2fccd2b1b77de3bea5ac4715a4f3d77d497e8b8efb15d50a6a954f5d6fa94b52fd18e2b3d6fb2c81279e8789c164e155b056d822ec2f761f870e6da0ca386fb0b690a8282925edaa900d34ac675f63b0614e13242b4985947a52f9701e6d5f63d4a1fff0bd6b45f42dd20c170eeb87a3c131e1d8f04a78553c3e9e14cf0b6787b3da17aa01ce8bec7ffd1cfaba7d0b328225c2a6e168f0bf78747c393e1e9f685eb16b43b3d8e7d8fff8278417ce0a170a4b85a5c14ae17570a6bb42f50839ba7d8fffa71f413fe0b570b3b879dc119e149f046f859fc3cfe14ff6e3e877fc394a8f3d0436beaf3b8fb0b936b5e671f6134a847cf63ec2a5c3e6e158f05f785b7d4179b47dbdac99d64894aaff10f7b8243d4179847dc85ea8af5c57aa7ed540eaa475c17ac5ad0bbb8743c13be15df0fbb87dfd817a092d0436824fdcf7a17d94a6e8775417aa17050e82af96549d22a7d0e50a6413cf7b093f0f92a53742bdecebd605e824b43f5a0abf0eb8be0755b7a1ca13fee853d4133a6b1504ad8236c12ba155b0a6d878743d8e16c713466b6f6157e1d711c468a53d797a155b04ad87aec298e0b671c54a7ca45c0214bb0e5d82d6c3eb609c7061387a9c2f4ee1bd0496afcf3c37b0b4d575e82255d97a0be50ef285f9453ea16b557ee6baf6604e08aee75eef9645902de09445e6daf78b5a1776eb5ec7ffc13fe0b5704678527c11bec63cfd5ec7ffc2bfe1e770a678727c29be1e7f0a7f877fc147e1e0f6974851bbc57b1fff745e68af63ffe16e90467b16b4139dbcbd845dbd0442c127ec4f65ee70f411761cbb0aad87d6c16ce1e872a2e652f7053ab9dd342287e943ae2903d5cce6e2f611121ce94e1ea1f73d17b1e8f0a4fb16b42b3d88bd8faa82b54ed39b0bd84f6a1473a17b146d4d1e642f78b5a177ef05ef16b417fda0bd8e79a68f3817b088905b4854157e7b9f3d579e82afb3e7b0a6d659aa57535e7b174d6ee6a94731e7b1fff0aff85d5c29be1dbf689e8783c15da0b697d9ec30043ffea63d046a85b542faa4a5305b385d9c3eceb7dd0aad82d6c3eb61ca1045d8281c2b0e1d070bad8201c715adfed0a82829b4117eba9536d1ba4f5b8721de32c1b875c5b47a08410490a97c3d27b1fff0a3782a14394a4a575ec885bbba27b1fff0eb487a942f5aa63d0b6a855b5bfda0ba10a82879b5548a08bf0a37aa2255411b63dd37687dfbac7b154f0f3fb16b43efda63df3b6a9eb38c7ba43d6084618f63d8ebced04e36e8f6164e2c80ed1edc78c3ab99a3d84b6875b42cdaf6b0e51ee48f42faa67032041910644159923d979f8d4ec3f0e0a470aad8536c12b60abb754a670f63f4a1d7106246b0f611760abb0aad8536c12b61e2705238b205d051a43d84448269412da146d441e6e0f6184e1ea70bd39d6f42d0a803d57ee620f62cdab6b0f81ec75c48c4a1d556178640f63bcac2f0f01eddc142ae2f210e01ecb20459b5803d8eae831743fc6154504a2859f4b0c9afdd8eae82cf42ea66d010e996df7616ce363b122a65f762e9ac7dd0a32a1f738fbb1e4d6a0e61f775dba1e4d16408789c2a4e0b2777d68556c3eb60adb0b6d87f6c3c7608bb04bd87e1c3d8e15bb0e6d854c5f43a7ec50f38855c418a18ddd86008592429e27ec50f38855c43f9208410e54877043be1b9dd8ebaabb742f0609570a3b82d3c2e3e0b5f0a3f82bfdbdba0a0505b482d44673a390b12978f8bbbdbb0b69628e873cd5239aeddbe42a0a742972de9d78d4a53742a0a0b69596e82745f9bac35d538e820bc3a5e1f2f0be782c3c115e1fd751ae6cb7616f209d12aaca93754e3afcdd778ead373f9bb08010524857843bc20be10a8b87f4439ca0c1911956d3776eba0ba5446e65376134a1ca50b37693762aba0b530bd18218c38dea3150b8882d44165623c10fe86237761baff5d15176c3761002155d486ec30d4146a16350f1a85cdc5429ff5d8400855743dd215e90f8782d442e221ce5119587f436ebb70d93d43b1d75d6badb5d151771d76164a44d975aeb4d75b6bb16af65ae855bbd6bb1f0f0a47b2d7616a217110e7287855ac49d35dd1ae8c4fcd41215eed1aec73cdad61c35d8eae82de4d08ab99d059282d5429aa0ba541ceb4c746a76c05d062087ad42ae215f50bda829d4167ab05d0aad828ec16f61cfb0afd877643e7242c50efcbd0a42b86092305288734416660be305049fb1429760b5b04e387c9c3c5a1e7d0f0e8206416d208010524a127514ba15e10ba48795c3eae1517278c82c5b14bbef1d0aae82d4d18baa25d0b6eb117344bbbc5d4a2e873cc139e72d8de2ec20042aba16350e6f919647d823754c62ec20042e020877357c830db28bb155d05a9b617588bb1edd0fc187ebcef6a1ceeec2ec557550ba15dd37dc6a177e0ba1f0f3b8c8523be0bbe91d396c6c1762db608bb0bdd87b1c104e7f44e02ec30043aba084104ad8756c2eb6155b05ad87d6c12f617270b1d85dec3bf617c7057d87d9c2b321f3965ce857d42d6a0b3d061195313973b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8f33aca998c171dad63c6b1a958c103d8d63841a8257c2ebef7030a36bb1f5ee05a563852482d4dacc61e6504b2855943e2e09370547877bc163e0a9f48b182da5c2c5916384d2bdc0bc2c7f7030bd6875b43deef70305c9873cc2a0a36b3778e82aad704617f37bbe9d68bacc7a6637b8182e4dfef9a663fb81822243ddab3a306028775417aa17550e6a87b54110a17050e82ae08db746fc6305b48269528c6f874fe31e718dee060b93538e6718e1002f703723182c043eae1e1705b482695784594638e50bb08bc8c7155d05a9bdc0d6f4609dd0431825dc3e5e0b6904d2bb08dee061ca11c56bbe0da94a095b0eb887c2c2ab617f3045d87cac2f1214f10a3688d3c177e09090f776de8e1002155d486ebdc0df7460b6904d2a848bf747f7030e79a90f3b747155d05a985b743dba1f83062185b4d29f9b3a38aaeb0e8c3dba1e57043bb8b0b87470b69052482d4deb460bed0bf68215c3b6e164f0b2fa350beb4708010524bdc0dd24609d1425187404160215e10ef085f843eae16017251826942a0a81a37c7e82935c1fad9595c11b1df5894581a3fb81851b43fa217970f858222c29161c8b0bf98202c14161e0b0ef585a6c14b60bab053585e6c2d961c9b04f59768c2aba9bfd7b81b328d7046af830e509f1e43c727e152a0a85af43c1a0bdd0e8e82bf411fa3754e651fdc0c39e61fa505d28545d6e520b16f251fdc0d9efac4a38a3685e5b094708010aaea730c11021ee904f4877a4399ef7030bec826942a0a8b230526a648c189ebf230e50990537e47f70357c18240c5902b823051c8789c2a4e0b270fd282e943996155b0fad82b6c3e1e148f0bf9822ec2b761cdb6c91b2473164799230627a4c8c3942f874c991e6ff5ee0696b10fd282e943e1ec0fd0a478240c59020a390f138549c164e1ccb648e8556c3eb60adb0bf9822ec2b761cdb6c91c7a2d1bb999238a36bdc0bd2470801052485c043e020b310b9887cc42a92097744116848e10020a490fffa6ff5ee060b930e9882cc42e621f310aa482f9c3bae15370f9b82edc28ee16770abb85add30460c050eea82f542eaa1cd50f6a822142e0a1d050feb85eb412daaff10e5bae08d7847ec236e11c72842e22ac22f611ce23444b5ac238aaebdc0c5a5a1f0b0a4585fcc14161deb0b659768cf8f24dbd0f1c6e08e59024f3d1c466608fee06096d0eb6872dd1047f7030e7987b5c3ddaa4fd7b81851b4136ecf7d4fe182935b2b2b77ccfe1e6ff5a586150545e187284715a095b0bad8556c3eb608bb0543856ec3ece38a91700aaf0dc1060c36d5e1c306439caff68c5e1ebe0c12062c811c4687e94174a0c370b1b85575ee061cf36f61a6b0c2fe61d2b05758226d0386e9c305ee82564122615c50455852ac10160a0b0f4d8796db651e9c385a9bdc0c17d617eb04058282c1156099b0f69854543c2609c4c0e1fdc0c2dca1d630fc277b0fee061cf305b182465bc3a08450e9582cac2e5617f304058282c3bd6169b052d8526c3f36b728cd61c5575ee061f2b0ef582f7412b209130ae274b0f37fa08e1487e78b0e2aba0b534e6185b743f060c430b69b0df3398708010aaeb0d0c186a0a350b1a878d42fde165f0e6facd0c16d2b8c325acbdc0b718708890f76a6ff5ee061cf3527e85f642a0ac0c30a368845418be1fa5576e7030e12062c8104938549c711a0b5b0fad82d543f4a0ba50efd82bec2d5e14b97b81873cc82b21f390e7285c45b6bae61d04179426414721fd1042c9226366871ca105b4bdc0c39e61505459470d0e14920b537b81ba90c17da17ed0e8f82da43ada8d43fb8182e4c101e1eed54a182935f1fad959647eb83f4175e2c810b52b690c7119a943fb81873cddefade430e508541412ba0aeb04f585fcc3c160bf30e45aaf53bc87f7035321ad90c3c9a1ce9647e851b53485b643fb81851b42d7ecf7d57c16990fee060b9316408e2343f4ada4385d2a1273348797dd0b5f7a90e2aba0b53578185e8c3f461e9f414182da5ee060b930e79a93f5db061e4d0bec854151e06090f0f76b610c12062c81279e8314c711a089b0fd285fcc38def77d46547610f37faf7030a3682efd5f061ca11c568256c2eb6155b0fad822ec150e15bb0fb38e2a45c02e08377c1f6aa438ddaf838b2485d4d37faf70305c9a03f5053ade9d0eb887e95387a3e3b4a5eb0bc4711ab7dd431e822ec29761cbb0ef282f942fca155b05ad87d6c3f921d330ffd8541c2c0eb83cf6c1e6ff5ee06ee830beca3c0c121e1eed77d4851b4177eb983407ea0a7591f9b983cdfe8e2b412b6175b0e6d854142ab61f5b056d822ec150e1da70add87d9c164e38a9112087cbdc106a4dcf741fdc0c17261cf304818b20418a6152705938226c3eb60adb0bf9856ec39b60bf37fbebdc0c17261cf3044487bb4715238ad647e871bc2a0a69596e5460a0fee060b930e79872d4149ab8fd05b4bc20c1206be092a9e826942a0a0c53044d85fcc17e6695947818243c3dda38a97c7eb23f5b9521c6ef841fdc0c172644853031bf423c1071fa5781e6820e3bda0c5705db8793c2a3e1e5f0e3f875fd5e07f7030e79b42f31e071d6d7b81c7ffd9a0608890eb4b8af5457a84fd6b1e87ffd160609ff0b3b8237c2cfe08ff61e662c0f37fae8fd56818775c131e1d8f04a785d3c3e9e16cf0ae78213d3a0a16ed500e6b40f8b5abec4e681fb7f42c921fff4dfeaf00c13fe15ff0bab859dc3cee08cf0a678527c393e08df0a6f859fc3cfe08ff0a7f822fc3bfe1e0f0532827b416d2a63d585e823542daa17d525298728416ce17670fb38539c2ab60b5b0fad82b6c117617bb0e8385d6c100e0bbb1c56828fc2a0a086d0edfbecf50c221fc9050485e243ae29395749e6f00f200684030acf85dfc17fe17770b7f8277c139e1d0f05b485e8410dacd0d605e6100f37fa15f36801a9bb4131e1f4f0f678213c29ee0a6504f6bffb3a007154f5b1e6400feffaa6ed0acf85dfc17fe17770b7f8277c139e0b690a82b13f537faa0ccfbfee6ff4131e154f0fa787b3c2b9e) (ReplayFast.packedGroup 3 0x90f5331858fbe3c79bfd7b8182e4d1ac6096d5041874c42d6eaff15331872dbbdc79bfd7b81a358c12daa0830bc18555c38ee174f0f8f873fc2e7ea563041f61b8fee061cf375718278414aed0bcf571e6ff5ee060b9346b1825b428daa08358718225c166e098f044f8267c2c3eb7e1048f8307d39860c050eea87b543a0a0b690fe782695b846f70346b185eb412dac03d0f1382c9c2ab60adb045d8736dd529b0e3cdfebdc0d1ac6096d5041abd8c3bce0c1704ab8235c3b2ea56304cb6bd8f1ec6094f578163d8f36c6d7630abfabc0baec7af034dfebdc0d1ac6096d5041851fc3a7ea5630bef66d8e2f6eaf02f5b1c7ffd37faf70305c9a358c12da16e9050b82f5c2d1e1e4f05a78233c159e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1677046f859fc11feaf02ebf1f7b8d77c6fbe305f385a5c29ae86e2fdf1f4f8dd7c5bbe38a9b85fbc3d3e86e2f5f1e8f8d7bc60c170eeb8763c2d9eaf62e9f1c2e8c2aee0adf757168f8e12ae147705af82bfd5ec5bde3cdfebdc0c17268d6304b6a820de3c6c5e37571822dc3f3e6b59533182e7b8bc79bfd7b81a358c12da1d6d5041875dc297e) (ReplayFast.packedGroup 1 0x3ffe9bfd7b81825b54106bfe30b328525c3a6e1e8f0b8f8527c2d3ead63050f6ff8e3ffeeb636bf1827fc16ae))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [58, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b20 : f 20 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b40 : f 40 = false) (b44 : f 44 = true) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 45, 65, 77, 79, 80, 89, 97, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 80 ||| 2 ^ 89 ||| 2 ^ 97 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h80 : (2 ^ 80 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h89 : (2 ^ 89 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h45, h65, h77, h79, h80, h89, h97, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 80/2=40 by decide, show 80%2=0 by decide] at ek; simp [b40] at ek
  · rw [show 89/2=44 by decide, show 89%2=1 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b40 : CertH5.Sinz.extAssign p w 40 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (40 : Nat) = CertH5.slot 39 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, true, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b44 : CertH5.Sinz.extAssign p w 44 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (43, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 43 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b22 b32 b38 b39 b40 b44 b48 b96 b103
