import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 4496334851) (leaf 1275125763)) (.fork (leaf 4496384003) (leaf 4496449539)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 13087334531) (leaf 13087563907))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 1105927))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 22541666164743))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 79791760605869319544422404)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869320014209028) (leaf 110511187370119)) (.fork (leaf 110512261111943) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (leaf 111610833232003))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42333143932933) (leaf 42334217805837))) (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017453136196747268) (leaf 112711552835717)))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (leaf 113811198697607))) (.fork (.fork (leaf 113811198828687) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 46732801155093))) (.fork (.fork (leaf 29139004465157) (leaf 46731190509573)) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136348821)))))) (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 30238247673863) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (leaf 100615582834823)))) (.fork (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 48929945346057) (leaf 48932092846103))) (.fork (.fork (leaf 48929945329673) (leaf 48932092846101)) (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 123318403422878472489566344))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 6107144219) (leaf 2080595987))) (.fork (.fork (leaf 2080595979) (leaf 6107160603)) (.fork (leaf 698225385127853240133640929290) (leaf 10671579283))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (leaf 1318945))) (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677893785)) (.fork (leaf 125736550106432867944038544) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 56628003266567)))) (.fork (.fork (.fork (leaf 56628540137479) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 127550160291364786691915910))) (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 57728185999369) (leaf 89464347826477860678582308)))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 128154696997159993552978084))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 1400875) (leaf 90068884532266470469812234))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447)))))) (.fork (.fork (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (leaf 64325255864341))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (leaf 65424767508503))) (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 135802505322663)) (.fork (leaf 132386453901671256282251430) (leaf 1515577)))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 138001394393243))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))))) (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 35738356211759)))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 96114251522628260181950494))) (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 4362592317) (leaf 4362592313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575905) (leaf 4362543153))) (.fork (.fork (leaf 4362543137) (leaf 4362477601)) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953559217)) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 55531042086981) (leaf 97926681115943860034904130)))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 125907840311429))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 137221566992417901034094726)) (.fork (leaf 119311039013063) (leaf 128106595131529)))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (.fork (leaf 50033081294923) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 51132458688525)) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (leaf 139035177109789777520525452))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104534031))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61028197556239) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192721) (leaf 114912858317001))) (.fork (.fork (leaf 140244250521373594172850320) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))) (.fork (.fork (.fork (.fork (leaf 64327403610181) (leaf 48933972254741)) (.fork (leaf 64327403610133) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141453323878914215296663700)) (.fork (leaf 1777753) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526963769369)) (.fork (leaf 103972048106303450790821912) (.fork (leaf 136903762026697) (leaf 119311307448473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (leaf 138003407855771)))) (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 121510330736797) (leaf 139103053652125)))))) (.fork (.fork (.fork (.fork (leaf 143871470702081848601378972) (leaf 1826911)) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332555735073)) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 15504007363) (leaf 16309313731)) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))))) (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 128108474425509) (leaf 134705544192197)))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243881) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642281)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136904835670185) (leaf 138004616012003)) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 1957999) (leaf 62129856897103))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))) (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230478) (leaf 1974385)))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856913457)) (.fork (leaf 62129722695761) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 67627817787491))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461493) (leaf 151125025714356761367576756))) (.fork (.fork (leaf 2023543) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672183)) (.fork (leaf 136905775440055) (leaf 140204310323383))) (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 66527500640313)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 16846315739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 153543024963568506460930236) (leaf 69827243663455))) (.fork (.fork (leaf 69827243532351) (leaf 140204578889967)) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 4210947)) (.fork (leaf 4235779) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4210951))) (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (leaf 4260119))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4342041) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4227357))) (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4210975) (leaf 4227365)))) (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4227369) (leaf 4276521))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4210991)) (.fork (leaf 4260143) (leaf 4210995))) (.fork (.fork (leaf 4243763) (leaf 4325683)) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276537) (leaf 4211007))) (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (leaf 4243781))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4211019) (leaf 4243787)))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243795) (leaf 4276563)) (.fork (leaf 4227413) (leaf 4243797))) (.fork (.fork (leaf 4276565) (leaf 4227417)) (.fork (leaf 4260185) (leaf 4276569)))) (.fork (.fork (.fork (leaf 4325721) (leaf 4211039)) (.fork (leaf 4260191) (leaf 4292959))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4211047)) (.fork (leaf 4227433) (leaf 4260201)))) (.fork (.fork (.fork (leaf 4276585) (leaf 4211055)) (.fork (leaf 4260207) (leaf 4292975))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4227449) (leaf 4276601))) (.fork (.fork (leaf 4358521) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (.fork (leaf 4325757) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4530727))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4407687) (leaf 4424085))) (.fork (.fork (leaf 4440469) (leaf 4424089)) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4456865) (leaf 4424101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (.fork (leaf 4407723) (leaf 4506027)) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (leaf 4407755))) (.fork (.fork (leaf 4440523) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489681) (leaf 4440531)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4424157) (leaf 4440541))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4440549) (leaf 4407791)) (.fork (leaf 4424181) (leaf 4440565))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (leaf 4555259))) (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 286731) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 12080021515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 548875) (leaf 1597451))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (.fork (leaf 13691347020) (leaf 13825564750)) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (leaf 94567664025616))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 9664421904)) (.fork (leaf 14698020880) (leaf 15771762704)))) (.fork (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (.fork (leaf 286739) (leaf 1204259)) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11543928876)) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (.fork (leaf 1204283) (leaf 548883)) (.fork (leaf 1597459) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 14228283476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 745491) (leaf 1794067))) (.fork (.fork (leaf 1204315) (leaf 1925139)) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 10201030680) (leaf 10201096216))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (.fork (leaf 15771828248) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11275624488) (leaf 11544059948))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 12214255651))) (.fork (.fork (leaf 1532067) (leaf 13422362659)) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (leaf 1794211))) (.fork (.fork (leaf 16643981347) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 12550766636) (leaf 11543273516))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (leaf 116559775957036))) (.fork (.fork (leaf 117659287601196) (leaf 14698250284)) (.fork (leaf 15771992108) (leaf 16308863020)))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 12550783022)) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 15772008494) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 109963377180726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 12214558774) (leaf 136351656640566))) (.fork (.fork (leaf 548923) (leaf 1597627)) (.fork (leaf 13422362683) (leaf 13691740236)))) (.fork (.fork (.fork (leaf 14228611156) (leaf 14362001467)) (.fork (leaf 14362828886) (leaf 942139))) (.fork (.fork (leaf 1990715) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13423370312) (leaf 13825065027)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 1990723) (leaf 1597555))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14698578004) (leaf 15772319828)) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (.fork (leaf 14362042454) (leaf 14698594390)) (.fork (leaf 15772336214) (leaf 14362239062)))) (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 1925211) (leaf 942171))) (.fork (.fork (leaf 1990747) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 16644923512) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30a986f6839b42fea0b75056583b2c1b960a5304a98234c3f660f6b044d8d3c24a530ded0bfa839d252530b090fd9826b41bda0e6d0bfa82e241cea0f4906e58324c785308d3044d4b0a61b3209e506ec896c41ef12829840082c243fda1fb3057e8260c1bd6095304b98392c1d9609ad06f685fb41eea0e6d0bce82e241cca0cc906268db2616820cd49364c2d2c1796086b06da883c245930801058487fb413560dab05d585eac14a6095305a98234c18a61fb305a582f2c10d60b1b047582ccc2fd60db5194082d4441e20b810ffe8220c11020bbd0be082e741c1a0e6d05c48d2c44a1134498ff687ff411060f1d0bce826b41ee93f898fd98be2617123789873689e26135a0dec9dc4c2c243fda0e6d0bfa82e2418e60b53053583c742f3a09ad073a4862616122289073682e243f663a898529827ac65130afd04c148a261bda0a75063a8260c1a1a30b104f54a2261c660b509844c2c241cda370904648d4226e130b0905c482c4414e608d305f9820e45a130a65049c4d4261612250987a48324a721308c907a48c3c262131fed04c1836741e3a08d506ee8ebc4581239d107298cbc41aa52c0984718efc42f96095304398ffc416260dec9ff8c2c2411c60e6d06c68c7c277e30b09047182434161a0db507368332c1b1a08d305398c7c6171208c904a48384c2fda0b4d05e64ebc610560c2b1978c254c16a617cb04658858269e30b0905c48d2c41cca30f19fd885fb241e339b10ff64fdc61bba0f1c97b8c200416121fed062987ecc16960bcb1ce8822041b6a26b10be0838341bd60beb0486839b412a60b530ffe8d2c417120b1b079583c742fda0e65047e8324c19860d4305e64fec63fda0883064982e8c173a0bbc95d8c20041612099105c88de425b630c0d05d6837b24b633c4104dd4e6c6121a098306ee836741e393eb1879982b4c3fd626b18ff68360c17061ffd1be848ac6161217ed05a48282269630b090fd98e2c6175a0b889458c94c41ea130b1852982f2a41631ff905224fcc618020f0905bd833ec15360f9b064d8236c16b6238104c04d4c661c20c529298c27041aa1393184008314c11023f6104e089f425c630eb50684833ec74630f9b05ad4a8c6139a36d09918c7e941991223198708b84278630b130bf64b0c6139a21d09a18c26ac2f560a530469821ac2fd630d09fe8ce88410012fd184018df4611fa0f1c93e8c354477a31feb056983cca67a3080105508368411012dd185fd8266c1ef525d19ec08260273a3080104d083284110121d186298fb4614a609ab1b68c2ab42fd926d1878487f34116a2cd11168c22a419520a489668c300412120d0906908a3462f6209809868cca047ec120d1847183b346502375185c18384c1cc53b51875d8266c1275335186c68253246a309ab0529821ac7cc2239092a8c2d4c176539518400826ac2f560a5304698314c166628909328c234c2fd63f609528c2c241c660b3305298234c3f6617ab124882e2250a30c0105ec8376413d2085904c04de4617120de104404ee4618020e6106308260247231fed05d585eac16a608d3077985fac552131918ff6834cc1e660b53056983bcc3fd62a91866c82b6417060d830fee829741e39249184e683ab42fd9289185a883d4415223f1185f0822025e230f3314884dc4610020b090435829ac12d60a5305a982b4c1c660c7306698a44616a20f5105f087f8458c12e11840087fb418a6086b1fb082fac16a60ef3056c8336414d20e69044082c641e39201184d585eac14a608d3043585fac57c33e611fb04cf8613aa0eb491f0c2c2413d60deb05298254c3f6609731a7082e241c220cc89770c300411820cc11d70c26e4192a0ab89970c2ba417b122e18529838cc1ea12ce184d685fb269c30b090494834a4171128e18fd98c38614a609eb1fb0c3bf417052f618bd2831a4162a0d8b07c58294c16a6086b07798f9841eb1256187318c18417d5296185298362a62c30bcd0bf6485861b6a090c9f30c7fb4157a23209b30c2f6413b20bf904ac4a98612a60eca9930c35441ea23c6184e08220258c30b8905488220248c33ec104354e18613562ec10bd54c18616a60e1a9030c234c2f553fa185a982eaa5f430eb51bd0c2a6c16f527a194d08f5041ec60823063748e8618a60cd3052982b4c13d6096b16c04a68619c63d4107b182d8c1b860ca3060949a8612d60ad306694aa8617360a471ea048a86103a085b1c508316c1e0e0e9c9c50c338c19360d9b1a6082a6c17360ca304c38291c18260dc307b148c86137a0f1c9e90c3c2412120d0905b883ac41491292184458322c14a6095304f5831ac5b012621869a832d274430ea105d0822026443302107ac82bcc1de60a5305a9821ac17d62d809810c200447822d810435825ac14a60ad305798334c638123c18400827ac17d60a5305a98314c1de631c184408210419b13ec18529826aa5d830a530469821ac2fd62d809560c37a413d222c1874e8296413012cc18bee8360a69830c9b06cd82a6c1736098705238fd067a820b6297a0cf5041ec537418ff68302c10d60f1d076e88d0617ba0a789ea0c338c10a60f9306094950613d60b829ca0c3004103a0ae907748f90613022e41874e8d90610b60c5b07834e906153609069520c3c7464830a530435489061c760dd89e20c2a6c1c752c41849c82e0c3fe6095306f54a1061e1208db04dd829241bca0b789bc0c360c14f209eb15c0c294c18153381854d8236a470309091ec0c35c414912d819f4087fb26b030a9b04838a60273030a59074e4a606103a0e7d043e83a727d030d8305c187ff419fa0f1c9d40c2e641bb12a81854d8326a65031fed065e83af41e392c8185848238c1c5a092d06f64a2063fda0f1d0fee8236419b209c5047449c06161208e305f185f8c171123018584820fc163e0b889a80c207418fa17bd074e4a406191a09fd05c14840614fa1fbd074e4b80616b6360187cd82cea4c03081d064d8216c15360c5b071d83c1c17b20a7d074e4e00613020a4906cd82e6c15b5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9d05ce8260c68eb0c93101c837aa70eb08e304f58a31260eb3281065e821ac14d60a5305a98274c1c660e7304d5827ac11960db5151a8bad2736b2dd5048b8d2d41e9d21b595d28e3127d6b0de114d44bad618d60a6b04b58254c16a60ad30be5831cc19a638549a5acf984528a086b0535825ac14a60b530569838cc18e60cd317c24acd645920d50999ac252416992335840e8338c16f60cfb054d83e6c120e084705c38d8d41d392e3597ea82c226c6b0c131ea08228c16c52a358584821ac14d60a5305a985f4c1c6609ab05b58346c18e627d517eac2e445b620b8893eac200416120b5106a882e0472120b1096eac30041e060b6d06ac8245c432a31950435831ac14d6096b05298254c16a60ad304e9838cc1ce609ab04f585f2c18e608cb0669836d470aa17fd04418a89414262e3907cc82e645c4a26e906fe838ec12760d3b054d8266c17360c9b077d82fec2ff609810bda826341e221fd5057a4e15610020b0904718ae9413060b130789837b42fda3f69073682e24664a0b5106a8824342f820b810fd04c65665020cfe90cac268c7a4a2ba517b28294c18a61fb30ff68207419c60a13138a83074133a21251712824f412060dd91d628304a4e2b0801060082c241e121fed040e8338c1e060b6d078e8daa415ba0b9104c88b8941712088106fe83ba41c920d8105ec8980414920981071d824ec1a760b3b06f282e641536099b05cd83e6c5c722841052d83bec190e084705fd8381c1cf617fb05c382c0c1b2617b51ea082d8c12c61fc307ae821b411ea0ef504c683ce4166a0f95051483c825ecb1fed040e8238c19c609ab04f58260c1b3a0b13078e8284c2fda0add05668b8941dd20bd9071d82cec1e760a9b07cd8316c12f6084705c382bec18263d4107b182d8c1eba0d93171c87f7c1732262095d2c2c243fda08e30435831ac14d6096b05298254c16a60ad304e9838cc1ce609ab05b5827ac2f960c7304658334c13060db506ce82c4c1e260bbd06f685fb41bba0e6d048682e24664b099115d88a6a27a4b17fd0ffe8849410d60a5305b58e4e4177921258ff68e4e41e392e25840e83a74603229b904834a8961802086b05298346c14262e3907cc82e644dd230191ca0838ec12760dfd076a82a6c13360c9b077d83aec17f6088704c085ed419ba0f11077a8250c1b7208ad05d28324a758b0e3b054d8211a658b0dd912d882de2798b0f911c628294c498b39d913644e31613d635f89462c2c4c130530c59e828b914428a0a031b828d8144a8a3e6106de821ac192e0a5314a28a2224a8b36f919408373a528b3e6113508cf42428b0d8f06de821ba5c8b09a31bc28363c7cc2086b0535825ac14a60b530569838cc18e60cd31a708279c67a22f859adc82d426f0b0a031b828ba1414a609f306058252c16960bcb043587f641b6a3e6119cc83e4415cd2e858400838cc14960a2b0695826ac13d6091707c882d441aa20b811884825ac6df20ad306698cf426e0b1fed040a8d3843f6608731a82829ca7a0b0d5913028a8126a0b0a5304a98234c13d60a0b05f98a8643fb223409b02c3e44122d2605848b83e44175d2a059b7c8ca0457f209eb052987ecc13e60c0b04a582d2c179634e10fec836d473b2339904f34afe6122e0f291afc8294c743226c89afcc5f4c1c6617f30525828ac1a5609ab068d8e2e26df308010584821ac18d60a6b04b58294c12a60b53056985f4c1c6609ab05b58346c14160d4b0be5831cc1be608cb06698d3843fb20db519cc8279c16a20d5105c082c4411020f49046485f042fda090d0ffe8fec278f3081d046d82b6c49320a9b05cd838ec160e0bd906ec83ba4730127b9879489ac413d60a53062987ecc67a235b995d883d424b7308db124c8a6e615360b991120486e61ec63eb98fe183a725d730a0306c1827ac14a609f306058252c16960bcb0fec836d4673138b9840082c243fda0b5106a882e0462120b11050187ff4110608c9078e837b43f3a0b9d18444e4e61426099d171c82e641f323018971cc338c1bb20e3b054d826ec108e0cf91e1cc2f9418252c398ff689fa413060e750ffe85e741e39203984a982c6a7fb30e330565826ac1aa2081110c487ff411063b889eecc2a6c1f36084705c38fd0273b308010584827ac1bd60beb0bf587fac14a6095305a98234c15a60c530fd982d2c17961fd3058d8374c11d617ab0799836d416a20d511ce882e0416221fa1044485f04121a1ffd1a784a56610020f2905a88354417022c5913588e96613d617eb05298234c2f562f70962cc2c245b0238610408827ac14a63f88902cc399419253f99840087fb419920f750526839746d91339984008d6643fd93d9985f6839b4793135998501839e4121a0c3d0510828d243330f2306314fa6610d60a6b052982d4c13560c730bf682eb446013c9984f58f46414a634b0924cc300411b60adb054d82e6c1c760d9b13344dc663fda08fd11f482e0a563309ad1e8c4cc6669c20bec918cc2bf417053d1984f585fac14a608d30fd985eac69c217ec908cc5f343f7d3e1984f98302c3fb20978930ccc9a411b53a19850182eba54331fed068a8d38413060d8306398367416a60a6b078e4c066103a3941074e82f647882090693f4c26ac13d60ded0bfa8260a47d30b9d06494f7a6176a0a5305a54d7a63fda09ab06d58294c12a6086b076583c7419fa0b749374c2f641bb20f991ca04cba665020ebd04358294c14960acb04d5839d42fda0ecd066a4fda665020dcd1bb4c21ac7d8217ec9db4c3d8c1f360b8699b4c3004103a0ce305218390c1e5e0d6304c382e1c15360f9b064d82cec4cd332e104c04e9a613020be9074e4c9a6153609869134c266c1b0d3c6985fc85fe4179d3469850b835841ecd38698bd58234c2fd632889034c7fb41796086b1fb8828324f530cd504268324a57530c9b074d82a6c13360abb06dd83ae41e2a08f894d4c20041ea20cc904f883e043f4136a98ff682d2c1796086b06da83c741bba090c9654c26ac2f560a53046985fac4d91) (ReplayFast.packedGroup 6 0x1ffd0bce8f6327dc71fed050e8347468060bbd07658254c1ed522e3841b83a9c71f92ce38ff6826ac1b560bab0bd587eac14a6095305a98234c15a60ab30fd982dcc19e60e0b04458306c3fa60ecb058d8374c166617eb06258e7f46806098318018c08c14060c030ffe826f42f3a0e7507ba826d4101a17f51b8c85f941cca086505328e68c10020911158682d441a021fa09cd1c200416120a01070082a6417121ff91151830a275470afb062d83cea65470d61057348a8e1a46084507384b28e1b1a0b4c9a51c3054714524a39530837aa714731231a918254c1d960c6b058d8d00c1efe1fed11f487fb41e3a30231f7e85fb26a470b2b06d585fb43f460bcc9891c327c14be1fed16118219c73fa0dcb1ba18234c173a089b06494b08e1efe2bc318118b204106e38fc9811c7fb4135617ab05298234c10d617eb16a14af0e10020b090ff6826f42f3a0b9d19618334413a20b4d0715824ac12a60b5306d5837ac1396357c9961ce30c1cea0ecb04a9836ac590238cc9c61c26d4679a0dab04a982c6c19252f43852989fa26e871fed056583b2c14a609530435837ac5a870f1d0ffe8260a4a870b8304f5837ac17d617eb05298254c16a608d30fd9821ac12e60ecb071582c6c1e560e1b042585eac59020ded0bf6839b473fa37fd1a018f40c182a0c9f16c14f60e128a0c2496c1ce60c179a17a306494e60e3fda3a8307ba82d54189a0f1d066483cdc4e013a83840082c243fda2b0318418334413a20f3705a68330c1e393083858487fb411c6297d05c483e0c188633349581c7fb416aa0f7f078e4f40e60060801058487fb474060f7f1c7e83c7419a209d105aa8330c16993a038ff68238c179a35fd07c18210c18c53403840087fb418aa0a55073a4c00e161208e3065282a94162937fd8ff6824741a3a3dfc95fec20041cea094105ba4f7f611c60de31afec20dc52f925fd84238304a73fb0801058482d8419c20b749f7ec7ff4197a098305e682fac16a60f2a997ec7fb454820a4b0565827ac19aa257c9c7ecb38452fa0f0f19e6483f644d20c069fbec338c19360d9b054d82e6c130e0a4706098f5046d192d7d855188a826afb0afd12bec94a41305397d85fc8f13252fb22dd1b9e8b9f41e1e2b3c973ec200416121fed060a83c3c524223a11f4e8b6043f8a0cc50be2827ac1bd60beb05298254c16a60d6b060d825cc1c960ecb058d83cac417a0afd04d6837b419260e6d059182e24465a08811e5e82c641e3a0cc305e64f2f63fda0bcd0661821341e3a2529061a828f2417b0a6d06f6832b41799373d9e6e87eca4e7b0b5305f588c62567b0801058487fb4524223a11f4e8b60413d60deb05f58294c12a60b530fd9825cc11e60e4b076582c6c1de60f2b18ee8a7741e3a378905c4836b415fa0e65064988cb411020b19066c83d647fa20bcd1fcc83b0c1c2208e894eec33f4685931dd87668ab7419fa3add06d68350c40b13add97c482c2255bb1fed1a6e83c7245bb086b1e6ec294c15fa25409a6ec2c243fda1ffd06c1827ac1bd60beb0bf58294c12a60b53046987ecc1d160bcb06b58392c1d960b1b07798386c1096205d191083464107a0e1906318be24161208e30444836b41bda0a6d07728344c1629205d840082c2414020b19061a83354147a0cd906d182704161a0afd04d6839b41eea0c9307a482e227d3b0801058487fb47a5a0afd04d682e0c1bda09eb06f582fac2fd60e6d05298254c16a608d3076987ecc19e609f306058382c1d160bcb0435835ac18360973047983c2c1c960ecb040d82c6c1ba60bb3054583cac10960b8907328324c465a08811d3687f9479da0c1d0ffe830d47bda0da3051e83c6411320ee49ef6cabb411320a3d05c289bb4179a084d1fcc839d410221ff5195649bb654622d2d04e14abb616460ee5078c828f279db0801058487fb41e3a0ac306a18330c1cba1ff9069183dd44a520e750708825243fea1fd910b682f342fe20a710610839e41dc9216d84008370417820e79052283b9274db1fed058a85e8c7b5a0f1d0661839741eea2529073a8384417ea1ff50fec825e4179a0bf1056283bc419320e209ed6c7fb4183a1ffd061a8a2b41eea0e75040887fd4455a0a3d059182b141d0a32ad843083882455b089912568a8c41d860c249256c270c1b8a0bcc9456c2004109a09c304628381416460cc9051e821d41042090c9196c28447f313d2d85718238a5a5b08010584839b41eda0b890432830c4162a23e106648284411020b69061a82264120a0d85051e4d0b616121fed04d6837b41cda0b8907328324c1986095d05e68ff4415b133cd840082c24719a3e61055e826f410d60a53052582b2c1a3624f504418b384135a0ded13f4894a477120b7504a083d244f5138cd8ff68a6343ffa08831726820046502086b052982b2c135a30a913f4894a4128232e892a6c30041e120dd105e8838241d2d3e4d994082f325c9b3d8d0bce82e7459ea0a530565826b44a513c4d86cc83762589b0dd9171c82cec10a60bc31db44c136103a0c9b042d8d30415360c5b071d83c1c1bb2238d859e83a727b1b1fed078e82ef410d60a5305b54a636122e3a8918464863617260c129f46c5fe41dcd2e8d8fe1823326d1b0bc307b149a361c763dd9059d4aa36103a0ce305218cda43f5e0d6305cc82e1c6c020dd89846c2c243f6609ad06f6839b45052081105c44ac3610020b090ff687ff4110633f504d5836ac2f560a5304a98234c18a61fb305b9821ac1d960b1b059985fac1e3a344904d685f84576208111b8c8220416a20b891dc485f941b820c2899fac7fb47dea0f1d0bce82e7459ea0a530565827ac135a2c389f7ac21ac14d60a5305a9831cc5c6a3fd913c448bd61d7e0dbd06a74b3d6525209ad1854493d67512086a9c7ac7ed4618a2b75107ac3ca4122d3f7584d58e1d42fd9377587368e2c24eeb32811f308373a56eb237506bf8e6d246eb0f09067183a94134a0da50ff38d2d4189e3675171283e646589367586fe83ba417b23b51065c4c9d63fda))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29fb856c8912c19b121fb95bd8294c135609eb05c18edec122e33d107298354c19a6095305a982b4c15560c7304b58a6ea7ef70ce304238351c4319277b99c08a74a76f732bb125d4adee18a61fb30655821ac73762351194d8245c10020b0904718ea4c1ea227b91fdd87f2417120de107a48220410420cd9077982d4c1f160b1504c98f56a7f7708010584837b411920b89054885f2411020e41056c83bcc16a6270a9cddccf44122d29bb84718d3844d620ae305898db6c4e1526bb84a8835c467352abb847e82e0a65771fed0579827ac19b21fdd06c1492ee11c60ae306f18d0ec170609eb06f582fac14a6095305a98314c3f660cf3074582d2c17961fcb04358306c19660973071583bcc1e560e1b1a7082b6419b2298b0bf28932a68771fed0471823f41e260b13078e821ac18d60a6b04b58294c12a60b530569839cc15e60d8b04c5831cc19a60ad9066c8d3845db7364b058a4db6e7ab60dec936dc238c13c60a5f047182b8c1bc62d5b19ad8936e161208e305898224c170617eb1e4c8234c109617ab1c8582c5266b717ed14cd8245a7ab7258b05844b56e11c609291a708f2643f660873063982e0c14a6095305a982c4c13560aab053583bb44d620d6c9a2dcf0c41705245b8529827ac14363750982dcc1841cc5205b8fd9831cc14a60b5304f58286c14d620d099cdc356c15760c7b05bd837ec140e219b1e4d4a66e13562feb11a84866e175e0df904974ba6e155e0df9041749a6e11c63875154dc2b8c1c05329b87198c90463213c9b85d7830045356099b074d8336c13f60d0706238260453a63beb158d4ec6e1bc608e2958dcb46c7a36336b13f54f46e1f1a3e1a968dc30bc1e5e0a2f04178d4041d1a3b9119f04f86e11fe081d05b683a747a820f9505b28359410da0f3f0fea83c441bfa0ef504fa85ed41d1a1fde97f5c294c18a633d093f5c93ac43d53beb86008207419c60d7d05be832fc165e2ee10788834241e820ab890f5c20741d3a3d4107ca820bc17be17e905b2825941aca0f1106fe8f1aa49d70c011dc8834242f620ac1063f82cfc137e35011db5c3a341d692b6b854d82aea66d70bbf055f87ebc127e0f2f053f837e41d1a0ad51e958a6ac1536099b06ad82dec1d360cdb1dc889b4278d70c01040e8faac105e0bdf055785f7c1bf23d2b054d8201c5356099b074d87fec1a0e098105c683a742f6217d510d54a6ae14760dbb1a95486ae3f860ccc9f55c2db46796382b06d782cfc137e0e2f06fc83a347a560a9b055d837ec140e0a8704c3836e410da0e951295827d41daa0f35071183d8a7a570c3b04dd8d4ae1cb20cf89295c30045c560cf9072c830ec74560a3a9715c300413760dbb1d15c2a6c13360d5b06fd83a6c1a1209f505608260270570c0118e98c42c6a020907078382a6c18b60d5b042d8ee4a67970a9504ca8a74c11b60cdb076d82a6c13360f9b055d828ec1b760cbb06dc8396418720b7905e748b2e162608e29e65c2d4c14d52ccb8604892cc17d924cb9b2583db410020b090ff68238c6962091304d682ab416260ae5047285f241b6a214b060e8266414420e0d11c54852e3fda0f1d041e8e62a6c9708010584837b410520b891bc9822041a820e4106644912e10020f5105a88390466e5204b840082c2419a20ad10bf882a5a771709091e9083dc41301238b9a3a83b94155a370b1a854962e10520d6c9cc5c318c1799298b840087fb411c60f1d047e835a41aba096904ae82e0c110217eb048c8234c10960b150449839947a3208b116518dc2e43320bcc9385c238c1f160beb058a88c2e1e260b829e85c31a42f4a0d049a85c2c2446e6390b841482fb252170e99063c4c42e18020f09040e8cb4c71e60d09048485ec41b62098106b88c7ca5817081d06ad83d6c15360c5b04838211c1f0e3d4105b18a68415460e9c95f9c280c1f220b5107198294c7c3135f3840083d4416a209911f884c7ce149208db056d8276c15360b9b062d8261c160e0e471e79cf5041ec61fc305e18adca71e7081d06ad83d6c73260a9b062d87f0c1786090715b9c9b4c1d39337384108220246e709ab05d585eac14a60b530469833ac1de617eb066c8360c10f20e029339c7ecc10e60a5304a9826ac15560d6d06f64d1ce10020b09116982d443f920a9106f68220413560a5306294eece1612084b06258234c15a60b330fd582d4473671fc906f64a6ce12a60e5298d9c38cc13d60b5106068360a6d670801042082da275670c29052982dca65670b1514b08314a79670c2104404b2ce14a61fb29a59c5fb449673fa105d94e2ce14be0b090ff68238c4a660e2d06968323c5902386106d58c08c12a6179d0765839d24a670f0f064f8a4ce746638fd18118e184137a386915868245a74670801058482d8419c222e30ff68c08c183a09ad1af44a0ce4eea0e2506f7480ce1802081d05fc82f641bb20f9905cc8e9a267a70bbb043d8301416892dd386008258414c209809ce9c26b47b2529d3916883c2263a73b91042d8dd4c65a52ed38616820b42fbd26d3867183e1c1c8e36349969cf34c103922d38bf083d4279a70c9b042d8fdf469820a9b062d83e4c114609870783886e26ea70c5b07838d40276a708c50bd282c5266a7081d064d8366c10b60a9b05cd8316c130e0a4707838f50464a60b631fbe83d8c11463eb89929c8404103922538400827ac3fd60a5305698314c1e66088104c882d427f270b331030837b26f270919050c83b92772709810bd883422672738611c7e48e4e750226e89ec9c3c3c4a8634a307bf8ca4a73270d5b07ad82a6c18b6084707c38bd026d270b2b06d58c582752733d105a84aa4e166232309949ca84c197a0dbd075e8ec4c604617ed076687fb46e860f1d197e821ac5e862bfc9d89c20043fda0c5505138335c123e095f1a0182b2c1d960a5304a9836ac1bd617ed04c182e8c59e92a1396718b2046fc609bd052f8f9846e86086b1cfe8294c1b163003041b8cf326fc71fed1f7188b8c60060b8b04258254c11a60ecb0bf58260c4afa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb30ff982ecc3fd61ff104c182ac41dba0e0305008350414820e99063c82ce43fb12faf93578fcba6f5f21cf0604895441a652baf840082c24162a0d8b04258294c11a60c5305998873c1ea209c905488fb3c110126af99698cabc555f3037067b4cabe695e09171e57c2a34495e0bec9a57c27343f7d24af858487f24439e3d4f0fdf482be68d217b69f97cb74c1e9d2f2f858482af47cc2086b0635829ac14a6095305a9838cc13660d8b0575831cc1712222f1d17837b44c5f0a8d048b4e8be16121fc910e78245a445f2dcf0546823b4405e09c50be28f73c476e0de69017c2c24479e0b1506e483024155a3dcf196987efa479f089304714f73e77220f6696e7c245c11c634b510e78e1d41b222a9a90e7c2a3416a13ecf84008238c148217f105d982d4c1f160bab058a8224c1bd934cf840085fc4162a1fc10672825c2419f0c1506f8833225e9f339907724dd3e135617ab05298234c18a60b331ca74f53e614e0b3296a7c2c2411122a511ca7c2c2416a20f5114e38232469652e4f84e482a44770e1ff09d27c7ecc10e60a5304a9838cc135609eb055582d4417da17ed11658260c181a26c69bc7c9e1c17d9278f86c88380a771f0b0904a483d241609238f86f68f63e162a099306b64d63e7d32328092c7c238c171208c918c7c37b415c60d6c9f47c259419d20a849b47c936c2fd9268f860488ac417920b889947c207419c6360f06bf88c3c193a0a9d05218390c14ce0ab706fb824fc3ffe0d631dc88aa04130d230f867f833bc134e0b7f072f8223c19ee0a9f11db830dc77221fde9b07c223c4c1f081d06718b7dc193a0a43072187f8c10260a67055b837dc13de1fff06b18261c1f0e0a9b062d8326c11b60f5b1efbca74c672d2df7872f8269c19ee315705bf833fc19de0d7f054f8dbde72ee081c937bcb3dc19ed3af791db8b74a55ef0c01040e8261c412e0b86967bce3dc114a0b2506e74e3de111e2db6947bc2074172a099514e98236c15b60a9b05cd838ec130e0b0705ec8376416c62b8707b14e5de44ee0b9514e98236c15b609db054d82e6c18b6098705838c25a44ef22571ea088a5c6f2e081d06ad8261c672e0f63056d8276c104617c305cd8316c160e2b7291dbc366c5542229696dbcff5c636e2c370bcf835841c9d31b7840e8badc193a2c36975bcb0dc18020f09040e825541aaa0d2704eb8347c2f3e0f5f066f8377c1502089d0727825bc75ce0cb505bd833ec15f60a9b07cd8316c11b60c3b042382d6c170e0f3b14e98f50412120d0907b1826c4110a0a4905b88d982586f303717eb4d0de187e0d6106674e0de10ae0d6105eb4c0de3fbe0d6107a74ff5e644e0cfe97ebc207419c62d5705ca8265443ae0a430ff18204c14ce0ab70fff8a75e1ec6261914e94875e62ae2cd706bf8269c16fe0cef040e83d3c153e271714e94b35e1802081d06e785ffc12ce0bff05cf837bc53a608db056d82a6c17360e3b06cd82c1c7c2d2d57867f823fc62ae09a7172b83d3a62af0f09042483124502d2e5785bf8d95e1afe0cef054f8fe5c7a82225784238291c1c8e0a9b05cd8316c1ab60d9b04ed8ce5a7f2f22971ccb8de5e153608db04838d85c672f0c010784824241a120bb104d889742732f0c0106ad838ec130e0909068483d8c1762088504c08248413b12297840e8326c10b60a9b062d8261c1e0e30979c6383d8a412f0a9b07cd8241c16763e16938bc236c15b60a9b05cd838ec130e0b0705ec8376416c60de911c64c45e68d232a304a74f85e17b22ac106ec4d85e1eb60c5b1a634e85e10d60a6b052982d4c13560c73198c4d05e1b560953058d8d39a502f0b37072b826dc4a9a0d5b07ad82a6c18b609071a634cf9e3fda0d9d0fce824e25bcf233519c34d79e2f620db11f984e79e1dfa0c9294f3c31943fc20e3890f3c2a6c1f360c9b059d8a1424dcf0efd16844eb9e1bbe0c2d04bb4cb9e158e0c2d07334f39e152e0c2d075b4d39e71ce0efd04c14e39e3fda0883076e83c74173a0aad05328324a4ecf1fed0471839946e320f1d18b383b741c26098292b3cfb4410d53967847e8330c19253167840082c247c4e094906988c9824ccf080119e88a20411b22267872083d4278cf0ec70fe682a9a68cf1fed047182e0c1b060b13047e8384c2fda0f1d05d585f7416a628a699d3c2bf456320b829ed3c2c243fda08e305f585fac7a323c9905a98234c12260e1b0bd58218c17da0f230fe48200c107a0d789a53c238c494f09ab04f58d16a514f0e1b04314c29e11a617ab15184fc9e105e0aaf0ff7835bc129e2e9b04f28366412ca0ce9067c836e456d609ba9493cbb4c1aee17cd047b4f89e10020f4d06648250411a93a2793e38a89e155a3c269913c33dc185a1fde9e13c5fb47a3209ab06d582e0c14a609530fe58392c1c560d8d15e349f1e19ee082d0fdf4af1e100208e3116382bf41c260e4d06a682d0411a929c7840082c241bc20949044087f043fe126c785848238c1d261fc906b648b1e3fda0c5d042e83932698f081d1cc98e31e2f86082315b94c31e1b8a17c5072b8215c12ca097d1ea34ed1e16a60bb305044cd1e14a61fb305c44f51e16da08f10562837142f8a082506ab8395c10ae09b7067485fe4190a17bb0fdd82a6c133608470bed824ec14f60d871ea082aa41db20b6306a283e524f0f1fc905a84ee1e1482088095c3c237447193387856a8edaa470f3f611ec3c2004161209eb0ff58294c15a60c530fd98bc427d0f08010584827ac3fd60a5305698314c3f660f3312434b21e170624a306ba4921e1ea2370705a84a21e10020b0914a28ea4c1ea2370791698204458c13b07988382c22560f08db056d8276c15360b9b062d8261c160e0e471a034c41e3f920d91134d837b25c0f09df13ba8325c10d6294511704c81e17120893041482c52580f2ffb1c034d01e103a08a51e794e01e114a310a9403c9b6c12fe3b1b052f8cfea5ff708a518e94dfee1b623d8093fdc35941b6217ad05644cfee41ea21fa91fdc27ac17d60a5305a98314c1de6) (ReplayFast.packedGroup 6 0xd82a488c846419fd7111857383c94192d6111877482ba445817e11841285f141b9d6e1186ec8316410b23a68ab08c261c43ce0b86a308c238c97820f450ff283054104a17c505628371415c64c10ae08c29e4570275c0a608c223c153e08010ff693284123a0b1d056e82eb4d3c209ab06d585eace5420a5304a98234c159a0bf10629825cc166617eb10678873cb54209e106f087f8419220f7d044083b041d2252e1045e8360c2ffa52611f935a786492217ed06f682b3417e27ce10529832ac10d60d6d0ffe98b8457e652e1045e8360c7d62225306f083d42a5c308ff2fb058b861dfa3d8704c15f3861c6609eb07a88873c13c20de10ff08204419225aa107be8284cbcc20d83045e823fc92c25f6187a78f1a41cbe09a705bf833fc18020f090fef9f5841ba217d1062483e24618e0c56beb0c35fc19de23b716e98abdc125e0baf060f8b89450a23ac513d05258610020f910748835b4110229b3055557986100217fd040187ff47e4e0d6d05558254c1ca60881076090184a4c37c6104e7825f43ffd7c61840e83d3c12fa3c69073e8377c2ffe09b704b3822bc1bde0e9d04b28e50495020906a030c3d3c78d20e5f04d3830dc103a0ce33750823fca2022dd3064d8366c10b60a9b05cd8316c100e0987052383c1cf3420b7d05978aea42f5d79a187848207419c60e9d13d082cb41e5a08bf043f83b545d196ea1bb508cda43ffd76a185bf835fc175e0c1f06cc8b8e2b5431fed04c183b74170572a184d585eac14a608d3062982ccc73a2394ea650c3dfc3fda6821070e97c8413560dab0bd58294c12a608d31a5882c6c2fd63718af90d890416120bf124909ec84119222e11a585ec861bda327506c1827ac1bd60beb0ff58294c12a60b5305698314c3f660cab04b98374c1e660d6d19928873a92430b090ff69f08411060b9d23108294c1c660b6b068d83d4411923fb0a310c32ac69620ded0649835b416362db104a9824cc439d7c21ac108294c1956086b1a58837b41ada3eb116d88a562b04309eb155d5a0863fda0f0f078e8f63410d60c6b04b582eb414a609530569826ac15560cd306f68e74463660d6ca5e0c3c3c8b8173c185ec838ec12760a9b04cd82eec3f760a051f475d70616d609eb05de8360a8b830f7f28e087f7ab3831fe10632834e293830a5306298e742a3831fed2e208e7442f4209a106298394c1aa60f5306698b0c414a6095305a98234c15a60e3307b985fcc16160d8b052582b2c135609eb068d8322c13160aab0639837cc11960d0b04b59090478fe5a4104c1836741e3a0cd505ee82774c68275410408836b412ea357d05da58d0611c60c310fd28384c1dfa0b6907825d5063ff20f6928a087f8418ca29e706a882c5417720838a8a0c238c175a3f7506f682bc415c60e650522835b4162a0ee507c8886d2b4831fed076e8f634175a0e651b8c58906175a17eca120c373465023466ae20c200416123b3f151f89244159a0dcd1e7f822f4c4020c5307298354c19a60a5304a982d4c15a60e3304d983dcc16160d8b04f58346c1d660aab0639825ac1ea221cf1f30827841bc21fe10408825241e9208c9064885fc4699e0b1506f687f041ada09711b8c837d41f222e3504c282da41306090507be9ca041cbe7080a540cadac1b717281860082074175217a90fd48371c172e090f074785fdc3fee0c0f1d708f1a415760a9b14205c206134e5b010bff87ffc136e0dcf075f821bc115e283328808f1a44b722b74ad80da404186e0f4f040e8338c1e4a3c6936808390c55196d0185bf91404125e0baf06bf8bd928a030f1f0be788dd4195d6901861b823fccc02510186e7837bc115e2dd31e348259419d20db915b58326acc035a01069283c94171d5a0187a7833bc1afe0a9f05bf8ebdac4030801058487fb411c62fbf1ebf838cc12660d33059983ccc14a6095305a98234c15a609f3060583a2c12960b4b05e5832ac10d60973072583b2c163608eb042587fac7cc234b106f68cbfc2fe20d49041882c5458fe0880997fc33c41cca3ebe9e7fce5fc5f7e3d7f071983ccc14a60ad30655821ac3fd626b106c18edfe66fe34b106f64cdfe11c60e9306b64f5fe16120f51105f825242fe1397f86298394c1aa60cd305298254c16a60ad304f582aac18e6227f84b58f1fe53760b82963fc264c1ada371904c882ef419aa0edd1abe89b225f7f0b090471826cc17660a5305a987ecc19560d3307c583d44439e0f4904648aec4471d3ebf858a8200411c60cc906f6837843fc2081104c9822043fb20db506b687f0414e22f4e905fc20041ea221cf06f087f0411013b3f840082c2413560bab0bd58294c16a608d3062982ecc16660f5110e783784129208810fe085fc2547f374f058485fb4456208c905d983d4416a60d32941fcaabc695e2f5f05468b3bc19360d9b1a6088edc15360b9b04c38291c7a820f6316be8250c1c2e26ef1b6f82d1c693d36df8ff683ab414620a0904d9836cc14a609530fe5825cc1c960e2b058d8e67c2f3a0f4c97afc7efc10020b0910af83d84178e2dd305a388edc439e1fc70699838c41b8a3b4690afcd27c58622d4f048b4d97e10020b091f30821ac18d60a5304a9838cc1b1609ab05558245c151a21cf07a883d84693e34b5044483d2411920ded12cf827142f8a230e92cfcf63c11c5399f875682004191a0a83154f8b28c11aa09411d4fc399419912a9f858482d241a920c929e4fc2a5c2f8a204a9a4fc200416123c1f04d582eac2f560a5305a98234c18a61fb3043582ecc16660b891f308245c151a21cf07a88272415220881052083d3c1ac22dd31969833dc695e1ff09e0fc2c245e5e2aaf17d782e243f660c73052982d4c1c6609b306a98245c57df0a8d10e783d447e5e0d9b1a6088edc65a60b9b1a578291c7a822d7d157789bbe158a0dc506374abbe10020c09050487f04770d2cef96e982b9a69df0801058487fb411c60bc90fe4825b41cda0f6d10e7838cc12660d3307998f53c16260a5304a982d4c15a60cf304f98302c19d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbcf077e8d7ccc5c25aa10701510a610020e91044082f84125d482987848338ccb920b2d07968357c162e0d2f2744820941b8a0bff0777830fca79217ed04d58b2ccab1153c984d682ab4117e087f061182b542f9a0f63107e82332cb930f7f2e648245ca5921fcf0471907243f660a5312535072611c656490bf682c4c170609eb05f587fac14a60b5305698314c17660f33312454b2614be62c991c38d4c473a17cc98fdc83542b9930a5f0ff68238ce2921fb30439831cc14a6095305a9838cc136617f304d582bac1aa60a6b0bf682fb4650209171ce89b22416a20edd07498db44181a3d8d04d68380c133a1f9d050987ee4b91208af0417828bc1c5e0c2f0be68afbc5bcd7149b8c487f94182a082506e282b14142609172124824baac9309ab05d585eac14a60b5304698314c17660b333124ce744f5e14249858483bf4ab1217ed05f682eb4135a0aad063682e2469de0e6d2ad88228473a20c530529827ac13065aa10bfe8f634133a7d89069f83afc1cfe0e1f0bdf8ce1c16f60a9b30988fdeafb1323350fef9b6261e7e0dbf3ac4cce1c3f7d55898584826ace5420a5305c48314c73a23950b8c4d3a24122d51899fb48ca0410d63a1705298362cc5114e89b0788e74418a60d53052982d4c1b1609ab063985fb417da628985848238c175a3206ae44c2be44dcd6c89be7883d141c2a1fe5060a85f14104a0dc505629f7c42fda0bed2684822f41b0609eb05f587fac14a60b5305698314c3f660bb3079983d3cba127d0904ef9ebc4192d7d0984be87f7aba13098f04be8343a9a130b7f07a78223c134e0a9f061b87f7c122e0a5f05849bfc4bc12098f280495fc2bc1308ff072f820043fda5c091b6895fc4922209a906d482a3c1c1e0a0f1bc09eec417f2080eae04c35fc801208010ff682fe4e01209a906d483874163a5c1104075c026161250099a779fdc417114009860f833bcefe27bb0b7f8c2c2411125990bbf8ca8c4ab6157f186c1827ac17d61feb1d278294c16a60ad3062982ecc1e667af0bef8c7fb413560bab0bd58294c16a608d3062987ecc176608eb059985fac1b06098306ce9bbc41a3a0bbcb778c7fb4ade20b1d05de55bc6f5e20916b378c307cf7620ceebd78c20041612394f10e783d445c9e0b88b178c2aac7a5a0d6cbe78c297c1e1e60f1048b533c6bee23a17077c97dc446a2086b05358294c16a609b30639926c2c1e309f93138503c665020a62bfb8c27e4749d5f71877c8f984e3614f7184fc8245aeee3080105c0831041ae94771856d8f1e417360b0714c052dc611e60f0b38b854dc61c760d9b05838a60440655d718ffc83e12dae30b091d498cf443f920f51046482e22f2e317cd1969565c6185a2276b4b8c3764a5220bd8b8b8cdacc1e095171854d8241c64a5417185c082c42fce30b090719826ac6f1d4e718584821ac14d60a5305a9838cc1b160c7310e782c542f920b88b138ca8fc9e2142719fe897642f8e329811b208b74ad8e322a13fd8531c617067471ad508f632a8e30c01040e8236c15b60a9b05cd838ec1b360b07370882f6280e30c2d3fd8cb02cde215fb1840e82f641bb2285106f4831645c8147b186168dbdaf7637c5116e98a144ac220e3b134682a6c19460aa329989be42db63292705fb536c668ce24db1e8c556c692221fdeb2d8c20941cc545b1873f87f341a7d59b18fef87f343f7d49b1934782c22e36341d105668327c1e1e097f2f98835fc111e5cb107a287f142f8a09c5066292cc2d5633e87118c52ac65fa21fecb958d8544115d52b185c88873c1c6632411f58572c646a2329b24588245ae9630b9110e7552c6180238010784512c63f7e78b18766833fab1630c69249882b6291630b092bc888fec439e0b8930e882e0abe630b0904449a8c41e8a1fc50be282714198a0d7f044792cc6186e4d31067f54cc6103a0ce304838211c1d3a0a230609534c61cbe0cf7047f833bc153e09a705bf905443fbd4931877982d4c17d63f60b098c207419c60907042383a741d460c12bb18c291c1c8e0b9b062d8366c13b64250b518c8d4411c65dd105a98354c1de60a6b056c83364dfa20b8304f5837ac2fd60a5304a98234c3f660e8b04b98212c175a0ae307328bb6adfa308010ff68238c14ba0f1d0fee82c641b06088106f5839041a82095304b982c4c753d5dd1875582fac1b060b8322e88294cd3a145d184718caec15c6343ab4e8c21ac4d623b7eb8e8c2c24439e61d191658e6ca83a308010ff695b441d5209a93f2882362ada308e321689ab441bc652d0ad68c22444ff56ad19640837fc3f8a2350a968d7e443f8a0cfea168dd3441e8a08a538288ec6cbf2174d1861b9034491a270511d8d97e442f8a3a26a468c23c4185a083f064f8e89a81a35f5107af91d42bea30c013ba883a048ea17751847f92d441a3e475186bf823fc111e0a9f39a852d461cbe7351b628915442f4e0aff164088d44138a0cc505778287caca2083ea2a8c327cbf2209c5066287f7c134e0b7f30a8c33bc82a35651060f5f94611c60ef305a982eac17d6345aab28df144772236f71a808241c160e0a9b05cd8356c15b6425194e99bc42f8a3085b1ba988edad8a370512028829dc2f8a300306c583e2c14a60b53062997642e0a30af7164085f1446a14051867b85f14bf2323511b475be46120e08471a808bd02af231fb306398294c16a60d5331c85ae4613d631b305c188b2c1bd96391871982bcc53f57d919bfd8e0aabb23080105d983bcc14120c09056c833641a823cb2acc8c39248c220916a4c8c39248c21719186ad8e904103a0d5b05ad83d6c73260a9b07cd8316c108e0b3b07c38f50417b20dd915c382d8aa5230c0115608207285231fc905f65f24618020f0914c087f34120e0b07078382a6c17360c5b06ad82b6c10b629d30524824241a120d7114685bc4677160c00a788c2c2486220b890fd9831cc14a60b530719826cc1aa60f5115778873a86230b09228882fb4599617ab04e48234c166621cea288c2c2417921fc91bd75a44666fe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x907058382a6c17360d5b056d9a5e48af27b79059483ca41ecd7b79b9bc82a5c104a0dcd361c5cde692b20cf6a9bcc20046726290104fe83044f6b209eb06208294c72616579abdc8f1828af30bf7075b82ca492b1697994e9833fc82f20acd303c966c282f30d09273c912c4c0f21fbea73cc36c4f92176798746929e41c6a0aa3062c82ad46f4233d2a53cc300445426c7104c08236c13aa2fa0ae3cc2ab472cd6c79a4ac9dc6298f3080105848334415a20809054b5e1e611b60adb23b882a6c1736537105e7581e612fe7fb8a03cd986472f97fb9bddc834541d4e0c9f041b9b6e2af730801042082e041c717bb9864f820dcd7730ea739dc52ee665020d3eb9dcc2d0c155a76690bf68385460b60baab6dcc24a41a5209153bec556e612fa0cb4b2dcc295c2f4a74d8bcdcc9cf4176559b987a787f14122e5ab9395c82c2413124039071983ccc14a60ad30655821ac3fd63eb1348856ae6e57240391de894ae2e5730837315c54ae6b9720b82b15cdc6c45336397f19e8572e63fda08e305898384c11fa0ded04d582eac2f560a5305a98234c10d60e1b0bf583c7459820c62b79cc2c24a1320b88bb9cdddc445a5573985da8aff465d14739ad9c9ece61b7a0f4ead9cc20043fda08e3301c9b0e43fca0c15041283b143f8a0bc505e383e5cdbb277191a1885fb4694e49398529827cc18160c1b1fb0837ac17d6095305a9823cc3fe60e1b05718244c16263da70431820e41e460d391620830741c820f68b61cc238cd07217ed122d8238c10d6091312b08d19ad07309ab0bd58294c11a65568b01cc278c11c54039840082c2416c20f6106a853f664ace3280bbecc2c2440b60b88b3ecc30041a122e3106ad82d6c13aa0a9b07cd8326c19f60981049a82ad2dbb30c8d19d3537663f9a6269068498ea46b020d5abcecccf44e36159d986349ab64c1b149d986818f4aae3b30c0107848338c1bca0be505248304c3f5a0bfd054982b241b864468bd6cc382c11165d70b56cc3d9418322f60b96cd35a417d952d9877c83d3ac5b35cd907b150b661cda0e0cbe6cdbe44b9b30bc329d45b366105a28f718855d36618d20904aa6cc3d9476a564d98584820a44f1178d985849c364171168d9863283ab4199170d9857282994162960d9841c9722281b30f7105b8952c2beb30c0104848b3441a420e9b069a8266c1af57b5985c18b21c7bd209eaa5acc236c15b63c79054d82e6c3fb60e3b05bd8366c160e0bd906ec832d4a5220dd505ea8206292b35699056683734139a4b99048b98b24ab3273993e2c823fc16fe0a9f06bf830dc111e0e5f067f8269c1e7e0f25222c5f166f8d27d991ce89316618a60cd3052982b4cdc3144598fdf8cd4cfa12705906df521662ff24798b82cc7f7c125e2dd30bfc8ce1c16f60afb054d8316c120e0f3b23ccc3004103a0dd9308882f629733799907a75ce66e1320b08a9ccc2c441ea163998be9838cca5d17d99858494ac4668e6b90a6ccc27247d9e0b10aaccdaac473a245999e6e8314af33362a90be29aea489520a5305a98334c135609eb063983aac15a6227ebb4cc994410955699a34c99a66bcd22ce0a34cdca646a6209171ce888e1a953374992c4c5ca66c1320f0f3c4c9d264122d7c99b1548294c13566ca90bf65d266d13217ed324cc26ac59665648bc4cc3d9cb1332a27358c5a26616125d19384cc2224932150998fe494ba2c13308f107879dc62fe330b0905c483644a5d14f19861695942ee332a27358c8245ace330e170773901a48ee229d2b58cd4864fc325d18b98cc2f14ef515319847782dbc1ede7c9119c357466161208e3058982e0c1bd617eb0ff58f26412a608d3056987f4c2f560f33214894ba2fc330b0904449d862dc3309eb04b589ac2ec3334b105298d29acc330e3b059d82a6c1f360c9b046d82d6c84a152198bf68f46413560dab05d585eac3f567c6905c18360c14a6095305a98234c15a60c53061987ecc1c16088b0745821ac19d61fd30659825cc11e60f0b077982a2c16660c4b255897da468ce75e8bef4c20041aa20f5104e082942ebd30801058487fb411c60ae3047e8384c1e260e030fee85f744cce62e905c494ba4152217c904e482204162a70e9046282014160a0841113354ba6e6d20800b174c20041612088906648378411020b6928749a3a4162a0f05105883b92d1d31fe520749c3a63ff23d82a874c20041b8220bea074cee3cfed308c5040257da610020b0923b48220419620949145851da610020a01052098da41aa14b6985568f462e6d30d5120b882d42c6d308010440831441f020a4107a8535a61b0626b119bf555a610d617eb1a33515a61ab6517138c8565a6a4d20b82b4b4c338c11720db907ca828e417fa3c38bf34c3e445d715e698bd58234c2fd62318bb34c5fb47a3209ab0529821ac68cd5a69844883c4410e14a698600991a410395269a5588360ac4d30cfb1d189bea2f8d309ab0bd58294c11a6086b0bf589ac2c8d30b5d2234c33043fd17869848a8d38418e60b53053583d3c7cc22806a034c225c1e2e3807064b5bea66bce0d08a7d4cf32c7cc177a9a6d88936c6ed167a9858482e2411ca5ba9843282c52d7530d5305359f2a2e7530a651cf354ea63f862334b1d4c3004103a0eb5055a82f541baa0e35049a8f902cb5317eb10308f662f3530b0919408ddd4742d49a98fd9831cc14a60b5304f5829ac650226b0b754c280c130609eb052982d2c179634b106da839b410a20d0cb954d6a84133a3d8cb154c314c10d67ca99f30912a2b9532dd1067a5b2a62f8a4cf1126d8ff444d423e60a254cff44e36178a9851283c941f1d68a9847182b8c1dc65729048b582a61716084b04a98234c163617eb1b8c931c2ae530a5f05849bfc4ec520b8905d78364415ca6529047183db411266e2915d78873c1de23ab30719594a6125e4529853283bf4dc523d8710e788e1cb54209331ec68254c16363718b714ce74417e232b2bb14c7ecc10e60c7305298254c16a60e3304f582bac1aa639d110e783d448852) (ReplayFast.packedGroup 6 0x3b0731cc590d6f7aa67d53bea87efcd9b217bf045783afc2ff23c7919c38a74cc4d16fd584778dbdc1cfd77d58616916c2afab6cd9067f59f5611c60ae335ea5ef56b8aa1fcd070b5af5611c646d532ea82c4c175a6ea920828f1a4f0f20bed14e982b3489f165d58ff68da4c1bda095304d585eac820a0f4b058d8294c11a60e6506da85fac6e323d8d076e881a28dab0801058487fb411c60e6d3d2a8da4c12a60e530439825cc11e6090b0785831ac16360b8907328b6dcdcaa0a53044583a2ccaaa65a90bf68dc64175617ab0fd58f63460460b53046982b4c1dba09dd05ee8384c15160b3306258b2a4798a62e904c8824c4110165558ff682f341e5608ab05a98234c1a660beb05e98cc946e32652512625b95613a60e3304d5827ac6bf233250bf65e95611c60b1305d68d2c41eda0a5332d48fdd4b5424ac4ae2acfa34ce316c55b30a93454812a0e6d3c2a82ab4d0a97855994083b344acd6855840082c244dee086507618245c894a17ed274a8294c13a60e33073983dcc16160a2b04f58346c6e320c930441886d41322499505c4831cc16a60d530615822041b1a0f31375282d32932b080105988fad416d20881357283d4c11a60d0aa74ac2c243fda0c530fd987f2c17120b31264a8931411060edd06498f6341e365f2505a9824aa992b080104c88aec411020cc904b9835cc12a60b530499824acdd4a2ca2a04ac2ab41bda09ab06d585eac14a60953046982d2c10d60b1b0bf5836d4650226f7043283b0c6e320c930441881a29a2b5615137b85e94155a0ec3255283bf41a36089b1a3a96a8413060a5304698f634140609f304059eb92ac2b0ecd2a525985610020b0904719be94159a0ecd137b8245cb5ca17a529f2822241c920ead395287f841ce6097305298254c18a60cab049982e2c1b560f5106a8837b413820d6d04408264c1b023b53067f8a3dccd4a0909206c8307aa7cb08e3057182ab41d864aa5077e9f19468ea0d1b078d96a84130660a9052982d4c7b1a1fcb0675824acb64a0e030fe882b9476a60cff147b99a941a117ae5841c8cf9ab5cb0aad39725ab96160a7f6907825cb9610020b0929b2837b413560dab0bd58294c12a608d30629830cc3f661fcb0fe9825cc1c960e2b05999ed94171252e93f8c82a4411026369375283b0c59457b658fd282cc4be4a0cc907619fe92a6cb0b09047182b8c10ca0ec336329f1943f920bc9041498e6414a609f3044587f64ecca5c79058d8226c12a608d30499820cca5d176658ff68f6346e820add04ee82f7478d2787914e990994c54a0cfea132c23141c897c658584899cc17116c6585848222416620d6d065582aac14a6095307398292c1456082b066497c94ff4b2ca306f082352df4b4b6923528959c122e080105848db4413560dab0bd58294c12a608d30629830cc3f661fcb0fe9825cc1c960e2b058d82cccad4a0b893f8c94ba41522088131b49ba94155a3350b752c20041882094107a855a961d5a2766b352cb02c183d46a59b68826ac14a6086b1a0b52a96155a64a4b952c2cc43fc268d8b152d15a4183e76312a388f504d8e14ca5a99291c9419ed54a59a188db42c94b0ec339d45129613560dab0bd58294c12a608d3062987ecc12e60b33279257c961d5a0b312d9253c96820a2b3515d883ab45525472584e69cc94122d5b258ff685e74173a2ca2b992d926454615325bc92822845ba60cf7229292444aa4a283f073f55496f2e20cfeb292c3b747b19452586e69c492f24b5e250566833dc9222712584129449665020a6b05a9831cca3115e25a812827ac17d617eb0ff58294c16a608d305698314c3f66086b079585eac1e6632813a129bf12d84b0b7719c383ddae84b3d99048b82f34161273991ce89d2c41711482585fc85fe4d1515025aca297314122e4b4539cc91f12df8b0cff0fdf92814af8b0f3f19c3836fa8f8b08e305718284c11260f13053282194b54209831ec682674838a0ded256291714466a6d88a2e2c22bc2f7e0ebf06f785fe419d275891d5182f62838b09ab06d585eac820a0a5304a98234c3f660ceb0fe982cccfe320e02a562c2c24546a0e6d060682e24596635f8ae62c2c2411c60b77047b83d9c968a0bf727a292814670e0f7720828224c6d260ded04a9839b410e60b88a7a2c31943f4a1fb7063b85fe419d20c233dd89cf02968b32810435829ac14a60b530be9838cc13560c7304718224c14ca0e65379c837b2b28b64851940821ac18d60a6b04b58294c12a60b5305698274c1c6617f306c5826ac2f960c7306f98232c19a60db53a4282ddc11ee0f67334283ddc670e0b7b07bd82bec1536099b062d8326c11b6090705ed83cec4066087721c291e6417b20dd90fdb821a4a5220efd2e44831dc130617b905e282c52870b0b09078482654192a17f90fdb83bf41306768505c483b241b220ae5052483544162a17ad04f082f1415921fb1063b5da163fc27cc92ce059a1660ea35f3077e820041612098305018b8d4107257b92ce087e84171217c1216c5d216104a0dcd28c45921619fe0917388283654112a0bf90bfc97c14d1524828a042c26bc670e0eaeaf82c7fb416ee08f7043b82b54b20a33872adc83ddc106a0a0307c88260c595226c91d788367414a60e330525828ac1a560d5107aa8b022b20b0cfb07cd82e1cc5b17105867b9ce64f40a1fbea082c2c24135617ab05298234c3f660b3305c482e4456697a05879f9b014b9f20dbea502c2dec19f60a9b07cd8211c170e3d41316c5b01616120df524029bbe42f560b89046982e4416662b34a402c2c2415aa42f9377c82e2417220e6d06f69f7e414a60b4b05e589b241b6a1ffd0509838347b1a083504ce88cd4ab717df9847185f4c1c6617f306c594ba4162a0b13057282394b542098305d78307c7b1a17fd161485f6467cd6ef98fd9831cc14a60b5307198354c73a235f305a8832441f2278791c7a824ba85f30dc5056299bc2b9f3338705bd833ec15360f9b05c39f36289f30cff160387efab1f308bd04be8a604f8e2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb530569838cc2fe60d8b04d5827ac14660aab0575831cc19a6561d0bf682fb4c5120f45072f96fb41bee0abf05df963b414fd561d8fd18397ce43a0b7f044b83d9c164a436cb90ed48d4de6a3710b10ed27b497da6bed05668397ccfda08bd1940821ac14d60a5305a9838cc159608cb05da93fb4803b0f67057e826b4ee7232e8a7f6c2c9411fe0b7f2d5659fb6d5da0916a3f6c2c9411fe5bed85bf90db2d7db79ed19d352fb610aa08df056f87e7c1cee085f059287f348b6a63a93e48939e419524dd8bcf6c297cb3db328112308b38293db0dcd19d3826b414be3f68a0f6c3b3414be0f0f3776d3f64e7714eed8fd9831cc14a60b5304f58286c14d67cecb576d79a48b32373d33e68ce9ac5db09cd399250bb64c5e436cbe76d03c465020e630ff68238c1a860e13078e85f741d0558ed8fe6996d2d1db081d071a824d41d3a4b6d17d08241afedb0e0b044587fe418894f6d84d985ecc14a60ad304358246c65020f4332d852db61802081d04ea83b547c81436dac7c883d4849a48cd056696ab4a2da08a1041b8aabc1b9a495937f88d27c19fd516d857e9eab4935a09a33cb892814106e0cf724ac94eb4142609ad2412824bc875a67ad05d79a1b4835a0bd906ec833a4728208591377833bc183e086507b29a6b2d0db0c010671838d4ab720bd504c0829641bb20e3b134682a6c114625fcb3d6c30049b5a239304c0906b417aa0e35065a54eb6135a7dad048b50eb652660dbebed6dd0b47b1a51ad2d50536b6103a0b99072883764589a41ad071e89a32d35b60a9058a526b619ee0dcd067f546b613d649c11f43506b6103a0e3b059d82a6c1f36090705c383a743f866f90bd56cd2bc19ed5aad8478835848c5a09a3366c8dbdc51ee5cacbe56cac3470d15cadbffa87efc106e0cad2856827f42f4a0917366683b0ce85a34753a38542b6125e17f922b48342412121fd128c6838ec12760b3b330c82a6c13360f9b048b8307c1d0e0b8704629be4412860afd3c968284c10ca0e231a3a9caa2f25b0b8304f5837ac2fd63e8705298254c11a61fcb07158212c59460b5525b885f94b751462dbc58900b4885a0afd2e668ca0410d60a6b04d68294c16a60acb046595ce2e85b4ccd0ff6550b616960ecb2a66510b6106e38fd04d582eac14a60b53043583cac7c99402da2cc979a46e7a0917117197334106e67cd857e82e0c13d60deb05f587fac14a6095305a982b4c16e60b4b060d8392c1d960b1b070d83ccc176a7739040082c243fda3e87044083704178209c106a882044171264d9061483db412da0e75066a830741a860c93060a82194f5b22198ae66d5f541cfd6ccda9bc88e1a999b1f9d05ce99332a99b0bb530665933618220a65059c9cea47852080aa466d9a64106e5d4d3fa6583363fda0d9d3ea65fd363fda09ad057e8ac642fda5aa11ce9826ac1b560a5304a982d2c10d60ecb05da83c74fa9b179d073a5753659c209ab06d585eacc9320a5304a98234c1696086b0fe983b2c163617eb3b26826b415fa2bfd1c5982ed2ec9b1fed04d682bf4b5420f1d0bce82e746e320f7539d4839941221424d841b941d492b2460d06fa93164ac1a0acd155791234a91a0cf73b469be3453a628f723b8822bcf6ea0e2eb7c6d12c41e7e597122b482424f01a092f28c6838ec12760b3b134682a6c13360f9b04bd83a1c170e6f912cc6956e41daa0a130711566361802081d0690834f41a69518d860082f641bb20ae9077482484609a0980bb46d16d4ba1a092f3546832d415aa0f3eb546c2074b91a0a9b06ad838ecbeb20f3d06ec572361936090723cc8b80459a1548d9f469f9a478d1448d840082c2451c209171fb088e1c13d60deb0ff58294c12a60ad304f9821ac3fe60f33218682f8410820d5107c882e44107229e705c450c3672622bb11d2c574361802081d04ca8a74c11b60cdb056d951c496b20a9b04cd82e6c1c760a3b06cd82c1c40660dd9059083cf412b1560db63c996a47ec1460dad0697fd4122d5a0db63c82b3419ee0d613c06824bc1b7e0f3f0bfc83a341d6a0ab5076a838d4126a3018bc06c2dec15f60a9b062d8326c120e0f3b242c824baffeb28f71b2b57fd6470e769914708d4c411425b753dba9afd4b3620cf6b5fac33dcf5ea3f6104f5837ac3fd60a5304a982b4c18661ff30799927d4d3ea0bc5387a984d2d3eb73353c6c527d6926a0b7b067d82a6c1f360c9b046d82d6c53a66f1119cb8207ca9b208eebd7ad73d4926a0daf05bd82bec15360c5b064d8241c9ae95cf5b09a8a74c11b60adb054d82e6c1c760b7b06cd82c1c40664084b87ac265453a60ca9046d82b6c15360b9b071d82dec1b360b0734b894c62f6eb0ecd35dc56dd6eaea3fd7067b8fd841bd60953058d833fc51ee4aa51b2b535d61e762032babad69d4e4ea0b0926da82cfc137e0e7f37ea83a346dee28f70bd292ed4cfb2081f0fe88ed4c11ca0f6505c4929d49f695a75b6d88a49c8b614a75a13a9c9d611ee0bf725029b09284eb0b0926da966d4167e09bf073f9bf546dee28f70bd292ed4162a081f04728e2c2a0eb4ca5047883584d8aa41352f5a9fad29f6b1fe10664839cc12e60a5304a9830cc12667de8a5dad98645816763104848f5041ee251b5044a9d9e29b6b6cd9075f85efccb6b338722dac2dec4ef66268acdadbf541b5e08c5203c8207aa36b547106ec83164d8e17eb5abea87efabd6b3281065e8d0c410d60c6b0535825ac14a6095305a982b4c13a60e330bf98362c13d60a330be582bac18e60df304658334c1b6a59b1305a942d4122d70b58be482c52a16b4b453342582d6122e3711349a954d4de6b0b0904719ccd417120ae3053283bf4162a098305728380ae66b080105848222418ca1fe13ef482c541aa20bb932bc554d6178a0ec506778307ccc325fb0b49ac2654a2694935859f9d624137d51358fdf984d6c4d257c4a09ad90d465020cbd0435831ac14d60a5304a982d4c13560aab0575831cc122e523585848238c60ea4c35044482eb4631d4c35858482e24a86b) (ReplayFast.packedGroup 6 0x8a107a79c6c47cc27c99045e821ac14d63a17052982d4c1b1609ab063985fb4644e1fdf1b2f83d14c5116b23b41e8373c114271b11f30821ac14d6096b1d0b8294c16a60ad3064b838cc13560c7306699b5c42fd9712386ac98f0ce786683d04508297cb4460d3f21b6835841e8a71113e6e82fdab4476bc31a3499f0c197a59ed194091f0c10d60c6b0535825ac6e22436d05298254c16a60ad3183a83d141c6617f306c5826ac13d60a33055582bac18e60cd3390e59f0e674e789ca3e1cd63c977232413f385af0e104a512524ac5cf0e1e4a423d0fef58f0e15f209f936e19e8f4142d6dc3b41e82284102e0c973ce193374d9b979c386419b22468d169c3867b82c2411c646c33161838b4125a0da7051b8257c1dfe08cf077c958f28d870c2705ab8247c1d3e084f077c9dcf4600562c387bf83a9ca5b2091705468297c10020b0927448380419120f97263c99bf4fa8609b3289e9e6e28187097f07a797d0e1df20f7f1317927f41e1e5343059483ca4193e0ea7052f8359cf0d15343a0018327c106e5942bea1c2a5c2f423c9f06d982ecc12a60b530fe9834cca731594387538297c16124a4331549aea492b20a5305a982af413560c7307759bfc41712091728019200ca8694a4387848245c644e50032401833dcbf7a7e83045e85ef46a0271b1048382c1c1e0e33d1054d82e6c18b60c5306698396c1ab61fdb055d82b6c10b60a5305698a74c13d6096b37888342412120b832cb48360c94d20f7d0bfe9f6441e12092f079f836fc175e5a6906fc836e41e2a0d65135d82922fd07477d25819c6c467a20c5306698294c15a609eb04b5965a4125e0f3f06df82ebc1d1a693d05bd83dec11f60cfb057d82a6c13360b9b07cd8316c193608db045d8211c12b60bdb041d83aec128e0e7b05ad8a74c7a820d092038969a4d6794b039f308a51410d60c6b079f8294c12a60e33064583d4413c2092f06df83a34d27a0b7b07bd823ec19f60afb054d8266c17360f9b062d8326c11b608bb042382f6c10760ebb04a3839ec16b60b8714e98f5041212407105b1831c4183e6b3d049182ebc18320f6507225200ea7ba77dd1f305400e696a4c593cec5000e2f8a0cc504e2982f4857a4cbd3dfe829dcd3fa0a6ebdfedcff487fa0acd30a8833dae7fb0de707b393c6417cd43fdaefe94f7495315dfd9f3082d64696a086b06358e85c14a609533f3898bc2d3fb0c2d2fde527f61e1e76bd2bbe82ca4adfa0c2705ab8247c60062961315455bf6106e72fcb37ec26cc17660a5305a9821ac17d62be0b97ec3a9c16120a5f10089baf49cfa62a935d49256414a60b531f3085f4c1b160df304b59bfc415a60b890669985f414ca0b15326c82b94c279577d864f8297cb6f9477d95838a74c62155b7db75e9c6f49cfa7d7d054b8f39cbf7a507cbebed65f4644e557d056397ef43f8d557da2be822f44c1d457d9a988e6ec4461597d8bd2831a482fa32272b3e833dac2fb33d11b88505f610020b0905b0823841c714e7d8bf9986f43fe5567db5de921f4117a3e610435829ac1cd60a5305a98234c2fe60df3068596764100a74d91e8587f4412863993068482e5453ad487d9a988e6ecb161507d840082c2419a20ed132dc57ef66dee7c511a808241c160e0a9b05cd8356c15b63df6b5dec200416120e29050a8d38419a20ed13a6c8295c44ee7c511a808241c160e0a9b05cd8356c15b65f3cb8dec2c2c1e1661bd85298254c10d60deb15f05baf618e64fa914705daf6122a17c5066282714c17a4cbd215e912f417de0a77278c829ba857b32e705638209caca21fc6a65ec2a5c14ae09571e7395942897b70bd045e8f98416b23711271e5c2f66a6239bb38d8582f61cee0e6f278c85fbabe7b0a97052b8f39ccbb9773d86c583e2c14a60b5304358f9849db96b3d86fc98cf41e2a71d934b458cf618020f09067183e541aca0b651f98829244da60c1306408254493b1693d875a82ad41daa68eca89ecc9047cc1613d841c83bf44dce0d390534834429c7b0f6723d88379aac7b703d04f6891847cc17a3d86ac83c941afe623ca51ec2b1c15ee0a773a1e588f6193e7c3ca11ec297c86d97c3d84bf83dfc9ee20ea7321e5d0f61cee0db72176590f61e1e0a5f21765e0f613f262ecac1ec35fcd07b62dd04bf9bf72e07b0b29276e8fe8413d9403d879482a3453360decb7eec327c87ba0cfebbeec21ac14d6096b052982d4c15a60e3306398334c510d53ddb8d89166467a143dd87bf8297c1e1e6ddd8753917729bbb0f33056987fac463165dd84928ce5a8bbb08372cee5e77616520808aceedab74adb969dd84d982ecc2f660a5305a982b4c10d60beb048d9f3b29dbb0d5321385db7615360ddaab6edeb741df209f905735eb764c5e5addbd9c966e2d5bb0b29068a9937415da7868b16ec3564186e58dcbe6ec27e4151a4e88b66ed3dc4d8f14cdd8646967b49ee233a6b26ec24541a2a4eed1a70563769ee21fdf07bf8200419fe097f28ae98d74e6ba675d05809f574151a0b46b3aec2004193e415d0780822dcaaba42ecb9aec271c132e415cb1aec389c15ae415cbeaec3a9c193e415d045b90db4aabb0f45059283894152e0a570594837349eda4c78a8aec7e9c1a6e415d840087fb4193e705d069482ca41e5209151a7087ecc14a608b305159a1741e1a088d0576833b4b0ba0c55072a8240497da0e4d04a68230c1161585d847393bb2d0bb0817047399272e0bb262f3f4e83c3cdd3a0a5f2bce9afb4ddda771d3c4e55e761d9a0dcd072f9767416fe439d217682c941eee0e8d05bb50e76177e0e8d055f57676cfda08bd1940821ac14d60a5305a9838cc159608cb05da90074164a0b7f047f918b2fd3b7c9d07879ba761cbe6a9d052f926a4d7da560d3cd48dda465016a9d86e6833dc164a0b7f052f823fc86d97c9da0f683c3cc43a0a5f3b8e92564c93b0e5f23f6833daf13b08010ff68238cd8f27319361c8d0c4694e1fe5060a83b14927217ecbb8ec22f4197a32812292821ac18d60a6b04b58294c12a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbab37f882b4c19a63fd13cf98223c1cbe0897058b87f7c1e8e0b6705bf91f4c1a4a0a2506f399ea417cd618b854f83d3c111e1fdf061b8269c16fe0e5f317159a2e1d4e0b093f8583be41cbe688b217183a24152e17c5263c826cc17660a5305a9832ac10d60bab05f58f984e5b1688b85bf8249c19ae0ed706af82b7c8b457f0b85bf96c2c10aa0927066b83b5c1abe0adf38918293ab617730b04fc8359cdf45730b872f9582c134e0801058482dfcec16410b04688334415a20e37045b82a5c86da0f4507929e774d3ba0eb6a085d4d8c1afe0b7f061b823fce785760b87cb9b68aac170f2706eb9de8a8c170b29068a82b1c12ee0db7053b82bdc176e47e2a105c397cf817780b06ac85e84186e0d7f0fef9030c114a0cf6bc05d402c196e0edf071f9e8f41d9d500b872f830dc193e0f4f07929e8f4187e45e2bbf9c2c24146e093705af82bfc13fe0a8906c48b20413560a53062987ecc67a223013d1e8233aebe7097f075383dfc8be70f0f3cf9c327c106e7e73052f9e3cc111e6ef3079282c94935a7b62b779d5bccfae65add06e755bce134608a52d79923cc2f6d5af3bc1e83d3c16125f7124019c6c410d60a6b24718294c16a60d2b063982e2493220bccbc79c269c11fe0a9f3879523cebee60b08b879c35fc111e0b09072f98dccbee75f712801821ac18d60a6b05298254c16a60e3304d582aac18e6258f07a858dce186e0b7f3de95f5ce16120d592fb89c6c4a006086b0635829ac1b7a2e0705298254c16a609ab0555831cc4b1d7e73858483b2411120a5f04d3823fc111e0e5f054f911cc159a7b633f388268c14a6086b2fb89538cef460c2d0be698e8cc9323caea239d3ecc1e8a507304d19e74ce4666bd2a839d6d8cb07a0cff06e696b741ab22aaea7d9dc6cc1f1a47b3225896d8a8f6709a338199e6ccbb660ccf38d8822f491c609cd2519988cabb670b7f061b9f0cc934609cd3de99a8cce36179b386ac835fc16fe0c3722f15c6cef9667eb304d19e74cd7a57eb3adb1960f4c9665ab3395982ffc187e0dcd06b083bdab5675add06e799d4ce3a572b386ac9178c136e0dcd2c995f2ced2665b632c1e994cc916640b33259c5ffc1b9a0a3f2d6e8358413ed48b385ff837343f8a3437077b502ceaa667e112d6e839fc1b9e0bf72fb89200ce3620cc504e2834fc6e2222f5073083184772272b12a588326c195276dd2d68554ce1ab245e2b299c26dc1b9a1fc52c99ce0dc1d2d693384d1830dc1afe0b7f0fef938cc1ab271b12d1997d0a9c6742ed05a79030c5ff617b724ac968ce117a349eb519c22f4946709c519475c8ce1cbe0a9f3119c35fc186e7c3385bf9168c159a09cd2fe983c941a4a08a5063b85edcbee2086527385c0ce90063e8706568d1ccb0264ddcafe9def4c1ab2235138d8822f43fbe47d39e0f9030af7a71fdf217683d3ad7a7085f063f82c3c3fae0c5f0553829fc10fe089f22d19c74ccea60b4f07929178af3a70f8d05bf8223c153e7ed2b8e9ceeccf6260b15376993e4afda70e5f06bf96d4adda7080105848238c77667b1334c982c541c660933069982ccc1e66086505298254c16a608d3056982b8cc5260cf304f98302c10d60ceb060d832cc176617ab0ff5837b417920e6d304985fc414020ab0b3a9c238cbee20893273856d4ed4a60f7f07879654c161241930be4820a4439e0d33059982d4c11a60f2b0bd582f3417d959538471823c43fbe08ff061b8297c134e4959045e9584c3f6a089320c9939c411ca5f713c549be4ad4a73bb33d8982c541efe0f0f052f93e4c11e2495934c987f7c11fe0c37045e838cc134e0a5304329584c10d60cef0fda97dc41a4a6f93a65283d3a9f2708e3057183c4c14ca6393069982ccc16a608d3079585eac62c16393858482d4468e666930fe4837b4807a17ab046985facb54241c504c15a64e16120b511a3987f24f2266292a0c9c238c15c6089327f182c5414a60ceb398959a4e161208e305a887f241bda17ab046985fac461562938584827243f920ded06d582eac2f56095305a98234c19660bb3059985fc41ea23ecf05585824e11c65f710789914a4b54209830fec8348c1c067f6d14855ec4e161217c904148fe4c439d731384258312c11a60ad3059985fac3f5671d105a896a8413060b9113c75e44e16123bb306f682c541b5617ab0bd28254c11a61fd3059994ba49b320f50ab09d2564e8260bdf2a0982af446a25f7135d49400cc552371105a98294cc7320eeb1d835d04e90067812aa09c353c2fae0f2521b65e04e7d0e5813a97182bf4135a5aa11a398f6341c66093305298254ca8594fe38584838cc1b1670b505a851f8e16520f29052f94f8c1ab208373c3454f8ef3c608d1066383d5c1c6e0d37045b83e5c152e0b2522f1d0bb43fbd79e38ff382c5cedc6311730f183d1cb07961e3844b82d9c1e8e0b7f3c349e8f43fbd76e3876383a5c1bee09f70bdb835dc415e4a3d0792960f2a5c77cad1c7e58b8e11fe7a3ca171c2dfc186e09a7072f823fc1afe45a2aa71c5f1c139e0e4f05678215c199e49a2a471cf984528a086b05358e85c6e220a5305a985f4c1c6609ab063998904de717b63854f96d8ebac6536307939e58cecc55363ac1e9e58c17ae179f39d15758e8e7209670fff826dc2ffe0bff06ef9668af2c70d6137319798cd7861fff04db85ffc17fe0ddf38915798e12ee63a2b731c259cd7860ec6bb31c30041e12583d057083b8412ce6bc3239c83564cf8608bd2cf68ca04ddda08a70435829ac154e3c67052982d4c15aa09ab063985fb4f35208ad06539d6241d1a5ca8b7d1c27e419ce57a2bbd1c2f5ce74557a38ff38305c1e8e0b67058b83c5c112e45a2b9d1c28fc127e65a2b1d1c37dc1d2e09f7077b9c48adb4709cf05678215c199e59a2b2d1c30fc8b477123052f9668ea5b2473924d1dac8c894674a304a79f26485463e610435829ac12d63a17052982d4c15a60e3304d5831cc19a617ed36b88285a854741d1048b9200cb132353119e85d28e81860f4504529a70a8947) (ReplayFast.packedGroup 4 0x153e088f04d38397c1efe7bcb27b8898bc8c160f0f33159d7cc1142583d29158268c144e0cd7048f8257c90960e76b315c345c1ece17e705a399a2c1b9a5fcb3125548aeb07a09a327e5930ac90564f4b068b530ae16fe0c6705a382b1c164e75f33d1e85e84178d482bb0158267cc89617e6b015d7f2c8c9608b729a557f2e1ece0d67242553f2e11a208c7046b824dc90960e96bde5c23c4eb9608c706cb83b5c126e0ab727b882d9c1e520a8d28a5917caeb9778cb2c1e822849ee20f0f3f658289c123e095f131791f8cf3e60816bf65d9b2c1bfe0d9f0733898bc8fc6624ab365deb2cc9960d16bd65d0b2c151a34690bf38359c168e714b30a550b2ea99617e705a38285c8fc60d6130a55532e1e5275f2b265c3ca4151a75f2bc65c268c114a08ff27b883c3c9a960a5f3ba58345c1e520a8d27a5de12cebe5774b931792d2c168e0f293af982284d8960b26a5a5d4d2c2fce634aa9a5c3ca4d295634ba3f187f7cd89608a13af98245a9a970a2d05d38357c162e4f71079482a34d29779f304509912ae2970aed326e5452e1142744ab0a5c2dfcdbba624b048b82a341cbe79f30450823fcf815464b85bf82a341cbe79f32425822841bee7c0ab125c325cb07a0a8d04509e7cad8970b7f3d1e9030ae897583d04d19912e16fe420b3cf95e12e1b4e0c8f04af9dfca9097618b06ac83be42f8a0a9f052f9f264d75249591f3082b3416a608bd04b5831cc1f16)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 3 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 107)) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 72, 86, 97, 106, 113, 125, 128, 144, 193, 214] := by
    by_contra hno
    have : (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 72 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 193 ||| 2 ^ 214).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h72, h86, h97, h106, h113, h125, h128, h144, h193, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b36 b43 b48 b53 b56 b62 b64 b72 b96 b107
