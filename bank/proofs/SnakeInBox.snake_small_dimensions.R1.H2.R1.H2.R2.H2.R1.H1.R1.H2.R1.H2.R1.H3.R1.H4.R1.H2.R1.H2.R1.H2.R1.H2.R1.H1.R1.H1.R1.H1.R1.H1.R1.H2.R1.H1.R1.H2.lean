import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 25840603750407) (leaf 43432789794823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136283269) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 30238650327047)) (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 100615985488007))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))))) (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 48932092846101)) (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 14698127515) (leaf 12550660251)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230797)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125905692565637) (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59927477723173))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 95119232770189) (.fork (leaf 130303739125901) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 34637770743823) (leaf 61026049810447)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 105015105904783)) (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))))) (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 33538661720085)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 65424767508503) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135801968418967)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 56630151028807)) (.fork (leaf 56629748359175) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 98531217821735768159698950) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127007083520135) (.fork (leaf 1646665) (leaf 57730333745223))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933166964745) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119311039013063))) (.fork (leaf 119311039013061) (.fork (leaf 128107668971721) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 51132458688581))) (.fork (leaf 59928551710789) (.fork (leaf 59929625469003) (leaf 51132458688525)))))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 51132458639373)) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887)))) (.fork (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62128917192783) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858284177))) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (leaf 48933972254741)) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 134704738771093) (leaf 134704470204565)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 1777753)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 103972048106303450790821912) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003407855771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 53332555767837) (.fork (leaf 53332555702301) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 53332690018337)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 53332555735073) (leaf 53332287299617))) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 16309379299) (leaf 15772442819))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 62129722662989)))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 148707174052606756505026764) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856913489) (leaf 62129856913457))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676557187077582258228) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 69826975162423))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 140204310323383) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440164409) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816731)))))) (.fork (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 141304224768237) (leaf 139105067245805))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 141304358969537) (leaf 141304224751809))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154751987681179281534091488) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276537) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193)))))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4424089) (leaf 4456857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4407711) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4407759)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4440531)))) (.fork (.fork (leaf 4538835) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4538837) (.fork (leaf 4456927) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4440557))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4489729))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 13825064971) (.fork (leaf 14227767307) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286)))))) (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 10201292824))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336)))))) (.fork (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 117659287601196)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13691740236) (.fork (leaf 13825957966) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))))) (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 15772270670))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454))) (.fork (leaf 14698594390) (.fork (leaf 15772336214) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 1925211))) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16644923512) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28209db4c30cc2e660a330f99877ac3ad63ad09ab4cb6245041256986198260272d30cc90ed085f6c3f361f5a9f34c30042cba3fc1043887e6c3db61f070b2d828f410761efb04de8332413421f0c9834c324c46121f130b8982e8c3dc609529dd4c75ac57531f330b994cea62cb61d4711844f6a62cba155b1a548756c150e0a3c94d4c200414ba0981061985ccc14661f33055982c2c3ad616e10b6e876643b7134a9864985e6c14b637890fcd8596c3dc60c470ea38254c17461f129594c280c2db933298f6483324159209890ff8826a24a5308a519188784a52530a330ef54c4a618960a4b0519878cc3bd61e6b1d684e8a63a5a08b104384c8a610021fe90eea8752c2e960a330a99830cc2e1615b91fe4c31843ac209809be4cd7243d720b0b0b85828cc2a66166b0bf58eb426b93080113648eb442cd61d6b051987ccc161617331a6449b2610021deb0bf5828cc2a660c330b858d326130215410adc4e3261886280913604c3262cba1ec3051e85a0c3e0e1f9b0f434ed26146617aa95a4c28cc1666166b0ff58eb425a931f590bac89526147a173905204a5262d462db098a4c7d2c18460b330ff54b92614ba1fe90fb6877543a96174b0fa5828cc2a660b330b3582c6c3fd616dd0f09879f410452f8985208de262f360a5b0fcd8596c188e1d471ec4c8c242e252d898f838ff441991258986008597461121eed0f3c89ac4147a08d905de829042f360a5b0fcd8596c188e1d471244c8c243e253889852082344135130898f768dac241130a6105b0826025e132309045a4dc263fd627098eea82ccc3e952b0984d485cc458612309864987f4c2fa609529a84c8604190d25098b2e828f45ce221089884c7e6c15b521098f6485974147a22f104438321c3a620c5b0b2d876c414f6093b0568827e4706128099b1885be260131e330f45480262eb21f5912784bfc61802165d0e7e85ce43cf233f19f188290247e3165b06434f7c610f6165b0bad4d7c614ba0c4b0b358229463e317630b6e487c62f1617ab060d8546c2b8a0c5d0489830743b4522f18600859743ab20b591278c290471e30a3d1478c556c3ab60a869078c30043d921ec3064e87ee4197616bb0fcd8596c2f361f5b0b1d831ec3db60a071238829043a6226709738c2b6c6ce31f9b0f83499c63b62087117d882b4413520b2d0f4487f343b4124718f618327419a21db10638822c416592fb18f64876c43b0a0ad104aa826a267631edb063848ec62dba3db18519859aa5b6309130ee28746c3c661f8a94d8c30cc14660ab290d8c23e419f20c430ba84dac65fa220b09358c30043d921f07064382a1c3f36165b0ead82b6c2fb6093b0aad894c241630c010f64832ec2d761ebb0fcd8596c12b6179b0b1d87b6c18762531852083324159209c11e18484c6197616789f18c5e6c5c631f9b065d4d8c63d1626318f1982faa74630c23059e8244a64630c4b05198546a78631ff111084b0c63d92163b063d8e0c6135209550b424c0c615921f071fe8c7e6c2fb52fd1865d89d044fa31f9b0b1d4ef462a720a3c95e8c7b2412721d310b3c876c442a20ad10f838321c3f36165b0bed824ec6da30cc91368c7a2413513ad195488297255a317850fa18541245a30c01056d87b6c7d021f9b0b2d85e6c3e0e083b0b5d8854419920ac90b3c877043d420a4091a8c5b747aa30b3d05e14b5466ca20a409aa8c32ec3f712551852182f0a72a31f9b0f838854262a31739051e485462cba0c830b81828f26ca309390fdc4994610020a5d0a86824345f22097d04c0859d42db92451852e85b743cfa1e130509825943b452f91852e830cc2e660a330f998572c3bd61d6b04868208c1846097d0b9e85b7263233e910411486463bd608229f48c29742a1a090d053a825f42db92a9184118308c2a861f830b6e4b24614823491849c859e249231f9b0bcd4e24614ba0bfd040185b7241231ec9066885f043b621ff10b98826a256230c010f64832ec2d761ebb0fcd8596c12b6179b0b1d87b6c18762741066482b2414821ff106688884613520ae90ed84b0462d9208930af6877b43f392811840082974162217111d80821146d42396104c0830cc2c6609330b99828cc3c6615330f998282c161615cb0ef58542c139609f30eb5886844b42092d04818208c184633610f2e85cf43e7a2ac10edc826e410ca09f50fa1858e266c30a5d0b6e855f4137215b90b328256272c30801052e82c442e223b011b5082604186609330b99828cc2a661f3306658572c3bd609f30eb588684125a090304118308c4d82084312d085b7412fa2ac10486825b416e925a18b648224c3d2609930a94486862d921fdf040f854a26d430801052e82ad42d6a1def0acf8d004558234a185198572a49430c01199082b2410760c3b0b2d8256c3db609fb0638857041519332186008270417822d218638890841519252186008c8841992083b061d8596c12b61edb04fd821c42d420c8c9910c3004194209a11610c21c4191a24218f6d8596c3df528218b2e87c0c3a060a3c9fe0c300415b617db04388328419912bc18bcd8296c3f36165b056d85f6c127639c1866482b243d920c710438859a415d209a89360c78b418860c229560c24b412061e0c9160c30042cba2e410fcd85e6c2c761f07052089d043cf22f41844182c0c14792741860087b242d761ebb0b2d8256c3db60c3b066482b2419421e890ed8859a413512e41860085f6c19760cc90f3c87ee416061ea11220829026883095b0f5d491062cba179b0aad87e6c3ab60cbb0543879e411060a3c9dc0c30042f3615bb063d829043af21f390e9885a1273030a4114c0c26a414b621818b2d824ea7d03165d056d87b6c3f36165b0f8385aec3cf21fb90e7e8320c147924818b2e8324c13060b830bfc87b3a7e030c010f64856443b221db09d80c20042d921f0f064782e3c1302152904998e4062a6609f29480c59742f361e5b0aad87e6c12b61d5b0abd825ec150e08c5051e87af43c493401840085b24186616f304c08257c2a51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ef0fb288c92416b0a5d159a829f4726a15cd196287bca566b0a5d0b6e8540c3cd61fe30f198566c13a53935852e829f418fa3de504e9854ac16660b9a931ac29743c56166b13a285732446b0801060085b243d920a5d0fe1877ac17d617eb0ff5828cc3c6615330599830cc2de6088b0f65878ac2cd6099b0f4582aac3e9615291c48825a43fa20c310bb485ffc1302152f0abc8274c2bca16411192831f42dde16dd0e9e823b43dea0c650ae6877543f1a1515057c87b3c74aa0ad104d4858ec12761f9b0b2d832ec14b62c90932ac24e414813a5586008ea94100a0a410bdd824e43f360c7b04c24e156112629450fce4c15610020c010b648297411360c9b054d85a6c3d360a330f19854cc16661f3305f98332c14561deb05d98562c1496092b0499825ac15161df30fe18e2443c7a0c430bff85b743d9e09790af2859f414fa0c7d1ef287e7418ba1d1d0566854a47fca1fc10500820c43c42152f119285bbc602a24150bc88ea9414821d5918748bae47d313415862d87eea482b094d0534832b43ae93015866a82d5415493fe5840082604146209510a828253416aa0cc105344f7962d92161d0bc6854a43ed215cc94f2c2004180216c9052e8224c3e86154305a18270c139a16cd0a9787e742c8a161d0ac98226c15361e9b0519854cc3e660a2b0499825ac3be638910b6e854a42ffe153d0fe8857942a9a09810bc8859042aa21f110f678ea94748a0a409132c29742ffa0c030b6e859ac3cd6096b0519878cc2a6617ab0ef5824ac153623a505a18c292474b08930fe18564c2a3a1f9d0bc6821743fea15cc90d2c20042ba2314504c08558413613aa58bcd8216c3f360c5b0bdd829ec100a0bd50ac24e29618f628a58fcd89c92614b0a5d04498300c69312f258fce833343c9927258bdd8311c51d208049992c31f413a523258f1c829542cf222450f4249496112616f30ff987b2c3c56089b0ac98d896100216c9052e8547410ba1f9d0be687fd42c3a0a7d0a948215419d20b210f7a4ff1614ba08930f1e85b742b260a7d0a8e85f32478b0801052e85ff4180616dd0b35875ac14661f330fd985ccc2d621eb10f2082184130132c58f19824aa458b16c904498c7e43f3a164d0fc687f0c179a2d850ef54fd1610aa09d297a2ca514112537459e22829724e8b0a7d0b6e4ed162d9208231422827343d361f9d0f99821a43be6152894a2c54742b253145840085b242ba20bd11a9c4d916408a08929322c29f43de93a45849c826142cf222459718831ea788b1dcd0fe1829f43c7a16dc9c22c7ecc2d61284584498c1161046204585a18564a7f0b16c9062e85ea43a91278584498ee161136159295c2c7b0c15f61e871c3c4f616610a09b096c2c28cc3c553585860087b2415f609fb0fcd8256c2f36163b061d8db4414813a858f4483322550b0c33049985ccc146615330f99877ac15361d6b1a8c4c216104216b09042c20041866089b04c08d46410422cf89582c256c187533058eb68d7e2460b289904994f4163ada27d91a82ce3e410b92505852e8224c2aca22d9051982c2c3a961deb0edc856e4184608230f9e855f43ef216dd0eea825ac2da630789802c2bec49220a409ffcc244c167a0a429bfcc75b446f127f98bd5831ac14660b330b358226c3fd628789afcc5b24112627d9042e8c7e63a3a151d1f7cc54a45df315930ef987ccc3d353af99fe48200255f31529197cce40412d522f98f208260279f317430ac94b3e62d62081b0f99859ca71f316c9044985bcc113636789fbcc20043f42096104c049de64da20a409dbcc20043cc217a104c048de62d9208930619824cc146615330bd5827cc153627d9042e8d9e667b21528933ccc9e474f30c190b0c826a264f30c01066482b24134234798b048290248f316d30eea4e1e62d060a8c943cce2446a3130798a99881e6153615929fdcc2b4c2b252fb98a9482bc43a9127b98449855b4712208230f0987d4c2b252db98400875b43a9215490f7885c24130121b98ffc879e45d731fbb062d82aea4d73172d04d64eae62f560a330b358efa442713cb98b5d859e259731eed048c892e64a423f989c5cc5eac18d630b9851982ccc2cd6089b0ff58d4624e73154905b48217256730c010f3c859e42eb21d3905204d4e62a521f9104c04e4e61802151104088290242730a5d0435831ac2a660b330b8587fac50713239852e831cc2ce615330f9985c2c103628398adc876e4184608230abe87cf42db927d98eb68287418b92bd984288260267b30b1d0ac948f662ce626d89eecc20042d92166b04b5875ac146615330f9987ecc13e61733136cc7ac413620851052888fa245b30801052e830cc2cd6089b1a8c85fac2a66170b0edc856e42b321d9904c0820e42db933598bd5831ac14660b330b358226c3fd629599df48d46262b31d6d062e485662a5208f10ea44b9667fa20ac89b2cc290416623a598efa820b254b316c90f6487b443e62170504d485e542b521528942cc7b2414321e1904d44fe6618022bc11250829024f3316c90ef582fac14661e330b7985fcc613215290ea8829a253330c0104e0877047d330c05051a87fe26d331d590f3c49a661846082304218ca6614ba08930ea185d0c693316dd124cc564c12d628998a9982a6a613316c905f485fa42a512f198b79827cc3be60a330a9987ccc3bd6096b0f4d8d46614ba089306118208c108621198b6e8f86612861592970cc5fac2a66170a930cc28cc16161db8950cc5c84558132199cf485faa44330a330ea54f0667b621d4a960cc5b242de6088b0a94855e414a208f90b5887a2c3c66087293f4c7d442d613be9852e87ff4565133e98f19858aa47d3152904e8826025bd33b490b354d7a62f562b4906354e7a62a660b1a94f4c79a418d931e9862189b043ca20beb1b74cc0243df126e98ae2877142d461df09974c2ccc18d522e98a99821aa79d31eb90510876e269d315450ea285b6271d3169504024a3a63c6a1f129874c75143cf120e9983488c243e260c630f9749da66a12) (ReplayFast.packedGroup 6 0xa330bb94858e48c616e71731c7fa46f453663840085b24132215a70bd382b1c183a1fe9163e8317248c7091f183187d0c2c5d30639bd18c26465862fa3949485bca6f47089312d18564c1936169b0f1982ccc2b160a8b17514968e2a3a085d0bd5828cc1116098b1751c25e455a2162e9351cc88c2e9a312305f282c9c2e2e1dcf04b78287c2f0a1595119189c8c2a3a337d1b91ced2410b927239d7a8ec8e10ba0c5d0e8e885d246471ec3064e877a43fd20871051b87bb4165931238f6183274461228590a89821c412c60ced05964c88e3d920c931fa18e08c164e3b4305d34e08e3d920c93064e8247c418623c30ba98254c1952161f044e8a40a47870a5d04498850c65862ac30b6e8bb0c5206091d157a821725d870c2f049f85e143f061fc29561c9264112532c3852e8575461321fc30411827cc3c7a153304b585b72418735831aa14fd0e3d920c930b8b85e5c76870953142c8a40c3b621f1d16a1c2b441351354384498564c70861e9b1b3a8c262428708931f21ccbd43bd52e438b648224c2bda1ded05f682c7c167e0b9d142c8b1f42f221db09c21c224c2b26089b064d828cc3c6617ab04f5821746e06091d0bc28b80c6306093e9ac1c324c2ea617430ee78254a630716c904498564c11360c9b0b4d828cc3c660b330bd58562c13d60a8b042e831746e06097910ba823a43ed209049b81c324c3b9e08c30ba98254a66070c01056d87b6c3f36165b0bcd85aec463929038b2e8a00c5c0616fd0b3c4b80e1802165d1bfe8a00c3cf216790eac857f414820c2d042d8316c100d28038f6182aec4bfa0c5b0ec38590a6ffb165d1178828f43cf22e310f8348ff62f561deb0fce833343f8525fd8600832ec157616bb0fcd8316c2cb6179b0fdd87b6c14820cd10eac8ffb279fb0893167ec81143f8534fd8600859746f7a0a410bcd87e6c19761e790b3c88bc413fa151f1bc44cdf61126088b04c58226c12f215930ba18541252fb089304c685e343f960c2b051982ccc3bd6169b1e7c87f0a44fb098d051987f2a58fb0a5d0bd587eac14661e330b35858ac2dba1f830ea64def63d920c930668875643cf20abb175e8316c142a09150fdd82fe2537b09f90b424c6f63cf216790a9c88bc25d7b0c01065d85aec3f36165b0bcd858ec3db6239c965ec7c443b3d34bd9c4887db42cd63b49062e4c2f610020c010b6487b2414ba165d06498ebd418ba38550f368226c19360a9b0b4d87a6c14661e330a9982ccc3e661fb30bb982fcc19960a2b0b95822ac3bd60c1b05d98562c149609330595825ac15161df30fe185cb471223be90a9485e0c3c7a0c430ad485b7412f21fbd0b3e831f46dea3fe50fe082804104208310f108dfb41532091505c882e0c3b1e360d1ca68d7b42cae2b5c93aec7c4c12b6164695aec30042cba345d0ada876d43b3e0b5f0ea78223415f61efb0afd87e6c2cb61d5b0b1d87b6c137628590f3c827e43b61345d86008d67417fe1fff0ae7878fc45e23e810f3c832ec3f36179b0b1d88e76148228590668876c26b3b0c011a4e8f474107e0b4f1178879e448820cbb0b5d829043f36165b0668858ec3db62ccc9a4ec30042cba0c930e9182c8c139e0b1306238591c3f36095b0bcd87aec463b369905204f4761802165d190e875e42b761dbb0fcd8596c19760a5b0643879e4743b0a41046c828f2643b0c011178879e448823e81055d8290418b60cd10fdd8ffb6140a16350ed84dfb62cba0c9311668560c3b1e360d1ca68e7b46bdb1f110bef497b63e2215969cf6c797c2cae0c010f64859745cda0b810ac88209c11ce09a705738289c6eda16c7048c8fc0415b63e810fcd82d645edb1f07051e4ddb62d9233050eba87e9c129a1da90b24831943cca15270f13829543c720a631c5285a125cdb1ec31a3687edc2d860b2f0b2788bc4170e2e310f3c4d1b61802165d17d68226419321d7704078c2b25f5b16c91f968cc143aea094d0bc8876a42c920c650f328333c455a0c1f041f878fc17be0b6f0f57878e414c628a516184cab63f360c469156c80b4133e0bff0fff857bc45e21e391856c79e45c622c309f96c8cb4425a099f05ff87ffc2b9e392d0f5b48cb6183e083f0b1f82d3c126e392d91788246456221e789096c300419261ec31de6880b419a20a410bcd8216c3f360c5b065d85e1c3cf20ac30bc988bc2405b165d06498f7343a4622f110dc4ef362d9e094f05eb8273c47e93dcd86008324c3d8627250fcd85e6c2c760b87052082b0c3ab217930fc98214c7d022ccc9166cf7d4699a1d8e9666ca1643b6134cd9b068e5344c9a3a0d1982875d4129a1791060087c442c221597047b8767c134e0b4f0fe78ea941481394d8bd2827942bca0ae50b3787adc19e216489326ca134789a1fb70b0b8289c7f193c4d91928ca343a2e16770a938fe32509b17cf11928ca343add3f8d86008e634165e172f0b2788bc43cf22441055d8290418b60cd117064e636464a328d1906827bc3c9e33051178875d43cf2310d04a64ca362d923015120a85e44149a1da91846831942c91308d847682eb4114609a30fd282a94132a1585063d87e6c15b60c470ed887cd412321f130f5b4c43615761791062d8b8363f763e989b06c5914128a164e9d06c7c44162209369906cb0343f9e232505b74b036501a232504b782bbc4019280d8ee7824bc401b27f50beb82cbc47ea172e93fac8c9413de15ef041b88fd6123225889efac597419261fdd041e8594c3ca61d670bab830fc45ea1f8e9b7ac20042ba225749d7ac224c55eb17ab197ac28cc770922f584008a7947b6a15d105e8899d42a3a0acd10ba8e15411360a9b0f4d828cc2a661f330fd9828ac12661df312bac2604628a094d0ea0826c242eb16c90449858747df136758f99877ca4ceb16c9052e87e742c3a15290b7987bcc13e60a330f19854cc3ed61deb0495825ac3f8638910f1e85e342a060a7d0ae64f6d614ba08930ea287c4460aa3855060e858742b26151d042e888d43c7a178d131a828cc3ed620b50fca82e542a5e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9b04ad87c1c128e1647051e8981e12a623090b7185c4a640f0c010b2e82fd43dfa2f889a03c5974147a37fd1a3d87c1a600f0bcd0ae68ffee2a421ef497fdc8694478937fb8f648324c2c2a091504478267c65f62b53049c859e4448a168494fdc300c2ffa16dc90fdc290c3f853efb9df48eea47ef136fb98bd87ac24df70a5d0575877ac7db532fb8f6d8c1ec6606165b0b9c8f2e249f7165d0b1d824ec5cb61f9b0b2d832ec190e1e790b3c82d6462a1337b840c82f4442f61deb0519830cc2de63f7918bdcc5141361217b94228226c15360a330a9985eac12663b451fbc826c278f7163b172d8d1ee3f36093910984e1ee3e26287b8431828f260f7165d056d87b6c3f36165b0f8385aec45b60a3c99ddc324c2cf20cbb0fcd831ec128e1d850aaa8254a63770a5d044987f0c4cea1e3d0bc685b746e8a0c7d0495854ac3c660b33064d82e6c7e8a1592985dcc2642de61ef30ef9828cc3c661f330ef5824ac3d363cfd04e18ff126a770a5d11fe87f0c3c9a15430a9e85b727c771f9b04ad8251c2c8e3d889d1dc7e745477151d13c24c8ee11360a9b0519854cc161609331fed4e0ee100236db052e4c0ee10ba151d10a14ff6e14ba17a50ef28579419ca1ee5049b85a3c16de1eaf1d7c856e43b721fd90bcc85b7243b7172104dc4fb6e3f861e3d05214db6e3e861d050ee685df42e421ef4916dc2d643cf13cdb8b5585eac7eb534db85f587fac3c660b330f55831ac7eb71e1d0fce4bd6e16420ce89badc2dec2ef61f9b062d823ec2a8e2f089eadcdd1410452d5b9c488244c3daa28449cadc856c3d91295b8f6482b4442b7173f050f826a25cb70c010b1d824ec3f36165b065d8296c46393c5b85f485fa43fd23401051982acc2b960ae10b064fe6e4d96276b0bfa8c7ac2c3a299b160d8826c3bd60a330b798e3e473373099042e4a66e18021fbd0ea188bc43cf22441065d85aec14821f9b0b2d858ec140e162f0458856fc2c3e285912384826e14ba0893160d8f86c423632990b6e879ac12d61e330a99827ac13e608c3184c82b4c10b9211b8fc18fd4a7c3708930bc28575410ba0ad304618564c13d63c1b8f198326a58370801052e85eac3f56086b0519878cc2a661fcb0b35856cc2c560bcb04c685b743f060c03043a855342a1a1e4105a84c7ae14ba33ab18758fcac146616f30fe5859ac6132098d0b6e831743f0608750fd58cfa43c9930eb84498250c75ea0c5d177c8c2624ed70c010f648b8ac675629ab0fde8750c45e22e330f3c8910419760abb0b5d829043f360c5b0b2d833442c7615bb04a387eec19f620f30adf8587c185e2309142c85cc413521695045a8321417f133ab8ef587fac14660b330b79831ac61320c5c94d5c29747e560a330b7987f2c2cd6309904c685b7418ba1f830fd5878cc2c561e4d0a9e879d4184617851e254fcae14ba0a2b0bd5831742baa309904f9857cc2a660b3304b5830ac2dba098d0fc1879342a7a0c229715c300414ba08930b0e83074789617850ba18ca6452fa159310ba87e0c11360c9b0b4d85e5414661e330599826cc14561deb0ac582a2c184609790a9e824142a9a15d905a8859e42c8233f09365c98cc6516384b14658217418ba394b0b0e877ac71970a331c7c4a32e14ba17ab0fd58a3cc14661e331e2587f2c2cd6162b060e826342dba1f830f3a879327297085d062e85874183a38f9051987dac789617850fe18208c3f0615029e25cb8cc19da16bf0458828ba70973f8b042e831742c3a3d8a9fc5c29742f560c6b051982ccc2cd61feb1d4585b727b1716c9052e8224c71f20a330ef58ea2c2dba096b0a99827cc153636789d45c300c3f060bc29945c200418020a5d0fde879746ffa22f10f3c8910419760abb052087e6c18b616410668858ec2b76094705ad87eec2d0e2a730519830cc2de61ff304458262c1136098104bc8b3cc2ffa0af514058d02e10ba0c5d1c05c587471f1280b8fd5821ac18d61e330a9982ccc2c161f8b050d82f2c3fd6165905068208c178617b50fda82b543daa17830be087a8c140a17bd0fb885eb4112a08250ed74b3ce46e60c5d14798c3cc5c6528f38bc28f34a61e71ebf1079c7b24192608b10e96831c42c6a0bf9048a82de246e708010b648224c2c3a0c1d0a948e3e42b2608550674874843e0a2e331d39c33b410fd2a73840087b2411260c9304d98332c2b960a2b0bd5877ac10ba0c5d0b0e8307416a234b30ac9885d41536169b04b4854cc16660933061582604131a29330eba855342f060a051f4c828542d2a0b791169826a2696708010b6487b2419261753058e854a413e615f30a9982ccc12660c2b04c08263452661d750aa685e0c5da529338bfe82bd41786084d05064b8ce3bbe08b10fe7498ce18021ec904498324c2baa30990b79877cc14661f330ef587a6c3f8632c30bc187ef42b2622f10ba9879e448820cbb055d829043f360c5b0668856ec128e1fbb1769c28147d320a150f4a82de412a622d38458856fa79a717ab1d7a828cc3f2a088b04c5825e4160920d39956858ea7ea70c0306114bd4e14ba151d04e9875f42f992b53847f8b54a66a715d5184c8be8c10452d5386008597416fe37bd1a7e829043cda179b042d8296c3f360c5b0b2d8576c2fb60cbb047d8301c3f0e0c470fbd8201c2e0e093b05fd8751c3cf2167918de88bc42ab20b590aec85bf416721fbd04fe857f42bee2a931749c28b43c5a0871050f8a16255271ec911898924c75c617ef184987e7a49271ec9054f82efc61272309142c876c415a21df90ac6826a4116a09e9061648c4e14ba08930f61832742e9a2be30b118788c12461523054f874bc3dde0c6f142c856543f4a0871045282cb4189608bf067687bb414661e7f055b85cac183a09f10ad64af8e3d860c9d1d718229c3bde17ef04af82f3c2ade28590aca821c4165a1eed1731858da75c71ec90649856345c8626a30ec982e4c3d2a1fd3142c8544c3b6208b50bd185e4415a209950eaa8742413d216e905a4830b46cc6091f10b187afa62c7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c90eea8d97c18b216bd04e285b1442be0c310ab4828e43e49215f8be688b14101a16c09b2fc568c3e2a08590b5e4a97e102617e30eea85af418b208590f8a4917e10021fd117ad85f3260bf089313cf8564c75a22929044d49e7e1126166b04b5828cc2a661deb054d8c1126b3f08010edc87ae41442319f8bb082602433f3af90edc894142f321f14934fc224c3bfa2265184f8efa412d61533054d881146b8d389f84498310c59f9309f852e8224c7b1e1e430fa182d0c2a8609c31d91879b476de378f0a9e89e1414660a2b17928307442ea0a9d0ac9825a419361e3304058542c1496091b1f1389e3c4fde15e50fb2827942bde1eb704718cf3a4fdf14ff060087b242cba396f044c8326415321dc705f3875dc101e0a0f0a87827dc3f6e0a7911cb8751419761ebb0ab188c943f36095b0b3b858ec187633cf142c826a42bae0c0905644edbe112624991c484cdbe18021ec90eb882dc411921ee692b7ce24411d9396f860087b2414ba165d044982f8c6f1e163d0a9e874f44f0a0a330b45828ac11562f25040e8307442ea0a9d0ac9825a419360a9b0b4d878cc2a660b3304058542c1496091b049982a2c2af23e270af28f0bc2b6a1db505da85a9c3d2e1fef0ecf82d7c3ebe16df165e85f3c14be088d0ea282bec2df609fb0afd87e6c18b6095b0ead858ec128e1d070b23826ec135223090636859e42e260c090f1c8558c3c6e33cf0eb74f0be2cae37ce9617c59742fb60c3b0fcd8256c3e0e1ebb051e8bf3e2a7216789be7c9e3c2efe2bce9de7c78e42cf12bcf8ea28b73a679f08010eca83194609d2dcf8633823fc11da08e30b1782dfc10fe151f1d678d33c3da220ce9d67c57643c7208ef0eca831943e120aa49a67c59e467761ebb0fe985e8c4eb920cf85bf82004180208ed0b178547c3a62264f05208590413021709067482d543b2a0cf904778333c680e09e3143b4993e2cba179b0aad8de243f361d5b065d82a1c2cf2384f84fe828f2509f1551057c4c13e3e120aa50674824841471378f9dc7829724f1f35ed0ec74ee3e2dba15030b35828cc3ed53d8f9edb87e7418ba151d0e8e879b4776e35c71c488c49c3a8a3ff70a7f4ea3e1802165d0e9885cc445e2210f063c82214411e1f750bba893c2411f2b0f0fcd85eec15f60bf90ad882a32561f0c010f6485e6c2c760a4104d48334412120bf91ef885f02421f0c010f648597419760abb0fcd8316c2f36163b0f8382d6c148209a9051e8334411ea09090be04ffde2bca35ed13fb4dfde3e2208f693fbc5dfc11fe0b7f0efb8547c73ed3df7860088bc443ee24411b234e7de199e1e5f06338bbda43ef1e79175c82fe25def1657137b4dbde2f461f12937bc7b0c193a24fb197d89ddc6c4e2fa70fe78a16469fa0871049c82cb42cf22f7785038596c2d7527778f688cddc75ce1fc299bbc5b243d920a5d0449878f42dba15930b3e8326c2d361e9b0f1982ccc3e66158b0545877cc12f215290e82856a4135217310b174a1de180223971bc4879e42cf21d59055082902776f0c430fe1877ac14663a3a9edbc2974112632e71ae38e244616e27230ac982a7411360c9b0f4d89b9c14661e330f99877ac12561df30fe1878f44e8a3de4985bc2004180216c9052e8547410ba26750f36825a410aa26e70f68830c42ad21fd1140b828cc186616f30ff98242c3b160c4b0f65878ac3c36089b04cd82604468e09d30b2087f0c2ac60c7d0bf587fac2dba0a390a9982ccc2c7a08f30fa58e35c3a9e0827060b82edc3d9e170f04e78bd9c169e16cf04a78593c6c1a15e50f888de24472e2c909c6bca49c6c1a235705d08e83419c60c650f92877542c920ac505a248d5e18021ec90b2e8d15c572e15b50eda85a9c3d2e1fef0ecf82d7c111a0afb0f7d87e6c2cb6163b0f6d8d05a68af0c010b2e8226419321d7704078283c2a1e0b0f063c85794472d2b9796cb8595c7e2d2397865d8f8ec3d752d97860087b2417221d67047382b9c144e15e5114b8fc044d2f1edb183d8596c2a723cb8914bc59743e6a1fd50b898311c3f360c7b0f838ef442d093f178a7f85794622e0b7f118b87c7c6ff61dce918bc59741926221704c18560c170622f5061f4c45e2cba0c930e918d274165e0b13049c8591c68821678910bc7b2449f632fb1a0bc26a4482f28590568876c2502f0a5d0fb5877ac3f861e3d0bc6882d24fcf0c010f6482b441352163b0f1d824ec3f360c5b0b2d832ec14f60a5b0520824e4537a0c789373cc6ec75cf1deb05198949265cf0893062187f0c3bd6303b051982a74113626750ac9821544ecd2f679ae38e2442b9d276784008297418861fc30ef582fac2fd60a330f19854cc186616f30ff98222c3d961e2b04cd87a2c19d6362504e9830c43fa20c7d0abc82604566a15510e9e82be27f4f096904d44be9e112627230f368cbd414ba1f6b0ef587f0c3c7a16dd0fde829f4748e1d1d1b13853fc2c5e340705ac879e419761ebb04dd87e6c12b61d5b04a38591c2bf637fb05bf830042cba0c93118487c4c2e260ba30ede8254c111a1dd315a985684677529279fc38c49e458e0b431f13c224c49323c869b13c224c4cea151d10ba8cbd414ba08930515877ac6a761e3d0b6e8564c2cfa0c9b0b4d878cc1666158b049582a2c4c8e09790566874126b8f166b0f35825ac14661e330a99877ac101609cb0495827cc153623470fe148b1e790e166b0f35825ac14661e330a9985eac3bd6080b04e5824ac13e60a9b0fe1874fc468f0801052e8224c2b26151d1b1287e747bca0a7d1ffd4f91e10ba151d13914d91e19a20a409323cc2f47ab53a478b648224c3f3a2675042e8c6ec2f1a17690ae6882d412563c1b0ac94fe1e14ba0893046a8c2642de61ef304f9877cc14661e330a9987ccc3bd6159b04b587a6c77d21e8f1e7e87e0c138615930b6e8547466493c879df48763a590f38911df48293a490f37f91d7c8eae2510f3be91f7d859ac12d61d6b0519854cc3e661fb304f985ccc6df53d078ed482eb25a0f165d064982bec13f6) (ReplayFast.packedGroup 6 0x1f9b0ead85f4c2dc60c4705438e1eaa7237d9136a058e463ab60a8714105f646ab220892aec8c566417321f14a6c8c7e943a2a1dd4aac8d8a842f5565918ef58c17c14660b430a8e878ac179971918b2e85e6c14b6155b0fcd8596c3ab60c470ea382a1c46127f110b899e5043e2616e3143d5ca463e4a1516a948dd84414ba4c91046e8337416ce4890a648c597c2bee08010b649224415226f413c889d28291231f7f048f90242a123165b3048c24ec13514091852b9ec42fe232f410b2e57c462cba17db290887e6c11060b0317b651c463a8e4580bd88d4c443fd60b3306358b044c221531186118846ce7422c111132574461802165d1160879e42b0208831358828f2f223211b043a82fac67d20b4cb888c29042c120ac8b088d7844e7426d40bf08d8d843a995e1186019b8466bd26d40a708cd244637976118afb942843bfa7f6135085e846158e09e505e35a8463efe7410a508d4844159172118eca87752a42317db051d87e6c3ab609470f238922298233f790f585d046cfc20bfd040197f84e7420c5d0ab682974e94216dd39a0859ac994260c0aff0c77bc12be59c105159fa842c5567e1b5708b0449bc20a030b2f8efa4e942166b37a0828cc3a9651c1052b89a7a9bc30a5d2f709eb84a3820b4b0fa5878cc1666162b0ff587f0cdc8215430a9e8de3abdc30a5d0aae85d74b38215030b15878cc11d57ae1852b8219cda816ae1852e8224c2f561fab0635829ac14661e33059987ccc1136162b0ff58232cb3821fc328e09ce841686153d0f2685a342b257f6184008335486c216010f00854043efe4b610aba8280c123e76a0a5b0dce845822091f134f58d8667d20beaa1b0d6184a8c21e330ad987a2c2c561e6b064d9bd04b3821f7f0b648297411265c610401854f43a7a0b4d0f2685a3484c20c6b059987fac3f860b430ac98305417920cf9055882d4284c30c5d2da09b902b8c30a5d0b6e9ce84ce820c5caa30c32ac3f560c5d0609823b2b0c3091f0b2f85b24112647a1049482d9cde820a2b0b15828cc3c66089b05f58b3f28f431f7f26d09ce8458220a5736a05ce8614ba17ab0635828cc1666166b0ff5922829b4308010b64829741406153d049e9da842ce215710b1482eb42e561f2b3f50c28cc3c66089b0fd58e152ed436aa10f26858ac3c661fab16088c27ad54308930b4688ff44d3e62a18519831ac11360b330ff58b3f299430a3311fe5d28614ba0a2b0b15828cc3c66166b05f5922862dba15430fe15428618461deb05f585fac3fd60a330f19854cc16660c330659855cc2de6090b04458262c2cd6089b04b985fcc1596162b0f9585acc15560b1b0fa5831ac58221f9d062e854743a3a6f41246090704b38265c10baa83354123e4620b310c5a942ec94621840082974ff8208ed0eb28299412ca305f0fab825744b42098105f882a243aea0a6913cc8bc943c9a165104bc87d34159a15e105828fffaff830a5d3de082d343cea0cad0b6e829a43eae25a0bde0c224c9b8273c10fab8564ae78316c9052e8224c8c8215290b118248c7a0d4dc1852e879d43efe16dcb2e0d470411261f7f0ac95670610020a5d055a87ad43c9951c18b6499b04112541c1840085b2411261e010a8093304f58266c18bf287f943ba97ac18b6482974112646410a948588c3c4609510b0982d3412ea08eca660c20042d920cd5048f854a412a20a69066082d3291830a5d05ae85d74be8160c18400879343e821d4cafa0c247c60bd6f41840085b24152209910ea659d062a860bfd0fe196d0611da17eb0a9982aaae6830a5d11d88332c14561deb0eba9b902da833e472320857dc4d3d5541864d87c943c660a4abca0c324c2f360a5b0fcd8596c188e1d4704a988c246ded5e4184f18f6a2dc832f250fe1539062c8a3bcebb20c300412221fe10520519064f3e69812520857dcbd014a41844985d542bee31291db49000475a21d650432855943bd617eb0519854cc3fe61e2b0f0d8226c13360bcb05558564c100216c905a18547413a61f9d060e858742a52245f04c0823b419c61761063a833d455815d818bed828ec3f361d5b04a38791c8b0323090e895e60612320ac8acc0c9ac442a16981844985bcc3be60a330f99877ac3d363044af40c5b2414ba31291db49000475a21deb05f585fac3fd60a330f19854cc166616f30ff9878ac1336094b05b585c2c15561f4b2a8095c042dba154330409e0042a516081852e8747460be0855122f8274c16fa37c8ab80c20042d9278010a94874743f3a0c1d182f82d0c10aa1dd5122f8867c13021f991acf823b2aa036e010fc19e004100216c90a948747460be0b43042a8917c13a63abf04c05b80614ba16dd0b64829742a8608230ef5828cc2de61e2b0bb58266c900237c905be85df4f00215290e8e85f342ed209d3182f5e0062c3a1f9d3400c547460bd4801841c85bd43efa1d63182f500065ffe305e9fffc30e43e412fff840085b2414ba0b430a8e89e7c10461f9d0ef582fac2fd61feb060e8587414661e330a9982ccc2de61ff304858222c3b161ecb0f158786c133608b30b0587a2c3f16094b0b1582dac143608f30b2582f2c15561f4b0a948215413a6245f04c0899fc3f06178d0b6e875f42b99267f8b6482974757e3cbf0bb68aefc3cba1f6317a9875f43d4617450618855a42b9a15790fc68763455bd2bbf852e85b7419c61ef50aba831943e1217cd0eea830c46cbe0a39062c87c942d8a16bc9d5fc29743ac616dd0aba8a97a797f0801119f855042e820ac10aa6823b414ba1e0d067a823342dba0ce3067485c9476bd233f8400829747fbe1dd5121f879743ec62f530ebe87a8c2e8a0c310ae6823b42af21d8d0f068a13c128217c50f8a490fe14ba16dd0aba823b476be0ce29fefc297419aa3ddf0b6e855d42d7a15a30fd28338a7bbf0801052e879743ec61d7d0f5185d142eca15cd047687f143b1a09410f064ab7e100228df0aa0823042c920cd50f3285be414b128df94278bd7c18920a490b604bd7e3baa1f150b7885f1276bf)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f304f9877cc146615330f99877ac2a36096b0f4d89ee2f95317df05b6853fad953166112b4532a63e5a166cba54c5eacc6523ab8b254ca084191944a9846787b3cd25158a98b648224c4df608c30b69999c43c3940a98f0e828cc2d555f298fd98f6c464714f2985758290aee530a11123855ca62cca08650f9751ca62cba0c930f618748c164615dd2994c7a0c162563298519830cc7ef17d298600833243d821f48a694c7e6c2f7575298b2e8781c110e1f2d051e8218c2cd9692986009ed44f41228210f8382a1c3f361d5b0bed8556ce2217629852e87cf43b7258893d14c28cc16155a29852e8d26411254a298a99825aae45315492d1882172c4530801052e877ac17d617eb0ff5828cc3c6615330599830cc2ae616f304858222c2cd6160b0fc582b2c143608f30b8582f2c15560b1b0635876e42b722c110e8c9b724bb9153c98400826c43d6217413378577263efe2784b6e4c224c15260cd30f69821543f2a0b950fce82174be927ac9043397b22c3930871064689da450b15ec9852e855e4b99216dd0bbe820e4d29252c8bd64c20042d9216710f38859242dcd52c98b64854a4f49217a9263857326100216c9052e87974157a0cbd0b1c8584c160217210e90854a455820a1d0bd48592411d95f49840085b2414ba178921a485b742c720abd065e874041602172115608584c84914349852e879742efa0839043391522ea930cc9199485624148145498abc9a52414ae7a48b4a4c20042d92096d05b6878343d460ac104c082dd42ce2097106268e324178a0958bd24c20042d9209810a9482e64143a1da33e44509262a520a1d047657126100216c9052e87464757216dd0fce859ac3cd6096b0eb58587414661e330a9987ccc16161e4b0ea58202c13e617330adc877542a525d9104c0824843a420ce8b1c4c200414ba1deb0bf5828cc2a66166b0b8585b743a321db8bcc4c5b2414ba1f830611877ac17d617eb0ff5828cc3c661533059987f2c1296162b0b8587d2c131a1db90eea82af42f32154d0fd487c52f91316130476572262c5e0ccf052285cec2f761ed90502512262fb20c8905525622614ba08930b358226c2b2651c13ce885d2c3e7a15330b85876e2ee130a5d11d898422ce130a33044d51c262e22159ebd84c297411263ab91608974242dba1f8306119e7447c855d098449859ac12d60a330a998752c153651c10ac956426100209730fc591bc2e21309990e8a87712c2130b0b0ea582bac3bd61db90eea8308c3ef20a42b304c7a24196215e8bd04c30043d92165d2fc89c7c415920cc90b048302414821e8931f8530262cba17db051d87e6c3ab61f0704a38791c4612171318348278c147940098b7987bcc14661e330bd5876ac2e3a085cb3f8c22d43d2a0952bdf8c208c3d9a090cb5f8c200413621eb10ae88af62c7e309a90b1d824ec3a761f9b0b2d8756c188e0c8705a39e7c646121f13043185e8cade171f18b2e85f6c147652110fcd8756c10c617a30f8395bc6c0a20a3cb378c2484130146f18ee282f1411821df0b578c597418120ac90bed828ecbe221f9b0ead8218c2f461f07051e9fc44c0a144f18b308c67af1e315450e968b2e450421d03135882cc47cd140f1840082b0412b15f718fd9877ac3d6209cd041155dc61276165b052d8321cec826b71bf88893ea96e308010aa085962a6e308010bd5831ac14660b330ff9829cc19d216b1061088be28ae31dc505e2823042cb169718f048298ce3225f113b2082b2282e30b4b0fa5979c63c660b330b7587facace30a430611599c618d21dd4a338c221c190e0c5b0b2d829ec3b7652718ebc87a12c4e315cb0bd582834109a0c5cb638c748413014c718b4485922e8e33ce90400551c6cc620be90bf487fa4123e089323d887b1c13ce0bf70b078c2642de61df3051987ccc3bd61e9b167e51ec6100265b104538325c12be08df0a8087c0468020a330515877acb3821fc305a1885d2cb6359b10ab382d9cc36159b18fbf986c416ae1cff2498546c6146616f2b0d8d3ac42ece08d7064f87bfc92614eb1848f95ac2ed630c7504c055ac6a562099d0ebf9a4c4100216c90b4882644ca6152b1ba589b2c492620b270b33922c2d963171704ab922c2e96316c9052e8224c2bda1ded05f6940c4173948b1840085b24d2620c910b4882644118e09c7065382b1ce7a20bc73d0882c44f2620c230efe994c4103a0c1d2fa89a3442f4e4e31067385bb4faa21ea6b298dbd04b2620a2abc98c77acb2630a3333e85a4c614ae49318b64854a42de61df3051987ccc3bd61e9b1e7e538c653f60a5cbb18c28443bc20a40b318c7dfce861463184a49e8c618ba5a319174823cad4631ee10ea4528c63c921d49063285a22c463161105f082902f8630cf10ae2570c618021e110bf082902e863165f0b6482974112677d10af682fb417ee2c112818cd7a43f5673a10f19854f42c561e4ca7e8c3194c7a177d1848f9f644f5c167d18449878ac1136159305a185474179973d1afa88efa486a163d1840085b2414ba0b190f8c879dc17ee15290eca87c243e4979d1a8e08efa4629169d19d5c8b044da8171d18600859742c8a1e790b3c854e412723a1ca768c75b415e227d90ad687eac3c661f2aad68c75d414021688a568c307462b172d18b3d82dec3e8a15a4a168c30043a220c1105205b3462d9208932948857b43efe091f3ec88597cf5c168d1840085b241102169104c88e24486a17f519d3c87b22bea308930b35825ac146615330ef582a6c59f97b519c9c8556cc7225f90a5a8c7bb42dda0bdea9a8c29c42d2e6d40a1a8d964418457d51afc89d944a42245510ead8791c168e2488a2a8c30043d921d3b048382c1c3e5a086d053687dd418120a4104d483064750976518f648597410c617a316839b144147a1f07064387e6c2cb617db049d899e4e0a16c51b0288756c14760907058387cb4e0a232070b0487dd418d97051844687eb4f301605186498791c168e2606afc8d3e442cb96f918628826c29f23179b0aad9e5046f12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5605061e8748c16460c5305298239c15ae16b7053787ffc16260c470f2387e6c3ab6179b0b1d828ecec0b7f513dbc558163cbe0c672302c5cdcb9f2177f0a7f82ebc16fe151f3102d8fe42cb94205860085974188e5e790b23530163bca09e505275501618021ec90ac882e442f8e1e270413825142ab2089510fb500162cba1f35059a9fd442c76093b0fcd8596c19760c470643879e42cf217132acc87c4ac7f359f90f9a9fd442c76093b0e9d87e6c2cb61d5b06238321cfcf159f9ac7c88c24b2f277790b2e85f6c188e7b790f89824ec3a760c630fd18596c3ab60c872b7856be614b633a92cbc52be62fbe08910ec754be6807214feb17cc7c4c41a67f50be7cc556c14815cf98f6482aa42d525c78ba7cc2dfc175e151f37bc88c24b1f309470ea382d1c3f36165b0ead85f6c14b61d3b3dbc5bde6b2f263793bbcc7e6c2c761f072d3c9ede618021ec9066482b241412080913bc58de6180217db065d8311c19920ac90f89828242c4a0a410f50829e2b2f3165d0bcd8556c3f361d5b062382a1cfcf35d590f89579e63f36095b0f8387aec8cf156799d0685c442d1d46798f3c8b5242cf15a79851d8756c86b14a798b35825ac146615330bd5827cc73355c798bab8245c3dae336f0bed828ec3f361d5b0f8390d62d0f30a5d043e8cc92e0f317650eea541e610020a5d0e8c85c64120221b0b7dcc582418123584bbdcc5c5414a208f8b3dcc20042d920a5d054085a042ce21e710b6e8252462c6166abedcc56ec18f65270b6dcc7e6c12b6179b0f5d8ace2cb730ac70f768339af3730a5d0b6e8290c10fa1fc2b8dcc5b9c3dda16d6b0dcc2b6c3db61f9b0b2d85e6c3e0e16bb38e855ae679f20892b35cdeae42d9146b9854d99662f57315690eb494dc43d614ab98400930447ef255593a5450ae65f9e3406be5cc324c197616bb0fcd8596c128e0cfb118499fc2f17340b90ef587fac67560a33059985874b33140b984498308c10461f83284c8250c2b26089b054d828cc2a660c1b0a8d825ac48a15339840085474168667d104e9857343ac63ffaba9cc29743cba0b3d05718284af2730a5d0449859ac113665991a8c8564c10d66c690fa9854cc167a0b1b0509558e63bd61feb051982ccc18d63d04b51cd2d44126e0ced059b548e614ba089331ec97f64143a403939cc8217471f20a330ae5877ac2a1a090d0411829d412fa0ad32d14500e62e6e1eed0bef57f6618ba33ab0bd587eac184608230519878cc3a56166b044d87cac2e5a7dd8b1ecc5cdc2dda087ebeecc2974112656d9108c53766100216c90fc8876a413021e210f24567662d920893056987da42e3951d985198572c3bd6090d0a868208c12fa0a75284c55b6614ba173d059e87ab2f5b308010f24833a42fe20a010f1854b66100216c9286c877ac2fd60a330a99855cc71f208f305e5827242f52090d0f2482c842d1150d98b648224c10464c9905698564c11360c9b0519878cc2b9616ab0ed59efc43c3a09c90b8e54d662a1a173d061150d662cba52112eacc7e8c18c656f0a6acc25943f4a4c58aaacc26e410ca09210b1c5e56614ba5959bdd4828cc3bd6151b06118208c12261e13059e879f4a1314e599d5c82174f75267a928d4828cc9ad27b08b52cc5dcc11e60a330a999896610d63d04a12cc224c1136337d362cc7e542b254c598f6b930243a2d54598b64821a42c9a1e1cbc2cc7da43d61585985a082602d0b316c916dc8bee2e0b30af10a94541662d920893062e82174143a38f9051987ecc3bd65f710f588208c3ed20ad32004854a2e73317ab0435831ac146615330599859ac17961feb18c855666177a384eb2ccc224c7f72085cbcccc2874b3330c6b1a825a666100216c91eec9ea646a32089b054d87a6c146615330f9987ecc12661df3136c5ea66100216c90ef58206c14661f33061985bcc47b17c999a5082432b93308931f0c8208a99330a5d04498308c1046211b284c8250c12fa15933384989c2a1330a5d044985b74b452166b05698dc8a9e3308010b64877ac10360a330f99830cc2de61673228c5cc663e26171304fe8a1ea86330a630b365f4663bea0b3116105b4663f062118a68cdd1c413017519bf088308aaa330c2331b0855328a3309b1350c87ac2b2331ec905468b48415f61efb056887e6c2cb6163b0f6d826a4ec331f31043855866100216c91f7d9304413626a19b7c88594447d17219b20c85b22a433163b049d874ec3f36165b0ead8311c190e0b47300c590663ed21dd12c5487e72b0335fe93ff45a06614ba159f10d08cbe42db960198b2e87794f3e17fe98ef29e822bfd31de53da85bfa61126159305218226c14660aeaa3f4c308c3bd61feb051982ccc3e96214305ca87754a3d20b151c7c5b7a6504271f0a6f4c59743d861f0d0546853f450421ebd0b415a7a64fa27f50a4f4cd0542db571e98a999dba2a3d316c90ff58d36c16661f4b06359d3a43ba976e98b6485d2c1356086b0eea87e7418d21e1ca574cc264e5d308930ac985b24112616d305698775479b674e9863487e72a9d30c010f6485e6c2c760b3b052099824135170e9bd1485bcaa1d31deb0bf5828cc2a660c330b8582f2c82d177698b648297411260c23041187cf4ec521db9056985b4c2e161f9d0a99878742e966670a6b4c297416161deb32b4c56e42afa0822bcb4c224c82e26e69052194704128632f50575505a66b3e7a690adc579a62d2a09a8b734c29742dba63890b358308c14664f28bd34c200414ba1f99055e8a864130152698f6485cc42aaa09a90b4a822d2d8d31fab2f38831aae8d30c5d19d587eac184678698f1985bac14856869856982e7290d344f104005c1a63c661eaaa834c226c2d9208930ac98e3e415a61ed306348dc24104567a9bdd491ea6146679a8bdd4c2174a3522784b5d4c200414ba0ab50b5a85574141a1dcb05e5878cc2a6616eb0bf5959c2cb533ab90bb09baa2f3530a5d0575877ac2a363ff90611546a611260ad304698208c64321e12b754c20042f563ab905199b2a2cd53) (ReplayFast.packedGroup 6 0x166b044d85fcc2c161f8b0565858ac2dd60a1b067587d2c10363be93d9a87e74b96a164905d49df543ba95cb5840085b2414ba0893042499754abaa0b4505aa87ea42e2a159305698234c2a3a1fc304c6878f42a0679b90b3e82534114a5ad0bd9ac20042d920a5d044985ea418d2161d13c285924cbaa1dd535f282e543f2a16d30b4487f0c14021e3d0f2c8b064f37151358b648224cf06a67d53a1a87ecc14e61673051982ccc3e6615ab044d87d2c1036284504119b0d43f3a7c358634891e44f096c35844982b4c2e3974358b64826c485aa1da90b245e0d6186609330519854cc3f661d4b0ef5827cc153609b104118594495d177d58f698e1542e3967d58b648224c2ee608f30519854cc2de615ab063985d2c136252150fd4821a4628a5c44aaead7b543ba965d5852e8224c162a1dd513c282e542da617450fe182f143c7a1ea2af6ac200411260a690fce87e4414a216510f698260412f21e8d0b8e87884111243e4a16ac2004136252150fc887884130174d5840085b242f56086b0635828cc2a660b330619823cc14e609b1290a87e443b5209810f1085922aeab7de533aac5b2418ba3f850434823cc13621533063954d5677d2166b04b5875ac146615330f9985dcc13e61733208a85594dcaa5f912e18525562d9208930ea48fe142f520ba90b169ff12dcab4c550ea4969542f4e5c3104f896be42c4d5a55b42c821fad4ab42550bd5828cc2cd63be913c750956a8aa278ebe2ac78f43f855c55a57c85cdad8ab17113a2a531563ada087eba2ace8343bad54558b64832e477d2166b0f35825ac3ad60a330f19854cc3e661fb305858792c3a960bb304058292c2b3609f3054d85ccc2a526e952e188224c14b637892d7c8596c2ac61d47118497904ae52699519ec87e72d32b08930ae197a5416aa33d904499fa5613a61592af4ad4a5411256e95aa4a8570c2d3a4a950b3285594b8625af90b8887f5a952b0893214a94a563baa6295842a8564a852b089305aa8564c13a615631bc4970c2a92b080104498324cb862179b052d8de24b5f21f9b0b2d8558c188e1d471184979043e2657290477876543baa44890a8a826042b2616412ec885d4c163a16b904a98274c3bb20ba30ea982d0ce22a3dd904d885e44b91171158f18833a43e1241158b8885cdafc2b08010b648224c16aa15930f0e82c74e02a1569310a85922d42b69852df28240c2fbd52158a9687ac2c42b6c150f6285bc4cde216b8b60ac20042fe21f150500823041886284f1c4f878c43c0a1fc2b80ac200411261dd5067485c243e12159304c08338cbb2209d30b5c8ca642c715be5a41291912d7cb08010b24877543c420b950b4450f9670760c54bef2c5eac18d60a330599830cc14e665e58b6487ac413624dd904349e8c293cb156904e8961643c9161e585fb9491283cb65a535329dd942f561fab0435831ac14661e330a9982ccc18661ecb0b35825cc11e60bcb053987ac4136240e53272879dc9c6164e5840085b242a5279450ab49c8a43c921e6505a085fc281cb08010b6482f24d0ca170126ec5dd96100216c9042e83174e6ca0bc9343285c04e88973658b648224c82ca1e77061485a4c9c62166b0f35828cc3c661fb30b55876ac13621e1d0b8e95164c2cb174d2a38505962d9215290fb487ac43f6608730639828cc3c6615330ab996e92d4cb16f30f79828cc3c661fb30b5585eac3bd61dab0f58826c410ba0c5d2a2c87f0c139a59d8b432c5b2413926ba5042e8317410d209b10fd9821cc18e60a330f19854cc2ae616f32dd2c7b2c88496ba58b6485eac10d60c6b0519854cc166615730479829cc13621da9251859696100216c9052e904943a320b190b8c879dc12021701399285eac3f56086b0635828cc3c6615330599855cc2de60c4b0f658786c1136099b0ad987a2c11e60bcb053987ac4136268a504e482bc4946168a58b648224c2a524fd10fb485da417a2156906719c8a413ea0cd50b0687ed43ea20cf90ac98270c13a573258b648224c10ba27d91e828cc1414661fb30f5887da42a521ef32004878cc15a61ed305d98562c2a0a0930a092c5b2411267445061485a4c9c6223c50b35879ac3ad60a330f1987ccc3f6617ab0ed585ccc10ba4ad10b8e9afc4c8497425bc2c82172a84b0a1d276859096139a26faa212c25cc159608f305e592d12904b1f7f0433857dcdf8a17dea012c78742f397fc5b62285e72bf8b15e538c85bf16125a1603060185ff42eda524526e28579c2e2e0b570bf399ee42dae17a50f3299c14b5f21e16a6e2d93149d8a0be50abb877bc2e3e1e9f271899c142bca166b2d7c828cc115e1d4b0f32947029d8b0801052e95314156a16b50bbb85fbc2ebe1edf0b0699c142bca15cb05e59c64414661533312c8317aa98b58c52718593163e1e0c8f2842963162cd61e6b04b5929e414661e330a99879cc2ee60ccb0ae585eac3ae609cb04f982a6c18ba764525a2c20042d92794504e4858742f523f850f24831942d120a01059082dd42c197945840085b242a520b690e8e855243c921e650bf882804198209f50b065d9162d92089313ec8d9e28c8b5a450ec75e91616221636ad22c2c442e6d6a458b64876a43f521fc4a922c257c3fbe2c1116f4938c2b88b1f9d3622c77543da6171cba22c20042d9223c52718859ac3cd6096b0eb58f76414661e330a9987ccc3f6616ab0bd582bac3bd61dab04f985ccc13622ffb3ac2827243ed209d1042e87e741302096d37c887872eb0b16c90a94821a42ca21f9d2cec887ead30b0be90bf487fa4810a7485374282adc1622084eb742c5b24b50a1f0f05c782f1c2fce2af9284256a16e50a5285058885b9ae50b0b11056354a16c90a096b0a99827cc16226c85861b87cdc6131748584db82c4413ad6485840094214741a4e310a8087c0450221636a842c5a3c191e4e30a042c280c3ffa0903051f87a9c3eee0997340c59c16c4620c00a382c22542ab21e24ad82c55247f0a0b690a945cc16108a2505272c58c16ec620c00a182c59741926))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ab9062e82174a0d26f0d262ec28cc15a62190aa2eca0842e223030a22edfd44135209890fa45a176100208f30b85875242a921db90adc82304d8e16f9d8b6485dcc2f562738abcedf834cf3b15a933b651e762fb636710b2e85f6c18760a3b290887e6c12b61d5b04a387aec3c8e23090f3c859e4ab321712bccec7b341419599d8e96892e2d33b0a2104c0526761002162104fa5467618021ec910a882bb43e0e0c87054387e6c2cb61d5b0bed824ec2ab67f5104d48332415921e891a3c50a76ea920c00be4ec7b241926179b052d8556c3f36165b0ead823ec188e093b0ea382a1c1352285911849fc442caa1513278ec22d43dc60a9504a959c762f56086b0519854cc186616f304799a162a63b0ced38c8942b2863b208904005f476100215490a8682c84ed61751d849d8596c14b60c8733829adc2b23b165d0f9a8a1642c761f9b065d8311ce6321678af0ed9db43bfa1f7f20f65d8762cba0c930f61858ec3c76093b0e9d87e6c18b6165b0ead87a1c188e177b0f3d82d1c46121d13053187af42f461f450f418254c39fa1e550ad2580763fce0a830f6b5ffb615ce0a830be35bfb6cfda0a830f479b844131d67ed855f87efc6bd2442cadf6c21c487da1f310ae787efc7172442ca1f6c30042a8a0c710438833442a620a40aaf6c7b2450421f07064387e6c2cb60adb049d98724c3db1f3104d4507b63d9217df0efb8547c2cae08ff06338797c2efe0b7f0afb995b429fe0a8314108763c3e0e0c87054385594c61a7d0d1d7c8eae44a0a1f9b0b2d8756c199e0adb049d8556c2a8a285904d4970c43a7e432d0e969d862cedb17df0fbf877dc2a3e1657047f8319c3cbe177f05bf857dc92da456d32b6853fcf99a3a72b2b6c2d94cf99456d8ab298c34ab9a696d9d39853fa92db7bad0ab298c34fa1a55cd1d7c821fc29fe3ab92936970c4bf221ee5067282ebc11de0b1532e6874faa4db165d23d6874b4f0da446d064682a342bea5f2d0bba8e3c288db53cd0f645e1b611261e450aa2858bc199e171512828efa42cd6096b0519854cc3a960a9b362c877528f5b7d2d0f5f5eeb62cba1d8f0ea287c44c35a17a505b2831943cca14ff047782ebcb5f22b392102832ec472e1f9b04f187c1c128e20e9051e586b614ba782d33e6821fc29fe15e538c8874fca15a1ebf21969d0c42f5635e9062187e0c146609c31bc78333c3b661e2b0b358226c2cfa32fb1fe2909643da20a310fe08ad4aa15b1d2d2f96974b49d1a0c8caf96c30042bea1df5052087dd4151a0afb0b7d87e6c18b6163b0e838a16466427528a196db5043d7d7d2db6a0874faba5b0c010b2e8323415f61efb04fd857ec3f36165b04ad8756c2c7608bb0f838251c3db6164704dd8a164e3a223090438859e42e260aa104fe822e2945b1f750a848336419a217c11ef882812b85b0c010b2e8c3a42cf2542d85ac875644a91442db6a082afaf05b27d91bfc85eac3f56086b0519878cc2a6616f30e9587cac2d6608f30b9693532cf9b08930fb692f34b79b17ab35e6d363465e94bcd8fb696e34a91953cd857d87bec3f36165b0b1d87b6c135228593b0c557363eda7e8cb2e6c29742c3a1f9d3b66828cc2cd67acd1df482e542a3a250519149e6243fb216dcbb66c224c3a961dd50f699bc32f59b15ab0b358226c2e3a3be9142287facc4522708be66c9f646ff217ab0fd5821ac14661e330a9985bcc3a561f2b0b59823cc2e5a4d4d0f329fd3614ba1d6d050e82bc44fb217ab0fd5828cc3c661d2b0f958286c2e5a542504d6822f413457d4d8bd585cb414661d2aa6a6c20043ada0a1d05789a1648c6209ad0ea0830843dc1714db114947a2a29b08010b648224c3da60ad33226828cc2ee60a0b05858752c3bd61dd5041182ea4162a17151df48280c2c921e6b2efa878cc14021d730b4459136100216c90ab9859ac77d208230bf587fac2a660b33047985c2c3e9615b90eea82ea42c921d210b445ee36131a094cadc6c5b2411264d8d042e83174f2b21ed306348e24478321dd4a6c6c224c2f56086b0635828cc2a660b330b3582c6c3fd638910f0987d4c10457e8d8f0198c34861a7304a746c2bec2bf61f9b0ead85e6c3e0e09bb3c465aa362f56086b0519854cc2ae616b3047985a243dc21548a646c2d942aca0a4eaa46c224c16ca2499333a5e2361802165d0ea28c3a4e11b1679059c874e47439408d86239b6e42c8d5f0d8f2285a12de1b08930ac98226c15360a330a99877ac12d63be926b48308cec525a28b186c921c4fb1430d9d7c9f43618661633049985ccc14661e330a9987ccc3a9617ab0ef5876ac13e60a9b0eb58efa4bce97e0db3fa83354ac196e0d841f82ffc1506178eab06d083418920a490e9f859442c3a09b10534821cc3c6617f2a106c57dc801a0c5d3606c58743a7d4c0d8f64858ec16f609a90b2a82e92f01b0cbb0f5d87e6c12b609470b2388c242a25400d8bd5831ac14660b330619829cc76f265e4b3fac57dcc7e947f5865d82aec3f360c5b0b3d875ec118a4704b1fad97d4d3ea1f7f38fa577d69bea0800b6facc01c10014df584c0825643a4216b8b2fac5eace9aa0a3306198ede2d3eb176d047099d52e3eb0a5d3d3a8ede43ec21e610619858cc12661d330b998dfe414661e330a9982ccc3e661fb3050585a2c2f161d4b0665828ac2f561deb060d876ac13e60c8b041582a6c17161d6b333a979d4b2ea1fc30f1e875d4b6ea5d750b2885874129a385504c656dd619e20b150eea8224c2b261ea305ca85d1417895d758f2c89bec14a217153bdc85ac43baa16050abc565d614ba09c3043e8de3c2a7a72e90b288587416995e7594228208c95d26c350b0e87e72cceb1f6d1c489e562f4eb16c93a6a95d544fb21f6d289a99ed4186616330499828cc3c6615330fd985dcc3a961d730ed582a6c136252150528859443b521fa904349af943f3a171d1b2289beacf6b16c9044999f54e86a1fb30439831cc14e616730519878cc2a660b330f99855cc1116098b0ec58312c2a961ecb0fe5878ac2b56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d63858585c2c146615331c7c9dba2aac75a290b699dc228ac728212a2e8321c18125090a4b1c7dd42f81716384cc9208c3b7161638b79877cc14661f330ef587a6c10465bfd06115998e2a8a0ad105fc5e98e71961f9cad31c5b24139215a9232185e943aca15650b3282194cf46096d05bf877dc2cae60630a7f5e18e2cba0c930f838251c147a166304a95818e3cbe1737047f82ebc2a3e0c670bbf9e1f42fbd67a38f648324cb34617ed0ff68259c3aae080f05af82ffc116e1faf053f8298c3c12091905368541ca9461d06acd1d268c17ce4dc2a4d1c595ccd466ea324518267c195e56a30f0f5ba8e166e1eb70feb95a8e14c67aa2b351c7fbc91461e36bd51c7b24192668a3050a878543e4e0a37065787824123209250abd875eca9471f9b062d85e6c3fb658a3b18282b22d14717372451c7b242cba0c930a7f9348c187a1d23059187c8c11ce15dd05ee829bc13de097f37ee87824bd861f9b0b1d82dec1352165504c4876929a4775c30f2f821fc18ce08ef0bbf9a48ab2471fcb04c65a48e175e49238b2e87b0ccd861e0920ee8278ccb8662230fcd85f6c2af61e87062399d0c3e921e350f5287c4cfd861524b111c7b242cba163b0f83826a4147a09890fa487f6c98120c5b04de8741cea514823858585c2c146615330b358226c2fd63518b7e1c30043d921d7105b885dc43dae0917062b87b9c182e08950531824943af60c5b0fed824643e914dc3ab218575aeb8714ff35a1821facb87165d0f61858d4fea2163b290c87e6c2af61e870e929fb0e2b7a1e82af61c7b0c2fb61e8706239a30ca65166c3a4de9bf74bb0242c30fcd8311c3a2617352ea1821fa85870c010f6485e6c2c760b7b214e826a42caa098905d29f4a4ae8568c38f6487d241592098914c08e4e28187165d064987c1c128e0a3d0af18254aae8708a1052059d0e2fb6157b0fa487a9412496b43853182eba96871d4705a38596c3ab60a5b0e9d95af2ba871ec905898744cec3a08350f1a88c241352375b0ea3826242cb61f490ed2879ec3c121f44af21c2974148616dd1ed882baaac8744dd05875990e1162162ea321c5b2411263ab92f9496a0c2f1248430fce8287418d2161d38819bc34104616d304a187754ee120b4b38349dda2908716c9052e8224c153a6f0d05698234c3da608230ef582fac2fd61feb0519878cc2a660b330619874ac2cd622d90b0587cac1436170b05e582aac16361f4b0b96876e42b721dd5058a82ea4ad06156d274182af4197a0baca741d03c413460bacab41c2974fa0655032874823b2b5074a8313ec85cda95077ffd0a99824cc16e608f30f058742c2e16084b0b6582f2c1556096b0b0d82c6c3b7215b929e49f80c18461deb0ff5828cc1666089b116c87d2ce2061f9d052e8224c2b2608d30f6987754162a6d033e81c584c197a1da2b681d540ca1d25e1d04765540e14ba16dd207885df43fb21e0d28a6823b2e20716c9054e831a42c3a714cbf01c20042d920a5d0f9e85b7416fa4d690abe82f6410721fd905198208c130216f3044587f2c113622d905f585d0415821e330b1585bac90060c692f645200e11261f9d0ac98290c2a3a7b8cbffec5d2c175617eb054d8208c184659fd2dfe828ccebf95bfd852e8224c16164d690edc87cf49bfa16d3056997124f2d14dfd8ac98224aebfb284522fe9b0d43f3945fd8b649f0d4112559fd844985c5448f21592b8fec200414ba76fd0e8c82c643cee0bf73f6e826e2edfb08933e7e92bf4c5fa16930f4f87594f5794afd9608877fc3aca3ab8b17ed49743aca14febe7ed70f4c9fa17a50ef2928f4a1fa7f3cb27ec595cb6fa5f7d251e943f4fe7a1565291c543f611261693061b85594f5795f7d8bc487bb42dda677d048f948e2cefb2c110fef9ce6418fd5b7da5be82d7cbaf94b7d860098df418825d7cb1bec23fcaafa1fef2ebec2dfc11fe1df70a8f995f2aafb1e5f32bed92f42f127c7d0f33873fc582217ab0435831ac75720a330a9982ccc2cca08650b3585c2c17961feb0bd7833bc104649bd0fef85434c0fa090cbe3ec247cfe7a16650432961f418ce177f223ec2ebcf0fb49bd0477561f6af7a687d8ef587fac14660b332ccc581f610020a5d1328825f42e4216dd055e826e2af7b089304119cef412d64a790a9982b4c40f173bdaade97f64183a473d042e8e3e4146615cb1f4885f7aab7b17df2cde83174a1b2085cacdec5eacce126f3ca4ded9af472726205141087c1c190e1f9b0b2d85f6c127656bdbfa890a72cd7b155b31c896be2f57b0a5d28e08752c2e961f4b0519854cc1666166b2c4485c2c3fd665690b6e552f63e561dacb25ed28f4c47a0c370ab2947043a96174b0519854cc1866685cbf9eceae4ee7a085cb79ec2974daba45dcbb9ec224cde1a4c5d1c7c51cf610020a5d044985eac3f56086b06358eae466b20a330f19854cc1666166504329b1a412161d2b044d825cc3e56170b0ff5879742e5a159304118308c2e860b3d0f9e85cf413721dad0b1c828042be14a3d8f9b8b0442aca3ab8b11ec224c2e6e1565312e570f62d920bc90be4856a4a4ba17a50ab28599410ca1657291c9ff742e6d503d8f838251c50422488bfeec2dfc11fe57dcb7eec7cd4fea220d30e8955f76f7ba087f050e97f62f7bb08ad226e8547c14ba177f3d6e9e7742f560c6b36ae828cc1666166b044d87fac8bbb5c990b6e5e77614ba0c5d042e9436442866b5d0f2e98d7283bb7b51316e5fb761616170b0519854cc1136086b0bf591b76cb320822bd6ec319c3cbe0baf0bef9ed443c1262ddb1028a0843e0e0c870fcd8596c2fb6093b3fa882b2289bb0c010f6485974113216990ee3875dc13ee1677063b8298c3c1215250abd875ec3f360c5b0b1d87f6c88b96b5dbd2e8250c10466c0d19d558d76daba0c5d042e82874b2b96d5d852e821ac18d61533059982f2c3fd65358acaec200414ba151d286c877ac2fd60a330a9987b2c2e160bcb0a8682434157a21db04fa5e97614ba50990b6e8208c5252166aa92ec224cc4bb) (ReplayFast.packedGroup 6 0x6704a7a5c2974d696150d04869cd2c12fa1ecd3ca55ad2e180617fd2a625cd2e14ba08930a868243412fa794b05698230c3dd60a330bb985eacc8e5794b84008297410ba4a79391485eac2dba0b210519859d44ad16e4b85e585f2c2a660b333325c21ac19e6798abd25c2c6c3e3615330f99821ac15e6798ab125c3004c37224fb2708832ec2d761f9b0b2d85e6c140e77290520874c412721db1120b883c413f22c30bfc5c20043c821d410aa653e2e127624fb0b2d8321c42a1478ba43494e2af7170cbb052d8321c42a271d0b9c5c33b4bf21538b849698e2e12064472a1c5c77ac2fd61feb0519854cc166616f30479831acf3176473042e5662e11622416b4c5c2b6c65f6718b8fcd87c1cfe21618ba18e8fe1283171e410fa85fa2e14ba095f16088b7a42db9768b8ba285f12ad170a5d044985b7412d61533054d96e342b25728b8bd483172a51709730fc589ba2851716c90fd985eace8496c8b8f6f8580c2b3d748b851f87c44109d648b860087b2419261ec3064e8cbecf1e64e41142c832ec157616bb0fcd8316c2cb6179b0b3d82dece5a21fbb067d87d1c3e8a09a521f9876c4194217310520826a43ab216950502822d42ba6155304195a42e8ae20800a485c5b242c3a510bad1482c742a51410b8519854cc18666e0b9d7c9a1729c171fe90fb69882aac172151147890b428c170c8310a885c0c3e0e4a0b928487e6c6aa1520b9ed49bdcac41776f331795082e2cba0c930f61828f4a7e60c010b2e8334415a243f30520930343a620afd17d85402e2cba67f30f6e85dd43cc63a8f0bde876c42bf21684b3f9c597419261ec3051e957cc174a43f329f9c28142aa61642a1f9c30043d920cd10568829043b1209a8aaf9c5974192640c30f7e82bf42aa60c8d0ec2856c4140961f39184833b460d21f1311cb85e8c818576f385b28e244783251c0a379c324cf01a1fa304a987954116a0c250ad258bce14ba0b6528e08b9242e961f4b0a9982ccc16361feb1d185e3ce1802165d0b1d824ec3f36165b065d8296c190e708d0f3c5bdce9812429ca7b9c59743cf21679159c87d64167238f0adb9c78e414aa46713edc885443f360cbb27205f5cecd7a42d1159c90234197623970fcd87b8c13c67863281e5a5ced4721eb6a4b9db1cc16ca1536a8b9c2d94122561738abf82bb43c7d7e738bef82bb410fd6e7384499e4e42b261f8304a19e9728ce717ab0635828cc16661feb04119e4e418456273852e9ce6410ba51d91c7c5b1ce1126795913fc9af34f3516473ad8285b2288e70cb93c39dc7f43cda091f0afb875fca0e75a6305bf877dca66617a50eb2855942cca08650b9b8547c29fe08ef06339ceca9767178304025cecea16616570f2f82ebc836616193fa8858ec3f361e870623946cc2fbe177f04b6821fc14c64922a8d9c597417ba4728a0d9c23fc2efe17df04b6821fc3c120a63249183254896658a30b2e87b0c3fb60c3b2ec09302418b6095b04f18741c2b0e752904de87a0a8967179b052d87e6c2cb60c4733a191c42a1671657279985abc14de086f223e5bcce6bd25832a799c797c11fe177f3c3e59cce2a860cf50ae65ecce18b616daad99c59741926098305c18e3a2a66716c91d5c9438cc2c6152904b48333cb4664933378682c743f3a723304b685f7a92670a5d2c19904cc9bc67b08a099c29743cba4d690519990cc153a6f0d042a93f4c12860822ad19d8f4c2f3e583334195c8ce14ba0a9d37868d36c10aa082306119f58cf2d21f3d0edc590ce71f21f9ca219c250c3ac609d2ac19c5d34da816833852e9bd4c153a6f0d042a9e6249fa6082304a19978a9fa70a5d0ef585facc7120a330a998250c1336170b04e982df42b7163d3860087b24192615450e9f9234c2c2a09150f938225c3e3e169f346985d343a5a47630ee7822c4e9a60c7b053d87e6c18b60adb057d8216c110e5c310bd8821c419a209190520828dc3bea1f6d06468a084133d74d38ac297c343c8615d904118b8642b7168d3b4e88587a91a74b5334719c38c2efe775304bf83074dea71f9d058e9bc32eea71657262a8319c865a17372da9c24643bca78f0a5a9dde4c18ce43530e9690cb286a7432d0ba691d8c98a65952a6a9c2b6c3db61f9b0b2d87c1c3df664a8aca9c5dfc2cae76530bf087844b8626f930bcd82b443f360adb32c95d94e3d92671304d482b4418e20adb0f6d87e6c2cb6179b0f8387bec11fe28212f968323298a71ec90f0c823fc2cae09a9049d8596c14b60c872e1885dfcff2628212f965fe4e88da55ed06465be4e180239810f645de4eddc6432d0ba6874b48ec60c670f649164cb862179b052d87e6c2cb60adb049d826a450b20ad132c9d990c3f61459386008597496261df50afa9b24c3c3228592236858ec1276153b0fcd8596c12b60adb0bdd8296c17760a41066887dd42f620a8d15c2827742b7a20f2b649c30043d921ec32cf199c4c13520ad1063882b6c2db61f9b062d85e6c16b60a410fba82424b23217c1056c85a0ace27163b3df187e6c19a20adb063852c4e1802165d0f619e84c3c3228592236858ec3c76093b0a9d87c34191a1f9b062d8596c12b617750fba87a1c100e0a5b0bfd85a0c14821ddd047e82cc42b1a082cbd09d678c84261f0d0f7d911b42cb60ad119d85084e18021ec90b2e87b0c2eea1f753df1826a415a20c71056d87b6c3f36165b0bcd877ec3ff61efb05208323416621683047e820b43bba158cbdf1c30042c76093b0fcd8596c15b60a5b043882cc414815de3857387db42d8d4de3842a82c74f31265e38b6e971244c32166aacf1c7b243d0e09870fcd8596c2c761edb3f71c26a415a20c70b771c30043d921d7105b887b5c3eda1ee7048c85c442e92083b0b2d87b6ca9c6174d0e9691d8c10e208b10b0b5538ea6a21f96b271d40f42c4a1d08bc71c7b248ac67a08b471c21fc91c7156d0a7f5c38e98aa4114a871c224c904622d90edc828cc3b321deb26b48208c4d825562a3b1c5e54de1a79890ba18208c3bd66389051982f6484b1))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40a91c7c5f7ee112616f30ef9828cc3e661deb0f4d987ea8bf708930bd5831ac14660b33044d87facc3f744fb0ac9507ee2e8e0b5304a957bee2f56086b0635828cc2a660b330619823cc14e63b793c6d52beec5f66b4ab97dc5b24163a5f5ab17dd38c47752431cbe7dc5e943eca0ae5053b821dc9fa20b153e18513ee2f0a17430411563ee2f761fbb0fcd8316c2f361f07055d99c14b8595f7bba8e8a162def708930fa98208c17861f85052151dee4a121fb8bdbdc5b2414ba08930619858cc12660a330f19854cc2b9617ab0575877ac139609f3054d8317410ba0bc30ac982c742a3a15290b0e8290c3cba173d24ce82832ecf70801052e82ad42d6a0a0cbd3dd5d6c2f4a1ed50baa833542aca0b650f3283194e1760c5d042e9aeec3bfa08230ef585fac60760a330a9987b2c17964fbb1c058763c157e6fbb854185f7a9f770801052e824349d9643bb0b8087d7413e96bbb8bbf8763c3bee0c670a8f9f6ea87777cbb26dd5f6ee15621d452b5d9d6ea9b7759bb3cdd5d6ee2fbe59bb0b2f857dcf3776b4b296c566eeac723d05256889f6410460a3304d985a2c2b9626fb2765941e4d69556bb8bfa8595c3cbe14ff047f82dfc11de44db2ed5978aac57716c904e495e72f9770801052e9a2eca0b26a65296c85c043aba1f5d343290592d17717fd06019e72ae1770a5d0bd5821ac18d60a330a9982ccc2de6098b0fe5878ac2cd6099b05e5833ac3fd608230fe1877f43c7a4d3b0bae93b2c2a054d3b840082974cfb61519058c85c642b8e1de704bb82ddc2fee0c0f0f07826dc3a1e0a77043b854142f6e0a550f1c85914b07667050bcd8296c3f36165b065d823ec12761d47043c8a164461208b5064a82894f939583b864993dccf1e60cbb0b5d8a1643f36165b05bd8251c19f62309278e91bcacfb70c01052e85974d69616dd053e859f4c1b617df0bbf99b6c11321dc705f3875dc101e15b71bfb87bdc61d21d450e96832ec2d761f9b0b2d858ec3db628591d14821c454b21fb6b36dc319c2cae1d8f0ea2823fc2a3e14ff0f2f82dfc11de0baf3eb99a5b475ea68793fa68e3e2c9b708ef226ddf5cc175d78db840085b24cbca521504d8927942a5160db8b649bd6c3a3a5f5babce854a2deb715cd343c89c8c3d19575ba1c59b8acc1565e6b0bef877dc10020a5d2c4d877f410460bc305c285e14108a0c450faa9816c3d0215c70ef3825dc16ee17f706078783c120217010fae925ac2f6e560b10a882a0c19ee1f0706438743c3f36165b0f0982b6c127628591d1485bdc91d627230bd59fcac16c60a3339149aa343d961e2b0f7a9ec6ac0b74d9b2fcd923acf4d55f9b865a82a9c2d2e17ef0aaf85d7c19be0c8f05e79582c42a20b9f0f838321c7c8e1f9b0b2d9deac3f3d4d9b8400829742f56086b0519854cc3b661fcb0f15859ac133608f30aa494dacb9360cb50b5a87ad4154e16970bf78557c2ebe0cdf064782f3cac161dcd10a89feac3f3d5c9b84009e9acb6d61e8d0ee682f3416421d1d3ad55626e15624d1b0b2f9fc6ae1370c1d04a68793418860b50bf8dd3c6c91d615f73d3553c6e2f560a330b35857dc9635471bb0dc8e8a2f63716c905b4855a42f994b1b852e8e24492560bc304898ebd4167a1d630b6e5346e2a3e58eb065c875143e22165f0afb9e9acb65648eb0bd5821ac146615330ed987b2c3c56166b044d8266c11e615492f159bbac16fe1e5f3af587b5c15ce1fff0bff855fc2bde1f65055f9e3cc9d1a436b142c85e143f0a172f0ae789a5c9c821e39052a832ec157616bb324587e6c18b6165b044a855642f360c7b05bd87c1c3f7616870ec3833eca01608b4baf5c5974192615e5047f9fbac2b060b830b7788c942a5e1f3f0bc290daafdd70c670b2b9dbaaddd71f0904449d6aaedd7087f0e9f90dac2f0a1f850faa94dac2c5e0ccf2db59384417860cbb0f5d9ddac3f36095b04448251c2c8e61f30477563ae92d6696b0ec7523ae10ba151d13c2828cc2ee664730ef987ccc3d362f44bbb5c5b2414ba75ab05b4899142f995b6b852e87e0c4e462f530b6e54dae10021e212ce550dae10020a5d041187f0c3c7a378f06218ff142cfa1e21212c9672ad2d7165f3555525ae10020a5d0e8c82c64136e08450b5c579ae1616170b0f85828cc2a660b330b799992af4d76aab3935877dc2a3e626ab935c2974c3560892b135df1ac3a8a1d8ebe35c797c16fe16570ec791eac3bfa7fed05418208c3ffe17ff0fdf85e14ac1621510b979feae3e0e0c870fcd8596cef570adb049d8a164745147ab8f88823fc18ce177f0a7f857943d7e531d043f99c74bb574ad10e9f5b6ae18861fc2a6d5c9a5c2f6175ab840085b242f56086b0519854cc186616f3047988564130161abb95585eac1466166b044d8e24492560bc3048982cf4f55716dd0eb18564ad557712b3595929e2e55716c9042e9f2ac1392412abe55c224cf15664730bb9828cc2cd627850469924aaf157089304f9900242a6608d304b5924aac157151b28d89e92afe5708930bd5821ac14661533044d82c6c2b2608d30f0956caece3a3304b595c2114e2563ab90b35825ac146615330bb9827ccc8e54d2b8f0c87e6c2cb67d192295c5e6c3db60a410468831c2925738910f095c4ae197208451df49e1ca825738cb37ce5f8aea63a087eaf15da5b42fbd6e2b84009372c2de61ef304f9877cc14661e330a9987ccc2ee60ccb0ae585eacdf3a1d7305258272c12661e9b0ea4855249d960c5d042e97f2cd696150d04868330416420980afe5c200414ba0893058c87c64120217010eae87d745e8a09f50b0685ab416ea21750f698234c114a1688a6e5db92c9d9615f724e55972ece1217aaa2e5c2114c71579cb862290792b39716c90ab4828c293970a5d23659ad2c10ba150d048682f0c2e7a74caa765c200414ba0ab50b5a858328d970a5d35a585434121a082305e187e142e7a74cb062e991cc109a78690fb95d32e100217ab0fd5821acce3a0a330f19854cc18660acb047987524fa3a0cc105ba5bd2ebf8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76472196900de3a5a7b86bfebc30043d9208970ff785a7c3e520ca9051b8587c3c3e09190e969ee1c15f616fb0f7d827ec3f360c5b0b2d8256c2f360bdb066d87b6c18766ed7049a8551415921609052085b4416620bb0b76bc3004fa320a411990892842e9208e505c456b5e18023a0d246b87c9c112e1d770ff785a7c146e161f0f0f827943a8a09190e969f464494230053dc35235e1802165d2eab822643b8e0be70aeb87bdc13ca1d45048c874b461d20cbb0b5d87aec3f36165b04ad858ec3db60c3b1ce05755e18ce1d4522ab5355e18021ee70e9b93e1c166d45578f2f85cdc13ca09190b2b96674865951578b2e830f415ae16b70bdf9b95e3a8a7d86a72bde25c3cda176d0fb6875b48b2e08ff392b9bccc3a7d725785bf85dfc3bee14ff0af28319c2a3e6fbb0bef8797c6bda1657262a87afcbf221d4528565c15e3d920c7121f68b50a80af0c330499828cc2a6666e6a7cbc7c1c13766b96abcbc224c71f215930fa98250c679d6b978600859742cf2542d0f3c58e5e186609330519854cc3a961deb04f982a6c95d20822a2cbd5a5c3b1d799784d987ecce74d69978619824cc2e660a330a9987ccc3bd60a9b0eb593a5e18465ec7041155a5e8b0e156528239b81c146615330b998752c2f561deb04f982a6c3e660c230411875acbd8e4ae8b24bc752c61721f4abc4bc224c3a7e66c721e39bccc18ba085d308385874d0fa0c23041189b0499321f830569978ac6532159310ba82a6c12d215330499825acbc0e1d4505bf85dfc2cae0c670f649185c3b3e0b4f047b8307c3c7e163f0eef82f7c3f9e323b3a8e826a4de96698b2cc55185efc0e1f110efb93a1ad42f7fed04d35285e2f5651b12f7d5485ef7ce7016b10bd0c74121942178f76926f2f82f0c010bcd831ec148209390ec25505e2f761fbb0fcd8316c3e0e0abb3f88879e2e02f6be70b645405e12323f00b00bc2b6c3db609db0fcd8596c3ab61f0704a38291cfe226018bdf3da89ce34e0822b5f3de39cd7f609c904349739cf5ce4ee70b585779e3bca16e50b375379e3d120a40baf3c30043d927191276382464ffd26af1066482b24fe2216090643829042cb61e89304853b9e7ef24e0719bd9219acdcf1deb054d8a112f5cf1fb30539859cc14660b330f998226c18d6081b236e5739e3b660bb30519878cc2f561deb064d91b72f1cf0a5d044983174675617ab0fd5821ac18d60a6b33238308c10460a330f19854cc16661f330619876cc2de6090b0ec58312c113615b304b987e2c1296170b0b2582c6c14e608cb2b5c9b69cfcce74690ac982cf43ea60a12bf33c20042d920a5d04499d1a42b261e5d0f9e82cf415a61f530b6992ae480ce09c9243387ea43f221dd504c09f69c2eca63a705a285a9412420a210f585219e100216b104d882084126140678b64854a4e74e66b904e8828e4b74e1dd505529da2c3e295ba7866a94e9cbb4e1fc4b9d3d189c100153a785a299882c74f0801061090b52fb4f6a452ed3c7e942e896da7840085b24f34e09810ef8876a47b0979a784008280416827c270b585c69eea4e16c9044982874c94e65990ac985eac18d6664722fd82b4c2da60a3305999f53418661db30b7987fcc14e654270a9499ae419d209d13e135929e100216c9044d87a6c14661f3304d987ecc2f561df3042e94164a24e15292a1387da4128227e8a393c224cbb8e46733c9c82174cb320a3305698326c2a366fe90f198246cb44d7527b8938317467561fab0611878cc3e5656d93a345c49efa9a5127862e82174143a38f90b96828cc16561deb0a9991ae4104546278b589062c3d615a2785329d4e2d44f1deb0ff58ceac14664826b113c2e8488e67454be13c200413021e3104a082d0413615427a3e3828cc113670270ff58ceac904f0b333ccc5c09e14ba0c230411996643f566c690f1985cf4167a54bcabe3c208c508a6c34a3e3c29742e560aeb0ef58308c14860b3d0b9e876b2878f0c1d336383172bb8f74c7060e9b1ca9b8f56c7184c8cd4c2de609f30ef9828cc2a661f330ef5825ac3d360c230e9f97b1e14ba6d19044953b1e2fb6718b23ce55b1e918e17deb363c2974112617ab0635828cc1666166b044d87fac18466d1904115731e2ada74c7060e9c91ae98f0c5d19d585eac1846082305198226cdce548c784b6874fc183a33ab264c5031e19725546bfa3c297410ba0c5d050e989cc71f20a330ae582bac3bd60c2304118290ccb321e5d0b9e8326c141a1e330f668272c93395547bc39825b48f160c3304999edec146615330bd591ae2c28f56b904115051e119e44a93ff49e38c3d123568bb23c27ec560a4246b323c5eac18d60a3305998226c3fd62844b923c7594d8e552478efe9a852c48f6c3505ce5091edf720ac8be23c27ccb88f4a291df45b11e18020a2d0b16824fcc88f7b873e8c82bec3df6446d0fcd8596c8a5550478499825acb30d404784318b41aff0f09c933ce57e1e50b235092c8e53e1e3a5a7b87057d87bec9a56446cbdc3c30042cba0a8d064687dd42eea15f50efa893c2fb0f09e5048c96672db0f0893299c8564aeb0f0aa318f85561e3fd632e9181d5161e1866166b2cc3cefa4dc0d69878fb68e24417fa0803042e825acb452153304f99cbea9d0f08ff0f2f8547cd7f63e470a7f85794fc561ebea543c5b242aca3be9050187ff42cd61e6b04b5875ac14661e330a9987ccc3ce61773058585a2c3c961d4b0b55877ac1766080b0a858246c2b3609f3054d85ccc3baa15291d7c9f852960f4085050187ff4163a5a28a183c2974112617ab0635828cc1666166b044d909643fd615930b3e85d0cf8aa16dca883c5db495f561078fb682d94f2b17e07b5039781e3b1e6e079d7c9e1ca9c0f08930619824cc146615330ef582a6cc3f56a078f648597419721d4505418320c2e066e0d300e9ffb42b9e0b0f04cf87ffc2ffe09df051e9582c3e0e0c8705439bfb43f36165b0ead874b415b6093b0aad8a164b7da7ee2adfdc547cc9b56bfba1fd8787410ba1eab0f1987eaa87f7) (ReplayFast.packedGroup 6 0x4a1f98848e8a2e43f1ec90b1d8ac22c43f092d20639f07e125a2a8523c55b07ef3de1fe90aea927bcb03e0adf2db782adab03f4fef3ff796dbc17de1d5f0ecf9bfbc61317fef849b9b214dfdf32f9271853fbeb7de5b6f0f9b830dc2a6e53ef364256fbe17de1d5f0bcf8c264a7df33530b79827cc3be60a330a9987ccc3bd6096b0f4d917bebd8e0c22bcf7d47bc3cbe5b6f0b9b527be16ee5b6f04eb547befcde1e5f0afb95bbc3efe61e5048f92bec2fbd56ef8fbf96bbc3afe091f3c4b56bbe170a17850fc2821143b1e15e537a59b5bcbf0e0c010f648324c199e162f127d9662c11624e1104d48ad4c1976239704aa856043f367cb90ee99f05aeedf3be90ab29aaac3ad67b6f95d48ebe2b6df09190ef29ffa4bf226304a9b7d5f1c10b9636fbb3d8572ca3626e4aaeb7c21143b1d6d6f856d8d9c48add756f8496833848b95656f849685f7a8adf165d056d87b6c13b61f9b0b2d8756c128e0a473cf85f9be2eda17deaf37d00dc15f609fb0fcd8256c2c7609470b238a16446127837049a949bee8de1f12b137db1bc821609ab043590092d8df16ab0bd590092e8df17a32023551be135a1ead0fb88228c9421586f8b7690014f411486f850e8e3e2e0df08191e2d541be9b220b950ac9501be133215c4bfd7c210c197a1ef8b7d7c2974117a0b74bbd7d8a54112557af8f6485fd4975e63af04549ba3c116d4baf8f6487ca4dd1e0a36b1d7c5cdc3d9209192747874a42b52472f22d7874facb5f1545382b516be835e08ad21e385dfcc2ee68e3047f96d4c199d41afb857925dcc2ee7aaf0f678551415a20c7124f496ccaf55f74af26578551415a25b530638825fc3db60c090b2d820ec15914caf84e79051ae95f64af0aa28333ac95f2bc12f97823fc199e22d133899c15ae15f093504f287794c2ee49772f97ddcbc2afe45930ae75dcbee91e68e322c98333a8e5f16c91c5c8bc64550a1529324b877dcd89e5d2f2cc7874faba5f17df0e9f9bccc188626c10ef582fac14661e330fe5858ac131a6acf043f83024159217db0fed820ec18760a3b0fcd8316c2cb6095b0ead85e6c2c0e1f0705ad87cec3a0e1edb04fd8561c3c8e6e4f32e790edcc05e482f10a896f3a905f1ec90b2e9c53c1925602f8b2e8324c3d8617350ea296f3c3a460b230aee82f743a261682ade7db7a43b1e1d6531e7874b4cfd963cf84008300488e67f8b04c087cb43f825c0f05205973e2cba0c930f6185f742b061d8304ee877743b7e1d2d2047823443eea0c710be082a343a8a34e90b4187cb486316acf8b2e8324c9e9e1fdd0ac18760c3b7e167f0e9683024159217db0fed820ec3f360c5b0b2d85e6c811e0b5b0f6d82344f49e0c710ea287e3a9e9f1ec90b2e8324c876e087f060482b242fb61fdb041d830ec3f360c5b0b2d8256c2f361f0705ad8741c3db609fb37279193c3a8a215138a7c748c2e4671770536874b43cd20c70b727c30042cba15b50eda929dc3e19464f8ec79e93e10020c0122399fe2c130277b70fe087a64148208d124b15b13e2f4a09e50ef285b9411ca684f28279613e2ada5dc6b427c59bc2bde1d1539085413ebf1e1e8f0bb7971dc135d5f8fb7998310c4d821deb05f5828cc3c661d8b0fe5858ac131a1d8f0400911ccff1609813bdb92edc14421d992ef387cbc168a1d951af85663e4d820c1d3d31877aae31f1df737475463e18460843041182d0c2a865a28b747c319c9d1f16573b47c2dfc991e17deb347c30043a8a69713f8882c0c110636b10f8389ac4ba221f9b0ac085cec13b14c8f8f2f9523ae91f48773c5c5523e1232497724475123e2bb617db0e8482b22d11f263104115223e3a7e6f3330bb85dfcde1d408f860085e6c3ff63658b787c23fc2a3e0c010f649d03c2f4a09350bea827943bca16e50472911b429fe48773c5c9a38c3b1e0baf0477911ccfb6e0ccf22c987cc410e20adb0b6d87b6c3f360c5b0b2d85e6c3eb61dfb0ffd8581c3e0e1d0704c3856343e5a5c0f2a74829043dd21df53f3b5703e2c121f7526f4859b2e81f4ef73bfb966743a8a15450f22853fc3b1e0ccf0b179881488e60baf0b32988dc17b24a36bbfbc3004bbee15810efa82cc429fe5b5314109354c3e0e0bb10fcd8236c2da15df7860087b2429fe545d141087c1c190e0a870fcd8596c3ab60adb049d8556c13520a410f988270417614ef78f6482f8c90ee78b9383b9a38ca33a76470ec7911ccb6ee44f70aa28333cbc6e096937c9826a42c122e590b1d513de1802165d13588af04148216090fba82b243e1a17db0fed857d43f360c5b051e8581c3a0e1ebd265456dde1002165d0fe0877d4166262770f86879043a82177538db8c32418861cfd06678e5a42a8a1e892589525de3a5a6176b8bbc32fcde6617beb0bbc74fccd8e432cbf3bc20043f820b311d2c989dc3b421e430aa08576410462e190f5c529de3a5a179f37998217ac4ef080104c08a6c42dc15c77a3f482974c46e08430fec968a42dba407705ca9c7a412d548778ab690f1ae0ef66c737999d6dac0ef6db73113501de14ba08930b6e968a498ba166abbdbc20043bd617eb0519854cc1866170b268c52ede10022a8534ce988dac76f0821067450edeeb6e17debedbd88dc3fb24a36b6dbc2e8488e65678badbd6b5cf36e0ba122399b152f36f1df706339ff5c11fe41b6b8dbc308caa32227d0ef5506de100216c9285b878dc3bae4d572239855143c8a0bd70beb8aa144d820c432f1b85e543bd60beb04e4828cc3c661ff30fe5858ac131a7f8b04c083084104270b79c7c833a2a16f0c010f648597412321657309b856d43b6a0bb5042f8297c111a1d2d057d85bec13f61f9b062d8256c2c761d07061d9a4dc126a154505648753c18123fa72f1b5a4de3d922d212236859a453d16137b41b821fcf06e432caf1bc5b245e3226c10621854a43bd6161d0ea8828ccb2467518a51bd208c133274713e1b588de904609990f5c5f0de100226c10621826643a2a29a905f5879046dd178378600874b4c88d6837849a8595c10fe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadb1d1487d3cffbe174ecf20cfa043f723a29065d87d3c3f3655873edc8790c1785e6418aac822547d029380c320c7b242c9e15591f40820bcffbe0c2f0e96831c410e20ad130f6749062cbab4410b2785564112a47f51f40820bc3f7230e93fef873f4185e29010e969c15b6883f8410f27855647d02176f1d14a1106ffbe1f6efc20c5b2411260b630ac98226c3d360a330f9985eac3bd61df3042e82f0c7c361d1d3fef854a42b520ccf0aac822548fea8a010a9f8c3a4a33a1536ebc0c20042d9208930f38825c4102e0a170aac822547d02938123fa8545c3f720b630aec955042b259381852a878e43f720cbb055d85aec3f360c5b0b2d85e6c18f61f070fdd8761c19f6420b045a6560614ba1e5d52c0c758c11261da30ac999c241835d9818600859741926098305c18559c16ae171f0f67859fc2a5e1f115b4085564112a4a2d0bfc85eec3f761f9b062d85e6c15762d50db40c29741126086f055185b743ac61e7d0bb18564c2dde089b052a878e4146672d10575877ac3f360bc3056d8290c4e463a290edf7f20615ca1f655a40a720614ba08af3ac3879bb99030a5d0b139d61c124db481dc40829743cfa16dd055182ebb89030a5d0f0b9d61c2a2db881852eac2042dba0aa3059e87cbc17860b6310a16c2062ec608eee840c30043d9215910ec882e443ace0827051387c443b620adb0b6d87e6c18b60c7b0f8387eec42a226970bea830d42d0a0bb905fc6ec0618021ec9052e8224c3faa16350a9ab78042b221d9105c885c9c3ace0827051387c45e202d901066282a8c2dba1d630bb18564c2a4e089b0f1c828cce5a21deb0fcd82f0c2f764bb2ec80d50143c4e21510aac87c1c9a520bf8f880c29743c861e7d0ac285b7414f60aa3062d95014110e2150ef00fb80554019e01a7c58a163dc03165d06498560c17061ecf0a9787c4450b2163b0f1d8f1ec3f360c5b0bdd829ec490217b90f426a8063e22d001142c6280610020c010b648224c2ee617ab0ef58317410ba0bc304698f86c2b267fdf064d82a6cd7f61e330a998fe142f52091b04998252415c60c210592826048fea1641215c87ee45fe20939148082903a003163b049d93e2c3f36165b3dc58593affff16c90449827b42bda1ded05f68799c2aae1ff7058f8757c39fe1eff0f1782b3c171e2c110f8885eac3f56086b0519878cc2a661e2b0b158286c16361e1304898558cddfe4f8b142c91bfaddff0a5d057287d942f5e7587067751bfe14ba0b3f397f82cf4117a1e4cb97fc29742dba1da3122885d8c3afa0cc506778573414aa1e3904df9287ce5a158ff8ebf923fad1ff1fb50506523febefe15d504338247c14ae5ddebfbfc247c2b255f7f848f8295caefd4f7f86498551c83f5577f843391dfaceff09f5050651dfe14ba089335139aefca2fe789f2d4f87d543daa17ab04359fcac14661533253c8226c13360b1b0ac98244c88660ca30b6e545fe8cfe17ab0fd5821ac8ce60a330f19854cc3daa166b3b5f519fe18ba085d050e9f2fc71f20a9b0519854cc15d6151b04b591afc10460c233faf9613c3c8647270bd2829942ef2269924b98319c2fbe08910efb8547c3cbe57bebbdfc85449c8157bf8bbf823fc2c5e08ef0b2296dcad77f0a5d351f926fc3daa08230611919cce98e79393fa3828cc108615cb0a8d942643cfa097d269f526feaa7e085d253c85eac3f56086b0519878cc2a6676bf844d85bac16364e3ea35fc29743f0a1ed50489924ac194616dd0521879f417857cbf84498564c11a60ad3041187b543c267f2b0a8d831741466486ea45fc2974167a08bd3cce82f0a817f089305c285e143f0a0845056a87b542f6e1db704db8a5243c2609e5048c821dc2ab21593107882d8c3c720a76a69fc2834155a0a12aa9fd14fcfe560c5ca29fc297411260a1d1c7c828cc2b96151b04898784c19460aad04699e8fa9c7f089324958244c19466f7b0ac95e8feb4521d7d05065a8fe10020c1d0fda831742f561fab0435828cc3c6615330619874ac3e560bcb0b96826b4141a150d04a0858841301603f8bd5827cc953d7fdf852e8224c7c8e55870bd5821ac146615330b358226c13360b1b16ad8564cfe560b43221988d42bbbf0be90bf482754cd3d75df8aa1833d43b9965df8f0b8745480dd79df84b690f1ab3bf51df0bc499b7a93bf1ec9052b98b7aa3bf6cdf30efc295c9cad41df8bb9823cc146615330b358226c2fd64e96b36fd2b7c3d920cc70b94981dce31d4adf852b87b24c0ee62dfb8c782ca43cbe1df7208f5b37e126e16c70b7387b9c2bae1e37303b95ebab1bf161923975a37e14865e4337f485bac1286688ea06fdfe2cdf217f5fad2f93d7cdebf1e030ec753d7eaabe6d5f0eb282f1c2fce789f0e9f56d7e2d920a5d04498564cd7f608d304348284cff5e1da2b6afc2974b2b25bcd04495557e14ba2c1105c785eac3f56086b06358759414661e330a9982ccc2cd60a1b058d87fac1226665f86118208c167a2450ad2fc2974ab3e685f160882e3c10d60c6b0eb2854cc16660b1b0ff58784c122608230f3e8328cfd15685f8b648224c878e6f9f0fe485f9c8ce61d652dcf5be7e2d9208930ec787594b98e0829233996e7e10ba51a90ac98226c19360a330f19877acf3521dab04119463cd869559f8b648780c590e080305fe82f1c171e17e728cfc59ac12d64a790519854cc2f5609f3062e82874a215669f8b6499aa42a517a9f8ba69b342b53f156d060e83172953f0c5d248582172a53f30990b79827cc3be60a330a9987ccc3bd6096b0f4d9687a893f15f506465e27e3c5a748eac4fc30043d922151049f87c1c190e0a870fcd8596c3ab60adb049d8556c10e20c71059887cc471116b1f8600880242cb9731f85769d91c15927b871ca885f6aba3f0a670f2b8b0442f56086b0535828cc2a661f3306198592c1196478b383c5847e7ef24472a08fd5ebc2fbd7e1fa01c98ebabc3f506f04495b87e125a621f23c5996a4c72d661fa72b9187e3c5a1d3ebd0fc2da4c4dd5a1f8f16917bc66a5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e130489b2c45d9226d5f28e08752c169683110fa57b246100216c9052e8224c17d217e90ff4aec4414520b57046b82c0591220c23041182cf43ea61e7d2d147224614ba1deb05f585fac3fd60a330f19854cc16661ecb0b358226c3d560a1b05e5831ad1b424dfd28d48758c3b460b9d059e822f43c3a0a0d2b58827d37623091f184c94a7c2de62f1923d472c462d920a5d0449857b43bda0b9d0bd587eac18d683118519878cc1666166b050d87facccbdad118b648224c2a361d1b058d85c6c14661e330a9982ccc2de61ecb0b358226c1596174b043585fac2f960c230411a3845822215ed0ef682e738223091f040082974bd8e309914228780585c21e5d4fd063846a3822c1136af6d846170a17850fc282114188a15d50faa82b543daa99a14f70ab045a8220a71046387c5c2aae15975e30b2f8414661e13058d854cc10d60c5d042e8e02c172dac1186488331c2e4e1e677b708269ba823f3e168088299c3cae1ff70eaf82b3c171e2c110fefa1b842f560b11051987cdc18669010e808c247ddfc190118fd5821ac3c6615330565823cc17960b1b6ad08244bdfc3cbe10b4787a9c11ee1d9f04cb82d3d4dc286e1044d87a6c17423a0d051987ccc2ee617ab0ef99e62b97c3a6e13384af183e7c31e130a8d8746c1636171b0f8d828cc3c661533059987ccc3d96089b0b75821ac2fd61eb30be582bcc58220c5d042e8247db3c21ea704cbb2583b3c30867040085b241126159305698547540c20bc31c05821342ce21e710f0082c042a1a0949057067b8617ca0b270b8b82c7c183ef6e1de30828cc3d96089b7b30a9b87b9c2e961048961b86123e08676c7085dcc11e60af30519854cc3e66089b043587c6c58221e136e708244b85c30a5d0b6e82dd412fa0a0cee70e4e842f561fab0635828cc3c660b330b358286c3fd68da1052e8224c2b261da30fa98f543b1c308010b648297532c216710f38825c42c5209570f0082c04132e0a175f108252413ca091956b0bf58412269b61044d82a6c1466153305598572c12d60ae10486854343afa08bd0b6e66d861126f361051985ead4e42085cf9b0c312c2cd68da10f0b8556441e215d90f1c9ca43fac3151b058d828cc2a66089b69d06b5863c26151b0e8d828cc3c660c4b0fc5832942a2e1e39107887a642ab215c50f0b6658702c217def4b0c2c6c2a66d3a0e4b0c784c2a360b1b0519854cc10d60c5d042e8e02c2bbd81618ebfaf18414660c330ec587b2c2cd6089b7930bd9863c261d1b058d85c6c3c661533059985bac10d617eb0be58317410ba2a3b1c05a81844f09f261e9d0854cc2d960bcb058d8244dab428da105a2b3e8378c30a5d04498572c2f561deb060d8546c10ba1e1304898234c2b260a9b0a99825ad10c20aa30b6e891443afa0bc331389bfa310c30a5d4ac08768c917e0b3d1f0d82f0b40c30a5d0449b948415a61e5d05e1a7e862e7a0a0d24ce854339f430801052e8224dc742d3a10a9982f2c163609134ac085b74167a08bd0506854342b2616210fa9827d4ab0e0bc2e9d0c21ad2743e721042e78e862d928da104898746c16361e330a9987e2cb212086b394582f131b430a5d044982a8cf555d5a1840090c74c42e1d493e8e8543419826faedcd0db92c9e967a7accd0c224c2feabea10b35825ac146615330bd58546c15362c11042e8784c11a67f7edf50dfffdf042151b0e8d82c6c3e360a330f19854cc3e660c3304858312c3d961e2b0ad58226c133615b30b0587e2c2c561eab0b75821ac2fd60af3062e82174103abca10efbbd28379430ba1362a85c44f5921f110f8782f1cc155f4a18ec7b1c842a3e091f0f2f8333c11fe0a57040085b25c142d0810e9f8e02c132208c70b338559c184eaf416290782863faa1635050c878655e420c9104638599c2ace9e00d790ce02c2cae0c670649a5c842ca6ee00cb90d3e2c72b5e7218449a9c8611a61592e390c54d43a6a0c3504f282b943ecabe210a8fac8859c4208ff0b1782975f242b5210f2e8219c70162a3b05d785b2414ba1e1d1f0d85ea417861f3d04126d48610ce380b13c2b948611260ad312a87148674526d8705d37e48614ba089304518564c2ea60ad30a8e82f0c2f060b3d05218e02c2cce156705d393dfcf6663a28df10c20042d9216710f38825242dcdce21840085b2414ba0893040a8749c162e08af0f37830dc114a0ca5044482604147216f10f2e8571496e21d48d910c5b2414ba08930469b10849bfa08150e9382f24185208af0ee287874d2160c590f9e82af416a2171d05e1833342a99c4218449a72042b25f8218f648297419261e1304898558c1146cbc10b0a878543aee1fef0f8f85a7c111e1dcf04a787c451f820ae50fb2832bceb0e096ec7e0c2975b3820caf055185b742ec6096f0f1c8569416f6177b0fcd8316c197608873bdf72f061802165d5ce08226419320a990ee382f9c101e0bb70adb87edc3e22e5c176e0c7ee55b830cbb055d87e6c18b6721f0fdd85a54ccc5e5c1852e82b943eca0c773ac3859db7383165748e0767068e0a15590abd875ec3f360c5b0f8382aec42a230e8c8e0c763c16fe165d0649ba3043e46176704738235c193e09cf059787c45e5820a6f057285564112a1e250abd875ec3f360c5b0b1d85b6c50b23a290bdf9ff7c197df2c1852e8224c154616dd0eb1879f42ec6159304f78226c3eca0a550f1c8569414660b7b0bbd82bac3bd61f9b062d82f0c15b61e3b052189c8c50b23a290bdf7a3063cbebb016840bf205b3021f116800bcd04123e80c10b17703062ab665aec060c333db682c4816640b5d05de833a2957a0d86e47d020c830b8185ee44a11d741852ebed04154616dd0bb1a11042eddfb418ad79ff7c135ddb41852a878e4c91672d1064185c0c9415f34186628247c100216c9052ebe5041522169104c88309c3f8e15591f408569c74520ba762a082cf4117a67d10aa6828cc1455c541852ea96042db9f941852ea56042dba163d059eb5e05a4828641052a878e5cc829e410bac8ee043f36) (ReplayFast.packedGroup 6 0x696cd2f8f65c42f55c5f1860e92b446ff217ab0fd5828cc3c6616f30ff987f2c3a56166b044d8266c2c561f2b5f7887bc412ea26b8df78c20042d920a5d0449826042b2672fb315d854a410aa17096eb8833a42dba1fd10f1e854f5b061daf1a0ef99b1d0f6243c7062e821742c3a68016a78bf3c5d6e2789f042b82bb42dcdfcf1acef8295c2d921529343e8e3e43ed20c230519859347089d4f18400829742f12f7713c4b85b5c3c02be21042b833543cca0c6506768785c2a2e59df3eb985914128a0a17040b89a6463d20c430f2882face36e1e33055e8582c3cb1f77185b29b57b6ee30c010f3c859e43ab20b590f508993c1481fb71b66f9da3c2b5258decdb8d0014e9f1eb71b4b99a8e4c2e5cb71857d9a7a4ec8df3718bed830ec3f36095b0bcd87c1c3d7671d0c1b8ef5c410fdfd71b61a887eb7ae3586f0a7f775c610aa6878ceb8c7e941549ed718400875043e8209b0c6b8d3b1c11de4b433c7988c24a415e5719c488200c17fa34bd253c95a2c87f5d97185199a5b42cd63890d4b8c2bec2bf61f9b0ead85e6c9f2dd1718b648c7e41125e171857d827ec3f36095b04a38591c4612526ecf38c5b243bd20be90bf487fa43e22f071052b854a42de609f30ef9828cc2a661f330bd5825ac3d363891513885cdb14e3089324988270c658615930a8e9a1e344e31d3f297cb71c429fe5819043f771c6115a0c1d0ea288b44fb0e36b10b3c8300550e268e30f5f93b1c926230bb06648310c3da21ea115a98333b50e3089305ce8a5143d7df071852bac1c6a53e1d3ee838c77f4150621512b0587c1c190e1f9b0b2d85f6c1276adb16ed8b5ec43fd216e7294f854dbaf63c7b10b7382d943eda6d5ee3d8d395c2e6d87b18b79827cc3be60a330a9987ccc3bd6096b0f4d93a5be7630801379989b0418861e5138db877ac3a820a330b3588213bb631eb70b6b87fa49cadadb1bfa8853fdab621e6d2c7f9f9cbab630ac962d89a38cb1fe087ee2d8c3024a33985b185b68580d4961b9b18b64aa6c417d217e94a586a6c618ba085d40d882874183a5a29058e8569c2d921d970a94606c7196208670b648224c3c3a15c906349441cb452acb10f69877542f4a151f0f2f823fc15ee177f05bfbcac5f9621fe762a8971e49ab2336ef958c5f1c15ce16c70fd3824643a8a0b11300b8fc03f96314ff0a9bbb2c4b48accb0f658d6dbc2b1dacb1b1ec853fb9963586f043f632c62d92161d2d1482c7529630867052b854a34963c1310bd287b5413aa0867052b85b2414ba08937c98bd4c413da1ded05f68799c2aae1ff7058f8757c39fe1eff16089fa2c2f561fab0435831ac14661e330a9982ccc18661e2b0b3585bac14360bcb058d87fac8f16673306118208c171e097d0ea182434c42e1e2f05d087cdc2c8a09197698bf8c41485ed3193609a3fd746224510a7f7d4c6123e1d3f264c99b1c3bd633ab042e828cda261f931c898877ac3fd60a330599831ac58220c5d042e8247da263380b0e9f644c642361d3ef098c21942cca5d1ee098e9e443afebe30ff18c9b04167dbe31848f82975f2a20b850bc287e14108a15d57f68879742a3e1d8f741885e24980a8a316e186e8c7346216ed3af3668c6145e08cf0b5f95dc503a18a3186008597411320c99054c8771c17ce080f05db87edc1622edc0ee18c2c44123216570f2fa60c410ce1d3f351f853fc3d9263d9406887aa43ace08e758689405bb063098d0f26660c6198e82d0f418edf442e6e08930433bbf457c4217730479828cc2a66089b043585fac2b26085d05698ea2bdfa3e1d11c25828cc2f563e471f0d6df462a6e15a70ecbb874557a20a330bd58f86cf4f67b7b218e66f47bba217312f346af461126e1d1051985dcc2d5617ab062e82174660a151d0f0e8564c460a618aeee8c30043d921d310b98826a5aba21d5919f8a1b43aba35417333183214110a1fb90b5d9f2e42cb617d3067d949a3d3a31e5f0633877dc11fe14ff58e8d8f6416fe177f6fa878746186616f3218eae68303a308b14f687fb463a7e9f517168bcb433da31ec934c59662c3b6209a90668825550da20cbb3e5c87e6c19867c16c368c30049c227f1105818220c150e477b0ead824e4f9f1f2d184338295c2e6ebd51044978b462f124c050efbba34305a30c0104ab82d5c11ae16d7050b8205cc496698b3f8882c0c11061f07054387e6c3ab60cbb06038556cee52265523bd7a3462a3e1e5f0433a154418ced0d0d868d805c3f4dd0d1852b9a8fc29fe63d90ec7a03462efe0b7f047fb7d46ebce087ecfa8c30043d921f810420829c43ae20b71046385d5c15ae1ed7060b8585c3fce15e541a882c4412320b490bed830ec3f36095b0f8387aecfe2230e905ac8b0bb06a308930f73af547eaa2431d04999edec2a665099054d8f863eaa30a5d3d3dae684a132097d3e4c85bcb8aa30b110f736154616221d8efca8ea54414ae08670e9f94a7cf3bda951df28877ac3fd60a33059985bcc18d60867052b8c26467565069042e6f946184608234928b49442fd2f651052b94a7beca30a5d04498765c613216f30f799a6045e327dfb0519878ccd1be16ab0bd5827ac3cba1e1d34348230ba4a34c990e9f64946100216c9044985a44132216010e80877241052d0510ac98226c19360a9b0519878cc2a660ccb0ae585eac12561dab04b582975cf225a296170825f4ebbe0a0d04269891ba0a3089305698250c1686d7910b35879ac14661e330ae585aac2f5609cb05ce87874109a677eebc8c29742dbae791908d8569b4f2308010b648297417c658ff5b08aca442d2209910f14824a42c021d010ee4a26443c26151b0e8d82c6c2e360a330f19854cc1666166b0f758226c15961eab043585fac2f960c2304118a114ad725ec761708797411861e1d28d482e7313230a5d0449a9a443bd60beb0bf5828cc3c6615330f65859ac11360a1b05e582c6c12268da10ac98768ccfa21d63045e99dfb4d230a5d04498308c10461f530f3e8224c2b265a29044d8846c108647a8d948c29755a22)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8d05e6701a6a5161da2c034c317410ba161d1c05828cc3ce61df110f873ea62a360b1b0519854cc10d6340acbd4e28a42fea1f7f0400853fc3afe85a97ed4b0ea5e7520c816ed4878b42b4df3a984008247d73521681046ba36a5d291c3a98f638279d7351fda9865382a5d7351dda984338247d735208d74e24a36a62f4a09e5057285b9c3c2e1fe90fb6a39257c4185a98ab382d5d73530801052e8247da6521de905f485fa43fd20819046a85b5413aa30990b7987bcc13e61df30519878cc2a661f3304d9879cc2d160a2b0b9585eac3bd60bb30ac58272c1256159b04b587a6d39520a2d0b16878b43b3a159d6e5482ad4136a1501729487ab4135a16a30af8772a619eee128ce54f32a4173e0cf76694732a610020a5d5394b7ca52152b329058c85c6416ee0c0f0f0785c0413ae50790b7b876dc2c6209e50ea282415de8217b6c854c200414ba0ab50f5a854043f3e709b799477ca610020a5d30b29a60413860bfd68b882e742f1a6df50b5a857334e5308930ab687a755652616534c08270c3fc67e94d594c57dd66521f9f7994c74b5ca51b3299c4893a5ba653461f0afb8797dfa52165f4a94874fbfa531f6d0b9b827942efe165f047fa71239a531e5f0b9b8279411fe177f4e24654a76252748ef294c32d42ebe0cdf0fcf858dc18be09e50576b2dc4f70e519d62d885864e63db1298b2fb44a671222de97104784a62de609f30ef9828cc2a661f330ef58546c12d61e9b44a4738a63a96174b731487d2b6c5317ab0435831adcc530a330a9982ccc2cd6089b058d87fad12919a29840087bc43f1263b70f70628a63efee9c952e4bd724123eac290e8787b7c3c7e09df0bff87ffde192cdc976e46b0a614bae5c944149b22c2c060bfd040187dddc05216dd0b35825ac146615330bd5827cd3b924a9f0aef620a7ef921f770acfb80a4f13e15def014c2754613216f304f9877cc146615330f99877ac2a36096b0f4daf723ef93092d0afb8200414ba92c9055a85ad42a021f013b3d9c1bc2b960bcb0519854cc1136086b0bf59eea418ba085d066a82594f97e380b77646f7263eee159f44a4677263c5a15def6e4c78fc125acac8e6e4c5db413ca1eb6fae4c2fdc12be1fdf4964877fbcb93091f42e46972610020a817f646172629fe0b6d0fb6824dc13cac9c8f4e4c20041102a1c8e4e4f87243a1e1edf04ef85ffc3ffef0c8f0e4c2db42fbda1c9864087a9d25920ce6ff64c20042d020997496485b5bdd93159f35d49d9ec2b961dcb05e585f2c14661e330a9982ccc11361e8b050d821ac2e360c5d2daf8217395931edf66a4878fbe5930b9505b1894a3a593176d0f5b64b26125a85b0f164fc3242fbe092d4864b35243cda096d0a7f85cdcec827191043f63326fea24005049d88fc4fe2194c9860087b24199e09452bb893b1cfea20ac90664821fc2c120c0938c889de3e193e0c932b785f7d2193176d66a4783263a8adb490a7fb7d25fe931e2d04968577bbe93ed492763a1d24126e0b4f04cb824646d6275e7066482f7c9b8e1dfd5bb861d279a92096d6fa885cdbb69317790e9f878b429feed490befb352412dae3490efea6523c69338b90b9b8246414ae529f2196821fccd1e6c1ef6a4c79b4a5f2cd49d258877f42ffa0c032718859ac12d60a330a998752c2d5617ab04f9ae6c33293ccb10b9b7a5262fea461f4e2472526b13ed248c4a4c29741126492b1c488244c2b261d630fa985b74167a17c2df24c200413020c33051982acc2ee66a30c724c5dcc15e60a330f99859ac11361f1b1c48945cd1b421e12dd24c59ac12d61d6b0519854cc3e66177304f985cccd0b1d2498f88824fc2e9e32fb127d8ba4d3c020c710f988a56b3893d0714f38874fd5a121e6d6cc4ae12417420a572e2a87db49cae62bb352a853fb7093d0497cc4bc12414ae88492f3787afb1093174d29c87c1262e6eb0498fb6853fba0930c430fc1ae625f31217370fb68de3c3f7a14ff39c5a36251f120945066763e2618020c930f3c859e414ae0ccf117882a849c226b970ad0874e42c5e1f0704438321c860e1f9b062d8596c865a0c4704038211c17f61d470ac688c242e261de30ee982f4c18598d898b2e832ec3d761f9b04ad87c1c2c8e0a3d0431940f3f3134c550b9b6e626c3be1736ecc4c5e241122c1892002ac62418867a9f5f446c626199e09452763833246d62b770e0c4d238dcd129e895f44c7514fb0e1ebecf44c5d3414ae6d410bd5821ac146615330b3582aac4adde689b4cb99b1d0f6259df6d4485d34f5c1da898400829741126f08958448295dbe121f83194c8208c3bd60beb0bf58206c9e320a330f19854cc3e661fcb0b358226c133642590b1585acc2ce6098d0b6e8564c144209e105be87e5418a2ed7104e982a741299f089e844ac22614aeed08e844cd835a0027f513471830043d920ccf6984858bbbe130c230ef582fac10360a330f1987ccc3fe61fcb044d858ac2ce6098d206f820042d924f1904c083084104216b10b28854a4ef5e70b6e984fcdc49c220ac90664832ec2c120c090fcd826a42f364de6f684fcec4d331ad098449b6bc414aebc0963049a89c183a0c5d0bd587eac14661e330625874ac2cd6089b0f958e2442b268a090b9694be42e6e08910a7f82974800a9b710b17951bc2c8af3710a9e833242dba0b090fde831f42cfa8d7105caa75c38c13b2090bd5828cc2cd63891690466826128e164704a985e8ca0798a09a18385d0cdb55b209f104b48262e6e089141b8788267122080305fe825ac72024a9ede04c75158be295f15a04831742c3a69871af693a1b681308010b648224c2f561fab0435831ac942e0a330f19854cc16660c330ed985bcc3fe6090b062587f2c2cd6089b04cd825cc2c5608f30ff58e245d7e209810ac99cbecff0e08010b64854a410aa17090674820842fa21fd1391487994f5b1ebf1840085b2414ba08930ac99cbecc57615296eb885b743c7a153d0fe19f6442e86098d0a7f95e5c2a9a7f8b05a0875243cca5bfacaf8e97c4d30e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e738dca57651bb1f039efec900e540720ac74aec8589b407330997fec877f48609ffd99542b3764a1c5dfd98e8a82665efb2403963ec85cdb1fb33f791eec7df66100216c9054887a4411f1e7d98b45bdb643d15c7d9f4ecbb7643bfa3be90b35825ac2ad60a330a9982ccc3a960a9b05c59787c2e8a406f388487dc411465211056487cd4c5f1edd995429c58d9bb33f797db863766100216c90b38825c4cbbd95d9b10299af450421f07064387e6c2cb617db049d9d813d3b308010b64877a42daa30990b38825c480de1e172cfc99af450421f07064387e6c2cb617db049da63639db3178b0fc5bdb6614661e330b358226c17d62958d36cc27ccb88e2f18c36cc27542aca08650b32bd365d9b2d2d9616c879bc186e4217045774b66cb720ac70493926f42c4dc2d985589f87c3bfa40392182773663dda620505d77b3662dce1e170a8b9c6e49379f4d98b1b82abc842e156eca6cc2ac450b2c8d94c6c9f87c2c6e0aaf0f76a426331b316e70f0b9c6e52131c8d9b2dc82b1d21321626d86cc752c2e960a330a99859ac77d2f918c06cc75acf6deba48dfaceb2642f3a2de91df47bd66197215e5054182dfdeeb31d456f2c828b556b21f7f0433875fc123e165f0afba7123b6b30ac70f9b830dd7d31ab598bc287e14188a15d50faa87b55a00228590e9687dfc3afe091f0433857dd0ab252f923ce85cdc18020cc91844859e56ee21ea10b27854e4779985598bc4874fd02b20ccf60acb25649c22162ee4acc324c19761ebb11cba36243f36095b0b71a682382b34c555f2c605663cda0ced5f2cffe6410fdde59848fbae643afea7990fbfb91656cb1f6598b2fa71236cb30ab1165cae965e4b2fe990bc287e15a002e058dd2cc2b1d373217850fc2b40042faed79905eb7c96788b2fe990bc287e143eaa1ed568008a16538b28f990eb6b016338b30c0139c5b85c4dade0a8d0646821c43eea16a10520791662c5a1e2d049f711663cda0ced7f4c85e143f0a1f550f6ab400450b28f99702cb01642c5a1e2d64a4781662f6ed7990edb7016610ce1d3f7fccd2b4410d615330479af8842cbece990f5f63e66119e0a2f34c5a5e63af3361b94bccd38447c62ae98d3ccc77a43fd215d554cca6e6459720ab6cdcccb2e57d31eb998ba6875fc3efe95990f36bfa642f0a1f850622b400450b2471b05e78309c2f6e082f050b8593c3c5a698b043887b4416623f9acaccffa642f0a1f8568008a1648e367d190b27a266552e2449ed4ccd96e449720ac6c4ccc5e143f0ad001142c91c6c2c9e698b1178891055d31fe998433a7a637d33163704ebba5233d3315f70b2fba5235d33285932d773a66660a1d6d352c85eac3f56086b0519878cc2a6616f30ff9874ac3e5616b36c0c7aa661802165d1290892841482179b0fcd832ec15f6448f1720859e4191a15fd358f7726616fe9c99f50c875fde931ac998ff4be46445d2179cfa4cc247d113214feea4cc59ac12d61d6b0519854cc3e661fb304f985cccac319899bc399a65c7ef1a8998f5bb2266eede7896c44cc7dfc2cbe15f70433b8263213316e53dbc7826614aec098d04cc7fa41291c099e70cae4643eda0b652eb79fd7d6c52ce297094878b586326f5f4d8c8763df232153305d585fac15368d195a8c8ebe3363316c90a948763df23215330bf582a6d6a323af90aa48b6e4f43dc3198bb9823cc15e60a330a9987ccc2cd6089b0bf5a14631a3316c904e4925536a330c330b99828cc3e66151b0eb5a25230a331f1b44a47e46612666e0adc8cf24643a7e1e2d650cb44a4b1fdc9198f3682db42cae1e5f0e9f878b582329e190b4770466108a1e0322399a65c7ef259decf0cc2ac4bade6f5f31d7738662baa3099490c85bcc13e61df30ece828cc2a661f330ef5825ac3d36b3290e9f7a86619721657610c728663c5ad1295b089d23b6433748f5b14b8823243309d50aeab84a46131c219cbd482e142f0a1f8506228575415aa1ed5230f87dfc3cbe96e95c0cac1242c5e0ccf0b9b823fc2efe9fe8dc0ced7a429fdd8198b6483074b656172d3c16854a43a3a9a29500c826b412eabe48d00cc20042d920c2104108252419d27058cff4c27941232a9e96800a1fa442a2460b0b8682a1c2f721d5b1f40b03030fd361b92708832ec15761f9b062d85e6c3eb60c7b05ad9c15c161a1d0d61f4875644121c3e986008290412721d310ed08bec43b622417161887a24150a27e6daf4c597d73d20bf7160885eac1466166b1c48aeda373d30867052b8247c2beeb1e8d4f4cdac445a24e1115e89660363d3b6e968f4c5b24befe0bfd04019467c712181e9afbf8e2442cd6096b253c828cc2a6617ab04f982a6cec89b6e9db08ac4a43a7d96e9f4e4a9725eb92b0e904f282b943ecac8e96bb4b63a516d2a2e9049b87ddc3d5e8e496db4963fd32c1a2e9840082974112692c90b018746416321f1904eb829dde5921593044d8326c3d360a330f1987ccc2f160a4b0ef99f3ebb1d3e8e96964878fbd1d30b6d0fb6824db91d31edf0acf82db5ded1b0e9be54bbda501d2171f064fa4da56ed180e9e3b485ffc3ffe936945b467da72592163ef7b4c77bc3dbe159f3645a95a4ecf5b769d3b4b5da63cee1e9f49648207b4ed38b6963b4c57dd2592db695db4d63fd6c21db699c48859ac146617ab71048577b16d31d0f0f1f87adca20ea4b0c9b4c5e24123ead690e8787b7c3c7e15cf0b97a92c412329e68d6b4c200414bac969055a85ad42b3e6c8b0506a95a62b960bcb0be5828cc2a660b33044d85c6da7421e12e4b4c24655cd2c169773487ddc3f9e0b4f4f34ad84382d3ee690fbb87f3c169e477f4f34c77f4c495ee69867ba4b235cd3cfa94b34877f42c061fcf312582d3b2cd30801052e8784c1226aa6923bf96a7c3a321f1932e5902fb54d308010b64829741126b6110e8c87c64120217010eae87d743eee80690bd587eac10d60c6b0519878cc2a660b330ed987b2c3c56089b050d85acc17961feb057085434121ac06904e4828c4fe5615930fa9827d41786) (ReplayFast.packedGroup 6 0xb1112f68dfdc3d4e1fdf060f8269c2c7e081f041f8265c3eee9dc96402879b43adad8e937a582f7be08b756f48646c1169d8e336ee822c5db5b7f1904584b6abde3c08b15e504f282c3c3eda15d6ffc2c54cca08dbf858bbf8763d3f0be94971647be163bd20be90bf487fa411aa165f4bc275e17cf0a159ecbc2f3ae54f09e7858b88a86e34f0b938505388331c2e2e095705ab8235c2fce16e704f282c45d292e0c949648265b270b1ec9184c85bcc3de609f30ef9828cc3c6615330f99877ac2b36096b0f4dafa143e4e08970f8f85a7c3e52088f051b827943a8a0b1144c28267d66520a1ec4c2ffa143bfa4e31060f87bb514e27fd70b0f822b50a09fe85a94f8287b7d0bba8504b38755c15fe15ff045b85e3c3a8a0b1104f2b726417c69079041fb89e412dab1d0dd42eac15ce0a56796142b726411ce09a7057385f1c71221d4530a38bc65a101c285860087b2417c61de55242aa2143ae20b710bab87f9c2b2e0b490541875143dda479cd242c239c189e163f054187bb4197e5157453894a7b510b0c010f64bfc142b221d910eb3876042e5209a70be387bb56609ff058e9f94a7d14e21dfd6b8287bb56e0a1f8f372b876fb6e0bf75948dc75c16187ee2c90b4779c162d8e1ee70b5b832dc3bae09373a2ab6d642bcadc98d582d38c560e1cb0584819a65c8f15f305847fbbd63660bf2b10ea282464115a1db1276382b6c2db61edb1f4082b243f360c5b0b2d8776c148e64e2da82c5dfc2cae0c670f2f823fc16fe8f78c282c74b5d531f9058a8fa44141972e27944828269dbc0ac604c482f7265bc0ab1058acb8767df7f19105bfaf82b9c3ffe1ed70bff82ffc13beb778ef02c2245cc0a9605793c87ffc3dae17ff05ff8277d4cf196058f1ba6fe3cc0b0ae7793c85b1b8c0bdc990573b29e5a2521da6ed02c30042cba0b850bc287e14108a9405044c8326415321dc705f3875dc101e1fb70adb82edd5b82f4051bfb82c45a00a15d6fa02c7ee42bcac7b905876501747f290050f2f8319c2a3edc9905f1af7e537f2d0054402b20162b2efbf8c402c23fc2cae177f77ac74016a20edbf8c802c2e8517f2aff95bfc85f1c2d8e1f113d3d8269c3b86dbf8d7fcc2a3c3c6e2cbd35a5b6fe36ff3bdf96bfce6fe4f4f61dc36dfc897b43e22fbf9861f858fde9f1dbf98bfaa92c337f316b70f73832dc116ea678c5fcc223c146e1f113d3d8307c3b86a4b0d1fcc5e255bf217f5423ca92c37bf30c4f0fc787f9c2f1eb778d6fcc3004acf2a5f90bc08239c134e17c7048cb42034bf3bef90ef2b07e563f2c9f9667c8313c2c7e0a83507c727e616be0a8f50fc8767b63f31ec90b5487f9c2b2ea1f98541a93e383f308970ff785a7d3df1bef9ee4cb1ee4133d9ef9860087b242cba0c930f6182f8c3bcaccf9050a824543e3e0b93060f8223c129e1dcf0f7682a0c12324e111bfd963ede6e20ac9065d82aec3a621f9b062d8f7dc2f361d870f6e829042c862998e67ced3e4187ef4f9841fa3de369f30b7f527ca3de415061f8ed27cf72643bcaa0f90f2f830043d92e0f90eb882dc42eae1fe70acb824643dda4ec705a4783e62efe8f78d07cc597419260c3d059182b5c189e163f0f768c45b5ef317f50481a92c31ef3a6790b2fadde74ef217f552588240c3b1da779aeb7bede417c67f5efdbced9e58af2b5790b47b2264126e1de54ebc877f477d2166b253c828cc2f560c5d201ca10e417be0a1d2583675e6e3facd79201c9277b9af3a4b9290b8aa147ef1b579c8dc85e94126a15350ef2bcee38af30ba10ec79e1cc77d2c8990ffe8280c3bfa166b04b5828cc2a661d4b0bd5827cc15364039254f9491ca6aa1ee50ef2833943fae0837284c9787c4df5b679ce4c8293c3c7e1711544c699e619729c79613ca72642cbee279553c87c45db91aa79f93c8e83394f358ff3c5c874fbe4f30b65272ba07a56432e570f13cc5fd52592cd48e13cc2f8c2bcadc790bfabd963b8f3165f7164671e6170a17850fc287b55ef720be30af2a81e520f2e8796c3cb04c508f317fd0ee18e12c3a7dd87985a7b21e43f9de8798aa782f3d90f3751d2fbdbc1e6d316b079c0e8b81e5f77190798bfabbd63c0f39bd10f64681e61742efb93d229e9ec3e221dc331b78567bdf7335ed0bfab04c4d6965a44fbdce72654f72c7b9058887c4516d1a7b98f88b23a38f73d1e9650c874fbf7731ec3064e821c43b620cd105968bddd0da18bb9f7ac87ddbe77317370b648224d5b72e5b90af6877b414ce1e5704af85bfc171e08455fac6b6e63a4e0b170ef78227c3e1e0845586c94703cb731f7f0433975bc14ae1d8f0b2fb22643c5a89b9406c8efa4cc3d89b99d399987c3bfa6c470a9f646e63afe1d8f50dcc21143efe461f449c857ddad72091f04338597d9d731d3f052b8c264f88e529eeb5cf82e4123e0a5704338597c2d9208934a5cb22648b0e5047272b875b4146615330efe87ff43a9616ab0bd5827cc2bd60a9b315d854a5e97277af254387e74e5f61592fa5ce12e5497272193ccb652e771721d3f525ce6265a9323be8c25cca21c80ae611edc5cc5cdc3dda7e1f1df4859ac146617ab0e9f960cc199e5b530f5f782e62aca08650b32bd365a5b2ecd9579c830dd927208aed79ceece43bfa28210f838321c150e1f9b0b2d8756c2fb6093b0aada53637673a939559cb73648072e538d59ce2ce531321d3ec59cc280c77d20ab91443859ac3cd6096b0eb5929e414661e330a9987ccc3f660aeb0ef590a2c3b5609f30b9995865fae1e539b66f87ff414063be90b35825ac2a6e0a330a99980fb52731e6d2302724e63dda95d8c49cc57dd0db2a4390ff4af8e43a4e0b170ef79470444324586df1cc295c10ce16c90b2f8cd654db2e7d922c39411c9cae0a330a99877f4eede1ffd05018efa43ce6177305858792c3a9616ab0ef585ecc18160a9b0ecd875b43cd61d6b315d878cc3e6615290a858246c2e668fd91d7c97a54fc2a5a29058e87e734873091f0b2fae0e3087352193fa89e8237073a6d9676cb9f65e072))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc615d3f287f9b0c2b1eed4cd2a2393742b0ba10b8882c442b2e45cb0ff37285617c6dc996f5285c4416da1596c90af5f95b9320ba15e0a821142baa9f44de0ac57dd1fcaa4150453877bc12be1edf6a0a878b4173dd415f7c2adf1416da4708d20af80543bfe1e9f05ff85b5c19ce901577c2be4143cda171105889491ca0e60a4ec80ac78b4157de015f47285c441622d76974e4a97252592168f0f01a7725df0a6076c7f2c337c3ffe17114fb475f9617c61de5047fb1f934fcb92e5713c71f9612320b7f5df27ef962baab0e4ddf2f23953bca86e50496bcf942baa1d7f58727cf962bee165f41f282f1c3e1e0b8f77c2b1b9307cb1d7f043385dfc123e9f84cef2c29742efe0cb90422b7b9417d217e9046a82754810ae9e5056e8229c3bde095f6bc2824b5df09e9e58400829743afe81e50e8c82c643d8e09e70f3b87ae4e1d23098c0f2c219dfe92091f4bc277b972dca0a6705fb8257c3fbedce5049685d5419aae130cb72c57dc2cbe091f4dd271b9775ca86e5ab3ca62942d1dbae5840085b24125ae2e50440832043c52092905e3b6395c4f192e58f36a6693c5cb1d7f0afb8247c2cbebf84fe72e6994171dbce58496a0713b9cb16c90449857b43bda1e5705fb8257c3dfec8e50fef824b43f3a524532d4b6fe4171ed8e58f3682c453349e8e5ed2285c45b931c8e58b88b5e9311cb17110ef2a169361cb0c010b2e82e142f0a1f850422bcd942a320899064c82a643b8e0be70abb8203c2b6e1fb705dbab70576ca08f70496bdb1413ca8a30ddb2c5fd43e221fb904f2b8115744a1e2d057b7cd962cae091f0afb8597c18021ec90bbfad9942f020c910ac8876443d520cc7047385f1c144e08277732b8595a1021f11048c85b1d12ca5de36d02828b42f620adb1ca889a5b12cb177f05f1a8c9415060a2d26d5785962efe09a70496a4b25ed8ada050bc4879b50e49ee658a9a85795a1020ae749648269b6ccbe26506538599c2ece0bc7061387f1d34cae9c90af2ba99334cb177f5ee27a9962efe1ea774e4824b5658a751d2fbd82c45e0f1e265e13282e853e89c265ee4c82f8d58ca15e50ef2ac4943c5a1e8ed632c597419268865061e82c8c11ae0c4f4c32858fc125ada055192879b5be4a3116cc32eb0943cdada050f16832fb10cb1e5f0bbfafe9412ae178f5f52a41e5314a1e6d0496b68137f4b177f6bd2a9e942fce0997040b97ded05a2092d596275e962efe17f5483ca46e34f4b1d8f0bbfafa95b0f21e6d0496ad293374b084579d27ae97158a09a70f538265d6209f3a584338295c2fbe092d6582874fb474b0a7104638779c3e2e16970ff38565c108a092d29c5bc115158a0c0d3e0fb2c15208a6fc30b329b87b0b4b17f50b2b85dfc16fe91b8ccd2c7b241972bea5053882aa4118e1de70f8b8555db9320be3230fa8c943a8afb24df52c547d3d49dea5ed02be4133d4b177f6e4c82f8d20f2f2a50efea5a94125a98a4cb52c75fd314a81c5048f857dc10ce177f0b2fb6fe412da0b7f4fc287e152991f2a58bbfa6294125a81c57652827b417ee095f2922a10e5b7f2096d063f7b296123e15f70b2f8751416fed4a4da52f68159a91d4a58bbfa332410ce177f4fc285e143f0ac0a54c18b6813314b177f041fa2ee43d4e1fdf040f8567c3a8ae2c90bc287e15b0f1c0a58bbfa41e5664a083f6c3c77c976e4a0ad70b5b8313d584a163f04b6ba7436e4b1ec90bbfbec95d64a1ea9350ba1c9612daf2b0fd92c7b242efe16a9582287f9bd64b1d8f0bbfa41e5664a6e0d6c3c6cc962efe81c504b682dfd2991a3258bc4ac494197208450ab28547c2d9281c50b2fb2264a08e4e571df4875b42a661dfd0eb5827cc10d60a9b315d87ccc2a5217331d7c82ac5124b77af25439bd4b624bfa250b2f8547d744a1e6d0ec7857943bee35ed73128269c2c7e1597041f8767dae0a1d450bc287e15b449e6258b2b8319c2efe1e5f79827e8962a3e81c4dd12c77ddd049da258600859743cbe9225044c8326415320bb776e087edb244b16570bbfbb094134e163f041fb63a5b88a15e56c3c7b097484aac258b2e8324c164608e70f88b72642bca0a83188b69097f04a5de31af6b7263f04b177f05f18d7b418ce9078f412c219c2d9287c504228797d6f8ab5050fe485b9c2acabe210bb9823cc146615330ad5859ac1136086b0bf58efa4a6ddb7c58bbf82a9c192e16970aaf8337d1ef187c58bbfbcf14196a0aa7064b85a5c2abe0cdf533c8323be78b177f76e2b681414e20cc7054b8235c2fce09975ee2c7c45b9320be3483c7b7163cbea1c50633820042d92177f70e2a271414e216710f388255c11ae16e74e2485e942bcaa099618c85b5b138b890505bf85dfc2cae08ff613c787162fcebdf8d0e2c269c132ec804c0e2c5fd5ed89fec58ff485754158e1e3704eb830dc3e6e15d777c27db17a58a82454562a6b15658a1dd70647826dc2fce0bc70f87b4013358b151904e3855dc2eeee0c4c562c597c2beeaf78d962c32e58589d2c585fb8257ca48ad0450f9b70b163a8a8245048f820042efed0c5044083204192208c706538599c2ecee9c96dfcb89e42bca1dfd0bc287e14184e1fc73a8e97dede18a0ba161a27c3162efe61b9583c743162bee165f7062f6fe5c4f217fd060187b55b40a67b90b7367d17f88a17f50496a6d15868a151904e38579c2aee17770ffb8243c2b6eda05058885db42bad9b4585f282c9c2e2e09770bf782c7c153e088f6d0282c442eda0a36e1a2c763c1622a94576a282b7c13fec144f6a2e9514196a0ca7054b82ddc17de1d5f0f1b85db55ff1a545e0a2827b42cce09570bfb8747c2abef645045b6a51619220cc70ae385c9c154e1e670fb385b1c2edada04e0a2ed915348a0a7104638779c3e2e16970aab8335c3dcef6458bb6adfe36c8b0a230bb38235c3c1e0c9f066f87bfc2d6e176d6bfc769162dfef5c8cd22e0915648a0bf704af85bfca48adbf8d922c247c10ce1f7f0bbf857dc14ae9c78c122c5db42e6dfc45ba458763db88b177f0f888b2f4741a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xec95a30fbfb1579ca15f70558aa25414ce1e570aab8257c3dfe1fdf160887cdd34ca086b7fc282e3b512b08670b648224d062adc9905d0bdc557e2a17e50ff2877bc9c160c36df8afa0943cdad8e90fb687c442c6e6f5f366f7dc562d921edf0f6b87adc3c7e1e9f0b6b87ffdbd4addb14d32875b43bfa2c87052793234c576096b1d5c854cc13e60a9b4492854a3062b0be36c8abb454192e1def5c8a7b4570a2a0b17064f830dc103e9a650f879161c2aca0a330ea5947030a2b0a57519285cdb722ba3250b1b7645614e208c70f8b8555d464a1ee6c48ac5e25242a0a7104638779c3e2e16970aab82b5df7ca9e150f1682e5b3c2bef85650a87b5c3bcaba15430a8565d8c2a0cb975d2879b54749) (ReplayFast.packedGroup 0 0xa8f877dc18ce1e5f0fbfa2455d92a08450aeabef9579ca15570f7fbf3943fbd))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 102 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 102 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 102 ||| pos 107)) (b32 : f 32 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b102 : f 102 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 86, 97, 106, 113, 124, 128, 145, 193, 204, 214] := by
    by_contra hno
    have : (neg 32 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 102 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 204 ||| 2 ^ 214).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h86, h97, h106, h113, h124, h128, h145, h193, h204, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b43 b48 b53 b56 b62 b64 b72 b96 b102 b107
