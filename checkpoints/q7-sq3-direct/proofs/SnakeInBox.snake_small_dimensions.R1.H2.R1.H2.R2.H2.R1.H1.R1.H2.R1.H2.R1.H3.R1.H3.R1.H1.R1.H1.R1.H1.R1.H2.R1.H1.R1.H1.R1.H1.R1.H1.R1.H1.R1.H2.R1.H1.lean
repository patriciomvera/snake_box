import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (.fork (leaf 118482109704489460334379140) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 25840603750407) (leaf 43433863667727)) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367))) (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))))) (.fork (.fork (.fork (leaf 9346855575561) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 1220629))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 99516339626117) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507017))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))))) (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121508719730843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (leaf 17044242358287))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))))) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 55528894308389)) (.fork (leaf 29140078338053) (.fork (leaf 55528894275589) (leaf 88255274414891845003001860)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 127005338427527)) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238))) (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743823) (leaf 61027123585067)))) (.fork (.fork (leaf 61026049810447) (leaf 61026049777679)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 93089501971846011145191444)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)) (.fork (leaf 134702859460787) (.fork (leaf 99517816152213) (leaf 103915996881045))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 105015642841255))) (.fork (.fork (leaf 100617327796375) (leaf 135802505322663)) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719529) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))))) (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (.fork (leaf 125907571875973) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 127007083520135)) (.fork (leaf 127007486173319) (.fork (leaf 1646665) (leaf 57729259987013)))))) (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 57729259986953)) (.fork (leaf 57729259970569) (.fork (leaf 57730333810761) (leaf 57730333745161)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 59928551710789) (.fork (leaf 51132727140421) (leaf 59929625468997))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 61028197523471) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 114912858267791) (leaf 131406606508239)) (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))))) (.fork (.fork (.fork (.fork (leaf 123709085573321) (leaf 123709085573265)) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (.fork (leaf 1744981) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 1761367)))) (.fork (.fork (leaf 65426781003847) (leaf 47834326425623)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (leaf 142057860602721072089546950))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426767385)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397276985583665217688)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218653) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 69825364353055)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 123710025179345)) (.fork (leaf 141302345490649) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15772475619))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 16309379299) (leaf 15772442787))) (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66528037642313))) (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227)))) (.fork (.fork (leaf 61030211084387) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773255855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 70926084202605)) (.fork (leaf 70926084186217) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (leaf 140204310192311))) (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393785))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))))) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))) (.fork (.fork (leaf 16846315739) (leaf 16846250203)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4292895) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (leaf 4276521)) (.fork (leaf 4210987) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4211015) (leaf 4260167)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (leaf 4227445))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4473225)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4424085)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399)))) (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (leaf 4489643))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (leaf 4440509))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4522431) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4407759) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473305) (leaf 4424157)))) (.fork (.fork (leaf 4489693) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4473337) (leaf 4522489))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (leaf 1335435))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14362001419) (.fork (leaf 1794059) (leaf 1794187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (leaf 1925131))) (.fork (.fork (leaf 1138795) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 14362001427)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 942099) (leaf 1990675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 16643981331)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 112160387203096)) (.fork (leaf 117657945423896) (.fork (leaf 123155503644696) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11677319203)))))) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (leaf 1925283))) (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670)))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 117659824472116)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 112162400469046))) (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))))) (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 942147) (leaf 1990723))) (.fork (.fork (leaf 1597555) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 117661435084876) (leaf 14698512460))))) (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff28fe212d80ea4076c03ca83cf90f4207a5a265091747ff947c908ba049303a703b5c1dee877d077fd132848ba32fd1ffe5166452783ab80eb00ee7079703e581f2e07d103e923e9c0fa807d607d70247c09220664066702b78973407d8468b813e4a32c8bfe0301018002fca852606d7236bd0db4868d068f01a4c1a5e0d3e0366836980dc606d1036b01b940d2451ac42a901550155e04b4025a842c92aa60f0e4381a1c151c1ccb4908fc81bc01bce0dee07cfa387c0e82073a03a4145c26b2c10011ffe0b1f0888145a4a33084b02211b0b8908b8851d051f0325818de519b42d7062fc7cfd335d13ec4a1e30830f0e45b34e4e8293022bc163e518e443783c3909680b669871516b42a901550155e04b408592554c1e1c87034382a38390de00de706f70387c0e82073a03a4016b021344b4907cfa62a50d8086c3434681a440d1806a12345a1474147c0f7f43db33fa9e0cd45a49f3cff56169c4c7245ab4e4e85cfb44e4a2bc85e3060b81f801fee04faa0cd515c43cf5131a8aca1e640f4d44c2a2aa8eee03bf01e023b643ffca2860fee03fc01fe40ec20fa603ef03ef809f44fd1430202b7897340b1f0c211043513ed2e56a27e513a2899218a27a9c3adc1d9c0ecf027d02c7e894c1f8e89943ffc10fe074d03a881d810ec60766027d5128827d512e827d01e8a799c3ffc1d7e0ef607f321fd6894538e28515447d1d7c077a03ce81f741fce07f4058f92e647e7c10019f540b9e465fb42890bb4062903150315818ae0ccf03b283bf81f5e07e4033112e680ffc8d17286a81e3509680b66052713745163e4a1e2713a2ff813ec0f6660b6337dd9c6c843006efa37990decbc4103780379c1bdc07c846ff01d041d1c0e76029d019799ab807bd428e02978a1be19b84b62a257c0d48b33e468f0118c0d72048944730a1f8200234bd0d30868d068f01a300d7006b6050f30824ca3c1498a192858c2866a2d5810de04b0285a0fd683f8216b88a3ecf6d9ba50b1f0437812c08538d0bc485921c151bce073a02d604268a1684b490fe150b503f8216b88a1405ce45b702af8cb342d58a15e8699685681a400d84f0d608b8844831bf0d2f434c21a650d1a0d1e034801a300d8806d006c781b0a6cec1001a138881703b113f45163f00a6173c8cbf683c217600c1a0c1f03be01f540fc205d102ea142001e2e84b4056f12e680ff88d1705b3029389b0c8b1f283ca27d881b8c2c92578010c2231c2b7897340b1f0258021bca0f2c2c988c74f4e9b0f5069477301f300f9a4f560787a12d0973407d95e270345c16cc0b1f0c2193e847abd40a8a09c505a27e8a5f951b5c86d8436d21a340d200693069781a940d240b1f80710ab603c433f6d0968060303f2af1381a2e0b6626e8b0bcc163f38e608008b9e424113d59156c0ab702ae015789fb68bfe030181f951a2e0526281f021be81cc2d3815cc0b5607dbb374a50f42c7c096005754360a1b091a3c0690036701a6408b8ba9a0c7ca2cdc0b5c4dd28a070400448ba103408bc08be023001dd898044fd143c0a2ff82fca860403010345c1b5c8daf436c21a341a3c06900293034f81b1c06cd06d3036f81b2c06d1036b01b141bae171b27fa340049ea0858c043789c6599b8cdd29c890cbf45a7016b86d06877942b8815c8165c85a1459fa166119ec067020f507695dff012d09ea0cdd142c61145013ec076e668a40dd85cfa1981851e4fdf453f819b90c74065c428a819402dec1366173ec28167ba2267e14553f649f581f961a2e0b1f27e981e2109680a4e75f7086f244107daa7e5a11740e9a076c058f8ffc03bc53e989f90877d9f4b0fff27e281d827d4d3f051d7c077a058fc70f82002245d9f48845e045f012481dcc0776077f93ed898041e06195c0d1727d922d3a7b0c2c7c9f5c848202d63d4f83b4a12d271dc343c8c9f2e6a081d3e9a1ffe07e8458f4f55856f4bb1827d02c7c7ffc4f3d9ad109f621eea4539ba0c1001122e8cbf45a713dd51d5c077207d381244199c4b9a03ec213e8163e05ae05b303e7d1e1c9c320eb2012c010de17ea436021b090d86868d034801a440d1806d0036a81b900d3206a12211b35950a98051d0c5a08e1440f413e67b5c10051bcc073a1e0ca10492134099e84f1109a5ddd90b2a5cd13d9d0ec40b1f7def0400448bb3d849eb884412768bc0082002245d08bc08be252cbbfea7a6b3d58163e05ae05b3107d03c5412c274143ffc1def01ba1fec04fa211c416d86570345e77c427d83d8d3d112e368dd743480347c0db017e5058f84441f9bc2c7c97324dd545af01fc9970816c58d6b0a8e02a501530153c171b4cd38375d0d200d1f058fc69d87ff81d4c0eda0f2f03cf03cfd0f460f4e278e33c8497fc85262782a2d3816cc05ae03c1b37803ce428dc152e4bfe6782a2d9a77cd3c489e2807a8468793c598ca63cda0f0685259e0b0d1702934f0385a713c2897fc8b6603c1a12c010de0b1f96150a9702a612ff916cc465c0f074f03468bcbfea5ff232b809f40b1f0c2181e4113ec4d864256012d09d041e0e9de0887f03a701d480eb00eb703b202c7e71bd3a349b28ceda2764a1dc80f2a0f9607d38f15c13ec0f56458f930e09dba0f0e5f8b8ffe480c68bfe9d8d04b00bf105f966ba41001122e8816040b811040ec43c57276703a79163e44236246bffe9f8b8ffe4163e4ec645ff3ffea74713ac49d6b3af633664ec046f3839b81d1c195822990700038601ce9f8b42e79163e4eb942ec4e559d7d8610c13ec4e560f09076944fb0fc5c163f05b208008917425802c7c10de4ea3420681178117c077c252cb33717ff88de78a210b9e465fb3a590bb0060d060f817440ba809f603d8b2b8d338a85459beb040045cf33a09156e055c02ae815780bacea827aa12ed609580aaf025a042c976a28e0e46f3837b80e74074203a44e80858f92e6635741001215ecdd9484d1213408604ddb032f219006c8c4d5c273812ed49cce8817058fcb07848ba32fd0a52052a078723e7d1efecb1525864d95a5da939841e2e07880d0d9343c3c252c3008008b9e658a82c7c9cb28ab702ae3a96a5a310b299c9f2e667e2f05b20ec80f17425a137457e2e09f682214ddc1fbd0f0e4527012d0943c30ea1fafa5f951b5c868d06af452682002245d08ba045e045f01d380ef84a59628a4cdc83a71377dfeac27da0b641d9097321d76173c8cbf42ed018a818ac0ccf03b283b381dfc07802703228dc152e4e2226f4128787faa87f066f082d583c6c2ff8197c90af03a0a42c80de04dd1650f0377c13ec404d47b33011c9bee886f05ab066e11a5e8698434ca1a341a3c0690034601b101b1e06c226ce8fd6a6f522ff80a4c10af065f242c80e82cdd1650f01bc013ec404d46ef83d999bea078d50c7c0dc8258021bc16ac19b85e3821a650d1a0690034601a8c0d4130029bce8556085790b29feab37840f1a8b5603f82149a28fc293a6cc52944bf2c1da5149c4a1e61c10b1e9acd42e70cb6ba3387072dc011bdc0748757d4b9a078f22c7e357c155a17042e79197ecc214657136510bb40bb6031503158199e0765077f02b78163e4db303c6b36d49a1e3741632b905b11bce30fd039301ca41d1c3fd545ff4d23830212b39feac12c010de429c426a1343c0b580f665feab35911a5e8698434ca1a341a3c0690034601b100da00d8f036113674943c1fc29b348566056fc06f82003365c2d0d287987ec23b82e3815d611def0d29b184d88455b01d680eea079907cb03efe602c12d80f2a07981d1d4bb5827ccd8683d14cdfa66b936051d6c077603f0cbe08200a2e7d9ab484ba04bb01d441dae07a226bba16325f3535cd78a08bfe02d63fd583c1a2c7c3086079065fda10c078a08bfe26b421a18153d2e628d08bb392d8b05a99abd05a985cd045c445ba4294111c0448022611149dcc8f192345c2e7d78bc198215bc0b1f268292bfc0800891766a1a1178117c4b3f03b4b195c61c03fd545ff018109a1e37416094a379c0e4c072907474d23a69ba10c09a703fd5669e10ff909d530420904465718b2a610e0c349540bf2c13509a1e4d311feab0fe18caec59617fc17e5436c21a400d4a0dd70b8d934596e828de7039301ca41d1c40dc43302863d08720ddf4378a1bd9788206f00379037b81c3e074103874d0ea66f2486e12ac2af89a20057c1d0340de830f396c82754b79873b01979197cbc2902ad21a000a86866e433b2b5785cf232fd0c1a0c1f03b101df00ba205d42672133ac1e2ec30e266fb0b2495e019096571a1530773242e65e3821a810d1a0690035181a6486fd337d99c2a18f5e2092bc01f1c853a338b0430043783c5d99be84ea81b94c100f630f1703b4ca4f85ab03f780ef204b025ccc2ca848ba32fd0a500529029503ab80ee40f2e07cb83e9c123e06642618022bc163e4c38263aa100199520f0e4258016b07faacc71430105f950a3a0a3e06d721b691efe87b6434681a4c1a5e06cd06d301b8c0d244423422e231bc3174081e4226121507ab42e7d0cc0c65707cfac3a87faa8bfe0bf2a863d6e828dae46d7a1b691bbe86f65e208379c0d1a0d1e034981bc01bdc0f7f474701a500d9a0da6035c81a481bfc0e1f03a0839d8197c865e462f819009902851c1e2f07b682002287d143c88e6023c82638781a881e426ca118c317405622223370017e38b5266345147c7cfcff552fca8dae436d21a340d260d2f069f01a49eb5d31501e1c84b002d60ff5517fc17e546d721b690d1a06930697834f80d243d6b428e828f81efe87b6634abcf6a1838eced755e09165875023980f6c846324960ff551efe8bfe0bf2a14701b5c8daf4346834780d6a06b90280a27fd0a1c8c5f025e02638197ca71509b104302225044410d248693187501b682fcaff567fc28430261610b7c7cfce8cd087c3c4113e623c391efe86400258023bc0a3a05a978694bff260ea3e5897341f62981e07e507a781da00f0207e603fe01ff809f43a3a058f8610c0f6884d4972b0b9e66062176a5cd42e79981285d897354bfd260113010973484fa8c950400440bcb9a8200210365cd4edd448741e6497341ea2156c4b9a0fcd0b9e65f8217600bb207a203f083fd897e44b9a0ff90cae25d94bb0a5f621d981dfe07a597374be5425b01d441dae0799058f92e6479b52f79156c0eb603bb01e60163e4b991f6d4bd21c1122ff897b04bd542c6453382002103897343d3e74ae4237026a4b9ca5e78165083feffa20802848c424b0d29564f08bfe201f92ecc975c418464f08dc0070984977186e0379c122c848a5b6e21c4c0e32283242c481628085c2dab764b040042074a1d8236cbaf82c83951a5cd4a1d826a4b05a00c09168246214d014de049d048b237f91bfe8700438121bc00de40de706f701d140e7c0e6e03a20c9f590752e6a5c641f8e11d42b7a412413ea006c5c6d70d4bb2384c14b8c42930f1390f02076803ff01ff009f40b1f94534b7903c081da00ffc07fc027d02c7c801a1fb20d4686a546a721a340d2006930360036f81a3e06d803769b2187ff92c150958055902a90155096ca0fee03fc01d801dee04fa058f92d981e2cc67c46f383798431f061210df2886096a04b408592259c096415530381a1c110e0a8e0e5c8c01bc00de40de706f7037dc0e820720071b81ce883088748084d010c084b6495104ff12d1a5a4416ba16ec13e8163f2cfa08008917422f022f80ef80efe03b4a16b252cd2c9d169c05ae259c03a781e2f2c4e960e42ca6597100351f1c8fde447781474090c994f78c90b9e465fa18a40c540c5603e421475e19442bd85ba065e462f8190084104b15258ba2e79197ecb07258a22ebc0ba80666225abef7874f03c5e58a416b1ff4d2c440f1a42567e7d0b9e465fb2c3096148c5684db051d051f07b59ed28f1c13180f4620eca310b315108af2513a345c95fc84fa058f900a5fff42e79197ecadd460f01df009f40b1f257112bb41e2e8b6620f8210c0896e8a9e0b62a5d34c84c21bc09604ae52573a16b885843f7a95c68b378585054c23469909a2818fde85a712b7d09050c3a1e2ec65761d10b9e465fb29c50c52062a062b0315c1dfc05d5027d02c7c959a8b4e02d601e358caec3f6954884820437812c095503c321e382ff550d1a0bfe06ab01ae00da04ab803e432af08a061fc211de05a15396a15a44cb413300a7c498e6559a1945e17c19790e828743437801bd41c6c0e3f03888ef1509b2850509fd051d051f01f2190a81ef60cc0878d45b30dd058cae3ee260f8216501bce0bfe10c7a39b81d1c497724f08377d0de2865e465f21f210de006f206ff0387c0dfa074024bc119f10a824a834337214700c741ef60cc0854102a0019b90cacc010031d01338091287bd426ca118c1fac84bc055f014090b30b6531adf0400448bb294908bc08be045f8203c94ac4a5903b4aeff87faa8bfe0bf2b25dc93c20daf432f21dc11a3c064006ab81ae433529cb6090427194c60c6cf85a7016b00ed2c65761c104f9949f43ce4233372e858f9003494524a4845a710f798caec3d29478911043462347d0d24868d034801a4c1b7c0dd7036d05c6e35b528d1153c16c54352a1a401a3e06d80bf2c676a51922d9a518d28c084acff560b5c078a612b10b3c7e6e1d6a0eb23b298437812c2132c3ffc0ec00ef7027d02c7c80dc1fa2895217e521244689859bc51f820022e791ffe04b604b7025bc097004b903a801d481dac076c03cb01e600f3a0f3e43d001e840f4807a5020281020174e0f4f468b922d517fc0526027c9243c115e0b1f24f0212b00a8c0a97025805b150f0486a3435221a9916cc068d068f01a441b1c06b2035c81b1893cc0f1f5fec87a490af924a692ee065e4320028780f26853e92ff494b078fb25cc938817d24218021bc8308878246f382d9892ee384c0382832f90cbcafc7048b2eabc09148c5f03200118c0f2288e6249601409906c1e4e0a9849af24de81e090a3a0793429f498e833022d986e82c977065f2379c1d1c467c429f015040f26866e428e018e83c8c1540934a8b661ba0b25dc0b28065e46f3839b81d1d25e20918866043c121474147c079343c8a133014ce4829429a814d01bce0705038981c641d1c092e426e819b9094209e7433cc6988200a156972588e4f4394a1bc01bce0ddf071b038fc8308c829027f01074781ce2b616cc49771e2081979431e0c9e1b9b36e8993ebfe883a0a1bc01bbe218f7af50552025a042c90964489503c121c0d0e088705470721bc00de40de706f701d040e400e37039d106110e9005ac24a881e4d0a3a483142d703cdd11de0486469f21a810d1a06900ddf22208200b20a4099804fe0517a2158b9cc13a8924e852e0547925090968489503c1216b246945f4909188430043781e0916cc37415c260dc005f8e3bb346f3824590914c92c025481c9811cc092e61fb2235c5efcb9920802b6e8423f1ff483cd22af9d03522e491c8c8d942181225410de078245b30e1306e82b70017e38245909148de71d57923e10f228d5e428e01a340f26b6ec466f289984fb03c7d163e48db0be922b9c10de0572247b923910a8a48f846af21ac10d1a0693035881b106dd886c91b57815f0740c1e6a91301e6a122e8fff0299014c414bc220d4f49012550d1a044e0697834dc0d9a0da60371822d911ac0c6f022498b5a45c92304441a868d06af0138d09c8888f0311151282a4922e4b62d234d1a5e86984346834784434dbb29186245e122ec8c94aa5014c8441a9e920346812551a5e4296122ec8b92460888350d1a0d2f022e24294c99c3438338c8d5e46afa1a341a3c06ea035e468a8351a7a490d1a0d5e338d04f92440a2a380a94054c054f05c6d334e06ea46eb21bb50d1a0d1e0349834f81abc06b206a701498163e489c44fb03c7d09c8862113bf489342181225410df225e185e13920f048b666f9b04b404378782848bb223909680782644308b7845bb221c0f048b66232b83cdd169f1832122e85ac024322439094646620b58ee8e906a0526058f92139169c0b6602d701e091e6ec8754437812c2426421bc115e04b002c2921a41e3ec86c4547921ad1034e48d185c3704905704ea242c120a00f22c85403c9a23bc090c8d3e435021a340d200696035c01a6433900452116f051d051f01e4d0f22c2884266014f872d0109a4ba1c27fa419c845839d450484fb11fa11e3e85440299079e06e08eaea122e8782641da27d88fd08f1f42a2014c40a641e788e454657079ba2d3c6f9a84308c192f1f4e5b04b403c1221bc0b5918320cbc8cbe5c00819006c8c391d1e6f3b2308529e3c82664281823402978121cbabb13ff040045cf23ffc195c0d0f030191f89096c096e04b7812e00972075003a903b580ed8079503cb01e600f3a0f3e43d001e840f4807a523f9a12b00aa40aaf025a042c90f0487044383213e8163e086f0290816b40de406f51d4e81c600e283b9c434691c000dd4463c0f2747ee03c1214840b5a04fa8ca304fa058f82d5c8c128a8f2365a27d81e3ea20646170dc103cf278f2173c8cbf63ec218a40c54066803b283bf809f40b1f8db147d5427d02c7e36551f188f9247cc23e823afa3e6c3ffc8f6e0760027d479287ff81f448f6e1f4a1ffe077a23db8ef78241014840b5a47c1025847bf82a6813e48f7646cf058f91485f7743ab80ee43d68458fbe24a3d3a2abc09680e9e03b481e381d3e0f0e03c601e0c0ed40f0f027d02c7c8ca8c718467d048c433031df1149e052c029683abc0eb20ee603ba03cbc0f9a0f0f63ca22d3816bc07d0427d02c7e38f51e4513de0b578bc90b57027d02c7c2324421455a623d5d146e051e051f818640f808f6e42660279d0e30871943790379c0de2218f206304f923b883a780ed2078e074f83c380f18076a209122d3a2f251dac8ed2845d03a683b9c163f0f4a10fe074e85db472122f511d910eec0f978e4b474043b903cb80fa80b1f23ae8c6e5feac2d380b600b5e07cfa759038641a610e1ca313934c60a37051f818641efe87b663a091d2913ec37501ead457146f381c4c0e32375007ab214f8099846b3232105588e470400448bb1c9508bc08be023001df4163e0b571feaa2d780ef2c6e045cf227d80edc9a801ff5264481b7c8dbf4346834780da006ce1b37848b0ef9c2c7c16ae96ee71c115c63d2412560ecc0eff07d742398d308759038642b4c4eeaa7798627d1c391d7c077a03ce81f741fce07f403fb2180c7fe03f3e8d5a45212372b1b91095805520859212d00e088706437901bd40e300714030191bcd1dac07a403c1214840b5a086f110221330137c04dd212d3c1485cf31bb50bb40efe03c6a148634dd1bad8d901e228dd0bef742d68f1785ab91b400ed2fe221e9f1b1e8d9446e043d20180e365c2e79197e86032365a17680c52062a077f0c6e80cb086e646e7a77110d1a0690021b40199e16a1001122e845e045f3d4f85abc62585cf217660d4416b5d2ac1e040fca076803ff01ff0801a46b54b62a1a8d0d4a8d4e434681a400d260dbe036c01bb42fcaeca68d08c21d75d10a6711bea15697bce863e0960086f85390d0f0547015280a980a9e03c081f940ed007fe03fe03d3c334e171b46eba1a401a3e386a4888426098df21b992670ff6e0c321e3c0f2b862685cfa1d050e8686f0037a81ce00e2242e9136f0dbe5d9ebc5c88e742e6a11a0a9f87ff84648163e07b0429346789f888444084c88dae436c21a340d200d2f7cc30705039483a38842ef0728cea8b4e7f113f2e70e7466b42ac8eaf91d1c8de706f3119601ffe0f1650c7c20487ff91991155e4658078b3085d72d21c1613ec0fff232d81fb9169e1d640e19075a9d94c21bde8c43ffc8cae0f16425846559ba0b0b52183c21be129c2c7e10a42c78096108f28c668aaf8c93040045cf22adc0aba1a458be11a4575f745ea020022e798c8084b02313a25b812de04b843a1462e420022e79096d18b6197ea2205ec00313d8c6a066a4aaa219d865fa1985117518c5163ed6de8c4a876c1e648778858fbeee84b7025bc097004b903cc118243c14eff0239cff1a08008b9e465fa3ffc8bbc86790330917d9096c096e04b7812e009720750076b01e600f3a0f3e43d082c7c6e080f1f630581e0910de3ba30f3504822304014950e4428dc0a3c0a3f03c9a1e450a7c45fe10c78e389408a86260cc08ddf46f321bc01bce0e4f074704034f89c1001173cc5ef455b81574163e37010fb50fff22f581d801def17928bd28b1f7ffd0b1f21098fc448bc2bb641ddf0b1f21098fc442d8a11102167c264a2eb21d8c0efa07a103f0115dd163e3f118aab45d3458f915322a741001173c8cbf47ff916440cd486ea46eb2375d0dd886ed4346834780d2006910349834bc1b7c06de068f81b181a9c459a425b025b812de04b8025c81d401dac079803ce83cf9175c0b1f0b628313d189c8c2f0f1e22bdc3cf20c3e478fa227872ccc423021801e090a4a218950e4281140a3c0a3f03c9ae3883c8c245d8b2a8492058f91554627c2c7c8aeebffe088825408617014c88b16c58843bd01e762bbc3ffc1dee0f3e8aef040045cf3160912dc04b8058fa20682002245d8aee845e045f012487faabf9b03b4a2d788ae01de6163e3ffe1d918313d842624747b4d3ae68a930cbf458f8fff88a98454e21098fc448aaa44460627a36f91b7e86e04346834780d2006ea03670373c0cd4c55a15c49dbd82002245d08bc046003189df3865fa30b80c2a066a52a0210c04eea44420800a2d2173d0cbf436025c1036142e7d1bcc0700038801c840e7416d8629daff6908fc099e02fc8467d27101222173e8de6038801ce82db0bfda42f2a267881a410057a84bfd706f381c001c3c0710039d0f0b07676891644db2ff6a102c245d197e8528052b067543e74fff90c061da2080089176281a103408ba045e045f012481dcc077c077f114411bce0e8e2169c50f86f310c1c0ed285ac1feaa630538cc1cd51cdc86f006f381ce00e8a0742700343cd46f381ca41cdc0e8e222221d050de00ddf22303139d0e9a0ee7077701df80f0017e546d721b610db4868d034801a4c1a5e06a5034901de109f5000a89c88a4f0757c45da1839132d1d5c0f9607d381f581e1c97e546d721b690d1a0693069781b000d2411f9027d012c0116e840043e7266790b580abe02140575a24d112800c0044bf43c6a13e810de04b007eb2170c157c3d1d0b990b9e465fa13e889688c1e078ba21bc096007e9455f39f7a18742b9a25901e221ef41001173c886f02581097d156e055c02ae81579d4bc36b90db086da434681a400d260d2f035281a4a1a1c1001122e8817022081d880ecb10a20800891744f7827d80c0406002245a205c0882076203b283a7922f497e548c20d2f85cf232fd88ee85da066781e351ecc886f0258066e11a5e86984346834780d1806c406c7816140af83ea180ad040045cf311bd156e055c02ae815781f7f0bea88d80784478b9a1b85cf232fd10de04b0223121834183e07b15e2e106acce2d003430841eba7ffc445b452781f301f5f0f7687ac04f905cf311590bb50c5208008b9e6225a2adc0ab8055d02af03e581f7e05d62183c2faa224bfd58437c329a223b0c1c85a50c1e200c36b948ee1b6287ae040045cf310c9156e055c02ae815780eb40f9603e603efc0fc405d6216990c1c0f1084fa85f30400448bb108908820eaf03b101d947ffcc2d3218385f951d3c8dae4346834bc09f445ea88168a4f07d381f5885a643070787216b07faa8bfe0bf2a19791b5c86da432881a340d260f7f4697834f80d24051d08fcc2e2a1fa22ff821348e7646f701bd8862a43dd21838ff55861c04fa02d643de85cf232fd09f443f8430681839906c16b0231e1e120918c235125d0b9e465fa19810cbc8cbe43270317c87be8c56062b83ebc85a643070337213e80f1a863a0437812c00b58429b0f7b43dd87b1400d0f1307d51c59a13e813ec18431eaf43d00cc1074d077383bb80efc0780027d100343bc419b90cec5cea86de1b6a1bcc0700039d01d0809f2040045cf22e7d86848bfe032f232f9193e0651062f8179518ee43b0455b815781ddc07cc03e0a3dbd0a38430703c4221bc0960dc9e173c8cbf61d0a315818ae066803b281e001f5e07bd618381e3510de04b002d6429b848ba32fd86fe866903b101df80faa066307c723ddd0a384307078ba21bc096005ac02340243978e08d3f435021a341a3c069003460365c0d9c0da7034c8f1900b240b2f422e224dd389c10050918c36d4230811880e9a0ee703b8a3b7d781a17e5428e01da90db485ac023401a4c6e56eea6122e8cbf4bf2a36b90db086d9436d21a340d2006910349834bc0d6a06cd035281b300d24059221a8a293c0a50052a07bfa1ed9860e051c0787211a0280d0d2508600ae702b910d2c23f30cbe0eaab72a865f113d21a210cbd431e40020f13121b2124917a9fff10c8d0860433a477701f3080c2086f0f1143342199a1e001f5e3fd56030c31283bf4311a198a21be193c21bc8652109a20c201979193e3af90c2287848527901847874100509188461048b076a8200a123186308461023103bb80efc07801e0681da90b58f04e860c43112186a3ebc7faac30702d6078d83ea8ff55860e05ac1e2f42f61feab0c1c216805ac1ff8a863e030c1001173c8ab702ae015740abc0f9603e603efc0fc405d6217c057683c4212c1d5041b010d1b052a149e0faf1fba0f9e875b83bb81f2c0fbf058f90045d7dc1d600ec80b1f2006875d82610ef104db4ea7dda8c1001096036405b9c890e827d012c1eb5d0b74859418287b14e8ce0e068705470721bc01bce0dee03a081ce80e90dd262e5a0ddf437b21bc01bdce1821b5c86da434681a4c0d24fcc20fd30a721b7c86e2434681a4c0d1806a3069b10df9e382f8907774068d0c84a1a8c0dd4054a1e3ba2c587c72147478e0868d034601a8c1aac0d67035c01b907b0c1909454710aa978f013f20800c29f43252ed4911de06a0538b2db450d20084f034c917a9e1a2287908ec66a61fad0996147c04681e382ef84121c917f4346834fd33b68d1e052f81ad8280c2e7d0cc08550029a864ca140c179518eef56a0a7c04cc2140a379c0e0a10b21cb4427f839d109e1e0cc19810e260719039483a3809ba3fe20ab5040145cfa1be40e200721026ca10740984087e42f2a1941e08c38391bdc07481ba28d9180fe087c8428ebbeaa12442559e2e0eca5764e08b75d8d845c8bf2a1b690d26069275993ab0080309e7444b0186446e445ea84a45f9684a417e502d63d1886d721b610db4868d034801a4c1a5e06a503493b159d86845c8547015280a98171b4cd38375d0dda869003498347c1a9c11ce762b384b08e73d97827c905bd163c3f5e0b203ae37a8b05436e6d0917465fa15100a78053d024aa19a9111e0c2e2112822d913ac04ee0273258f031341a611a6c8d1e03498357c0dc4365444eb862686d721b690d1a0693069781a4a0bac123109620966125d0b577ddd06a34352a35390d1a06900349836f80db006ed115cbb2982353c8985cfa19817786f176209cf032821ac18020ff2eaf91d1c8de783090fff04fb0b5245f8e37000245224594fc807ee45a7870c83ac81d6a0b8dbb298200a1231173c866060d223f9c0ba8059420d42345c83548bfe0302027d870982e4017e3906116e00048a448b2dbd87af40de704730118c1eee865e465f21c4c1c5c073407370f5090c800c5f03f4affa14fc00496049781274093c049c02092eecd61b805cc5437a108808fc042e029c816240cea0f8e5b902147009baada24274a1a400978069903700dbe93212868d02a52308854719099feab018587441ff163700d0f0301aef085cf232fd830c8629062b01fd00b28419a03ff2c6ea0074345c13ec384c17e3906116e00048a448b2379c08c627e4187e816141facbfe8455f101d4125e059857d2b6faa00683f3e0c1c27d9dd1505d11a2e3ef04bf2a36b90db086da434681a400d260d2f035281a482d8a111080034172430187ec9feaaffb013ece08a0c500ff620068fd7a0b3218a01dfe07e307fb0610c7b3c1001173c8fff2094a2adc0ab8055d02af01dd40fba07de47df81f880bac07ac60a42180c0fca8d1720a521a341b1c3aa04b62a1a950d2006d81d05bafc835185b15d50432fd826a8d1720308c3840ae886c04360a1b0947cc868d068f01a400c3a06ea036701b800cd49371227307e545ab832fd0ae886c0436128f990d1a0690030e81ba80dc0642a821ac1102090b04750ef40781430182d5dfeac1ed11ebe060318f1bfd585cf232fd2eb6411445d7818340c1c07fc430198498ceb21fd00ffcc10f801d0d1782113fec206e31ba87ff83fb80ff00ef70c2187b082002245d1ffe40dc422f022f8117e046003bd03bdd0ef80efe03b7303e06da4c06161c10cbf45ff018082fcac03f06d7236bd0db0b0e00346834780d2006cd06d3036f81b2c06d1036b01b141bae171b206ea2af8165c8598433804ee1cb65012a01e41001173c8cbf6035a2ff880be405c601f901358148860d030703078183e30e803d8a2af881661110205e21a340d464002434c21a651a3c069006c781b080b068575444718e0869781b001b1c10a502baa160d72e2056904471114848ba1a310d1c8d1f4346834780d200d8e06df01ac80d4a39710c84a1255151c522a122e8b9e465fb00350c52062a062b03d9961fa0abe2043a1a310d1c8d1f4346834780d200d2f036681b440d4a05964b62816e0728e90a742b881685094a2cfa2220407d42b3015d50d8086c2583f21a340d20095f78c14075086fa1a8d0d4c868d0348836380d8d01be1a5e86984346834780d880d8f02be3a0b87ff83fb80ff100361ffe4066203183fb80ff0b56e1fce07f408c78f5f9feaac595807eb18321350fe703fa061087afc1fa480ac8692434981b681fac5f960f5c8fd60bf2a36b90db0868d0348034bc0d4a437e1ebc87f007ef184285cf232fd183c2bde0da2b737036821b450d1a0d1e069781a9201c4c788630637186e93077943b7300d90acce53e222016c5762b0400448ba32fd1ffe045e045f01180091c049003bcac3806ce88adf32450400448ba205808800441022181d880eca17e546d721a341a5e0d8e022d215c874161d720d18ffba1bfc87024378037b80e70074503a237479fff900d8200a2158240c180dfeacffc12fca8dae436c21b690d1a06900349834bc0d4a069208883cca822e2ec4c45bcdb7c74741d880ecae0620e0a0e6e07473b93824621d090e88a30546f3837b81cdc070245c107895fba2e12c88841a942d8af98a1a2e3fd8641319126ea10b4f0f15048c438281ca40e680e6e1a55892e9e289f1282c80f221755c0de7039601ce9e24c4739f304dcbc4dbc227dfb042ab9b88c379971c0fbf67f0c86850557040351a2e0745474721d210de00de706f7037f81bcc0e0e058fbfc282002eec8103cbcb579390b9e465fafea90c52062a0667819a01dfc05d5033281ff90cb086e646e7a1ba10d1a0690034881a300d4606dd034c81b800d86d692080089175fcd21178117c08bf024983b5c0eec077c1b6921e0509f43f9b10c7876982583d4e865fafddc09f23f88479703e5c0fb0bf8e0787212c00a423e247ad1218f048b2c788755e3f150231b4b59f9eafc448884f97509043ee2058f8fdf47ef28ed7079701e89e27c1dd81f2e07e11c4f8fb6865fafdd50cd204fa7def04fa7ebf384b1fb522a782e3686ea4376a1a340d260d2f06a7394d865faf65d2d8a86a346a72dc400d1a069306df01bb517641878278410017e8284300433010d87e88081e43462347d0d24868d034801a4c1b7c0dd7036d0149476c807ce0a2e8911d2e36230e123a2fd147de01fb24b929782122e84930292beff9dd183bbc0f9c3f371ecf0deb070e6bf2e0b628ecc022e42a782e3686ea46eba1a340d200d1f069781b01f8cc1001173c86a3435221a951a9c868d068f01a400d2606c006df035fc0db006ed0577af7a032060c4e45f3810a056b415e17cca2bbe78ae863e7e0e245a0a3c0a3f07bfa40c43db41a311a3e8692523ca1a340d20069306df0375c0db4eca221340cbe432f2fbb575f28c7703268dc31d57c10017de4245e09188ddf4d13a50d10de004aa63bd0b9e465fa18340c1c077c4b6d08be045fb6d29be6a27d83d74343d1b841005173eb6f544fb8426875f2865e42ee017f409b4883f098d0b9e465fa18a40c540c570667819a01dfc07a603f2017540cca04fa1f5f228dc152e054c1e768f6f108603ecc167487fe821c0444110cc068c43472347d0d1a0d1e0348034bc1b1c0d57035c81b15f534fa5108600b1f021c0444110cc0436034621a391a3e9dc4029281a341a3c0690032d034bc1b1c0d57035c81a940d8a07fe4b6283f59089208b65f50015f0157ce82e08b0089f16d023d99132c092f04fb0b5246dd0048a43e422399396c100179da3e80454f05b1512be04ae0351a1a341a5e06c006df015e115de8c4f47eb215800b0011144214045a9f34a1a310d1c8d1f4346834780d200d2f0360036f80dbc06a5022e222dd0af08fd6448bae51c08900580024aa1895113c30fa7cc4869003610f0d47eb4100108b8bccb116f06990352bb1583732373d0d1af1da173c8cbf5f00228dc7c988629033403bf80f1a8526029181ff90f7a8d0f065baed89767a1b9a09f43e365f2402c783c4cf8dc6cf004b0058f0f8f5239c8d1f43480375c0f9c171b7c1b07ce1f1d2343df1ccf8e00a4cae4677f8f846163c1fa6173c8cbf5f15218340c1c077c078ba18957be204b006df24ce1ec34f8890ee40f0e42580f8900a4cf5a21aeebb3d7ae93e081f0c8f8791a1ef136789a852303c2aed6d76941e2609603e0b1f070f1c17b2e068d03460f83d76e83de644ad05260fd911ce5dfe01499e5d4f695239c97512e370400448ba1178117c07695b42012c07a9c9daa080089175eb2a16307bd284301efa222f8117e049303be03bf9b694f7c47bd4886f0f1b0b9e465fa18340c1c0f17427d0efac8e7421bddf6413e9ee8cf02c5cf440d8727c1001122ebdd604872121908ec0474040f21190092a86a3434681b98196c8cb74322a25b835121a4c0dd20cb65e5b0cb782002245d7b92845e045f0124c0ef80efe6d0f0cbf5ed70f68d0cd0078d42580f6f10a983c70434681a301facbc647b773d191fad04005e3822439090c868d1eb021a8c0d32bceb0348020790d84042a15df0b9e465fa18340c1c0669078ba18950960f1724b564ef22e36931778e13d89454b8153077d8bd697a31068c434921a340d2606c006df01b69633c32fd70963d8c4346834bc1b7c394d4627a35396e200616259706a303753c739e2127cc9df6212c07ad2f1fa0dc086e2434801a4c0d400d367ad709174370251980d2004954350372283a0a1d0d0de006f5039c01c45e0dc35dd0d7a86be434681a400d22068c035001a68090cbd60121d39440f9d0917465fa14a4cf8cf1547ab08fa703eb0f5707874100108b888b7441795f584378ee8c3e7410050838f086080089175ea621178117c077c077f0f53c3b4c65b5e8342c7dc6ac14847948121279e48a96054b815307a72078d058fa5bb9ea12379c1bccf34e0e520e6e08a621735091886605caa245810d0684da173c8cbf429081474147c086f1e8e231580fc807fe43e421ef57a548de7039d3d1a8382839b81d1c114c42e6aee4c16dc0fd642df01fc1786a8abe09c7bbd085b719669e8c22c7d77841d09e7bcf170b6341001122e8b1f1c39a46486f5836810c4c21171091a10a3024c0f0244e32884e040f2114961d61a3a74663adc4ce90182815ec857a46f3839b81d1c114c42e6a5c250e8286f0039c3c4c884d032f90cbc8c77031d174a9e7121e350960086f1e7622c787eb4e2d47eb4245d2740119748e5a15e1094606c2424aa1a411a442e79197ebccc4306818381e2e84fa02580f348163e06254370276f50d2013a03be93a33746b11ce434621a341b7c07e9458f06259e643bec820cb8958b62b94d858f3cb89e5ba13e8239c868c468fa1a490d1a06900349836f81bae06da0b8d82c7dd94c1fb15722e12e1a1ef0ba09f2f2160c8a89a208008dae436c21b697752868d034801a4c1a5e0d3e035281a48090c881e448ba239c790812561a7c86a2514001a340d2606e9065ba89e912fc2e79792e86a2514001a4dde8c245d173c890e42432119811ce04954351a1a340dcc1381065b22edd17cc4862097c1412091887050737374d82583c7f82002245d093004640afa8459858f8f1c10d1a068c035181ba82e36f1d2715e86a0434801a65d804da05c54432fd729ab7ae2ed70400448ba34bc1a7c045c445ba2439090c8498041782138094644521a7c86a0434681a400d460699729b0c77031d373b86df21b890d1a0693069b3b00837b266d4cabc1e880f4c07834437bc02861f89e78cd984d99c4f8f3682928149878f41005173e8ad76ca5040145cfaeed16c8e0ad702b60d98057b4327dd6b4377d1bcc86f643780379c1bdc07410747039d821340cbe5b23065e82c7386182432e46450fc2d980b5c078d5df507f09da53b408290bbdc86f301c400e74f06e173e8660432f232f919dc364603372f081d064107450bc2e7d0bb80bdf026984d99d5f055a84db2e2dc4dbc37980e20073a14382d8f9175c14f8b8ac1d34778c1de208028856042b8a36842b041285270489821704d38577ae141c1041001173c858d1c2c8ef0470ba382115df07511dd18f36874f22d983b441e0516cc1da677f00b9e434924d00c8a42e790d188692434681a4c1b7c06e6036d032d9196ea24a02f312f29de307899c7d062582002ee6477c2081e4477015a40b4286d05ddf86d18467815880b30b72549d286cd9dc8247e53450068c49a001a3424de86e6065ba2e790ba04c260dd246ce080086c04360a1a341a3c068c036702079119e0562165d058e71eb053e0a31099f0bcb04c2063b8a1682c68e165dcdc1a341a3c0d3e03523b528ba1870586df21b810d1a0690035181a81da9416c5b2ac1499720c233c27663ba905cf232dd18cc063105dba8ab49d1c36b90db0868d0348034f80d4a4e860b1ce5021bcc0710039d08bad213438b7136d06c070a3058d05678aef83462347d0d1a0690069f01a95da9412310cc085ae44c50400448baedfc196e86e64374a4ecd0d1a06930467811980d1806a3035102079092a921b2e5f0400448ba18c418cc22ad0937a4d0027469218092f13369c538486865faed6876120cb75119818c80cd4a29546eba1bb50d1a06900349834f81a3e0d4e715f058e1c0c38f585cf21768176c0765077f0c6f976b41e3657ee32de0dcc86e950ec21a340d2604ad034601a89159c486db28412310cc087050737042c90b6805b5172f0b9e465fa1b991b9e868d0348036b80dd406e01c1b8c4e865ba18c418ccae2e0d1a068c239d04b40292848a8351a1a951a9c868d034801a4c1b7c06d80376bb299d802ec6c76263b0d4346891e51b7ceca2189ebb26197f3b1f76473b1f268304f442a889ee865fa34bd2ed6868d2ca70b9e46272313d0c3464721bae86ed434801a4c1a3e0d4e761b045c5d8688b7836c21b690d200693035281a4808008917444781118cebc36b90db086da434681a400d260d3e035281a49c57c1171116e888f022319db83ed17e582002eb6c5cf41005173e8700070f01c400e7407421b7aa9d95091485e5465f227d817be04da4217028b8269c1f6845721fb21bcc0e6610c78b6782ac040350e8a8e8e43780379c1caee8d20e58d95e156e055c02ae815780bacea9a1bbe8de6437b2a0110de00de706f701d041d1c0e766e9117e542002245d1b5c86d8434681a401a5e3abf035281171116e9934103d0d2f6e710660434501a2033747a8069fc245d197e866a437521bb50d1a069306978353832661172083811c60a48dc0a09188de64a1a2379c171c07051cb1aa2804974ea812d8a86a343468363874161f6a750a1f6a1bce0de6746706a3510ca1a351084245d126e0498165d3a530fb5091742baa1b090d868690034881a640d42045c44872126031f28b9f464f8179508d00c771edf3a535d3fa5c6d0dd4868d06c73a0b84fb0e9b90f588a8f06178112474168d8f4364a34780d26069806df81ac0116c8626427604e6848ba27d80f588c2f02248e82d1b1c8d8f4346834780d4606b1037501a600d780dbf045b21899089c04ee0276813b03cd412560fca8603700105210301b5b782c28e8c9169c0cbf5d02221bc0f108b6605af01f951f6e8d0f03018e8286b6e8574436028f990d1a23bb436801ba8195e066a467b8b3e82c80e5607466396246f381cb06f76874e73f410067460843073ef3997465fab5245c8037001726abf1c1bce073407370e82d1b1c86c8434681a400da006ea06cf05c6c73f0886f03c42e1e9091489165b7b02b9c11cc27e4023183dbd1f6e8598431b02cfd6b4a16860c9a1796185eda5a16de06311d0325b8c2cb4185816de160672808575430181b090fca869002d702d980d3222fb31f30876021e84129cca39f386178112408b894090b070917465fae69073b28d2f434c21a691a6c868d068f01a440d2606a3036e81ba81b1e06be0371019a90c2c062642c1a1605187c8448067394d3848ba32fd116e845c42240e7090d1a06a3036e81ba8728e0495461f019a9094c06160313236fd0dc28d1e03488363c0d7ce54e122e8d770360036381b7c05755cd60e51c092ab97403d62129872e08a9f461f815040a5c055a4727a1bc01d2e37ff61c30cbf4352235391a3c0693036f01bb472c019aa0cf2396b4697a1a610d32868d068f01a400d460d8f03610e5d072e015d60fca8d0f0301b70182a602a3c731c07e5430182d5dca0432fd72d68d2f434c21a651a6c868d068f01a400d2606a303750363c0ddc06c20371015d572e8397803352185872688a720cf2397044fb0e5b43d64245d094204954224381982d601e2172d4e4c20c3a0c2f0c4d044908b905c361c30de76e8304c00533b92c844f022dd2e96e07e2e4c19821cdc16a472a90cbf4330818580b0286264673830f909dc2a7e1bcc943446f3817186e4245820b028ce7153f04b40cb6b675844f8187858741001122e88b7422e222380890675e122e90a5089a845c87ff81e541f2c38f50fa5040045cf2e4b9156e055c07cb015e10d80868d037505c6c09f2e4c6197e861603380581861796a9825a0dc15ba0ce4390f2ae43e0998053e02ad2393d0e5286f006f381ce00e2042ce122e8c4f4bb5836f928cc10a532cb07934477812194e5a91711a7d07034382a38390de00de706f701d040e740748708704f92ec30fff1c7a83bdc0fa43902455f815e10d80868d037505c6c09f2e38e09f238cb037505c6c708205784577a1581c7cc4ce06df41001173c868c06d738a2848ba32fd71be8528052b01dc809f40c2f02248d29909cc8a9e06af2357d0d1a0d1e034601a6151842afc9df4e0012062972d201b0400448bae27d08bc08be045f81180101e38d44241013e9b56c1da509680525027d0e325086038a04b8da1ba90d1a06c070c30b9e5b6922d9816bc078143bca2af81a1e38b902ba215a071760bb7536fa7e5830a0c3a4b564e105152ce21e0802b729173f0abe1c43057882462198114ae052c0ab504865c56090e826636dd82002245d08ca08ce264f38a4090d0400448ba23b89864100170f8245e176e856a103d384170c30400427d0e12c222038941c208e1cd0af08aef42b0010a040f42a782e3686ea4376a1a340d260d2f03600353808b88aef4224022388a1ce0d05cf41001122e86c04361a1a340d22068c035181a84090c890e4c8293288200a1231431e384c1a52812294fc0d9de70bc96c54351a1a950d1a06900360036f80db0b19e153c171b43752375d0d1a069006978347c222022de157c15e20e820e76700337ac116f385a56cea184d23cc47e5c2841b010d84a3e6434681a401b5c06ea0370230e910785788200215e115de85632e1f0b665a932479430b032fd1a3eb1045223a1a400c3496f216be109a6e8f0b9e465fa1b010d84a3e6434681a401b5c06ea03700313d0c280616470f06c0436121b0d0d1a06900348836b80dd406e00374032d970468b9e465fa2f980c8225be0c4736ce176f34a56c730ace20a90ace176f0cbf436501ba80cd48b7f030e0b0f82dc058282002245d1ffe040a040b0205c10fe04400220811080928074d03a883abc1d6c0ebe03b021d8c0ecc040304070247809f2dff22134dd26694ad7d20b88054103270684826a0de786f6e37f6454f0cf0cb8dcdf586fe28b4e1bdf0a47474f4dfb90a4a37be1d3d37be074f2df61201a8d1703a2a3a390e90b1e203b421bc01bce0dee03af216a81bfc0e0e152281d590a3c1def0ef09db29a528df35b1c427d80ea8b755114dadbb80d1a31fc46df01854627c10050918afc71b800b9006e82ad491a528379c0914892e439a039b811ee27e00825117a4437816b1bd642e7d6d2a860902f80af682180de88197e913d4697a5dad0d1a06ea03ae218586de619aa1a5e8699469b25dad0d1a06900349836b80d8406e24a73171b437521a341a5e44f6095804b402ac81558155e10b2474f21c0d0e0a8e0e445b21bc01bce0dee0697a1a651a6c976b43a081ce80e90068d034801a4c1b5c06dd037501a800d840dcf037105c6c22360c4e51870dda80ed0909a1bb5a10c06ee88b4e471f10af432f2dd146c8c075e43ab216a40a3a08ef090d375d5c9b0b9e465fa14846ec60bb745f301869ba942e79197e85d002f3030f90cf41966173c8b4e1bac02edd179c465e197e861a0335214c86ca88c2e4135066a466f86598627a31390c2a43d20b9a85c605c70dc84497419796e8a32fa0cbcb73f197d0b9f433021938193ed90a1bcc218f5c9b0b9f4330231d80c7205e54326866e8477122a825810a8868f068e83302b9000ab48a6f033721d156dfc3a3a6c7c26da0db4991b434981a488fcc11a02cc41334099cd8ea08d005ac02cc2243943921b3a08e8121a42f019820cc0871907470db7109e8866e42c5016f08a641d050e8886f006f70377c0e060702507331e2201b06a35b7321a340c2885f20cc0870547072379c1bdc114943a4326286f3b6dc883aa4ed1b764dbd848b41125669c1c0d0e0a86f006f38387c0e82dbd20d1806a3088805b159764a82024641c400e74b5021a6c99854349818680dc4313a20ea93b44537040045cf225bc097088365a9236d509150b9e4351a1a950d1a069006df01b6118a4379c1bcc863e0a7c28be091886604382839b81d1c092e4b7205cc8246211f022dc9d4a09f2db1e1aac06b804cb050e85cf232fd196c8cb742f30897d0cf4188e6d8836841b58a7759b588db046d7c1e064d3636bd0b8da7758687a77585cf21ba91bac8dd74346834780d2006c0035c81b600ae8a736176f36781b5136ac830f0227c279421bdb43c15841dde86140627a36f90d1a06c402c2815f00892b08a2e3686ea437621a340d220d8e0363015841dde861402c2815f00892160e08028b9f46f301c400e58073a02f2a68d1181c057a42b6817f80824842009b507695b41ada050a98d97a09068a97090b0d3e435021a850d1a06900348836b80dc006c358cf0b1e1ddf092e447b84129b2d366d865fa3ffc0b428b3f467b05c28322015a02d0c123133ca19d21b2ba245909148de70382839b8229885cd424f012a8497417950ac8104a153c171b437524e0915b410050874043c0825073a03a1364f9b23857a861704e683498d9f82f2a15913aec47e8c8fc2e7d6c8e27b3465f215e915ec85fc05ef05e58c950b9f85cfa19810ca00c9e02f2a18e0337412c0239c121a08028b9f44cf8267851341796163e040142462d7d00f0207d803ff01ff01e9e076803f28d7d5630631e21af90d7ec125c87034382a1bc01bce0dfe070f81c881c9e0e67039a81d241bcc09164245223f80824846e041f8d8050aa004f90330247110a82066e43f622e7d157c0c2f0224891e42220231248cf867a50bca8b6e1a2002f5c33c415696bf80660429c233bcb9d429b9a5bc11f40b8a048a4b5d237f90de0d53a6412ae421a1e05946b3f048c43302c60c63c427861ae1237f91bfe87004380a1bc00de40de7037a81c0c0e12070d039883a5c0df407230394839b822c087110497211f40b8a1e4e02e62156912ae8b7603372d73514ce34ad6b830538446f81644162c045402c4011280d0885a44329016691d0c41ac200c2e7d462e231c458b01150448a865202f2a134c2348136208008b9e465fa2adc0ab80f9607df815d147cc86c0436121b0d0d1a0690034881ba80dc006e842390cf60cd504fa086f87711189ca77b187d0b9e465fad3486b1685da05db018a40c54066803b28c6e80cb086e6437421a340d22068c0361813e84892771208008b9e5a928d5fd12dc096f025c012e40ea0079503d002d5d0e4413e408008b9e465fad5346ace32091337a2adc0ab80fbf07dba15d13bc206c04361a313d0d1a0691037501ba0196e8cb6466fa1ca93ae210010802848c45cf2d5390de00dfe048b2122908c6047d047f024b90e0a8de706f30104908dc354f455b815781ede8b5757c90b574cdf35420919048c475703e581f4e31b91a932d4c16a7e048a46ff21bc00e0607091a76892e8200a123108fa08fe049721c0d0e0a86f006f3837f81bcc091642092118c08dcaed20802916051210379c0e00091642452118c11fc102b57691c396425048c454b028fc0a3c351d1a8aa1ed96a383dfe40b0d2c620628de7038281ca40e68092e453f34f0820021231173cb4f9455b815700abc0fbf020483dbd0f828b570818a40a80ae88de711f321c141c2c1160430c824b969da04a1053f03edd69801a440f59048c5a6ea379c0e0a0e1608b0224b969da32094cdf055a429a8d29d5c7c2e7d08fa05c502452ac291bfc86f0072f81cc41cfe059302d2217f00b100957488b34ac8200a37980e0009164245299bd641288fe047f8104908dc1ed60800891742060103408bc08be0230012480926077c077f0203c09200b571a60a2a584d349c4609f29a52099804d84820a379c0e26071903948279d235e156a0cc085bd412907d847cfa343c0b50aed20ea0079507a7a343d90cc194d536429f832ac1500171c055a42e629f543304112566e41231197e849604978c9850d0c0d0e068782a380a94054c02a702a78163e327759e901e040fb007fe03fe03d3c0ed007e5033521ba91bac8dd74376a1a341a3c0690034981ad40d6406b903728347c0d6806d806a70969164128b3718c18c788640805941a288156968b20f7e4236024591bfc8dff438021c050de006f206f381bd41c6c071e039f039b80e220b9f5a2ead17917ae04c2136f2fbb18fd06604285227f914fec792173c8b9f5a162317c18dc0bb742f88d1342f2c1231093a093f049f32f6833021569687e8dff4380a1bc80dea074a03888d100455c066e42a091c49a170b9f8200a1231173e891642452235c093c08fe18ee810491bbe8de643780379c1c3e286f515722f580bdc26de0802848c5a052118c11ae049d18ee815696828048a447f010491bbe86f146f321bd10de006f206f381bd41c3e070e039901cc19f2c37f90e00870143780379c0dea070d072f81cc40e22cf9608008b9e4330224591bfc8dff438021c050de006f206f381bd40e1a0e5f039881d281cdc0711104c0156967ca846a040f2beec0cdc8a7f03400c7a90a8207ca447301ed10992051158ff8192917cc9ec2173e86604280a141109fa84bc028601361233e09b742f2a2f5817ae22ae033721a0063d48541047f04d3993c2cba4660c33b619e10cf2d0ecace6e08008917465face6d08800441024a019a92e981baa0800840c020683bf820f48ede43752375d0d1a0690035a81b619dac11b19ccc1231173c8b9f512d28a4918be05e905dba17c40bcab3a7048b2235c093aba561bfc8dff438021c090de006f206f3837b80e8a074a073701d119cc4ccb0671e2db2122d0b9f43302bfa40cba85e5593e8447c62ec22ae0cdd0917424622e79173e8cbf42318235c08d8049e024e8ba540bca85f1199f0cddd0a54079507cb01ed91f3eb0ea19bc231b8e19cca1c280c1005197e8660599f019a90dd48dd646eba1a341a3c0690035a836f80dbc0d1f035a01b60669cb34a462f845255fd28de703a0a1c980e520e961437a1bc00ab48cd6033c2377c622a86120209216140c4a847e061f213a82a1c1e441ede07b958811d6a820022e790a08850144b708a250a1832a905dba25f8103c842262030b9e465fa3ffc0c520c56062b81ef561fa050146b7235bd0d200693036a0367c165e8598455f05ba824622e7d0cc0b1e219020cc7111ae046c024f012745d2a05e5464f8adb119ac30fe622b0660448b237f90e00870243780379c1bdc0df60397039780e620e6e03a2082600ab4b30742de019b962de88fe61b12fbb50df0b9e465fa17600bb2060d0307019a40ec4077c0312a36f90dc4868d034981a301a6ccbba122c8dff438021bc81bce0e0f07370826025041fa52220045c445ba2238cedc100509188b9e433021ce10e72873a473b2c60c0de006f206f3837b81bfc0715072781cd40e820718039281d000e2606f6048b2122908c608d7023601278093a049c0473010490b98a86f42ad211f8085805be034188c0918be067502c48ae2109ba84e9425e0ca60653832b11959a17600ec4ca5e654232a9651d040045cf225bc0972079143c9a14395e3e27fe08008b9e455b815701f2c30e107dbabe903e0c245d197e84941422a881c33541df01dbca2925103907a987eaf1685cf232fd651c860d0307019a461d006255192185b865faca1c0a0807b603dcac4083ad419aa0d6a86b64346834780d1806ea036085c6d1f3eb0ea3859048c4330224fc14de17050b992b6f5cab0fff07f701fe00ec00ef7079f01f480fbc07fa4b8dab52911ae0fff1880ac99d6306c9925b668fff047f01fb9169e75aa0c7419ba09188660590621540093a093f029a029bc122c8dfe46ffa1c010e028702437801bc81bce06f506f701ce00e8a0e97039f039b80e2207440337219e41ffe322f504c03fb80ff00f3e03e901f781eec84f9058f8c8cc644007fa432701979501685c822d70fff18da219380b28c83a1ffe321a07f701fe01e7c07d203ef01fb91eec84f9058f82d3c1ffe322016a007fa85cf228fc4b7a85d01164230b95c5c17182e641001173c896e04b7812e01dac07a03d310f3707cf81fc00ef299be45de2e7e30921ec661beb1b3190382d3c16ae1fca63c4320418fc855a8394ac6dd1bce08d703800916848ba517508a01256197e866a49dc220998fa2150463c684f805ab91c4833023ffc0cdcb1d6446b824590e008de707370beed8da4198119ac06831437a169516ee164e5f7619ba16ae1ed20e8aa7af4378023f81bfc122a0802874943a521bc00de40ddf06ff904383302c72809148dfe438021bc01bce07450737019b95f760fff63690401424623ffc11fc041246efa1bc01bfc0735048b212782e74c6d2173c8cbf4314818a832cc2d5c3ff42d5c3ec42d5c3fe410051c9e90470e530b570ff5040145cfa198162d030d918b88c5e96306318e18caa33580c9c065e432ea2f5c0bcaaad402fd015690d06319c0209223f9394c1bc50de8a786037901bd40e6407302e770b9f5873ac61c0cbc865d45eb8a0d82f2c10050e8287444378037b81bbe070220870b9f464f8b60862f017960e70873a473b21bc01bce0dee06ff01c140deca0e61ffe0b4f0fdd0638173d065d833021c0150168de7034011538246212796a542e7d0cc0868003418a02d0cbc85fa0b4d2e5542c60c3658b04c3f461d430e818858464987bc19815d2a30c70200ac39d0b78311557f2813e861c030e1187e8c3a861d0310b18a7a2d3c79bc1005173eb11148c9017c461ee85e5587e21ce10e72873a4211011f8085c06f003790379c61e8afba1881a37f81c3e073503a001d300e0a0e8e188121470122c85cc432b0118c0b122bc002002c47c103c9110044701580106e8694434aa1a341a3c06a3034c2f9e83462347d48f2a447434681a400c340d7703528375d3e242e7d0914af9d13af8dfe82c28c3f461d430f458740c429169e1d7a23243106587ba108987e4c4102220c3da331e2e7a169e1f12169e1ee60802841253cfae3a97f2840185a787f08200a10495f5a8ddf429f221c85a78f5e82002c3cc40f42d3c7e746614111c1995422d212b82d8a845243522347869742d3c7cfc45c0627c2d3c7ef419810cdcafc147472bee91bce40ee169e3ede169e1de65a74ae4b427cb0da97322193541b4c33111aeb52a173e86605732219340d06068202a0819790bf4057d02c8822b858bc19815caa858c174a8c30919ac2e6443268adb108d8b52a5ec085f117cea23985f0c040058502205c0ec407650407013500cc0860617b8a1bd40e020706072701ca80e860e8f048b215695c74065e4337211b00a7227e40328033780a8684ea5dfd048c45cf232fd60f0862a062b0315c2262060617b8a1bd40e020706039501d0c122c855a571d0197908d8049e029c89f900ca007bd42e621fc10f9085be028e0287d0b408d76434986d2836021b090d1a069003518631ceaf4100560ea847e5f910401448ba2e79197eafba17e0a33780b78304642ec019a40ef816b047c723ddd1b7c86e04371214700d1a0690034981a300d4606ad069b0125514ec304a03030bdc50dea0e4e039501d0c0ab4ae3a032f2150d082486400275010896d145b14512899ec0264198082002245d602e840d022f022fc08c00493040789dd51dbc8770428e0c0a1097a302e08a4a379c1d2c22ae4777a1848157e043827790c5f0281235bd0ac2069306cf859883030bdc50dea07010383039380e540743048b215695c74053902a1a9f9009d40779574f8eef848ba32fd600285280294814a81efe87b6428e018185ee286f5038081d0c122cafe9432f2118c18be06400280abc7c50fc100108028b9e57f522adc0ab8055e03e0abea911fc041246efa1bc01bfc074102ba224595fd286c142318317c1a3c06ce0b3104d45fd11145173f040142c28bf8111fc05c30209217312264377e5f5a842203030bdc55fb286f5029c970b8898818185ee285cc437a816f80e020e4e039501d0c122c855a465f2118c0a868c5f02752ed882092377d0dec86f006f70387c0e82b8d60cc0ad674337211b40e8aa726122d05bc2e7506604236024591bfc8dff437801bc81c6c0745038f027f80cdc863a0a150401420924e28240c1001173c8ab702ae0be907dbc1a34366c32fd0ae8a2df436028f9919ee50822d8a1172080286604245237f90e0086f006f38377c0df0072403a281ca41cdc04124337215690b7805cc42b70162810be96ea02688543820022e7912dc096f025c8bdf911cc2d490915060617b8a1bd40e02072a03a1824590914855a432f2118c0a2c2f6c0f270401437a01c44082484d0136d070103a1824590cbc8cbe42360190018be07915396a14705e161ae208008401424622e79173e866042f2ab5690e708739439d239d919bc05bc037801bc81bce0dee06ff01c541c9e073503a081c600e4a0740038281c4c0dec09164245215690b98a7e402092118c08d8049c0473010b008fc053902df08c090b12042202a1a317c0cea058515c4213a809ba84e9426a012f05e2c2f1e44b7812e40f268791428e014090a1c91710d6b040045cf2bbc05e148ab702ae01d680eeabba6173c8cbf43150315818ae07c843dea1fc10b40851c036827a582814245d173caefe17772124c4eea8ede4777a1dc10ef285d0028e2e9f82002245d08800443024a01d710eac875543af21470157c2e9f5611215a1209c2e790bb077fa08008b9e577322adc0ab80f9603e0a8b7c7dbc245d197eaed84294014a80f6c8503435aa1ad90d1a0d1e034601b04222062a6173caed403dc2bb043dcc2e795d9e851c03e1abb043e242e795d880fce51940ad31157c23c505dba44681b5c96aa0ae90b9e575f01f0d38642eaf11940bb7865fabab10c922eb803352186959fc2e790dd48dd64346834781b7c06d1062722f9c2d1432fd56989d6a470d091745cf232fd1ffe2e9f0e19075a8176e866a42b0819205b4486905bcd0b9e465fa8c8c0cd4864816d121a400dc00c4f430a232e85cfa17705cc82d5a431c016f05cd6055a573d019755016276543a0a12291bce06f0038281c4c0e320726073703a580b98a2ae42c48186009baae125b04111f033c25d080e92874a474b21bc00de40de70381839fc1bfe2a4516c20916839421ca50de40de703a501d08223e8aba09188660466b0ad490d000cff02ad21ca51cac8de706f701c001cde0916424f05cc82462add80ab4ab7e048b2127822988de7038801ce96cdc3ffc1fdc07f803b003bdc1e7c07d203ef013e45c76055a4727a1ca50de00de7039c2d9c829cae3486efa1bd90de00dee070f839d96a04100509188fff16a52118c11ae046c024f011b41eecaddf439c21ce50e748e76437801bc81bce0dee06ff01cf40e820718039281d000e0a0713037b01229082488e613f20108808fc07ee43e321470163e0b9f43302b8150bb82e084340276196b3a19580c70b5da173e866056ffa1a000cac8bf75b5d091745cf232fd0cc08fff032ea317c18fe8cd6066f0150d09d404d40e190ad313ad4066a43240186819ee2da2519a02edd0d200561035281aa00da804954b62816e85b54253e0cc08b1f16b4233585b2cadc6084d010050cbc874143a1a1d110de006f506f70377c0df80703038881c080824848a423f09f90568226da08028b9f43280327c17ee2db902092377d0de286f00379037f80dfaae2a5b388de7038981c640e4c2dae024521c050e0486f506f72d428200a10b0571089be09bb05994366a1b390d1a0d1e03460676d0d82ae260d5806ba46530917434c81a955ad4b66865fc1c400e84b5021a3ea4474348018712de42e7d0bca863816bb2b608223e06784ba101d250e948e96437801bc81bce0703073f837fc2076048a53f206568200a1d050e8886f006f70377c1cfe070202092122911fc047e0cad040147ff89d955016280406f38122908248e96047f019e10fdc86120eb20c4f96ae82e7d0cc0866e56ad21d151d1c85dc03780379c0e7a69661ffe054108c787b08200a19810cdc874543a323a390de006f206f3837f80e800de6081d89d950914a7660cad091646ff21c050e0486f0037a837b80e70071103a202e7d2134271d032f226d90bfa17960800840145cf22e7d1ffe2bf1048b237f91bfe87004380a1bc00de40de7037a8377c1c6c073803a28383c0e3c073e03a501ca40e22055a429c8b2ed152c0a8f167aa1478147e2cf707f701fe00ec00ef7079f01f480fbc07c647bb214f80f60acf80c890b3e9097804c2026081795082485f1021102edd28ba86150627a36fd4b9e8d1e020a0357c4e7413610a2614221ffeafca56fc858c59e90f4f58730b9e465fa1478147e2cd202502111059c02ce44314818a80cb08dcf434803f590dc05b1a173cacc5166ca176160e4245d197e8a5603e7230bc189e963c09cd040045cf2b32d156e055d03ed230bd611419810b780b770337229fc13fc16f30f6b266f42002245d08bc0460134d2775820022e7912dc096f025c01d401dac079503d007ff8f4c41001173c8fff1656225b812de04b8025c81d401dac0795079f21e800f4821c81e9f0fff161cab1dc1fdc07f8077b81f480fbc04f915f902e790cc08fff160703dd9590c066e466f0ae2d0ba0139b12deab23558fa067603d821fa1142e8c66030a012f114643ffc0940a229422201a340d882c400fd10fff033c829fc0a8225bd43e321ec10c8a04ca3421066042a0814f80cdc89fe033b050a95bf2163009f2040045cf2b1ad156e055c02ae83e581f7e07e258632c685167a30bc7eb4b19962bc94e4627c245d197e8528052b03ab80ee40fa703e72b06c196e8c5f031a01ed9142e84bc44152c1c05cf21981589c85bc0337219e44b7a85d0576b0b9e42502a1bd08880cde15c5a1740273625bd5114a1a340d882c400777a66f82002245d0c282c224221815f1467846ca1ffe078103ec01ff80ff487e515bf216315c8419810fb4ac2a42de019b90cf20c2f459104a05437a111058448612033c2317c583e32de189e858349dc8dbf837421a440d8615d20ef899be0dcc8dcf437421a340d2006910346036b80dc006c30627a313922208e3e1ffe0fee03fc03bdc0fa407de027c8afd50dcc8dcf434681a401b5c06e00627a31390c2a066047ff8ae2d21e80cde08a807b083190319d5c5c32dd196c8c6756790b1e0fd10463023601001173cab9755e28af21147e2bca15f08af05156e055e031a032dd22e81662173c8cbf47ff818a418ac0c570331032dd1b9c8dcf468f01a400d6c06ce06d381b800a0285984597a15200b748afe057f8c4f831a0890065bc1ef41eee0f6f5783040045cf225b809727fee163eaefe097813620b0a2bb8454b028fc0f6c0ede03aaa5bb95d70aed009f427754cdf0917465fa14a00a5407b6431a228e85cf2174008008917427c84e6c574688be02300124c101e9a52122e8cbf5337a14a81d5c07b6512a270e42378897e0839a8b1888841e040fb007fe07a781f9457208b1e0fd904fa4cdf0660473703a38229a173247bc9da60902122a2d8aa0960802847e0217013d02a1c10051bbe06fc0209211f85690150e0cc08dfe4380242850de00de7034181d150bbc12310e528e5646f3837b80e000e6f45c1048c424e824fcd0ec123156be8de71437a127816ee091646ffa1c090de40dee039f01d1115d41c001cfc0742048b2aafc32ec12552d8a089e116d048c4394839b80ab489560b99048c53b2aa02c1bce0916424f286f862728f98488e24493b7b0401448b212294fc8283255a0810b027a41005085c1206189c867d4b8c8dbe8200a1231173c8b9f465fa19811ffe0640029289f50549285e202f1819b40ec605dd066b83fbd55140f8f544d89ed40ffa866a45b30345c55a82ad55580214d04e780c2e0627a36f90d1a0dae05dba19241fbeab0a423e823f8125c87034382a1bc01bce0dfe06f3064982094123109148dfe437801c0c1cbe073104972164c0b8a1696091887bc55712379c0e0a0e6e1573824b955c6048a46ff237fd0e0486f00379037b80e62073e03a20197518feaad742e281695166c1732122e892f06170a33c627c11f556bc10051bcc0700073f01d08122c848a432eaa0d0082488fe07efa9fb03f54aaf82ad4100509188e4f439421ca50de006f206f38377c0e06073e038001d08122c848a432eaa0d0082488f70497211b008da31fe173c85391423a1005173c8be60324831391fbe8dbe4370a1a340d2206a3035f0aa2c0f78a73c1551a1c0d0e0a86f006f3837f81bcc048a4c932766954e012291bfc86f0072f81cc40b26a57e0802848c447f011f4125c846c048b237f91bfe86f003790377c1c6c071e0209227f8098214222d8a40ce09188b9e42860a9384cde8cae068b89ff517cc05f60627236f90d1a06a303588a9c51bce070503948a95d0aa02a671536223fc3ac83f7e0e000e7e03a1040ed506a245a09148dfe4378038d81c7e50e209189031429a0379c0e0a092e423e012291bfc87024378037b81c7e0744028ca141832ec15690a720a7e029f024b90f64892f02792113885b432fd16bc0b6607efaa5fc3feca5dd0aa6055514c6aa43848b2a80c245412310cc08fff13f90a8bd0b6a05b607f32a4701a2e07f6544d81f15523e864403f6a23fc0914a7270b4b111008b9040145cfa3ffc5440897604bb83cfd1a2e100d43d421d19513606f203ca21c8028c42e79197ea9bd15012345c201a8745474721d210de00de706f7037f81bcc0e0e048b212294fc82a03150301fc90f94a7b50324a9128f2d811b04974a26c523e86440f8929be09190b9e465fa3ffc53aa07fa544d81f19514e840145cfa32fd0cc08fff02f8819100c8207ee4335223fc19bc048a46ff237fd0de006f206ef838d81c7e0e5f039881ce00e8a071e028ca28d90bca866e427f219f80b4a85a642c9a21780c7c08df2e69048c433023ffc195c068a0344019b90e8a8e8e43a421bc01bce0dee06ff037981c1c0916424529f900fdca94f432481f194fda40ee173c8cbf47ff8a6cc536e0760528b0b9e465fa345c0ed0a516173c8cbf548fa2f980bea064403208313947cc066a46df236fd0dc0868d068f01a400d460d4f03620365c0daa0dae036e037781b1e06ce06d3836dc0ddc0dcf14c8a2d780ebc0c2e4a230fff03b002bbd2ca893d6173e8cbf433023ffc18bc076603fca345c1ffca89b03e4aa5f516bc07f15288a19089a0ca47d0c8807f1447f812292d841466173c8b9f465fa19811ffe294d42f2018b80cd807f9548e8a29d52bc230707ff2a26c0c8807c943f8a23fc09148dfe437801cc40b8616960802848c43a0a1d110de00dee06ef81c0c0e040916424529f900fe28649144f07c985cf2a51065fca445173c8cbf47ff89fc8523a0760149f0a394176ea7fd46d729ed40d1a217d0cd50b9e465faa47d17cc05f503208313947cc066a46df236fd0dc0868d068f01a400d460d4f03620365c0daa0dae036e037781b1e06ce06d3836dc0ddc0dcf0577a30b927ac2e79514e32fe16cc99be173c8cbf47ff83f9916bc0b6603f6a1fd90c8406441423866a8246219811ffe28f642da016d40f3c0fe642e6239b91bce070003a10122951f007c5447f840c40fda87ba547c81fd94ffa85f14ecb0a3f4ed1289b142407f68200a2e7d197ea8a844bb025dc0ea228c603ca2a26c4f6a066a5470812290e0286f50388976585cf22f9850d21dbd189d048c546c8a3550c92079c423e824b9456a1c0e125e28ab03c92a34c4f22a7ec1e6d091745cf22f98189c8dbe4370a1a340d2206a3035f05b14092a8a7620670cbf433021430515488ff03ce2a2c04ffa8c8e033523378516c0518453f819b9456a1d161c7e872143780379c1bfc2899122d2768451f81e492eca902a429a172b824525b0828d4a221337c2edd1b5c868d06df0313d189c867a513905bc02c8114c823e011f93f0c4d0465fc14793c3c130c209419810e0a072907470a2343374100133d8045c426b222dd0830088f33b7048c423e029fc125c849d0ab50cae065fa9fc85048a7b5033523378509a283754312a16950f6282b091504014246210b811ee092e424f0127450de8de7038801ce8213426da0cc08729073703a380ab4914f0b99040045cf22f980bea23e602ba220b8577c3ffc50b685f103248a010501628380fdd2847173d040145cfa9e7c0cbc865d45eb818182134a804039c210490de0073d506907034382a1bc01bce0741141b276585dba85f86d74118c0a0807554f3da299c0980046c06f388ba809d0a203038984de848b29f902454a0ac48b4181832f4197511bc046e18ff04014246224b9090288d7037ea8aec209437f90e0486f006f701ce00e88443a22208e3208028b9e53fea17c417cc05f513b2a313947cc0de703828a0105016091642452a0440824847e03ab23fd82462104c11ae092e423e01d58edec2e7d1bfc87024378037b80e7007444ec50b9f46efa1bd90de00dee03a0839d93b142e79197e8bb746d7236bd0d1a0d1e06df01b94189c867a192d0b9e43492911d0d260be63227047c4f410b9e465fa9ed40c92066a45dba18582dc236ba0802848c447f27a293d00412824621981122c848a446f0235c125c84a90255015690b988cef0b7b0b9e43752375d0d1a069006df01b603b9a313a173e8ddf437b21bc01bdc0741073b064a832f4245d09188cbf4330219a92d8a0cde0673019b9153e8539053b01a11092a8b8f333f06480647a79183a109d950c0a197a0a7413ca0802848c43a2a3a390e9086f006f3837b81bfc0de607070245909148412423e8235c497410050e82874343a221bc00dea0dee06ef81ce00e220702020928bad107e245a173c8cbf45dba9e2d1b5c867a44110b9e45dba1929281836be0c8a9da609188ddf46f321bc01bce0dfe0382824590914846d023e892e8200210d815de857842c30106422d41001122e8fff022f022f8117e0460024903bdd101e04904eb705260f0326c0197f0644032125bd847f041285cfa1ce80e8405e5432f22f5c32ec17950de01ce20ad8104a0b869c96173ca71103c0a9d28176e8dae4346836f84e24313e173e8710039d01d084e3a109a02f2a194032f414984e240c4f46df21b810d1a0690035c01a800d84271e45b303bbd4e6c9c5e0c7808df032ea24590e888dee0e050b9e42b282fb80bea056803bca170c4e5607704289215142884194411fe05a6424521cc50de037fa449e048c42e185ae911fc047d0fe1892e938c876985cfa8bad21340bdf197d086f02580483855f0574828e850e8388a1bd43a1c3ffd129430bc777c32fd4d7ca6df5386099d91ef432fd0a8a270243732373d0d1a0690037501b804afe313a197ea6eb466f832bc4de4066a430d031391b7c868d036a837780cfaa6ec47ff815a1128c2e790dd4868d06df0313917ce24131ddf0b9e465fa196117cc06410627236f91b7e868d068f01ba80d9c9b2e173c8cbf45dba36b91b5e86d84346834780d2006c00366836f80dcc06d106eb831394bc2a6c9032c219e80cd48672165f0cbf466f832bc0cd4861c067b816802234269b0ae925bd4330a67085cf2313d1b7c8dbf437021a341a3c0690036201b541b5c06ea06ef0363c0d840dcf05dba99f10a8a269b05cf232fd1ffe057445f3817d40ad00ace032c215f00b82067d0335219c00b023bbe157c3bbe0c2a0c4f46dfa34780d9c05612d590cbf533e096f50cc2267049cd846c9197e86e646e7a1ba14678068d034801a441afc06d0037001b0c189c8574467b819e80b402b5a173c8cbf42e808f790cc222c8466f819c8196e8dce468f01b38597c8f745cf41001122e8b9e52dda110008820442022181d880806080e048f01da11a1e264442e809950189e8dbf4370234780d200d5f06e789955151e139a23008f7a4ca0254012a588dc822d410e04c928a970547828fc116ca6470d3123de430b075c868f01aa81abe98da173ca633131a82edd1b5c868d0354835781b7c0c4e52f0a2a3c0a400a3f04bf84e391f8015849de42e794c34176b0627a36f90dc0868d0348035f80d940dae03610373c176ea623454b88b6865fa4e6c4b7a8cb642ba219e80c840cf605878ad685cf210e010de260e05dba36b90d1a0d2f06df022d9189c8a974bc30b9e45e70184c0bcc25ef12fc022d9152e25bd465ba49680dcc8dcf437421a340d20069106bf01b800d8605744ed90ad68697a1a650d1a069006bf01ba80d840dcf11d88574865fa8cf03d820658465ba2a5c0a3c08b651dfa34bd0c380cf6034681b28587c8841156c1001173c868c43472347d0d249d5c4346834780d200693021301b981afe0dd7036d08ec45dbc2e79189e93bc46df21a341b5c45ee173c8cbf43462347d488e868d034802f980c3406e606eba3b2830b066a91e823da86eb866a85cf232fd4b48860d0307018951b7c86e0437121a340d200693034601a8c0d840d364b5525a7080104004888015e12d8a1dbd420c845c925b2343c4a22a54d52070954d4abc25814200232fd22540c3711f3031391b7c868d036a81b701bbc0c2e0335219040a7a067d52c4015d117de882e44dd091745cf23ffc17dc05681145a25382e0c32fd4afc861a268323e61223831391b7c8dbf437021a341a3c0690035701b701abe0dcf026e0959908008b9e4213017d4103c8cb6420a01058151e138e08008cbf42ba220b8103c842505f7a19049a0c1001159c0c3611f3031390ae88dbe441701a34475286c4221b061505cf22edd0db486930349111091f80950129c42e79197e8be705f30186815de866a4361a337c0d2206e80cb106ea46eba1a340d2006c006df01b60471e313a173c8cbf529602bbd0d8086c351f321a340d220dae0374093985dbc1001173ca52442b502f9c47cc244709c38578820022e79176e8dae436d21a340d260d2f0360036f80dcc069202bc231390ac4081e421407731152e22de173ca4790627a36f91b7e86e04346834780d2006a306a781b101b2e06d506d701b700dd40dde06c781b381b4e0db7037701b081b9e24f502bc28fd08bdc1001173c8cbf5268815d1157c056202b082bdc103c8bb7421181090084a24e2430d02f980cd486310cb10917465fa3ffc17dea3a90320819100cd4a2c842e0018c4152e05450547819d1129e05b9092b0400448ba2e79197e8fff02b801098103c8414020a8105827060bb745f382b380ad005f502be01648196c8583059728a180a8a05ba433521235129c1001173ca46642e80158448dc057842ba210980c2a2479040f21050082a0416125021ba90d1a0d5e06df0313d0a94273a197e971b0627a36f91b7e868d068f01a8c1a9e06ae06bf0365c0dc80dde06af836dc0bd4863503352245d44d289ce426e215240a880531030e81255478e067d523d04dd52dfa856602288325d129e850d4517059c0b25068c468fa1a340d200dbe48df1110421b0347d3b7a06900cdb0c4f836021b090d1a0690037501b802e3623df189f0b9e5205a9144176e8dae436c21b690d1a06900349834bc0d8006a5034908ff50800911002bc21588103c84283abb040045cf2911517ce056a11f30911c103c856208880578834628fa868fc1001173c8cbf520e82bbd0d8086c1436128f990d1a0d1e03480186817cc0c36034601a8c1b2e06d0036a81ba80d9c069903352337c0ce416c5045ba1171484c856245030400448ba3ffc33b6881e424681260109c05c245070cbf5207810d822209dbd068fa31390d20061a06eb9341830b02af80ae8a3c547cd171b46eba1a401a3e4442173ca3fc4b8da1ba91bae868d034801b001b7c0d1f036c01895176e8be708880aef85cf2313d1b7c868d0346036b8176e9110020025aa52778856a270f0b9e430982f380bcc057851dda3e6834681a401b7c0dd747c106c0436121a340d2006ea037005c6c627466805cf44c5916842edd455a22081b5d0b9e465fa19a94420868d06d70897c176e8cb748c1107785cf21ba91bae868d0348036f80dcc06d809250c4f85bf02dfc56b42e79197e8be7030d015d12eba19aa173c861302f30504032c432fd0d8086c3434681a440dd406e80335219e832c4483032c42e79197e85d003098179815ac866a432106588200231391b7c868d034601b28103c8423161d040145cfa24591bfc8dff438021bc00de40de706ef81ce01bde07230394810490bca855a48d2042185cf215e130d02bbe0800857851bda10642e9e36ba176e861a0cd50446022e234bd0d32868d0348036b80d848dee14ce04c043d3040045cf215e115de905a020c82edd08b88be7069b24f0862748d1d086c236a434681a8c2d8a8d9a0d800dbe11080416916842e79197e8dae11ab015e10d8486c3434801a440dc006e80627232d9196e867a05f3225f820022e792736041905dba11710d328d36434801a4c0d8406e20577a2f9c62741a64851c2e79197e9dc40ede832dd189e8c4e466f81799156c14840a3c1e1a0dcc8dcf434681a401b5c06ea037008c3862742e79197ea32303352192046500bb746d7a34781aae06b904cb0511830a02afc189e93bc421b1dbd85cf21ba91bae868d0348036f80db045920802848a44aba37f908a8441e0914870046f3a1a885dba1868627410051bee0e1f0824847285cf232fd0c380c360335241dc5dbc1ad428242e7d45f4198209188741517c116185cfa1981197c865d42fc818b419fe195a089011720c58062d0cbb048c43a121d111bce0dee073701c080b9a84aa0915065d432f22f5c63fc8b4c335442684dbc12310e2a8716437801bc80e060dff0394024b934b0122a2090245a122e8cbf42ba21b010d1a06a3036801ba8092a866a423c019202d141858627c2adc0ab815d2455a313a173c8cbf4314818a80ffc865a468793978687875e4627c4ce03604245d2436090e424321198092a84751142a1fc01fbc5c6e0de41bc618fe1976173c860105ff8bb79136876983780387cbb2c10012766848650ec22338b8a429bd115c2e79197ea2a2033521ba91bae868d034801b980db01dcd196d0b9e465fa18680cf40bb751450cb685b78674865fa1ac40dd4066a430e814f4278c32fd1b5c06ea44a10400448ba1178117e1406196e9ea10a0316df197f1723197f11731b5d0917465fa14a827ec18c42cc4245d09444ca60b440592165f082f0b330b9e4351248950d260be603748cb685cf232fd1a7c86a0435121a340d20069306d701b800dd2224d196d0425103d0400448ba1178117c12120c2a13961a7c86a2434681a4c44be86e9445505cd42e721714ca4c2e79197e8dae037522348321a23c82002245d08bc08bf13ff0522029187b586339ea382e0867d82dd0b2f856705c19119866a82e6a44c8381c19e80c8212490c490b9e465fa337c0c601dcd0c49066043a283a5d0e5c68690b8a50d21b9e86900370013e8b5842e79197e86a546a721a400d2606d80376847505dbc2e79196e8cb64633819045dbc29dc0c861050413f05bc0cf10643196d0cbf46df01b98196e8cb6462f819e80cf086120c490917435181ae0339012560de00e4f0ab50d5f338d0cbf4351a35390d1a069306df01b980dda12e9189d21a0197f0d3e09ca890e865fa1ac40dd47a2e185e881a0dd493b4189d1e960dd50c4f4b1e04e48b528f1f824622e7d0cc08a670260087a50a800541029f024b90e068705470721bc01bce0dee070f81c741c6e073a03a40467c13fc066e42f2a18f4284c2e7d0ab495530727a1ca50de00de7071b01ce00e2004d848cf826dd099805e544ff02f5c284c245d0dcc93b3434681194cb242e7d0e20073a2d5109ef04fb03c7d3d141e79437706840cdd06420cd50d1e1a7f048210ce086d03eca04f90f45086f913ec21bb4f3c8f1f8f4c27dad408a824e122e89f6078fa8690092a85310f179e3e8246210c009f40b1f10c7a37991bce0705049727958434e8540022b16e8878fa86902d8a5f4a197e86a34f4921a341b7c06e60627a337c65bc1231092c092f10c421560201a8745474721bc01bce0dfe06f30863108028877021c84128ffb22e5809f21ff73d31091750bda27bc163e09f6078fa79e4092a86a34f4921a34185c0dbe189f2176078fa13e0f4c43a382dc845324278216210b887a2809f2834a16bc0f37500107fec0910870046f381ca40ab4853403c8a7b7c09f21ef542c61ff7827d0854916bc0f37500102c7c08028877021c810491bbe86f0072787ffc0ab485340f230401458f821dc0872041246efa1bc51bcc86f4437801bc81bce06f506ff0393c0e6a0749039003a380e380489423620bf847307fcc4230890f027d02c7d09ac24fc2ad410050cc0887702092377d0de28de6437801bc81bce0e4f039a81bf40e3007130747084890a82112b41db048c433021569127e0a6f029b20fa8627a32dd196c867a24192112508a013e4408a7fde0b1804f93fef20f30f45013e409188660506f81e453dbe20ed02ad21274127e0a6f029b024591bfc870043780379c0df80712071781d141cdc04dd0337282600b9886810240a13304f3c393d0e5286f006f38377c0e007fda197e8539029f01e4d413e850e434681ae51b7c06e6068f03139196c8dd625d106604236014d0122c8dfe46ffa1c010de006f206f381d140e940729418506604245237f91bfe8700437801bc81bce0e36071f81d140e9407290737082fd0a68055a5057a1504895c12310cc08791427f07b7c415e8550049f829bc413005cc433723cdd19fe2088028c87938330215690a720541029f019b90f2685bc104fa1a341b7c06e60627a32dd0c240c5f0cf10cbf435c01ba8143c86430cd50d5f482b0c4f824621981127e0a6f0b8505cc82462816040f207915040012291bfc86f00381824b909426a6e197e86460d31a1b990d1a06b803750674c50f4123111cc1e55049721c0d0de00dfe3def04014246281ad11cc1ff30f2a824b90e06870543780379c1bfc0de60815891682462198109148dfe438021bc01bce070303a281ca4125c84a102a0015690a6a066e433c8795c3c78313e09188a3f028f01e450f2684cc0820a14f820540de7038281c4c0e32072904972156908f811b1422996c0824622d780b640b9602e483cdd4006202e451f814780f2287934266014f840641e16437801c0c3c4c24ba09189ff3023e045b8b6c47784189c86191001080a03f6c1e46091886605002024b90e0687044382a1c191c1c86f003790379c0dea0dee072781bf40e30074c038a01d200ab4a00a0533814d43ed484dd03372120513ce8a2e0d09040142ad2299c09ba04f5421689e782a01e268fff1ea7829c814f83c821e4e3dbe7bd6147e0791429a1f748231811b00f228a3f3d491e8a3fe504014fe9048a846b8412823f1f4e8246219813ed684960feea2d3832c61fe246ff21c010de00de703a281ca42298900d3f8b040142452245911ae1efd082504014fe4240350e8a8e8e43780379c1bfc0de60fe627f2c122c88d70236010490f228a3f3eab048a45af016c83d6c3cde3f620791451f9fb6849f816f08a8c10050cc08b5e0d0d0104911ae09164d0ea37f9214285bc037801710b96418d0196e8dce468f01ad8a17411b00a681f740fc607e7d11cc1fa502ad21ca51bce07000f618916829c814f80f269a0a428722d78f63419813ed4848846f3837f91bfe8708039483a380de006f202ad238d80a82053e0337227f80b7816f009410b9f4faa812211bfc8dff438021bc00de40de7037c038d80e70071e0394815690a7c09fe02842142917be05e542b70134408aa217e0a3c0793429f015690e528de70380040c50b647a7e3eca7d6608028de603800104908dc12220918900d43a2a1d210de00dee06ff03838125c84a10f33a2d38f36c7c2416ae1f374faa1a9b847f1f4b8fa5045811bce07000818812290f2688fe028f07ce479bc2d780b640f374f922379c0e000710039087b0d0a3c07934266814f808fc0a2f426c228382444239808fc794a08029f1145af016c81e6e9a9b4f900104908dc1f2446f381bf80e0004884f9385b60240c12310a8004aa3c4d048c433021c140e527c620918866046efa37990de00de7072781c141d1c092e42a007899171e055a429a866e8200a45811bce0de6038001049122c846e3537048c4250824b90e06870543780379c1bfc0e1f07278379816ae7bf211fc79ae3db80791451f87b7c3dea091642319ea4865fa2d781e6e86340ef0832dd189c86e646e721a341a3c06b8037501ad80cd48500433e019e80a5c0a1e02ad214f83c9c18c83d2a9ea1196f04014f69214780f2684cc026c214f809821e16423f04128f61810050914891648188239808dc07934209229d811fc050e479ba1ae122e6698e16bc1ea71e6f0cbf42b3015d10d8086c2434681a400dd406e003352187062741231201a8745474721d210de00de706f7037f81c1c0b1f0f54024b90942797a3d3e1de10627a30bc3cd418d0196e850246e72347835b428fc0a3c079143c9a11b02db0847e09110f1f4f451e89834686b5851f818c80a601402197e86a446a7234780d2606b20376879f033542c783cd4245d197e9e790f1f236f90d1a06a3035881ba8092a9e7c033522998f17c187488e4299c0980407e0a780cbf4227027790d6286b24346834781b7c0dd60627a41d49a0c122908fa05a81e6f0cbf454fa67cc4efc40350e8a8e8e43780379c1bfc0de60f2f0796cd4dc2d780b6405b03aa3040142452245911ee40ae0a5c78be11cc047d023e03cdd0f269a634323045c8288412310cc084a902a1012291bfc870043780379c0e8a0e6e033722dd82e64698d0c8c19590dcd0c4f483a8245d197e8c2e033521ba90dda868d0349835781a9c04954447814c4271c245d1b7c8dbf4346834780d460d5f024aa223c80742e7d0cc09e104ef0a14783c0087934266011f03c2c86f0071f839fc146c8cfe05fb865486ff0387c1c9e0488426c2283c2ad43139189e86190f000782834c677fe197e86e6434681ae00dd41de203c9a1918143c867c2683051e0ef10793865fa19a40ec4077c0b5821b813b7a8690021b015880d8415e2173c8598432c215848c0c7784189c8c4f483a877310dcc868d06d701ba888042e790c84061a0924865882661ddd8370275e50d2006422dfd1d710b6c2379c0e26071903948279d3ae4156a173c8cbf4e19075a80cd48631083b8196117cc2ede173c8cbf465b232dd0cf40be6031881798ebdc10010dcc8dcf437421a340d200691362b040046df21b810dc4868d034801a4c0d1806a30361034d8d88c2e79197e8fff06272313d3b0a8661030d019f00cf40cb64373237391b9e86e84346834780d20069106ab0359c0d700dae034e01ad80d9c0da7034c81b0c132c0bb7445b215840bcc0bcf030a015240ae885ba02cca165911ac859d02802144427ec2e79197e9654434681b98196c8cb74322018c418cc066a489a0bb7865fa36f90dc0868d034801ba81b9e53ca14ce137611ee04cd02298255d09ec8e17437a871a83752375d0d1a069003600347ce16436f90dc0868d034801a300d8470b20d3216c5116f0b9e434621a490d1a06930360036f80db405744627a2f385dbc1a141a2c055302aa82ab80ab0068902e5070ac09f404004200a2e790cc08b1f0e9722ad8156e055c02af01dd40f3207e003f1810240fca8fb743372180c0e8c8e8e4d2201bc81bce1c3e0f59040145cf219813a0e8bfe0301818000c0407e603b401ff81e9e07a803c081f600ff807fd07ff02edd0cdc8dae436c21b690e8a8e8e434681a400d2606f006f3834bc0d4a0692070f8379821be09b64209213343da410050cc09cfc03f301ea00ffa0ffe08d6a19b90e8c9c401d1d04014330273d5096c079803d081e94e53c10010cc09cc5420181010086c1cd00e7521e980fc80ff7390f1cd743a2a1d190de006f2070f81c2839c087a203f09c568e26270e50a3c17650e65a7159112c07c2423e09578330219b9182e0fdf4e45270e50a3c71f60c500ff603f8a70e50a3c719638989c39454b822dd0d329166313d0401433022c7c397a8751075b01d8c0ecc729e0800840145cf232fd0cc09cad0e53218a00c52062a03d301f901fee065843372726c373410050cc08ed703bb01df41dfe1c550cdd04004200a198139288c1703d101f841fec16b04337236f91d1c868d06f381a301bcc081e421104128e26270e50a3c1c650e420721839141c884797067d03c841f5033e81eca0cc09c560cdd0f970cfa07ad8330271f40cdc874543780387c2eca71ca173e86604310018400c2205dd05df83e3d099809e74e2b8e2f85cfa19810c40066e43a2a71590de00bbe02f081f091c3e0e770266170c85cfa19810c40062d062f017780bc007c94878811f01ece85194266038fd0de05c3a08028746474721bc81bce070a06f30104911ee045412af0401433021fc41fbe07dc07cf81e700cdc99f403a323a391ebc86f206f381c281bcc0412447b8114c4abc2e7934c20cb6465ba191018cc0bb746d721b690d1a0693036001a482220627a0802881f02080104408261c0c460b81d8c0efa07a103ea01f801fee07fd47efa180c163e04fa0d308698c33e80f8f43d9211f0364407bc4237012211bfc86f003849b578d7c213a837f48bfe030182e7d0cc08ffe033721d151d1c86f006f38387c0e7409b648d1013382f2c198137741bbc03b401ff81e9e078103ec01ff01ffc07f243372554c09f40b1f03a2a1d191d1c86f003790379c1bfc073d039001d001c6e1a7d027f03df9364e07ca428e032fd3790868d06bb81b001b7c189e4627a219822209114468fa297c12be0690054fa375c14ee4d0608008917434601a8c103c9110024aa5b140ad2193615df06990447845c8dd5813e4dcf41001173c8660455b815700fc6066e4aa982c7c0e8a8e8e4d1881bc01bce1ba11edf066043a801e943536866e4aa981d151d1c86f006f3837f80e7a0e3734fb040045cf232fd37148629031501d941dfc07f0432c22c7c0dcc86e8434681a440d1806c3040f244400ad22bbe0cc09b0c03372554c0e8a8746474721bc00de40de706ff01cf40e140718039001d001c6e1a7d027f06c9c36e096b047ef23e390dc0919334c70400448ba6d4436588440022081d550ebc8756451f82c7c0c8c1a6343732373d0d1a0690035c01a640dc008b64627215180c321b56022b09578246223980950051144c704f682002245d173c845e045f022fc0926080f076f21de50ee08a3f031a02c7c0c8c1a634373237391b9e86e84346834780d20069106ab01ae01b5c06ea035b01b800d860510428123139320684d502fa0996858f86c880f7287b54d309a6385cfa11f00a328a2f42fe8654851f9b20888819038200218d0196e86e646e7a1ba134c2068d034801a441f3e068c035181a640d86081e488805b1415de8428116f0b9f4330218b418bc0766077f83fd80fe28b1f0d308698c0f92847c028ca38fd0de00dfe0244211b834ca1efa09f41aed431401d981dfe07a507d701f8c1fec0ffe48d70f678330219b92aa60745474721bc01bce0dfe070f81cf41c6e1a7d0d68a2ff8136e84bc030181ff81e9e07e503fe03df90fd88a5e0bf2a30bc089216f51b5d040045cf2471135928ab702ae03dbd163e68c6122e9ab8424a01d550ea88a3f031a02c7c196e86e646e7a1a340d200dae037501b8020ea443235361ab343be03bf835101dba197e9aad0d4e219a41eee9a7e0f630b9e465fa18a40c5405d207b321961163e06e646e7a1a340d20068c0351836b80d3206e0212f1a7734e10400448ba2e7912dc04b9076b01e540f228a3f031a032dd0dcc8dce4346834780d4606b6024aa11a42814245d34ee8493076f228fc0c680b1f065ba1b9923a6373e147e695e08dc0488423e027f8201899f50a15119243db23e7d147e0634058f8698465bc3c7c0edc0f5e458f8698434c607aa423e0122108dc07a9451f818d065bc14780c8c32da0dcc86e8434681a440d180dae036184440bf5431fc8a4c12a42ad4245d0c680cb74373237391b9e868d068f01a400d460d67035b01af4092a96c5052f811a424b82a7e163c1f6a1ffe0574436021b090d1a0690034e81b400daa06e0091e841d40b840b3f459f2191823d42e7d0af285fa15ed0b4e05b3015d10fca86c3451f818d00d2206e8196f134023ed048c46efa37990de00de706ff01cd40e0a09164cad05ce848b245b08a642c7cc22c12310cc08de64a1a2379c0b8807050747045312dc824ba196c86e643468359c0d7004fc143d040142462658c0824846e0ca2a24591bfc8dff437801bc80e060e36038f01cf8125c89fe028522ddc0b78050842628c7e8301918f830e829983354245d197e852803ec2343c54fc100108640435103d196642c225b152eb8363a1bfc8700438121bc01bce0dee039c01d141cdc0744325f0400448ba1a300d4617b2103d17e5231f0449061784e6853b866a872ba1cb10e5a86f006f381bd40e700745073701d0cc97c11d014ec143a185c139233708d2f434c234d90d1a0d1e0349865191abe06e20223064250a94139a08b8888f30050dd72e370dee073b109a870fa1c410e2286f006f381bd40e8a0e6e08a621d0ccac42e790be4265a1a5e869a434681a440dd406be0b8d8a9f830a91918497892e8200236b90db4868d0349834bc0d24045c4447081e820022e79330a045c4447020790d188d1f434921a340d20069306df0375c0db4171b22c90b9e4697a5dad0d1a06142323040045cf232fd0bb0060d0307018951b7c86e0437121a340d200693034601ab41a6c081e44d7a106022e42e7d0dec995746f70303c0c0a0e760bcb0b1e2e65068d0351849582462377d1bcc86f006f3837f80e0a114c448b21278497445c450f45c242e6c377d1bcc943443780379c0e820e8e0b84914c83462347d0d1a0690069f01a94995424b90b885b920992207a324810020918914c42e72379c0e6a8736471b81bc00de409fe03818383c2de0092e423804a0844785d483614225c111e12560cdc899f064f192885cfa16c40b9c85cd4b84a1814181e17960cb88c770bcb0b6602370916834605ae440f42cb90b3086700b7504864487211d4b88c18545dbc245d1b5c86d8434681a401a7c06a531f90693036d0bb7865fa36b90db0868d0348036f81bae107509a0913985cf232fd0c1a060e0c4d08cf02b1171385cf25f942e3605784577a313d179c5f9a092a921b023a848682002245d173c8ab702ae015780eb4077507cb01e211f6e84b00437815d50d8086c2434681a400d4606d0034c81255116e847504a70b3f82b4881e82002245d22f4845c4c63a1a340d9a0da60c5d06338103c911443472128c129c0d1e036885a08477015a4112e05a14853a1b451a3c1a92122e86a30368012550946094e0b410d3e48c217e58c5d0207911dc0569022696ab820023ffc111c04190417816e82ccc2e791ffe08ee02b481134090c85c202a601689189c8be6192d189e1f3f076203af244f51a5e8699434681a401b5c06c20bf297ea8200215e115de97ea42b1015a4829c1001122e8b9e4258061ed0d1a0d2f069f01b001b7c117a422e215e115de8428020c82079222886924251822780d260486436d015302fd40561062722f9c88d4245d173c868c0351836b80dd404954b8d861990d328d364bb5a1a400d2606c20371015e115de8c4e45e702f9c5dbc1001122e917a422e2225c0946081e420c820bc0af091c609070b9e465fa18340c1c062546df21b810dc4868d034801a4c0d1806a30361034d80af08aef42b111438893044a80c4a93c121bf0e9e03b48463d2eb65f9608008b9e465fa60750bb40bb60315031580cd00765077f019941ecc87f04258021bc30048d2f434ca1a340d20068c03518353c0da006d503500429d08ea053c02270120d0b4288cf02b30441440f42e79197e97fd42ec017640c1a060e060f819a40ec4077c02e881ec50960086f0c01234bd0d328d36434681a400d2615c5035001b88090c854c0c4d08b7422e2429408980446222904004bec23ab80ee4079507cb03d591f3e84b0043785f882fca17ea436021b090d1a0690034601a64bedc2e790af08aef42b0815a05dbc2e790c040600176f040046d721b690d1a0693069781a48116e845c422611a58bc8218080c0004b0043785f2108008b9e44b7012e00f348c2f02248117109ca97500d310400448ba2e792f6207ac07af21d500edc0bb746d721b610db49779434681a400d2608cf069781a940d24081e445ba225c24ac1001122e8b9e4bd122adc0ab8075a03ba815d50d8086c2434681a400d46069921910400448ba2e79176e8dae436c21b690d1a06900349834bc1a7c06a50349044f421be845e045f0483865fa21bc2f068d2f469b25dad0d1a06930617830b80dd406e2089b07ae8bc005df52efe1e6a0fb484490258045c8bb081eb91dde075c231f091746d721b610db4868d034801a4c1a7c06a5034901255243611f9023a84838697a34d90d1a0693037501b88b9741005173e84ba04bb04d8855f05c610af0971b498b86c0834686a386d721b610db4868d034801a4c1a5e06a5034910df88ba845c88890dd7868f0d5f8346834bc22e44ed0351c22d90d1a34be173e8660464f019400cdc85e547472379c39d419811bbe8de643780379c0e920e8e2a2705930b4705c30b9906fe0390828bd0a3086510901041242628a178617811242814161211ce121a2e36313e1bce3a3a0e8a19ba0f06846c048b25c81221037fe1d1c066e473716a4835881ba8204219aa08028b9f425d025dc2844158040f432fd0d0c43d60d1a377a0b1c0c2f055f13bc826609e68473881e82bc24718487423b8119e4452159e207a1c3e0e77060b09b68395055a82e2066e8330232f90cbc8676067f866e834681a400dd406e00335230b8627c373c65b436f91b7e868d068f01b101b1e057c2dc104c20bcb09ce43468d5e828421429098431fa080286f1038f01049107c041e0a1104d202b7085f824621c141c2c1165125d05bc0cdd0d9e434806c889da0c4f855f058382f5236d91b6e868d068f01ba81b7e479a08028b9f4310037980e000710071f01cf0082484c10237026dd233e04d84244230590a280bd7142d0c2f189f091744af812b824ac37f90de038fe0802902a0245213611bfc84c1220f10a10915040045cf232fd0d620dae05dba43d0183e138009e30b9e465fa18340c1c189218cc16620b84168a0d1a1b0222d0313e136e919f030485e5825816a382e305cd820022e792d388405020402e9c175c563e173c8cbf4b38859f42d10166a43070307c0ba205d40312257d11b7c86e0434681a400d400486448721190ae2c1001122e8441022101d880806080e0a2d8563d186e118326b30400448ba2e79197e860d0b35211040884040304070516c26b6563e08008b9e455b8101808120ba602eb150382002245d244e048644872592108c80465024c0126428b615f4461b84d00103c8429021504e4d0c8216524a33a1a34197e86ea26831325431221a341b7e86e0468f01a400d54119c04bf9640865fa58412c4c163b0a8504dfc0cd486312b7d0dae087a027390c4890561abf0400448ba2e790a88053209b704c8025e404954a1b8128c08e80475040f226fc106c141f09dc02edd0c4893b41b5d061502708245d173c8cbf4a85058250d1a06a30358836b81bbc049545dba43d00a7804a30252830b809e4866a42fb067d8af4a580c2a1416094346857150c2657ce197e8d77037302a7d196e853d2419040045cf232fd19cc15f3434681b98196e85e609dc0233c2be8934009aca213840f456cca784245d173c8cbf435181ba82b8a84954335217400946496a0800891745cf2574526dc049544738128c08e8047509218575d0d1a068c0ae2a20790ba00836285b0cbf437304c94196c8cb743389410865fa542826fe066a4adf218c02b8a868d06bb84c94153e853c27810917435181ac41b5c0495487a014f0986c32dd0dcc8dce46e7a1a341a3c0690035181bb80d7a1360153f040045cf232fd081004090ad0218340c1c06660312236f90dc0868d034801b900d400dcf024324e1865b41001173c8bb74913836b91b5e8486434683478085208ee023b021380dcc06b20372840849c2c1001173c956c455b8561029e0896f025c01e802a86954a2af9040045cf220580ec40bb74913836b9272c243a08008b9e4a78225bc097007a00aa1a552d0a7a0cbf423304ecc121c8cb7469f21a349b0c1001122e8b9e4a81a25b812de04b803a801e802a86954a0aa5a14f42ab2868d069f03578121c8498201d0cbf4375019a90c620cb7423313b3838ea1c790de006f2038181d140e5010b226c514d7153f0917465fa151009320a660487254c069f4245d2a6a0cb7437321ba50d1a0693035181ac40d4404954243214f00946277a197e86310a89215102a58868d035881ba823ca277e122e8cbf4697834f81b7c04864a8e019a91bac86ed468f01a4c0d640d4e04ef2128c24ac245d0c3a062444efa13880d648d1e0352052ac24ac19e0337432fd2a14066a429e81874153e89df491f0d77848ba1ba90dda868d0349835dc1a9c534e0800891745cf232fd29e288170220811080ec40bb7492d036b90db0868d034801b981bae1228196f14e6020022e79197e881e4346247d90d1a060d0307036f831241001173c8cbf42af03efc291294d443188519d0d1a06ea0335214f429ae0531153f06bd434801a808fd418c4a68c12550a782a7e122e8cbf4a62019a90dd486ed434681a4c1a7c06e606a70121928d632da0a7a061d048ba52a90d1a0d2f069f035dc1b7c06e6024322a7d0c488cb643218190809c414ae434801a941acc148b092b0917434f023d909461166122e86a306ab01ac4092a949909bfa189125ca86e04251811d00d2010214278a265d0d5a51a2122e948b054fa1af50d2006a003568373c090c8cb642518496109e284e0135f04e1022704f1848ba32fd196e86e646e72373d0dd293b34346834780d200693035181ac40dd406ce035e81b800d4404864233012550a7804a3054fa51b00cd4861d0914862489b78cbf824aa11d008ea5042137e26be1a7c47ea122e86e0437121a400d2606a0069b02439093011720800912a103d0b9e42e8017440ba40ba605d384eb42416048644872502d080089174407023b808ec1437424c850f8196e86e646e72373d0d1a0d1e034801ba80ddc06bd24050b9e4318017982802137f0a080cb6827f051982002203811ce4f021bbe8de643780379c0e6a0e8e21370a5e0a010400448ba482c090c890e4232010682780853c0251811d008ea0615283f13170cd51407431805004196c9410430e818911b7c86e0434681a401aac06b10356826bc92c432fd0cd4864c46eb23478372c4f449fbc11711b1e8d1e0d310400465ba4fed0dd2841a034993ba83732373d0d1a0690037501b8092b432dd0bd48dce468f0db782002245d197e84b009f3a14a00a520a9f46bba1af50d1a0690034601a80103c88cf121d0400448ba482c23ec0486448722079105e046409e02128c08b28d2f434ca34d90d1a0690034981ba81b9e06e2092b0cb782002245d08800441022101250096004594697a1a650d1a069003750373c249032de0d261b8a23401b8a122e923b092b058e030a015e122ce313e0d44243a1a3c363e197e861d087a244d033541a346df41b990dd2868d034981a8c0d444e8608008917420601178117c049303be03bf899bc1a340d46486e24301225090d890e8200220d80832090e48bb845c85cf217a0179c0cb748c10c4f834681b980b2a32de196c8bef437321a3436e415a411dc0aee459fa415c36041bc50de41bf6141c146a0ac4207a08ec4e120c9832da11dc193218cc17aa0d1a34fa0dcc46ca109e277e0a7a061d0312236f90dc2868d034881a8c0d7c121b153f0fff03670369c0b742cba19be06720b2d0ce70b2d0cbf4351a35390d1a069306df01b980dda0624465ba18740ce219aa201a156a0dd448a2122e853c02a201255093419d2186e134c05cf232fd196c8cb742fb0190409e086b1435921a341a3c132546eb120c865fa1b991b9e868d034801ac40dd406e00278a18910a7a0c2e0cd50cbf43462347d0d1a0690037304c951bae483e0d1a1a32244e1216173c932c45f3032d90dcc86e9434681a4c0d4606a22655121809128486c2434129054fc1198103c88e7092b0b9e46df01b980c488be6196d0b9e465fa4c580c488be6030d032d90cd486e6434686ea865fa36f90dc0868d034801ba81b9e066a43208cb6825184f1840f211d408c8125608008b9e465fa18c00bcc05e802f484bc823f212e549738207908540aee436021b090d86868d034801a440dd406e0037412ea865fa1a311a3e868d0348036f80dcc0dd70312232d90cf419aa0800840225930cbf496aa1a340d4606ea090d819a9090c86a0435121a400d2606e00374818910cf432da197e8d3e06df01b98090c8624465b2486d0cf40d4e433521a4c376c32fd254612b1095e21a340d800dbe0373015e115dc8624465b21634947c245d0d460d7e090d8125509480475054fa1af50d2006c2245f0cbf44af01190121c8d3e435021a340d2006ea035e81b800cd48a9f433e0624848ba152425348499049b02439106e8d3f468f0695865fa49f00c488c4f42c684a250d1a06c0037302bb9196c859e033d02b590cd48d7f468f0dd6848ba32fd0d460d7e036e81255187c8475033d02b58196c8aee48e286e88200236f91b7e86e04346834780d2006ae06af81a8009b8090e441784e582002245d173c8bb746d721b610db4868d034801a4c1a7c06a503490486c23f20486448721198245612560a7404fd0a03053d030e925488102190c4cbc2e7923d032fe173c84f14358a1ac90d1a0d1e06df01b981b5e0624465ba17985dbc2e79197e85e60318019a90a7a061d0312213c51b7c868d0d63061e02c68c4e85cf232fd0d4686a546a721a340d20069306df01b980db006ed23d5057845772163456b431985dbc239c119e207a09c213c60c6219aa24168c37065fa34f90d4086a2434681a400d2606ea037001ba49084245d12bc04ad092b0cbf4351a35390d1a069306df01b980dda0624465b232dd0c820cdf0cd50b9e469f24615173c86a248f221a4c0bcc06e9196f0917465fa126409340a9f429e819a90c60454a08cc243a080088670437081e85cf232fd0d188d1f434921a340d20069306df01b981bae06da065ba2edd0bcc063003122187433542e79197e8d3e435021a890d1a06900349836b80dd406e0037482edd0c488cb7430e818c033541a340d200dae037501b8088dc100108620434103d04b0058f821bc090c85784350a1a44361c1f940ed007fe07a781f600ff8078108c907b485cf22d5c0af086c04361a1a340d220dae037402edd18cc32de09b089e644e784dd8301919283f281da00ffc0f4f03ec01ff00f02118f0f690446103d04c50262053885ff0130c4dbc1a4c69b42e7d136e8bf609b10400468f81ab42212207a08cc1256163e086f08bd245d82bc41a406e7c2c7c8c7c36b85dbc13744f3c431c21ac10df4697a34d90d1a069306d701ba80dc4446e176e868d1b5d062448b10dcf83220bb783188cb78258021bc22f49177121d0561176f04b0043782c7c45bc45d435041b090d201a6622de373a0d1a1b9a0dcc868d0d710dbf468f06ce86f381c144974379c38042e7d0bf205f80d090aef437021a4036142e384abc2edd0c28313e0d201b8220aa24ba09188660438281ca41cdc0e8e08a6224b90b9a895605c78156919de19ba0e52156a0c2619d20ab485410cdd06830cdd0de70e530b8f0cdd0e6e0747040342e742e7d0e74074202f2a19750bf232fa08008917440f21255085004ae116f0400448ba11000882116a197e9075087a8c4f883a866a82240495836c21a406ebc1bc039ac10050e6a90674378010e410ee441a19bc19ba173c8cbf43462448886b42e79197e86a34863a1a340c1a060e206b0b9f45eb017b465f414f44efc41d488042e79176e8ad648360daf823e815084abc1001200a245e0d20347e097820de0800886620b1109a0cbd057e15ef0400440b01d948804263c4d741bc838f41bc01bbe104a08008fff02b4810a80b80253e173c8cbf487d2183821e890770cd50b9e465fa1895189c860d0687066a85cf232fd0c1c42de173c8cbf431401d981dfe07a507d703fd8218e10d6086fa34bd1a6c868d0349836b80dd406e221790400448ba432c103c844c0433022dd214a095f092b0b9e465fa1a311a3e8692434681a400d260dbe06eb81b6885e4245d086c10a30852849585cf232fd0d4686a546a721a340d20069306df01b600dda107503352343820ee0c4e461b8bb7848ba1f5024ac16b07874426826cc123109640967125d07034382a1bc01bce0741039d0426865f4111822e4245d210c32fe095c044e116f095f0222845c86ff21c010de00de703a2839b8201a1736173e8608030305e582002245d173c8cbf48428207908980866045ba12b812be0a9e0627a31390c180c3705dba19a024ac1001122e8b9e4220011040ec40765045b22edd153c0c37189d0917465fa124c335434380c26313e0d0c061d189d040042bc215d110cc081e456b21a391a3c35fe09148916447f0237820942e7d0e6a8e6e43780379c1bbe0738038001c400bca89164303041384db410d80ac615e2086c207a0d1a1b421a3c36fe0de01c0e176e881e436d21a4c34941a340dcc32da08028b9f426802fd80824883f136f049e0b9d06f006f38377c0e000412447f048a8200a1c000e20103b448b220fc26c410051bcc07000209211f824541bc06efc36f8312c17b026c414c00a382a7e08028de6038001229122c847e0237041282462387d0e2286f0037a81c0c0e02092e423e048a829e8187427941005173e8de60388038dc1c7c073a026c226dd17ec05e545eb8285d0a12846e04ff22678209413e4271c4010330410051bcc0e37071f0104913fc046e0a111002103d0689068b066e868fa1a400d4a1256

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16902 20997 == neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16902 20997 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b102 : f 102 = false) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 73, 85, 90, 113, 169, 193, 204, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b36 b42 b45 b56 b84 b96 b102 b103
