import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 10939949187) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022322917507))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699))) (.fork (leaf 8247209713667) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42334217805837)))) (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 119691183188135269272494218) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367)))) (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 9346855575561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84022336846697872777953286))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 18143619768329)))) (.fork (.fork (leaf 18143619751945) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875298439))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447385737))) (.fork (leaf 128104984289417) (.fork (leaf 128105521160329) (leaf 128152926073696271925018760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 33538124898317))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743823))) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))))) (.fork (.fork (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325524299797))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 99517816152213)))))) (.fork (.fork (.fork (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702859460757))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 65425170161715) (.fork (leaf 65424633258007) (leaf 34638307581975))) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015642841255) (.fork (leaf 100617327796375) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 97926090784102505085681668))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98530627489893313900199942)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 44535120453641)))) (.fork (.fork (leaf 44535120437257) (.fork (leaf 57729259970569) (leaf 57730333745161))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107132035271) (leaf 128107132035269))) (.fork (leaf 128107132035209) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274))))) (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 51132727140421) (leaf 51132727140365))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589))) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 121509793800333)))))) (.fork (.fork (.fork (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1712209) (leaf 62127843418185))) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 140244250453817950360633488)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995624981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64327672045637) (.fork (leaf 64327135043605) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 121510330785941))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 47834326425623)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 122609976631495)))))) (.fork (.fork (.fork (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487))) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622509769)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (leaf 68725718491165) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))))) (.fork (.fork (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (leaf 123710025179297) (.fork (leaf 123709890961569) (leaf 141302345474257)))) (.fork (.fork (leaf 123709622460577) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442787)))))) (.fork (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (leaf 57731273482279))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648))) (.fork (leaf 1925227) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670))) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 149311710749391465442033838) (.fork (leaf 1974385) (leaf 62129856913489))) (.fork (leaf 62129856716849) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 66528440393817) (.fork (leaf 66528440393785) (leaf 66528440295513)))))) (.fork (.fork (.fork (.fork (leaf 66528440295481) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816755))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337))) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 4227373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4358455) (.fork (leaf 4211007) (leaf 4260159))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4276551)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4342091) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4342093) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))))) (.fork (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (leaf 4456879)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))))) (.fork (.fork (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))))) (.fork (.fork (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424153))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4522461) (.fork (leaf 4538845) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))))) (.fork (.fork (.fork (.fork (leaf 4489709) (.fork (leaf 4506093) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1335435) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13690830859) (leaf 13691347020)))))) (.fork (.fork (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (leaf 14362001419) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))) (.fork (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 942099))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11677319203) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))))) (.fork (.fork (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))))) (.fork (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 14698528846) (leaf 123159127523406))) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 13825368142)))))) (.fork (.fork (.fork (.fork (leaf 16309141582) (.fork (leaf 117661971955796) (leaf 14698578004))) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))))) (.fork (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15033327712))) (.fork (.fork (leaf 16309289056) (leaf 1990763)) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9b0bcd857cc17e617f304ad87aac14d625489214c200429a61d5305a9855f438c608330a118504c3e46089b05f9871ac2fea09210aba4d726100214d30555821ac2e36159b12c482d4c142a15f10f78879543d0217330ba085fd42aea1f230bd58508c2be620c98a2d820ca7e9314d304258712c2c961ef305f98202c2e36159b0a0d8596c7be1254993c485b24529315f10f7887a042e822e498aba85fd26c93080105d887ec43d0214b5049085fd27893280904118d12617160bf3044d87c8a50931e490ab4879a42d913f8984258be263de637898b8d87c8a4f131e490a69850a438521e550b0a820cc38c608b292c4c20042b160aab0ad5821ac2b361d5305a98d22417e61fab0a0d82af42afa3af10bfa4d22610021e490a698712c38b616c90ab48212428520bb10fd8879543d0216150490820cc2fea1c630a5a4e42610020ba1053087a02421314d30b79877cc3fe61ef305f98202c2e36159b0e2d8286c7be134098e31890263e46142304194a02629a6158b05c587e2c3de60bf3040587fac10b6089b0fcd8f7c6157a1f2305a98508c73e31c6304194a7c63caa0b8b05f987aaa7de31ef305f98216c11363be09d78c248455e309ad0aba4cbc6287a16fd10784f3c610021ea10fd087a0249e3178b1c78c5fcc14d528f1855e8798c16a520f184fe826ca7ee308410450873e26ee31fd90e7c8edc63d72093895b8c22443d013371854c872642fc93d7184058722a5ae3143d0b1c82c0c3fb139718400877cc2d9634e10f404f9c63bf21ff90eeb4d9c62e9a3c709338c50f4176a1499052687df42c713c719c308b9847ac224718b858722c3de6080b042d8726c77c12fb18f7987faa6f631f2313d8cd74417353bb1850982af257630a6305a94cec616d21e611cd889ac4109135b18f86871324b631535055e4e6c616d21e610ba6828c24363090f0f0982a3a5d631eef0f09826fa4d6324b105c54eac62bda09610ea98b2c42bb13cb18bf987b2a59631ecb0bf985e6a49630bf304454e2c65e621d9a9458c5d343c6d30b18f798566a4163159b1f98c7bcc2e552f318af9873aa6e631c830e1c49cc6138609b29d98c24ec49a216db0bce8f4c6114e083c9698c736c3b7617c89298c736c157539318a1e8540c120609729098c74843e613e318e69826ec2f76175b04ed85a1c164e15e704ea820f43fba179d12a84e0c612921c691ca8827542f3a1d87041e8276c294d3bd18ffa8226c17e61c6a91e8c2fcc11360aa296e8c57643cb135d185f98226a4ba328210be44e74612921cd30edd8261c3e4e1ee7192885f243fba1c690bae827543d6615329668c736c130e09d49268c252439a60a3b049d85d6c2db609bb05738229c2f9215330bae87f7246a3166b04058272a5aa31cdb0f1d4d5463e2a153292a8c79cc2a65395184a48734c2eba1c690a998275415ce26518bad85a1a74a31cdb0f934a9462eba15329928c7c9c3dce3c519600820f258a3143d0b538239c38fa28518ba98540c11a520518a00850f4103217170adb8553c3b9e0a0f0b0285f845d821fd90e6d853ea732308010f2487a042d92162104b4828c26d231e490514858a411652a91840a85c943b8922918fb087b8410812c918400879242c221e110a184a24610021631051882844399e3b109b88c9e8429a52711854885b2276231fbf12088f04411ee3d609e88c506c5a230bf30e2d4d44612921cd304dd871ec15ce3de09088c2b9c7c23175b05934b84628020b27119085d6c29c215e11470488463a6615329e08c534c2de6301117304904629a6084b1c308c0463de6174316204ff86287a1f7d057e8234a4fc316150abc4ef867e4220e095f0c2af42aea3721040d4f7862f9215331af0c58244bc3089505344e786100234010f244c78617e61df290f0c5c2c39161ef304058216c39363f210fdf8838245c308010ad08c88259c31f5710704d3862b3209d89270c236c2e4d38e1846d8581a51c30b5b04204c3863cba1da89070c534c114617431dd04dd8616e6083293b0c534c2e862ba095b0c200417d217e904bc4f58610021e491e3087a042ea215a105188e6843ad216c89730c534c2de61df30f7982fcc2e361c5b13d04f1863c92146118d08e6842d9138618a698212c2c961ef3040585c6c2cb627a19f908ee864142083295d0c208c157933a184a4853a42dd217c896d0c22442c6135a18f248928429a539a184b487d44146131a18eb487c442c613ea18a5d82aec2eb61cdb057387c9c65432c010fee48a8629c61c7c9e50c50f412860a430e3e492862fa616c89c50c792429a61cc904194828616e60aa29f90c75cc28461ca29b90c57cc2f552721852485924121233218bb8821024643143d059387c9c2eb61cdb05ad8729c157614fb0e3e85924148627c1051c4e88628c20b3504064c88628c21e809110c7bcc15d53c218400829d43b5a1fc10ffa4e0862be61f1a9410c5d6c137530218f408286c10161ff297e0c7bcc2b361d5293e0c5004287a08d90581821043d82163896e0c2ca4107935c18b21828e24b83175b0e6d82d6c157608410484829225d831ee716008c3024d831401055d853ec598216490f6087f62598314010a6d82aec10821e0905244c3063c761dbb0f93822c43e6209490fee820f428d21f290be44f506129216e50e8c8da0439b61dbb0f7d84fec130e1ee70a9c8b004177209d50bc8874542f913c418bad82d6a5883171b04514d106394a14430aec4e10611ca0b250f2a4c106280214db055d829242c921e091dc0c2dc410812b8184a487dec39f6175b0b6d826ec2d7617c905048292263031df904bc486062c2a3e818a1185de25d031ce50b5c4da062802143d0a6d853ec380e1e070b5387f642c720b030e3e823f43a8a1e4505b8874146e031759042049c06280209490a1e87c6411321c7d0e5385a9c3d4e175b0e6d8276c14761dbb0f6d87cc44c0317c90e688210254030815054a824142d093c0185fc822e2580330010e694d0063d0216c90ef982fcc389530018479873cc2a65) (ReplayFast.packedGroup 6 0x1d4d12d24f2d610021e49146a87a047e6a08c90f348a02410913f358f248534c446a159b0bcd87e6c3de617f304058742c29961c2b05d5829ac3f16080d042485e242e9a0b950ab48cd542cca3b18911ac534c16a61c630ebe896942e9a1d4d14ea8562c17161ef305f98216c11361f230a11820cc3c9214d30a32871942cca395494eac21242f121e9505ca855a43c9214d3116a859947e922b28916ac534c71aa1ef31d8c8774c72a938d58fe58d49251ab16f304f987bcc2be6158b04358566c2f562fe50bc44cd563f362795040587a546aab1f8b0424495562be61d6a9caac20042de61d0b0a65870ac17561e9b0f4089e543aa60b530ebe8e15450aa178912628762a70ab08d104bc4a1563d8a09130f2c826b42bb223510bfa49e562f361f9b0bf98202c3d960a6b0fc585fd42f1208d10aba8c6046e4a17f10f2c858647561269584008792429a61fff10848fd2450122b290b088784412220a010a8087524615227e5042485e24172a34151654820cc16a6159b0ecd85e6c3de615f30bf982eac39d61deb04ad829ac116617f50b4e855d43d5a162c9a0ac216c28b61ef30af9821ac2b3617ab17f2c5fd455e21d5293f2cf7943de62be585458566c45520b529ef2c534c10b62ca9041982d4c3b3615f304158daa27dcb1fff0f3885a744dcb08e504594eb9629a6142313b088b967a2208329e72c70ac3fd6276105bc493963de6171a9c72c566c3f361ef304058212c3f1631649bb2c20043c921c810e5882ac439921df70ffb8f4126acb1ef304258a12272cb3f891a248c5965092084890b2c566c17361ef305f98212c11363e790f914c996100217410ea0821244d6216309232c55f470cb0b531432c9ec4154530658400879243c22091105648b2446152170b0e4587bcc1016085b0e4d8b3824b4b080d1cd2c8f4438d529a58ea98780c2b361ef3048d4ba96280232510e6d8536c10820b910458828ec1276175b0b6d82b9c114e3c509852c736c3b8d20a58ef88bc927e4b09130ea94bc9617e209129b92c20043c2609ad0fc485e243d2a0b4116e88c6026a4b08010e5c852e412820b950424484963fd63e258f798562a5c4b098b0ec5851ac3b361f890bfa8754c135a14089612c51c410e20b629212c28842af138258b0a8508c3e46171b0a4d87bcc2fe6084b04d58a1243ca933c58a7285b22478b17c904ea89944137535c58b31820ca4b8b1f0d0a264e71629a6084b0b2587bcc1016171b0acd8596c3e460b530a1185ccc10653cc584f885b22598b1cdb0a6d4d316580209d49262c57cc568938c58e6789512518b1e950f348a124289615f30585828ac11a2318095a2c20ac297133458f2482854392a16c90e14822ca4a8b08010f248d2e4688a1e11048887c5c3eae21a91d22c208c6f621d530b01875e44d0a1c2a9a22c20043c92248505d08ea14447236851c84872c4156217490edb8f12410460b890f4a8dec43aa616031ddc87bcc3a161c2b046885de26d0b16f31342c7bcc77713a858a6987a8c3fee0b531c848566c690b1ef30b794921629a62a051b82888e43d461ff71c8282d4a6e0b08010f24874f45a0a1cb10edb8f416789217889682cd81410061d531c82c566c3f361ef304058212c3f163a049b02cfe2468923a05942487e22540b08010f2482ac4480a26f89602c20cc102608729202c200429a61ea30b1e874f416a6159b0ecd85e6c3f361ef30af985fcc101616f3042582eac3b560a6b0fc58a1241092364914a48d6824df31e490a69888e4387a3db91ddc87bcc2de6084b14248f9e43e4634490f8d8226c293608490af982fcc2fe61dab0e3582e6c1356364905a985b242e66217984d4879527cf308010f248500c10061d530ecd85e6c3f3615f30bf98202c3b560a6b0fc585fd4109217411b248dee63d021ef10b644eee62e36159b0f918200c3aa53db98a698bae43e4608030fe18754c1066159b1f5cc7bcc10b52eb98a6985c6c11361ef305f98216c1736083304098754a69731e490a6985d0c11861d570efb828f42b5e1f230b8d87c6c11361ef30af982fcc2de6084b0e15876ac17161c6b1c848a1243f1208491b2485b24135232398f5482de2447321a90f8b876dc42d238d905a98566c17361f9b0f7982fcc101616f304258746c3d56089b0fc58e42450921f89042487c8c6db21c2290ecc7a042be20bb10b644db6610021e490a6987ecc3caa14290b6487bc43d02174115744e366100214d30e31855f43afa2e591c848c16470b21e81049085fd410d61c6b053587bcc17e617f3042d8226c2f362c58972cc534c2de61df30f7982fcc2e36159b0e2d8b1663e4634598ea9876cc10653859840087004693130598a698c6643de6084b042d8a12410661f8919ccc2e2c3f160bf304058226c3f3639998f91876cc3aa531998a698562c2e36159b0fc487c8c3aa628490ed98592c1066080b0b2d4d26629a62819108c8ec643de6086b0b8d8566c2fea31e90f914ec663c92084b05d58a1242d9209a90af8879543d560bf30e358b922423314d30ab482ec41092158b05c587bcc17e6085b0f558226c10661e550fd987c8a50331e4905ca8cfa428520a290424823043b1615f30a054cfa629a637690f918aba43de6086b0acd85fd463d31d5304d6876cc2aea08330bd5857cc28b52ae98f248534c10960bab0e8d85b24384615f10ed9855d43aa617f51c7885e6a6ed308010b8d87c6c11361ef30af982fcc2b96082b05c5878e4109209410e5c485a610021e490a6982af43fd6141b050d87bcc17e6080b0ac582aac2b56086b054d8566c38961ff305a98a12472121f8904248d9242d9209a90f78879543d0217330e42851c416c521a99fa48f124421232a89b54c7394157126a99f408704c3cb12aa99a048534a655308571d9448aa63cc609630f384b2a629a61c631854820ca71531f910be44a2a6282608729854c585428463f298f9182de42e3627298f79870aa765308f71594c20043c9228491c8487e24109235c90f7982eac3fd6085b055e890a43b36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1feb048d82af44ec21c750f014d18e280209490a1e828f414fa1e630a9a8ca8c2f921d150504851a413aa17dd04f2871741722084105ad87b6c2eb609db0a5d87dec3d4e14490e3e821145ae132a38a00850f429a61cd30ac887b94108209d505ad87b6c162a175b04ed854cc3ef61ea70e99871f45ae20a190bbe8586c3c361ef30af98216c3e3624089711c5004287a15230a6d82aec29f61e0705d3821043e320b710b1c8b5c43fb214490ea18509411fa154493e1c252439a61d1d058e8537c3bde156f0eee8269474a2304094e1c7874143a143e90e1c2d343c6d3ec38f24875a412d216c89361c2e9440a13ac38a5d85d6c120d32c38bce854ca45873ea105244f30e100214d30e1587fac157a276104618909416f13f438a6985d0c3e4537438a16822d24e871e630b164ed0e2bb20bf30b654cd0e5ae21c7c91a1c20043f12084910528b10a4a871f9b040587e2a52870b9d0be44c50e2d4e1c7c90a1cef4415453e438ac5821225c87163916b88990e2a861c7c9d21c88842b352a438b6d8229a64871f9d1d984890e2eb208990fec4b10e584a1e809a21c500415ce1ee70bad8736c147614db04588de0e1722084093c1cc80c16d22e03042b8d60a4707083d1088854ca5b0716430e3e4d60e5092084b0e258592c3de60bf3040585c6c2b36141b0b2d82d4c59060a3d15544f20e16ba17c89641c7c8c12be27609241c252439a61d15058a85f242a6617bb04ed8579a4e07175b05734ec0e120e15070e8385d6c11b61cdb050385b9c64a21d45160082e742eaa39d09701c200417d217e90e8b82c045189320384008e00c3c020b01049e85cf458b938038a698cbf463fa24fd0ba18230c147a153d0f918f2f42e36089b0f7982fcc17161f89042482ec4707931fd8400879243c2209110500854046bda3a45162e4cbf6100209010b80878f4167a2c9c927ec792478921f8904248b9f4176217b10414850a46bda3cbd04118eee43e461ef30f8d8226c2be60bf304658e5c42a32307c973ec200429a62cbd13de8e674704a083313ee8718c753a094105a0888f460fb1feb13b08fef62d721f231bdece084105527bd840087924392a1ce51ce28f6e45cb216c91fa687aa413e215f10f4082ce42e82394d1d7282af43e4624e50ff548af638421e809e5ecc7746c392cbd8400879247c7a39c50b6487bc43d5209f10af88c2a46a7a1ef30b798e0f43d021c3d0ba08f9326a7b14d30acd8eee43aa60b530b998d6327c7b14d31cce8e094106627dd0e318e0f4447b1ef305558eee43caa243d850a8fad2707b1e490425870ac3fd616c913b082854647127dd85a98566c3b360b9b0f79857cc17e6084b04ad87aac668a1e5498eec200429a60b010b80883742e8615d30f9185c6c11361ef305f987a6c17160b9b0fc4882943aa520dd840082af478921feb040d87e243de615f30f1082fc43be21c210acd828ac133621811f924857668ba0aa29f2ec534c16a6159b0ecd87bcc2be6085b04ad822cc10652c5d8e678b27268bb24c50f8d49176140e16070bad8236c13760ae70f438ce846989279d84d9854ca773b14d31cce820cc2c2a14230f2a855e44e520aaa9ccec792410b6165b0f798202c1556164b17f649a76142a16c89d4ec534c14c617330b318d0743ce12c9d84008792429a62e1d0a408784412221d570ea482af4789230a90ff58506c10921ef305f982a2c2b361c5b05a9820cc14c616630f384b87612be361d84008534c3d0216f3108487bcc2e863788960ec53943ca9341d8f2482a2c2d161ef30af98212c2d562fed8b64828543ca927ed8ac582a6c10921fb10bd882d8a7bdb08011e0887a026bdb1c3d051e858f43c7a093d1bb28a02442121f89042485bc4705a2ced1d3a8a3d442d92ced8400879242a020bf10ef88fd342852256d05a98566c3b360b9b0f79857cc17e6085b04ad87aac4f11256d8e318f234704a358d0ea9485b610021e490fff87a0474ea3e8d0b0887844122215110b0b82c5c2d2e165704ab82d5c11ae1d490fa482e5c2fa209e918548a6b412c61e631654879c410b61ef305454a6b629a61fff05a98566c3b360b9b0f79857cc17e61e8b05d587dac15d60beb042d85a2c3ad61eab0bb58226c41c2083304ba87d342aba098d0f8e822743e6609cd0f388715c3caa0b050a0e87f94102a32510a048725c39b615ad0f528701c3a0e1fe30a8287892705b08010f248534c3ffe157d123282d4c2b361d9b05cd87bcc2be60bf3042d85a2c3bd6095b044587aac2ed6089b13c487c8c284608331fa687a042c221e1104188a3343e9a15351f724a3362e6a148d1372879c27e9b08010a8087bc47d69274d85ad8536c2eb61cdb059387b9c65412d4d84b1824646119254d9f5c820ca729b2e8d0e318f234409a1d529f26c79245d1a1c630ebe8a02460b23c8d04248754c17623eb5050a87aa413e215f11026cd63428461f230b8d8226c3de60bf30a65870ac2d9615d913544d63629a6083304898516c2be6099a90c6c590c3a193e8d94fa88a325d1b080105a98c2343f360b4104058d552451b370d0f1b4f2362b360b9b0f7982fcc10b6089b15544c23616a6177d0ecd857cc3c35370d84008792429a60b6911068519438ca1e55055585aac3d561ef30af982fcc2de6082b05c587a0410920b4104a085ae2441b08010f248a02442121f89042487a0412820bb11f5a87aa41062170b04458722c3de60bf304058216c17361c9b155482d4a53eb08010f24858443c22091105648705c16d208310b858222c3de60bf3042d82e6c59520b52947ac55345cea377518328705a5eeb080b0e4d4ddd64cea083f046682004163e0b3f0f1b8fd24421228490f4082a8c29221c9b1eb8858c25ceb26751b3ac2b34107d26758fff876fa74eb1e49115a8f1d4159226949e3acf2d46d6a31b5040087a042de609f30f79857cc1516086b0acd85eac2fea1d5305a9855d412c61e630f09879c42ad22e2498dac2ec4163e3eb58f248fd242d9136b58f24823247e92210914048aca2456b) (ReplayFast.packedGroup 6 0x1465171dc5dcc3ca9363b8bf88784c3f1225430ea94c8ee100209a1043087a0258773ca112b94d0ee29760abb0f5d85d6c39b609db0e5382b9c3e4e1ce710f54ef6e10021e490b798212c7bb73acb0f404b76e2d220ab89aedc291c3c8e09470bad8736c2db61ca7057387c9c29ce21ea9d6dc27c4282a09c4996dc5d3438bd22db84258712c3de60bf305658506c71d615d8986dc956c2e161f0b0e4587bcc2be6080b1ff5820ac393608911cb585e541571255b8b18872444455295b84ed87a9c7941215b8fbd853ec39f6175b0e6d85b6c15ce1f2719288539c56352c5b8a69879f429461423041985c343e660a8c9fcdc7ff42cb12f9b8b858522c3de617f3042d826ac78161e549ecdc27cc2be61cca9acdc5bcc3be61ef305f985c6c38b6288a9f4dc5d0c11452e9b9e58857626d37143d0f6d8cc6c13b61e430e2187a9c38f92c9b8bd087a0269371fc10f404926e10021e810eb08c26e2de61ef30e054fc6e109616c8978dc534c13461da30ae24ec6e165217c8958dc95cc3fb9331b85ad8536c4e9a175b0e6d85d9c3dce257319284c46e10021df104f887a0473c216f30ab48f7aa54371f990f404c86e1002081b0e0d8286c2be617f3040587cac2a561ff317f54ffae65d6080097f5c7a043c0a1df104e24efae17e21df10af74cfae3fd628eb1ef5c7bcc3f623e429af5c2d44392216c89cf5c20043bd217e91f65487ae287a161d041e87f744ae63aeb8e218790c38f932eb8b798f30c3d013ceb8ba6820fa59d71f890424857c457e538eb8ec18f22a51d71e490ff58506c3de60bf30ac58712c58d53b6b84058adae14360abc99b5c7fac28361ef305f985c6c38b637109cb5c534c2e8614a298b5c74d41019216b8a38874d46fe52e6b9de58a22a6cd709d50b438561c2eb616db15d9824ec11612c6b8b648a1242be21f889c35c7b2c77e61f889835c2014115d206b8400820343fea3fcb0e9a829d460412bab84008792416d2272b0f7985c2c1516158b043585c6c73621631040687fd42c421d410f408e7843fe61ea90405876243f120a1b0f38851547f9615350e518500c57c1272b8f2485bcc109616c917a5820043c9239b10b1882d443d521e810ea082504101a24f10ec4498ae17e21e809d15c74d43d012a2b848b872dc7c95222b8518858c47342175104488e78270571e49120885b245e9639a09fe5c20343fea15350e3a82af2779717830ac182af2679708010ff58286c3de6080b0b8587fcc146216310ba88adc27d9716910b188db2e39723f8b0f854eb2e16a216c89565c73dc38ae0aaf1e38824da59971e61053082e8413ae1437056b8705c7bda1dd697a5c5c2c39161ef304058216c3936288a91a5c7c343c993d4b8a00850f4103214190fec4e52e2c0a08050e1b87cbc7c973c711725c5e0c2b060abd0ff58506c14361ef305f98202c2e161c4b0ff98f582509715331825c21746b15204b98f08716a7f1715f304154be2e3de6170b0b1849e2e49ca084a9dc5c52a42b222a8a99c5c54cc38fa1ee70e6d85a9a6b1708dd05ee4962e39a60b5b0a6d85d6c39b61de70f7389e726d170b9d0e6e8ea2e3b9a1e6c9545c548c29521c510f664f22e3f060abc9645c210415321d449245c7bc43f11388b90e182cfa51173c0b05514c22e39b61ee69045c2b9c2a653f0b8507855c42c92390b1d85ce38439752b0b8ef987a0266171c2b042d8860410652d0b8b9d8241c3e120a249c85c5004287a08190e0c859127c1709490e6985f2428d2175d0598854cc2f3a15509e05c534c3ae637609a05c7bcc2ab5240b851c85d6c3ef5280b8a69828ec3ef63df29ff9c7bc43d012ff38fd8821226fe7080d12788212277e717f30bc54afce17e214711cf048fce2ab21cf89ef9c7cc411620a390b1c875442e222c7298f9c59cc11b921f38be48fbce2da21f309779c750c147136f38a69820cc14c63e5c9579c23742fb932f38fc88713245e72ec10f068b3ce39b61e469a79cee4c3e6124f38e30876846c3a36850f40483ce39a609bb0bdd85d6c13b6168705938579c13aa1fdd04f28d5ce3aba153292b9c734c11a61f530e59885ce38e615329f39c734c3e620a69049d85d742db615330ac38279413a92c73850c87a6443022e8104194a1ce17e6307385cd8754a40e716491fd9c94c45d812fb38adf8dece3dde177312d94eece3de61fca95d9c500412920b5b04dd8b6ce108215910be4496ce134a087f14d9c5c7c456531b38b2282514113215e29759c50043eb61607042082b04398216449159cb54c3c1233330bdf879bc2c0a175904588934c3c761cd10e6d8974c157615710a244ccce2f7e140104a48c8cc2daa2c01057385d6c147614bb0f98851242e421cd10a948974c3cdd323384a4879bc2c0a17591269873444ba615290f9485ca4289214bb055d85d6c39b61e2704c387c9c13aa17dd058a823724ba709490a1e85f24137615bb0bad8236c29761f7b0a83851243fb20a390fc289c042a0609249269c50f43e620a3b0f1d85d6c39b61ddb0423853ec15420a390e81823d246a716e30f61826ca5aa7083f04218f94c3cdd395384ea82c542a6531538f3182af242a7085d0a994f94e2c0a2e230e6d870ec3c761dbb04c38709c3e4e08670f7385f9c3e6208b10ea885c442f7e2c0116c9872bc772709490b68854542f923d938f72827525b2714790efc8f504399e1fbf04af82c7c3d7e14d31a318a24c11863f430b8d87c6c3de615f31e72820ac392a0ab89449c252429a61cd30fff89b8c28c60a631d728ff8c2a6615b3058a820cc13aa145b0e2d87b942be60bf30be48262c2dd617eb0a8d8506c3952155d055e823dc137e0a130e3a8780c2f5a08590ff84ff8e280209490a1e8548c13ca09d50e8a85f243f2215910f948210413660b5b05e185d6c11321f7d0fbd858e24dc722e304f2827543a2a0bd09171c500412921cd30a9982c5413aa1ee50be48282428d209bf0bee871741722084105ad87d6c2eb608db0a5d8541c289217850512878943d321fe30b298566c3de6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175b059385f7417ba224f0e1f82b342a6d224f85f687fb4287d2c4f8e6982b9c3fce3be69c27c562c2b360b530ea985214298a0b889bc7c534c10961c4b0b2587bcc17e6080b0acd824ac2cb60b530ea982414431f16631ab34fa3e17360bf30f5582fe43ca93a8f905d82d744e99328f85fc8dc3a451f0bb10494871041091348f8a698712c2c960bf304058506c2cb62f0f9cf882af26e1f1e490a698fbdc49ee0ad314fb873bc3f5e200f0f798212c3fd6284912078766c173615f305f982cac3d5617650b42879542f621e150b644903e16a61d5304b18204c1579200f8a6982aac2b360b530ea98258c2f660813055e8506c17e61c4b14248e7de2eca1e5494fbc705438262fc119b34fbde7e8617ef05b785c6c3e361ef30af98ecdc16561f650bd885a1249ef14d317bb87bcc10b608331353879ba5eef14d30e9582aac2e36159b05a98754c68ee1c63135385ccc3f5e1c6f1ddc87c8c157a081b0a0d857cc17e60b1b0e258a1243caa08150e114d1de3c9214d304198516c38b6165b0af982fcc10161f2b058d824ac2c962849125b85b247d6e1faf165b87d942f622a010f2a4fade583a08151d5b4dade12c61613055e4eade3c9224b70b648b2dc2c263216965bc865c3eca1fae925bceb6c3ddd38b7842e826ca516f1c130ea94c2de744e28491dce4fcde29a6171b0acd8e6624e6f1db30f914ecde3c92084b0b958eb6c2d913d378b438f1046a6f22910a00494de39a609870f738db9c13a921378b4285ec42d912e378a998225413a9263792e885a1a746f14d304258592c3de6080b0b8d8566c2cb634590e514a0de29a617331c32480de11361ca29febc7be439f208830b1149f5e3fca151519b38713a67af09491f1885f242e2a383115bd4975e79ae14009cebceb5c29a529d78a9c8cb5a63af14d310ae873941546171b0f798eb5e3856085b12134cb5e422e143c916bc2e6c16a53cd78f98822c415a23782926bc9394394538d78e7e8a35e2a061c7c986bc9e0c2f1d20d784a4850f439a616e50e8c8b15c2e2a1f150a8a85f2413761dbb0bdd85d6c39b609db0fbd8281c380e16a70af38b5c43a0a15330e3e85b8c3c892c578a1e8275448ba168704c385d6c39b614070e53853ec3fb22d710b1c8556438fa1d0516cbc23f43c8935978f248566c71ca1ef30bd88fc6a432f14d304198216c28b626978f79857cc15561cab048a87952792f143d04dd856ec3b76175b046d8736c3ef61ffb0a838701c2d4e1fd90a8285c643d7216250e3e85c0c15f125178a1e853ec2d4e2e42988bc990c2c7121178e8c8b5ea7c2f159d0bee4b85e15a208409b0bc5c542da209d51cbd87cc2642f1c230f914885e29a6084b0b2587bcc1016159b0b2d82d4c3aa60a6315f34bf9e3caa1d530bd98245277cf09730a994af9e2826083299f3c57cc3b1523e78e69852ec1576175b0e6d871ec15ce09870534827542eba36e78ef2854ca4dcf14010af085384108132e7850a8a09a45cf1ee71e73c854c64a12ce78f2487f94504e37c70b644a39e12920b5b0a6d85d6c39b6168719288ed9e115209d495b3c21ec295133678a6985cac10b615c51ab3c704c1065256784a48734c11520be510b3cd5cc17b93e678e9c85f925ccf14a5042787b94574d3a678ed8855c4109e14a519534f19e28021cd3040e882ec108209710b248eaec29763ea1042e85d6c3aba208a95d3c7c94389e151504ea8261c39b60abb182087874614d31a784a4878ec3b7621f29753c275413ca15329353c598c5c4e2ca705a94ca9e2ac622a785a985614594f1d9b0af982caa494f1401045082c8413f130a78a5287c94109e1c4f0ab88b88c3c1214489593ce61c154533278a00825243e6208b1056885b445b6539278a0087cc411620b210e60821025c4f14a50b31823943d093a278a698512c2c9615f30405828ac2cb6242784198508c4fc128278fa8825e4490e1c2a9fe3c24ec5486083c9be3c921c109527c78a00829242c921c091dc048f1e16ca2ac69ee3c252439a617a9044a8292429760abb0bad8736c15ce1f271363c54cc758f1d9d05ee4ab1e3c92171b0f8d87bcc2be6084b041585b2439223c009863c52ec3ef616870a2487f64108a09d49da3c534c3fa61d570efb8fd0c2cfe089b102382fcc28c21d3510a3c71ac10193e47932382a8a5c8f15630bb2826124c8f089b1cc382fcc282630729123c200c15793c4784008566c1736179b0f7982fcc2fe624069023c20042e36089b0e4d87bcc17e6080b0b798212c38d61c8b10034d61e10663d11055e4e61e29a6171b044d87bcc17e6085b05cd8aec410653a878b8d8226c3de60bf30b79871ac720d34878b798921e3de638878b8d82a8a510f0bc104204c21e38121ed105344fc1e7bf61d5305a98284c3cc60abd0ff58286c3de6080b043587fcc720f22e110354a41e740e33fa9883c7274116521078a1e828243c4a0a250e4182a4a740f159b05cd87bcc17e61feb042d8226c5cd524078b798212c11160a6b1003c7a0445c23ec30ffa8588414613bfb8acd8fbc4173533fb8f928784c3aa53dfb8acd85e6c3de617f30b7987fac14d622e11fe54fbee28021f31051d85d6c16b61c7b04208702414d13cfb8bf18b14259f70a370e76854da49f716ed15654e3ee3c1a27bb0e7a4c3ee129239d10e6d82aec14921fa90bd48adee3fba09d511bdc529c13b61d8696bdcb5c42c72267b0bdc4e5ee2b0e16db049d4c5ee2f5209d490bdc784c17593e7b8a1e82c344f76267b8fbe871f274f71fff05fa821ac38d61ef305f987a2c15d60beb044d8fc842aba1dad0ad68784c3fe127bb8a1e878343a060b0c99ddc7d442d9123bb8a1f823b4387d2dbb9b42884226b77094905ad8536c2eb61cdb0a5d82c9c3b7616491d8d820f27577164912988c942657714010f0e8592414921fdd04e08222414da1e0c985dc5d34545520bb84a48734c29b6274d0e6d875743b761ee719288854c2f912d3b9279820026a7708010b308b26a72771e050ae24a4ee10863c70989dc792429a6) (ReplayFast.packedGroup 6 0x1cc52130c27c4678a1e54ae30c534c4bbe646104198705473ed64619c2085d144d4d78618ffc871542d2a1d95042b820043c9214d30fff87a04c7420a411c8482e2413e216c911b794e8410660a9d0fa685c8aa7436da1043958e863c9238e50fc482ec479896da1840087ffc14820b8904f885fc412b979a1855e946843bf217f90e2a881faa34308010b6c99a845092207f0fcc8d87449fa1e410bbe59a8610021e490a69878441222150112ef859646152081513c1820cc708208e504c487612a9431e050ee25928610021e490e5885ac4707d68a184008792429a60bf92f409908439620ab10b58853243bee5a2105db85a943f6e099905cc9388417121e9505ca9f8843de61fcb0b8d8566c3aa61c132890820cc72de141b05f98772c3c7214b8a890c516c2be60b1b190b5f8862e564d810e09877129c43158b0fc587bcc10164d810fcd8a2dab44314d30b31882fc2d0a0b9505c48562c3f161ef3040587fac10b61f9b1277590861002774128108fd0ccb02089b04108ed0aa043080133609db04e3827bc114248712c45b60bf304108718456157bc1840094f0410421e211c3585762a783080132e087bcc159634410e308b4ec3d023d9b04ac59706100216f30a6587a0412b21c611c015c706100216031b4285e643aa61e810bcd871845d3576c18e4b85a94112d66c184008598c12c6263f1a208208438c27cc11b428215c3d017cc184008792429a60abd040d8506c143615f305f98202c39961c5b0ff98256410661e811d72858543c2209111f945dd063b320b9932c09ad042cc620bf10ff5ad0610021e49272087a54172a15690f34965043de60acb1a208718473c2161104889b902b283162b0b95936043c0a1c130ea9877142f361e89174d5b9063f9608b8a720c20043c9214d324208584412220a010ea49e1043aa61ec50e0982b149b021ef30ac582aac17121e5515f285ccc6b0d78418ecd857cc10561cb8a420c2004ef021d530acd85e6c3de617f30b7987b2c8301778184008534c3d8a1c130562936043de6158b055587e243caa1c610b9987a0440960832a6c0c534c3fd6085b17875960610021d571fa185c6c11361ef305f985bcc2d9641818f408718468815e81a2808977c5d7e283f23408569416dd4681a1408a12410961ef30acd8754c2c0662818e098d23a850308013b808580c3d8a1c1334408f1243f3238031b0e829041711688184008534c477e1c6304198c16428b608210af98732c2cb177018ea98566c17361ef305f98212c2c56172b0f558226c3c0a4d01040a881fc38061f22a680c79243caa1dc504f88cf128a0314d30b318258c6afe20bf10ff9b004d40216030ea98566c17362abf0f7982fcc10b61eab3d00c20cc2c2a39f6b500c2004157a081b0af98732c14b21e5904108c772d80308010f4a82e5453fe3bff0f798566c3aa61603055e8206c283615f305f98732c38961e590a808a12277ff08010f248212c299628490f08824442a023ce50e2c4a7fe1002277f0f24487fe10021e490a698dbbc10661c150e098754c2b361d9b05cd87bcc2be60bf30425820ac3d5617650f2a8adfc4eff1cb10b5885a1256ff08010f2488dfe509216110488822e26aff1d570efb8fd0c3d4a171b044d8526c2fde1ef305f985fcc10960b8b05cd826ac50921d53056287b1450ff1e550e4282e2240ff08010acd87e6c3de6080b0a6587e2c517e165891dfc20042c061ec5055e87fac10361ef30af98562c399626be975fc7a942b4a1fae935fc596410421f88955fc20042b361f9b0f798202c29961f8b0e2c8a2fe10421e210fc4482fe29a61d2b059587bcc2be61feb042d8766c49dd233f840087924607e0a810b58877dc487e283f0f5287edc53ee36ef1c50498fe29a60acb0f6587bcc2fe61feb042d85e6c49dd243f93538a0fa707f22a7141fc5694176d303f84008792462de14810b08854443aae0a010a80875243e9234ef1cef8977e2b4a08969cefc534c61de28ef1b778e27c15a626a70b318239416a6159b0ecd82e6c2f361f9b0f79857cc17e617f3040585cac17561feb0e8d85a2c16561dab0eb5877ac12b61eab044d8782c14d61f8b0ec2871c44b3e1df90b4a8897c2c262b9f055e4897e2f8a17f105448ae7c157a3ee517cf82c8c3a9a1e7514d24be7e2e46168d0a0187fd411692b9f8e1e8c2347cba3ee50a468708c2e45259f9f4f88284611a3e5d0a468fb927d3f0abd0b098d27c3caa1f450fc482a8c7dca1d4d05a687582693f1e950e4485f12713f14d30fff820cc38261c150ea98566c3b360b9b0bcd87bcc2be60bf30bf985cac17560beb0ff58556c16561dab0eb5877ac3d560a6b0be285fc4483e0b950e448c7bc3b09241f94f78e7bc387a39f70fff876543b0a1c71054487a744bde0b23184687a342aea1ff50f9a497be3ffe2eee9cf7c7ffc43dd29ef8fff8c7be12c621ef855e87f0c5ddf095d04394dbbe10b61c5b0f7982fcc2b36141b05a98dadc3aa534ef8f528725a49df240f04194e3be7c2209ba9477c5fe43db130ef8a6982b2c3d961ef30bf98216c2f362b6f85a98863c3aa5236f9147820027adf0b530ea98e5bc4e6e08329cb7c718c448e1f2298b7c534c2db21ea50ad28ca3c177e2baf0fd7871bc3c0a162b0495854ac3de60bf30bf98566c38b61c1b05a98754c2c261c1317874aebe3c92378f14248cabc3e0a17050fb282d4c2d92159b0fcd87bcc1016162b0fc58241413e20b889957c9cbc495e1c130e0a8fa3c3aa524af8e77824142c56152b0f7985fcc2b361c1b120749cbe29a6292f0482858ac12561ef305f98566c38b635c505a94a4be10021e490a698e13c3de616f30aa585cac3fd6085b0419874cc2cc60b530ecd82e6c2f361f9b0af982fcc2fe6080b0b4582cac3bd6095b0f558226c3c160a6b0fc5876142f6208710e3885b24282a09f11c2085f143f121ff90ff18784c2c262f4f0eea82f542e021d6105fa875347dc92f4f840087a0472120abd0be08c2343b523e5d1f72829743e3a148d0b9185f0c589e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ec30a6987fac8d12080d0e35829ac17e617f3044d85e6c39461d5305a9876cc10064d80a344c200448ca1d41055e858c411161c8b05f98202c38d61c9b0ffa8500c3945748985b487984811232650406821ac38d61ef305f989cac111631a0a044c811c15457f09855287c94121d6f0992438216a9e1314010a1e8734c2a46084112538228416421cc30e7c824e43bca15330b399a422ba1314010fc785dcc598208410e9782424b21179098a919a422b21329070b575a426dc120bdca484c2524287a15230bae851a44a6e09391feb5b8262b3a1ecca704c7c943aa576098f7c82be42e4209d0a304c734c2a46680905e6875744ace2a8b0a99852a43d9a0a5105c682ab415c61ee31ea591026287a78098e3e960262d322d70b404c5004287a14ad0456827f49fe214a90b6082e343f694ff18e6982acc3dca1de2b3f8c2284108147f184a49e7c42f9209bb0bdd85d6c13b60b270af3820f43fba53710e69537c6121208dcbaf8c25242ece61f112e8517c63eb21c7cbcf8c500429b60abb05248592438123320b0f8c252411ce1ce70e6d8276c3e4e1ebb0fee87ea4149146f18a008e74439b60b3b055d853ec2d4e1649057887b04e9e15cf18ba987d4c11fa17e2ba78cf2842c7154f18a008730415e2159d0b28563c6129215fb0efd85d6c11b609bb0e5d87a1c2f92317b052453dc65b821648bbb8c25242a521f290b24820f474a20abab5b8c734c2866085d157954dc63b3a172d0a99871cc2ea55d719c9382922dae30ba90be4535c6129215292dc8555c639a640b11aa89b6c2f2e309490e69828ec1276175b0b6d826ec15ce1587171b85f22dce3175b051d8e49aece332c30bee559c6129220730524874a4724e6a718e69824ec49a216db0f598f4c284e30b5b04dd89802b8e314010a1e828ec3c76175b0e6d82d6c394e14fb051c858e42e320b193038c71f411b20840bfd8c57b439da0a8eb7d8c284c9b014fb18ea682cfaef635cd10e5155ec68f620bbf39d851ec629a61ea304d18554c2ee62864b9d8c5dcc564d53b18400879242d7214b90b08878e2db63361704ea8d9ac2b0e0ad10b6d99e42f36309390bfd8719c7fad49b185938f104eba151b184939fac4836308db0fad5fac63c4e09270bad8236c147615bb199359ac6107a2c3b0fee5eac62fc61752ad58c736c29f63d4aa558c7c3c283a1c8ea958c757c283a1c5ea158da2c416a61d5304b18eec2996350b10e1f5d2c6382609f104a982e24290a1dc4ac58c903cd1630b8304c182af2e1635d610e5b542c6449e141d0a3f502c615ce1ee70af385d6c39b609db051d8536c2f763326bd98c558c12a55b318f248534c3caa5d310419870543c2a0905109b574c62cc62e2704a982314120955318fbd8f52aca6314d33ba8900c415a608e50b3182d4c2b361d9b05cd87bcc2be60bf30ae58542c1056095b044d9a8c410ae6230b518c2a8c7cba1c8d042b930c2c4631e392118c2ae429721e191b488264298631e39055c5d0c62802143d041a850d414be0b5f0a0e88bca906308510fc885f92a0630bf30e258a1228063148f047b8215cc7a21ef3262882e6c17e6089b3f6887c8ab7a308011c7287e246b2e08711ff958f462e36159b05a98258cb9a21f22a6e8c236c17cd75d185938229c2eb616db04dd824ec664d69d18e5a85674289971d18593820f2a3a314130e09857ba83a30be51c5b5fb4629a65cd104b182d4c2b360b9b0f7982fcc1096085b0f558a12410661fb31cfb58b463c7631a70fc8822c2b9a314d32468820cc10b61c5b0f7982fcc2b36141b11238754a91a314d30fe1876cc157a7a910ea95fd46113a08b2afa8c58ac16561eab24a85dd4610ae4b50aba8c534c3856085b04198508c2c2a0b78a5a8dd94411ca166305a98566c3b360b9b0f79857cc17e6084b0b1582cac3d5664510a47925463c9228490f2a82054142a09050b6485ec413094e518b8c871f2eca308f70a4799946e0a23ae535288be2498a16a518a698566c17361ef305f98212c10b61eab14249e80298a314d30ff58216c49dd6451840087924396216b104c25a14616a62ca704c25c14629a6096305a98566c17361ef305f98216c11362408abc8c508c3e456791849d87cc28f231feb1dd895642b7230b291fe3822c297230b9b05f985d2c3d564a90a1c8c50042c720a3905608dc029b23143d0a919ba42ab23143d0a9187fac12360abd13b086ff438ea1e030f4c87f6414721cfd3748c71f43a861ca70bad8769acd2314a50ea951a46661614d2bd48cc2c43fd55a91840e828746f654a918f248534c3ffe1c6505a4823242ed2313ab648c792429a60a650482552463c921fff0aae85aa42b521e54b448c298c2c5948918f2482aa442f150918fc58d124101608030fcd8754ade2333990a6953c46100214d30aaa88cfcc3c21e970f3b82b7c2e020b3d2f08871545092084b0a258592c3de615f304058566c3996165b05a98754cfc221c1304198598c2b4a1c6ebf08cd60c12b15e11a70887a9439dd4e11aef09704416a6159b05cd87bcc17e614cb0f5585b642cb215a5040a8e7dc38dd5c118b6c9e042d82325d70b1d8ecc411b61f9d0fc88ad9af02315a50e378598cd7c2081537f08754c17360bf30f558e7dadfc314d30e0987b141066085b0f798562c1556287eb5f0c534c2cb2207f0e658754c2be61c1310645778629a61df90bfc8596440fe1ccb0ad282d4c3aa615f30e378704c28b635c4b0f0da28416a6159b0ecd82e6c3f361ef30af982fcc101616f304258532c2c560beb0ff58216c2ab6094b041582cac3c361eab0bb58226c3f167f610eab877dc2a7a3f431424877e42ff2207ebfb0d4584aac25d61048299d8469de7b60b3b0c77e42ff22abebdb0c2004fac22ebf155f88a9c10e224fd041087a02fac371c13de05758610021e490e5882ac41711556185ca9a58453fe1fb70b5282edad2c30905142487a14ed815161840087924c94279a10e018580c28b27861233082e5446fd4661840087924b8c21e8131d0829041712) (ReplayFast.packedGroup 6 0x45b904a455ee6287a14d305098204c10661d33319c9e2e4877268b9052450ee6280209492f5c9a6e42bde1e090504821048b731ec104b88b4c44a2d69b98a0092f6412121dbb04208736cfd731ec1128b57ae612921cd305ad8536c2eb61cdb0b4382c9c3b761ee70a99972e42bde1d5d0b048ec6c17b95cb984a482824162a17c90e9482752c97317d70a84854daf173143d0b249a2e6297616bb0bad85b6c16b61ca70e7d9dce438f96f398eae82dd416d977398a008550c2c720a39050c8526411322e27042085d643f5d63398a008734c15de1c3f0a84829242976175b04838211c178e0ae70a9987574162a0b6d0a928728429e97e39857a96262bc731cdb0a6d8e49a9c733ca1051c5d8e639a609870f9387b9c13aa255105ee5a8e610020803050197aa417ea1e410ffa5f0e614765c71361cc5d6c394e3ca0ba1cc5924a8734bd90524590e614861f52a21cc5dc416e217e2ac1cc8b849f1168398fff8255c2c7e22e10ffa580e62a521d30a01cc50f429761ebb0bad8276c394e1ce731cc59f663fe6566904058200c56d56bd985049c56297b3140104a482424d2b163d98a008252439a640d9046693b6410821c09048485f2416521d2905ee82754e3b31e73046e5476644220832b0ecc7aec85b209db0e218739c3ea54ed984a48734c2c920a490bb8825c42f9217a90fd48275417ba62d98f598717285b3143d0a5d87aec2eb609db0e538739c38fa1e430fa95e36610b61c5b0f7982fcc2e36141b11238728a81b309491a1d9ee62beb3143d05ad87b6c2eb609db0bb387a9c75d61f52adacc2b345d816b59847392e6438861f52a9acc500412920ae70f738579c2eb61cdb04ed852ec29b617bb0b2482924d2b308410b049c56612e217c8a8acc50042ece14e70e7385d6c2db609db05ad8729c39f61ebb04209d3c43d821648a52cc792411ca38410eb182314282a09850b3885b2298b3094904dd8f20c6a2164598b0993e6288b3094905ad8536c2eb61cdb0a5d876ec2c920a490eb8858242f916f998448822e29f3344990a695de661426141333f459e662d221630a3ccc242410817b998b248c944165239d0a5ccc50f42d4e08e731ccc71f43ea608fd0ba9576662eb61ca6b6ccc5674396a083d059385c9c2eb608db0ea387d1c4b89499985b4870c2e33314010e5a85dc43c1a14a1042057a66287a14fb0b538239ca5323ca10e3e85c4c3ea55a998fe282a5417894a9985e39ca662eb614baa94cc50f4e9e23ca10afe8234ab9331e6105b4876229933172504e25d26674a20bdcaa4cc2a543d2a70b0a24cd9fa415a66928ac4cc252439a650190f32825942aca16970aa78587c3b3e0b9f0a2f827542ee6168704c385d6c39b609070e53853ec92325d190e1e91862ba3314d333f482b4cd2520aa3200c8226cb5520bf30f3188b5a9233143d055287c94294a64190e87853bc28de1c7d171187d643c120a24a30cc50f429a61bfd0e3e99064ea520ad3310cc2a8ce762089b05f982e6c3aa60a032d548850ac8330aa50f92852943a1e14ef0a378890c5c455019842b980662abe47e8a00cc2a8c4b4a171b0f7987fac157a1535293459fa6de124a28a3f4c2efce7d17be984008fb0c408e1d410b185cfa694d2177331f4cd66c1546171b0f8d8226c3de615f305f98212c2a961e6b0fb582fac3fd6091b042d8556c3ad61ceb0ef58786c12b61c6b05cd9aba4101a52692334896c2d5d31ebf2574c200429a64b6905fa874d42a6a1e81055e85f043f820821247487f0c1006083305318594a91d31e490a6987ffc3c0608130509820cce7621e5d053182154152a15950459876a4393a16c8a5b4c20043c9214d30fff85bd428421e810e20829042c827669055e8500c38ea0a030b86857343aa6168d0e169a244152a099d0419855245ddd76698f3185df2acd316f328d4877ca8cd3080110a1896942cea3a2aa534c5f34f5525269840085dcc1546214312d285c6c3e36089b0f79857cc17e616f30ae587dac15d60beb0ff587a6c10561deb04ad871ac173609cd2ad482af416fa157d0f1a82cd448ca16530f40856543e4a15210b109ab248d221e3915a2556a610021675050187a043aa61d410fa0856542d7151a98f7982fcc2e361c5b235457aa610d61c6b0f7982fcc10b6089b2354cf02c39457aa9b61496aa62ee655290e1e8da146a767529141b8e21c3de6084b0ae5870acf152080314328754af15308010f248728c3e36089b0af982fcc1196082b0ed5871ac17361d5305a98280c2c06166305fa87904296a1e810a8c85f049a522e8129d887a444d394d298bbc94ec2ea532eb93bd8554a629a66f09251482b4ca2526929855e9734449ae1feaa894c919410020aa30b8d8226c3de60bf305d5871ac17360bf50ea98508428261574a514c534c106638870f799360416a627b110505b0a628aa0a950aca82a9410020aa30f8d8226c2be60bf30415871ac87921c413fe4c59042d715fc99860894c414914fc98a69821ac14d61ef30bf98216c2f3608330ed98594ae7930abd124387faac793082b0b5c50f26100214a50f9287294710e1ef30b798572c38561f6b057587fac3d36085b0f4082734284217c1041082fd4de921ca30bbc87c6c3c7215f304659fd22d5931e490a6987ffc15a608b3048985a74784215490aae533263c9214d30fff82af4296a1e030bc98204c14260833045982a7461c216c8bfa4d3d242a32215cb7a4ddd24291d4f4985be88572ee930a1d2f24870f410461e39055187c6c2be608cb041585464297143498a00850f42c9214bb0e5d82aec2eb608db0e6d82d6c394e15db0b838261c10821c7d04ea8cdc43b815e4984a48534c3ffe0abd0f1a855f415461f1b044d857cc17e61deb04ad82e6c2ca61db304198244c11663c210f8e85a7414ba1fc905ee82c9c3e4e175b0e6d826ec29f617c91ea59e7c2df136f09041953e261002080d3dc4875045f161feabdc4c2004101a1ff51d1087504157a16310a019f62639162f750e515b626811214611c4387bcc1096)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d651add820f464a24d7104ea82104164e17270e6d96d942eb608db0fc38791c2d4e2cc105248751c3e8e09090a509b154287a388b0f86911542c9a16fd0e3e86ff4157a1feb0f798566c5d625ea4b62ac50f414fa1c7d10c6821d488ab35b11c455e156387e174d0a9b5a1563c7613fb04c3874c4177208f904ea5fe562be6095aafcac728cec4a254d0b8d5de5628021cd30b24852ec39760abb0bad8236c39b60b5b0eed85bec3c4e0ae7043d8261c3e4e153904ea87c5411f21f790a9982174b8f214a90a288210416ea090905505ba5661f65a64a74ad3ee415e17695a08a95a562802083f238a94254f12a1cdb0a6d82aec2c920a4904b8855c43ae208410f3787afc121214a51f23826faf12b1cd304c387b9c2a6615b33f8a542563dca1e6f143299a42fe2b763904ea82e74162a1ebf0f7787c94e76147158a1e874cc17ca085d3bb287c94294a1eef0f37855c4608216490e6d852ec2d76147b0bad85b6c29520b5b0e53873ec872261158aa18b60a822b094933f285f2413761dbb0bdd85d6c39b609db0a5d85a1c2bce1649260a874cceeca1f250a5287bbc60821e6ea60ac734c2a66781504ea8a194b34978158f8a8920c395e1eef270487c9417364f9905f98208c406d6fe58f9285294f8f230410b3759f9639521401041f82b34119a1e37059f9c39412aa78e534f28736c29b60b3b055d9e7c485ca164913e38260415e169e58f248734c3dce14173a72854cc3e3a1cdd04b985f0c3946171b0f8d87bcc2be6084b0f35875ac2d92170d054887a3285cb14010a6d82aec10827eb90b245d39639a61f270f738a94417b978e58e9982794eeca48e58a52879bae1cb44a50e999dd943e4a14a50f77972943a2a2cd0bbb2dd4a49f3157658a0087824114216f90a4a56d96e6ca1cd2b5b2c592476160944b9b2c52ec15763ea10bad8736c3ce60ae71e7353596129209870ec38736c13b60abb0a5393dc2d2cb140133328e744ebe21cdb059d82aece74a16492312826048fe20af0b332c25243a5208a91d5d5699612921cd30be48e744ebe209bb1f188736c2ea6175b055d8209c164e1649041e872cc2e5a1c5cb432c25248f4a1cdb3b1c82ca4173a16490e5d87aec11b609db04b38739cf56147a5855d8559c11ce16492fe285d4ae74b14010a1e8734c29b60abb0ab38239c973208410b2485d4c2d7a0ab3221c56696cd224e0920d28c104108a2517057750696bd4a6fb90b3757a96cd224e090fd753a96129272a50e6d82aec149217a90fd48275446f60bdcb952c2524130e1f2704ea871a417b95ca58a6d82aec149227c7050487ebac94b16911fde512961292395123928736c157679f1052485ea413aa1e870ec38236c13b614270a538717417b947258e698261c3dce2e36b592c2524973240390e6d8592416527638be92c25242ece08e70e7385d6c39b609db05ad826ec3c4e1f270f5d8592414920b292092d2f646b157e2591708c5aabc4b1d633fa85b896280208a104445d896394608731a0585c6a8c4b09490b24871142ea617670bad9489616b609bb13e385f22f84b1fe305d29e3642f7e6fc4ba12c2524149214bb0bad826ec158e0bc70be48773416ba156cb012c2d742ada152d05ee57f163ae217e2b7e2d811416aa1f5539229ef12cf8b16493c6282922f78b09490e6999714163a171d23c29d1e43bde73c90509875fc2a120a49254c855b2cb8b14010a1e87ffc9d8a14190e0c85f3c580216e73a3c8236c149e15070b1253b16ec8a58c5160082b9c3dce15e70bad8736c13b614bb0a6d85eec2c920a4925ec9e314a9894cc593e3855c42f9154c5ba3c9cf24142615eebc62db914129158c58fff9d1e417de73c90a00850f429a61cd30fff86ff41426081305bf820cc2a121d330524852ec3976175b046d82d6c280e0907056382f1c394e0ae70b03878942a4a1c7d0a998541428e6156d05b687734394209e30fb88b22adc8b6bd9166053916cfe20a38bb22dcf24142626750f0e82074143a1c3f052b98fa2e48b143d0e6987ffc10c608d709ff9d1e4103e78450f0e82874c7d21d3ebc22dcf24142614ff0a848292475861e24b022c21fce70a4785133a87874103a091d3f1c92e14387d47858fff873fc103a1d7f25c2c284ce791738584a48734c3ffe7e850e8e82c743b9e1cff05ee87c9c39b60abb05249d1e43bde15091820875fc2ade14a53bcc5fa162802143d22428506438325a853a3c8293a8d0b16c90a0a8e102b50b54850a8490a14139d72858a9982b9c2eb65530a142dde64294a144f1ea58ae043dca3f0aaa42c292475860924a242c50f429a61fff0ac99c9e412ae67d93a3c82fbc840a0a490a5d82aec2d76175b0e6d85b6c16b609bb04838729c15ce09870e7d94814820a1bfd04018204c38fa1ca3041985c6c3e361ef30af9858ac165609053b9c584163c462c4ea082c2524287a1fff27cc917e4294a17c90eb7874543c4a152504ea82e143eb23116a902c7ffcc00a163ea102c25243ffe0a090a8482dfc142677990a52875bc60821cdb0edd8261c3dce45f90be4580161002140104a48292429761cbb055d85d6c11b61cdb05ad826ec280e09070e5382b9c2bb609872c7c85f248bf26a39337c87a0412e22886a2fcc534c39a61fff055e93e643fd614a50f79875bc2e361ee50e51827543b660b1528ec59be6100214010a1e87ffc37fa080305019a8e438fa5ea905fa9a0e43d020a35059b82f04576608410a4c87702b1f308010e69872a43a2a1e250a92827542a0a1e9905b2827942a6615b3055185c6c3e36089b0f79857cc17e61e8b04258552c3cd61f6b05f587fac1236155b0ed5875ac39d61deb0f0d8256c38d60b9b055e8200c14060a13310c9a8e417ea1ff5040482154152a1e810be092ba499917279aa3c9cf22a4f31cdb04c387b9c72a57c79ac4c82bbab8f31cd30a198c12a98f33e110fee5d1e63e4a6458aa3cc6ff410061ca30b8d87c6c3de615f30b1582cac2c267fb8a03cc526410817fb984829f8e4af716fb9966093ee62802) (ReplayFast.packedGroup 6 0x171b0f8d87bcc2be644ed0f0d9abb44e625808b576c548c955a0bc3342a828643d7e16ed3b3485cd43fbd4ced853e993b2e9db1e3f0b76859fac9db24872276c534c3fd6085b055e820cc3f864d34a876c7b0c469560ed8e69829cc9ed97f6d8a0085a1c4b820986a7b6c500439a6626d0524852ec1576175b0e6d82d6c158e0bc70f1d8261c298e1f270420827543e2a1e730ab682db43b9a1f2105ba945b4173a0bdca8b6c7ffc2a4615ff0eff8255c2bee0bcf0b4f8737c135e163f0efc8d9c4166e1d310f9887e442d99626d8a00825243ffe0909042082d6c88b2175b2836852ec164e0a6d0b2482ca417ba1dbea836c500439a643ad0bad852ec2d0e0a4904ea824243ce608410fad82b6c88b208db0b6d85f1c3d8e3a8aa1d6c500416b60ac705e3821043b9a09090eb6596b6287a0b1320c693ab438f969ad8e5385a9c3d4e175b0e6d8276c29761dbb0f6d9d0e29d5b1763312685d4aad5b1401042094564eb197aad8a0a87712b55b144b3556c57cc16154aad8a008548c3d9a08c70e6385d6c2db60b5b0f138229c10824df105ee512b6c21a78ad933a85004985a098104b88592429761cbb055d87aec2eb608db0e6d8276c10761e270e5382b9c10f60be70f1d8261c298e1f270e7382754b6ca662d04a48734c2866504d0a8987c54ec7261d90f9487e74fc5a412d85e8874c2fc5b15230f66578b610021e490b0885444e9ea1796b316c50f439a61533042e852a45766622d3e16871f2c45b17631ff0826caf85b5c7905899876455154c2d8e6999934905a143328268544cd0ca15713586520b6869a42cd0e6995f34598215090e6d8549c3e4e1ee7142555f36dd9a71cd042e9cf32f79b28510a1e56f3610820bdd25e6cf84416b573cdbae6824245c220a4335a682f742db61d27046e5d7362802084132e6c2d6c3db6175b04ed87dec2ece598cb8e6c734cf91a15330eb882b9ce5321648b766c734c2ae216490a5d872ec2eb608db0a0382b9c2c0e1d050a998238c128942cd8a008734c149214bb055d87aec2eb61cdb04ed82d6c158e0bc70f1382b9c3e4e1ce70420854cc10ba0bdd046e82c4cf69a17530fb187732f69b0b130fba875b2d69b1401056d873ec108208d9051c50d36287a1c7d34468729c154e16a70f53821742eb608db0e6d8276c29760b270493876ec3db61649209282922dc9b3f310e95539363e7a1e3f1da385cdacc9b143d0b5e94134d11a1763042e98934fa4a1752b126d06347fc209b312c58779c17ce17e70bad8236c39b609bb0eb3872eccf8a518d0b245413612921cd30a199ac9414e61c7304ea8261c3b0e1cdb04ed82aec294e1649059482f72e71b14fb0b539c632c71b09d521c6c5a1c130e175b0e6d8729c9319758d85ad87b6c2eb609db0fbd966363d4e750cb4c6d52142929498d8a7d9c63611ce750ca8c6c292497b20992a0c6c50042ece1ce70bad8276c16b61d670f5d82104149209090f048264a951b1c430fa985a0c2ece175b0ad35f236287a1cd30a999a23415ce1ee70b5e85d6c39b61e671e7d5a23628021cd30a9982b9c2dce1ee70bad8236c39b614bb05b38536c59824b99052491e6413256b0d8b2492c36297616bb0f5d85d6c2db609db0e53873ec39ce750d8a1e8f284a5321f53051c8720c38f9690d8b60851d2921b17630f218234aa21b14830a8658436ac6a16490a5d872ec157616bb0bad8236c39b616db05ad8776c107616fb0a0382b1c178e1e270e5382b9c17b6087b04bd877ec2c0e17870ae38259c17ce09870a6387c9c39f609d53e3a87e542b2a26752db28553429a61cd30f9285294a1ea14a905ee9d8e42e221e73277a957d43d4609a314328594aabeb1ccf327a87cf43bee17ef05b79f8e42a2a7af50f1f9d5d42a725b59196b879429deb1e490a6985994cdeb0aa31bde82ae2f5eb14010a1e8733438a223530ee88237410821c7d048485d643eea0aa0ba7ac2a8c9e6a1e8cb27ac2004eeea1dd505ea85f54ee6a5f350b2f543d639a6085d05ce854cc162a1d0518d987ebaeeeb1cd30a5482f74ec721e7328ba823dcfc72757524728d9d43ca24d753e3c8545453ad4d75bbca8cb5aeaeb14010a1e82604158269751721859bad2eb2eb30e82820943fb151758a00850f4399a08cd0e2885e3491ca08dd23048210483a216e304848773438fa1f750eb68724c3f6e7c78be3ac733c3ffe1dbf2db28553417f20801303a8775417aa17d50a0f82b7c2bbe64b4b03ac7efc163e0bbf0e69976d410ba15330ad9829cccfd21c3d047b9f094fc721d531c4382e6c3de60bf33e9a576d639a614a905ee9d8e42e221e730e999dd94387a246533f48fcdc3de60bab0f359b2d4167e1401046685e3438a208dd04d9821042d5a146305e082d4c2f3617f30aba820fc14d60bf4b65ac20043c925f350a8885c32c96b1cd33b9a8597c816a085d05ce854cc3abe15b339d8502d6295217112f9ac2a8c2d1a4f3592aa87c6aee6b08cd0fce8717c2952763905fa85e343a6641d12f548518c9f914335846682cfafa6b7695042d8226c59c14d358a6987fac10b6155b160282af2f26b166304b19dd92d26b0b530ea98258cf84951358acd82e6c3de60bf3042587aac7d861e54bb1ac5ad41081563584a4876c412e215710594875c42a52267504009fb54a3aa14a53eea9a0d4edaa1dd50fea8757c886b156305a98e2c42c5968358a6987ffc3d4615a30ed185b4c12fe0b530ecd82e6c2be60bf30595873ac3bd6089b04c2858b4145a1d9504ce8523415457dd58a6985d0c2cfe156305a982e6c17e6089b1fa185c8c3ff2154d26b885cdaa3ab176f05b7871bceda97ed58400877a43fd23a670b675db56e6aa54d526b882b34c5aa1f950a52821bc176e58990b3758b56aeaa74d505fc823dcf84a58992b4a5d35617f26f54aa6ad2394aeaa48d505fc823dcd1ab5899041f5235615ea7f5505fc823dcf84a5694bfaadbd543ff21e36b7aac79bc12c63864bbaac5a44386157558f248534c28ca0a650f8f821bc2ac66850b9aac50042a9a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9870f938251c39ce5e2304ea9570c12e26622af11c252439a608a905f2885cc17b9662384a48734c16521d2905ee9d8e438e665ad2e3c5888e1292143d0b248292412e20b290eb8874a4cc9a1c7d0e219ff0c2eb60b87052385d9c28ea510d0fa95ff0e28021cd305ad826ec3c4e4bd9042082284294263c305ee823742ce61c73254658f0e2e4e1f27046d8736c2f0e1e470a3a85432ab8714010a1e8734c12aa0a730a999243438fa7bcd0a418710c3ec61cb30a869a434295176c38471854caad8709490e699960c3a5208a90f7282f942c9214bb0e5d82aec2d761ebb0bad8236c39b616db04ed82b1c394e0ae7043d85e1c2b8e09670f93873ec39ce15330ad99b10c15ea0bf90fff9ad0c2a9a66650edf5ad0ee6860b1f34a15cd0e39a61fff0eff85dbc4ace0bdd05e6823fc38e661d92121825fc294a08ed23d85a50e39a6267533328959c17ba0bcd0e399876412be085721218733c177e42833d21c23dc3cde14a52521d9fa4387a7c253b4a5890e299a08b0a121c22b4295a1eb50ef15b10e3ffe644312b3876faa88776090a005910e179a2675333285534fb06698305fc820043c92095f33c187c0411020ac90fab94064172d6783858f9ce0c399e08f723f4820fa970714a5349a5ce0e12fe176f0a5295ec287075cf10a1e5f60eea1a663caec1c5004399a1d310fda8260417a16583a2569e2b4b9066183133a5a60ea3061c3f0b76851faa3071ced11dd5860eed0616490eb890a0abd071d0d0f06853f428e976838a5d82aec2eb61cdb0f1387c9cb8f2763905ce90a0aa5071cf7047685bda85071ebf0476826fab90716ad34d69d0f4f8fa09090a849b80ca20609d50ff2899d439a6790304b88592439760abb046d8736c10f615c70f939d40ca606085d05ce854cc14e64a02a981c500429520bdd0b60859b428da08ad25015d40e39a66efd313e829cc2a6579038e69983b49dba1533042e900f2a20709873fb68736c12e20abb0b245b80e118e14c70bad8736c16b609bb055d92f642c916a038b4894df294073c67046694ff439a615230a9993b7410ba09710b24852ec39760abb0b5d85d6c11b61cdb0b6d8501c10f61fa704b382f9c3e4e09470e82852a417ba14511759829b4dfda0bc305f1826caa7fb1cd30a1987c54c1da09710b24852ec157616bb0bad8736c2db61d7b056382f1cec721cfb1b45875d4281a0ad9051c5bbf612921cd32cbe850cc3e2a60ed0a20825c42c9214bb055d85d6c39b6083b0f1d98df4b6ca76390aa687c743e520b9d0fce9a7b4e9da79ed3b1e877e4bc5a412d32f69b7b410022411127d87f7c146e0b770b488e0ac7d863ded0be094df65e961c30b1bec7ffc2bfe1dff04ab857dc179e169f0e6f858fc8c7a09aebcbec598c1165597d8e6987ffc2a664edd04b88592439760abb0b5d8236c39b616db043d8571c17ce14c70e7d989f42c7e4a3d0b76829fac4fb5b65042e8ee2af8fb1cd30a918292429761cbb055d85aec2eb608db0e6d85b6c107616fb0bfd8501c290e0ac705e38759c10f617870ae38259c17ce09870a6387c9c39f6094704ea87f944cea5b650aa6942f4e37a1533276e8217412e214a90e2885644dd7a1eccb8dec734c28661e733b1c855b4173a1dccb75ec5004287a1cd30a9993b7410ba098104b882744295216c10a2882b04127270bd0eb69bfb42a1a1dcd0e3e82ab4160609030f7185be42a0a698cb85ec50342c7150bd8a00850f439a615230ff1829cc2a661d33042e82f7414ba086d0e36934f412e214a90e28856442d821ecd0a869bfb451ad4d3dac1e850f4cc7a69ed3a769e7b4fdba143d0a6985af42d2615153b1e877e49c7a142337c4538f6bf2a14d2bb1ec2abc2dda08aeb31ec75c4d011463d8efc8d9c4166e15912096528f62802143d0e69854cc9dba145d0a549fa7415823342ba1ec2b9ca6b2175b04849e0f629760a48ac1ec2174abba403d0524872ec9ba26fdca01ec50041212166d2de65bf762802143d0a5d872ec2d765b650bad8236c2db608cd05ad85e1c128e084105ba9bfb438fa14750a8185432abbb143d0eb885924397616bb046d85b6c2b8e0be70e7d9fa74fdbb1c7d0a818720c14714edd8a008734ce63a0a490a5d872ec157616bb0bad8236c39b616db05ad8776c107616fb0bfd8501c290e1d4705e38789c38ce0ae7043d825ec2c0e17870fa38571c17ce1e3b0a63873ec128e08410a99874cc96ba1fbf34ae52d7629a61fff0ba1857fcb6ca645d0aa682bd416ea172321d68226c2f9a0bf30af5877b2d2bb1fff2d2e85a7cb6ca645d0aa682bd416ea0acd21d687f5c2f9a1ff90ef688f442bd55a5d8a1e87ffcad3a645d0b1f85bb414fe1d710a2e9fa7438fa1f750fae82db2c8bb14010a1e8548c10ba5b652bce852a43ae243ad0fba87c8438fa1d311978943b43d99579d8a0082524287a15230a949ba741272699d21d687dd43e421ca10e3e8588c2df214952a42854142dc609b30f7e87512d33b7e9d220487b8c155a09b3042687ed2fd3b32f1057182ab2dd3b1523052885e443d99569d8fff82bd416ea43ad05b685f343ae2145d0ef6852a413d615eb0f7982fcc10b6089b0a69820ccce3a1fff0a8a94274135e1df93b8e54276287a777137f682b3438fa1dd10e6c82a82ee3b1fff2bc8826bace3b7b1d0a4a51c763d6a1c7cbd8ec50f43eba6fed220e871f2e63b140104a4850f439a61fff0484854241082535905ad87d6c29b644590a9985d6c11b61cdb0e99852ec3cf61f7b05c38291c164e17a70f338779c390e16490a4a855c4165215293c0e829fc2dda163f220e871f42a8616390f7e857f41365441d85ac8d702f03b0bdd19288297414da154d31f6823348fd9401d8a6987a8c13461e52b7f6c50f465e2150d047e87df483a147edb5f68cbc4b7db15430a865afb6287a1c7d0a3a8590c2a1963edba769a7b4f3da75ed36f6c757c2dda1c5ebaf6d97b417f271ecb2f6c5b3c2dda174ebcf6c25fc2dda153eb4f6c7c7c2dda1e1eb8f6c50f499da1c7d05f1907441546) (ReplayFast.packedGroup 6 0x16b30b4387a1c2eb608db05ad82f6c3a7608412a7887b0410f14b8b84a4828242a2a23c4b1c5c25542dca140104a497a2cad161fa90e049f22c2eb60b5b04dd821043d8225170e6d8261c384e1f27276c57a2e12920a090aac8f25c2f91568b8a00825242f9209bb0add85d6c11b6153b0f9d82bc413020888be45c209c164e7412b645ce90c17594c8b8a4f87c7c2ee608ed2baa5122e280217713985870248ce60841059682d6c3eb61edb0bad8236c13b61f7b05238511c3d4e143d220e871f439ea5becb985c5004129217c904dd856ec3b760bbb0bdd85d6c11b61cdb0b6d8276c3ef61687059387cec3ff609270a6d8b30413f615e704209b89416427a0b1bb882752f417680b0e695682e12921cd33805995ccebc617c904dd856ec2f76175b046d8276c2d0e0b2704938579c13aa680b8f8a9fe4c4d8d700b84a4850f439a615233f7987ea42f520ba922f99b5cc17ba0b270b9385d6c11b60b5b0b7d85fec38ce170713e3824e439f217e50f7c8220c28661622a2f9c50f439a6152304ea912942d0e14330bad85becf3617ef38a00825242a4617c904dd856ec1776175b046d85b6c3ef61687041382c9c28761f3b0ffd8721c124e0a6704fd824e4c1e609d50a8a87c5411120b212bb2910742c4560f38e6982554f5c6544318f982f729ee714d31f388257c399e60d305b282554d4e65053042b85dcc806608c33eb9c5cdca0c614beb6b9de34cf5c627c71e208209acae71cd30fb8985ccf3e246730e6d87acc3e0e17e4b0b9c25242f9209bb0add85d6c11b60b0705938249cf3a5467384a487ea4e93279f0b539c25242dca1de53f9985dc4b76674730be49e7c439b674e4ba39c5004287a09bb0edd82eec2eb61cdb0b6d8291c138e1e670a6d85b1c2d4e084105e685284c0c6150d0f96823f43bc55bb38a008252439a61cdd059699acc2f9209bb0add876ec2f76175b046d8736c13b60a47053382d9c102e14db16608579c108215330a50922cc2a1a09731c9887a4acd6714010a1e82824381279f104208736c16b61f5b0b338505c4a6e175b046d8291c16ce48b304b987a4c290639310a86522ce287a15230f118e4c43e06150cbf99c50041292143d0a91944ccf5c608270a138709c144e175b046d8736c2db609bb0b7d8211c2c8e0b3b0fed86fec28ce17c90a9c82bc4a9e21c090f6082704c86551338a0082524287a1523341987ea4381274e505ee8736c164e17270a6d8711c3c8e175b046d821042df61dfb0fd3873043d8209c10a9c990ce3f7215c30b5e87df4d1c5683384a485f241376175b0a9d93a52806709490e699474c2f9209bb0add876ec2eb608db0e6d82c1c104e0b2704939e74c85067ae305ee823742b6614330e3985f946082501325215e74e39a61f710bf2850cc3b3a358aa8e9c25243f521c0923699e7c43ee21cdb0f8387c9c758e17e4a369df34c4f8e09e505ad8536c2eb61cdb04139eb8ce9c97cd38a009e34c17ba0b270f9385d6c39b60b5b35a95e34e39a61eb33d7185f942c4e09db04435834e2802094925a9827542d0e09870bad8736c16b609bb0be487024d6a77eb9042052d4e12921cd30ff285ea42f9209bb0add876ec2f76175b046d8736c13b6153b041382c9c390e09270af39fe4c17ba1f1d30099414cbf261d9d0fb8854cc490615b305399ca4c2ee67a43212987394f6c54253bdb182a8c2e361f1b0f79857cc2c56172b04ad822cc14a6166305c9952843f5d50538f248534c28ca5862bfc9dc76439a55f938e698717428661495182093a52cf2709490a5d872ec157616bb0bad8236c39b616db05ad820ec13761c7b0b7d85fec280e0907056382f1c394e1c670eb382b9c3fce0bdb0efd8581c2e0e15c70a138269c130e1f270e7d8251c2f921ca9214994a4ae52717732f1654a4e10ae1ccf310950a4e2802143d0e698582416ba0bdd3b099d78c3b3a3dc70a999316486263087042085dc4136a47130e3e90d2466e209512d89823f42c7147139c98875d42a195b138a1e871f486921c990edc8550c27f943138a00850f42a7215d104c09bce416ea165104498524c12da1c7d0e82854b43a5a092d0a86873f43efa15450fdc85f92ec271cd30ee69d094f5c61c5d04b68275428661d752909c74542d25621385e682fe4fbc65412ae09c5c54921209d53a09deb8c17b9541384af9df8c13aa4ea50e8a87c74c02649e32809c7c943ddd60138a6987d0c2e6e14bf0bb985a44e9e977e384aa9eb8c17ba74e50bae827942a0a210705df9278c294a1f250fd75f78e12be75e305b29118ccbc575e3a252876749d4965e385b282554177e49e30a2a96b8a93c74fa305b28255488c66ee2a0f1c5004108217713e715bb8e2ee65ae33d719d3943a6609e524d15eb8ec5b21cd2ad71c734ce6c65b630a999d3942b661f1d24715f38e136a1cad22718778c2dca144504a88770289c7143d0b5e823f4d1c71cf50a865238e287a7b63055185c6c3e361ef30af98256c1166146326c0872b437fa471cbdb1dbe2429a55b638e6982acc3d6614acb9b1c500439a61f710bb88541410821c093d3185f9428661d330f598841c17ba0a5d24849b98c29a66f090419870542c2a1d2eb731c534cde12083328e89d89428461caebd31c50042a461de5129b88f9ce9ca175d0f6887c842e420b2d0a868289472621e9330825118e3c9214d32c31c59943fae151f0bb99418e2d2266f4b031c50f4136a1c0d0f5a9be8ed69a1c7ca7d1c252439a644a504ea93a943a661fe50e8a871a47b8e1cb30e8282c7c8346428304a285dcc3c923a370f3785b24d26a1f65289a878da934742833bb2891945a9a1e6ea0d1c50f4850617733bb2829f438fa27c11ae059a8e12921ec90fe485dccad856aa384a4874a4115217290b24872ec157608db0e6d821ec3e4e25670a545928e119a5b230e5382a9c2d4e1ea70bad8236c39b609db0a5d85a1c104e0b270493876ec3db6164931ec82922b64762230a5d872ec157616bb0f5d987642eb608db0e6d85b6c13b61e270573821ec2f0e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cdb0edd87c9c64a21fdd059487ea42f915c7b8a6982b4c730e1f22ba3dc75d416ea1c7d0ada82102f0f716551e058216c7c4a70b0b83dc500439c21de10420501ee2d4e08e734dd57eee12921cd30e5385a9c2eb61cdb0593876ec3dce32510fee9ceee3f3a179d31ddca9442f9143bb8a6987f4c3aae1df71fa189e2c509155bb847082784108145bb97f98b3aaf37716c90fd88e392d377143d375d9ad6411a61d0d05868520c13fa1c7cb75dcebac28794ebb8ea982d4c14263152b35dc28543b5146bb8e3e85d8c2a655abb8f248787c16ee0b970b6454aee1002177304c182e0cfe12563b205d82f543faa0b0f0eaf85d7c38de1cef0ab185fc43c266c8b04a9502ee1002793b299d9a4ec3fd21c0f0f678213c389e15630bf88784c12a6733b905896a62a677098f05b785dfc2fde0b690ab1871c42fe21e1304a98950c1711793b8b67859fcd2770abd0ff58206c14361ef30af98202c2b16159b0f9587fccd475563bbd1d8723c15da147ebd1dc23b413da0a8eb51dc20043c926c3b3c1d82ac42d621fb72a4c82712d8771c57052b8225c392e1563221dc784c12a5783ba81d8723c13de147f0bf891f6aa07708012bed82da479e247db04248efacefb714710f4055f6e43627b310f0751f6e16d23cf10fc456f6e2802143d0fac85d64a7b740790e3e58f6e287a1f19044c9be8abbb7080b0ff98f3c29bb709493af88e74439b614db055d85924149247f13fad9a594fdb627c723785fb6e12921cd30be4826ec2b76175b046d82c9c124e1fdd0b36871cc11b972dbaa159f56c2a9a39d10e6d8536c1576164905249836c129209550bd49dd6c2f92174d05a68f8c43fbd60db84a49bd6cfeb709d5187d898dadeb756711458820faeeb7094904aa85ea42f9209bb1f1885d6c1476392729adc28dc3a9a1636a1adc75ac2b197d5b8bb995dacc2b6455b0b278787ca2b6149ea2adc733cfdd6495b05fc9e16a92b71c5f0e7685d7aa2b71ced3f755856e280209490e699a6b4e87a445920f5852ec1576175b0e6d826ec38f60bc70ff38531c3e4e39d10be48582416ba3dc705ee829a43b3a661b0a995e16e28020949398d85f24137615bb0edd82eec2f76175b046d8736c2db609db051d852ec3ef61687046382c9c3e761ffb0e438249c29b609fb0af385924149241eb0fb885dc4a3d649eb166082104dc4a0b21254d961ac2b3a2cfb05ee820f4ff2609d52784820fc39da0a570b7b9326a9537083f0e768295c2dee096f378d9d26ccae609d4a64dca4ec2d5d749b8e698548cde3609d5358d877943a6215330f668b3ec3fba293b0b39827e42d5d6f1bbd0585254ff2615b305ee9ed8c3e3a08e5260d5ac6e13aa15b90fec5cc6e28021cd33cf88736c2cf614c70f9387b9c282e39d1300d9d78c12aa741b34d6911642c120b5d20f5829a417ba14bb0ece85d6c2a660bc7330ddc86cf2121cd10f18821042ee27c1ab90dc50f4112609730f8182db2f837143d0e3e85ed486914c1baa0d82a8ae837501b041f5506e29a6171b0f8d87bcc2be6085b04ad9e5f41065501b8e76826fac03714010a1e8734c2b3a64eb233993a94e9ca0bdd05248779415660b5d0a5d872ec2d76175b046d85b6c158e1ca704bd8571c39f60bcd0f9696d8c13821db53c04527ae2a7e1ced047f547ae3c7e1ced0bbf507ae4e421400bf75da3acadd55eeb84008775417aa78eb0e2f55bae1002083f39758775417aa0bf52075871aae5d70b1f317554baeff2609d4b175c2fe4b1d542eb8bf78cfec2efd5ceb842d8dbbc3de615ef0acd9c9aac9d774e504f293a92f1d739a505fa563ae11ee7e38b475c534c3d4609a30b2982e6c81d70bf3044d9ddaabed71ff91eb08708c3945776b85fc82a8aaed708010a69823dcb4d614bd0e5e87a8c134615a30be987d5c2a7e097f3cf68594c2b361d9b0bcd87bcc2be617f30b79873ac14d6466b045b961ac157e16350b1682fd4101a1421052087a028cd71ff93f128f11ab4d772ab0e6782fe4d8d5726b8a6982d4c3aa642b10b31971ae282622e4b635c2c7cc0d66983346a82b7c3abe3e470baf561ae399a39d12fe4881cc76625e38b035c2004280209492cd585d6c297616490524876c42c1209090be4876ec39b614db042082dc4cb561dd50fea8717c3abe1c6f0b76910d2cb5768d5041f9e6ae2dda1ebeacd5c252413761c7b329585f22a357140104a485824121217c904dd876ec2eb61cdb0a5d8536c2c9208410ed882dc4aea972ab8fca852943e4a1ccf058f820041292532b0eea82f543faa0adf0b808717c3abe1c6f0e7785bb460822b8105fa8736cbd521dbb0b3d85f0c2f92652b0e54874542ebe41cb1d3d85cbaa65709492d158736c3b76167b0be4994acd3065019041f594ae2802143d0b0482d74149274250a5d85d6c108e0ac705e38759c3b9a096d0a41918ac3e4214f4a315c29a46bc25212ad15c500429b60abb0b2482924e856698304848542410820b710fd75d0aea0326fe4aa15c2bd411ee71caa215c2524159a5b59103997f2439b614db055d8e49cace20a3b187d897429f9716f729419de643aa567cb8a5d872ec2d76175b046d85b6c16b61407042382b1c178e1ca70eb38576c2c0e15c704d38259c39f60947214982f3483c571cb8fdf9eb2aa3972865200e5872efa964798a0e5c55643fb226c10e6d87bec100e0987057c8edc413a97acbb4a58e74439b614db059d822ec15761f870e238791c2c920a49326597d2aa99708ed13235932e280209490bb89e7c4108217c90a50826ec3c1a175b05969c742be97140104a492d2cfa9608410578870242f923e3104228945a96977d4b39a5c5004287a08410a5097a0afa97140104c0827044f761e0d0e7a858242a124bd91c778caead297140104a485534119a0acd33c985924149216f1212585824121217c90edd8736c29b64fb904205292e10661c130f295492e39a61c5d10b35092e9ee65a0b224598e2cb1e24b8b106b9112ac897522504a45112e280209490e6995a2c2f521c09225293a9413aa) (ReplayFast.packedGroup 6 0x1e330e6b9339c171e0a1d2c7387e54294a6c290fb787d543ee26b64a98bc5004129251170e8882c443a621e3b0e6d82aec99ce1517050e859243ee214970a529639aa22f15bf350b5845e143a1ddd059387c9c114e4e178bad8736c2db60b5b055d824ecbae21648b50bdc85c99ce148eb90bc5224143a17bf0a0082524287a63e70579873cc580271e72fb382b9c2dce1ee70af3851e42eb608db0e6d8276c29760b7b0bdd8592414921d713a0385f24170209bd05de8282415b27b06b1f3c557cdcce0acf2d735779e17f263e8b6f3c5004129208b10f9887344164217c90a9485122d3cf39a50fca91f1ae3cf14010a1e850643b9e1c2f0497856f42f7a7b070e6d87b9c58020bf92c4c56b9e15e6091d36a390e348c0e65cd3e339289af9cf14013843850f2d9cf15030b125339e72120bf91acd5539e3cc6308cb273c20042ac2309b0f405639e17f25aa8b473c548c39f21ef905ac8588ac1cf0bf934535039e143a60c6bfb3c9c0c14755f678a0082524287a2c01057387b9c2bce175b0e6d8276c147614bb0fbd8271c3cce17bb0b248f52c3ae274070fb885f24106a1c3504de87cbc2da21de30f9887b743e5941678a7d82e9c3a860838b733c2b3ca58d4e678b1a8203410d60a6b0f7985fcc2de6084b0bc59969ae4cf09490e698799412ca09d4be33c252439a61d1d058e8795c3b9e14df0b7f827fc3a6e0bdd059387c9c2eb61cdb05ad8d4dce7195fa78fc492e9c10914fa78a008252414921649276c94d1af74f1d3116a89ce32d74f15593bfd52e9e10021e490bd8821c46f7143a78ece87d8c15595da78b538f284bc8d4da7b6a3997348c0e6a26b2d3d529c3f1145a784a4876ec3df6080704c38709c2a4e1f270b3391a9ced4e6ea78be493a9e2e2a4908bb53c25243d9215e5297551a9e39a6710705ee850cc3e2a50470e2e54a9e29b6308b2a1350a9e10021e4905f888762d94f1cdb2653c531c3d9a4d7aaa53c20043c9208490fd8885ac6f7168a784008d66cd64e3c0b042d8716c3de60bf304358506c101a1ff50f1a824d4157a16750f405ac9e100239a5040687fd43c6a09350f40859d4e7916d27840087fe46b3622e128938e694904e080d0ffa824d4e24f16210f405449e2caa3c0b042d8596c3de6080b0b85821ac2c9616310ffa82a4429223990b513d0e34944f1cdb0e1387c9c2802094913739df1ccd460a49276c92deaa84f0b5b0f6d85d6c13b617670f5395f1a904f7fc73813cdf1c7d8550278b50828c2c04f17670f5397b1aff8f2f4b051857f1e12921cd30ace9a51aef8f091d258655f1e383a3ca125a351f1e10d61c6b053587bcc17e617f3044d85e6c3aa641fb040185c8adb8f66a3396d5371e28020949276387c5413aa15e50be485b4492120a690e989a41c13723f70bf63dd3942f915ec79e5096d1add8f1d61042453b1e12921cd30a99894dc3bca1715374385f22d58f1d5d0f8a8744c12e552c7b3519f56ac58f143d237d8550c3bfa0b0cb663c736c73a21ec9362395c1ac98f70c72f548728c3fea089b05018a1cae18f140310a15431efe8e0916b063dd01c2c9140c78fd29d9eafe8f66a32a1557d1e39b614db2ba353d1e107a7747b87d87f72ae8f14010bb085b8410817b47ab8385f22b68f1f5331a38234a968f1f533aa38234aa68f1d7125bd58d1e287a1cd30e8982c4c8d756d478a6d89b9ce71975478a1e8734c29c61f630e3e8544c2a65694785ee82d743aba17c90a998959c3ec62730af23c50f42d4e08e70fa98234c162622a0a323c2fc4efb57a479d478d4dab48f0b6916d05a91e3c921feb0a0d87bcc17e60aab0e258a1245fd96c4784a48d76c80f61cdb04c38549c3e4e32510fee822a43aba52eaa823c579413a96047aa218579412717f878e1b82b3414bd6f878e6990e3413aa0be50a9982b9cb40e1ee6adc3df61c13aa09490e6982f9411522382a1c3c844410797d878e6985a1c3b0e175b04ed82b9c294e1533042e820f2b30f3ca124c35a61e3d820840a4c3d1a1ce9e25187aded828e2c30f1c55142489e2c39455e878ff98e422dd0f14010bc89a1543a620b19170b51a1e2ece6c39254356a1e29f66c06b543c71c42c594a878a00850f439a617670a7385d6c2db614870e5382b9c39f61533051c858e417ca09d50a4a9c21e3ab20b5929ed5821e38e21eed3f83c58b4109233e70e7553c1e3dda1ebebb83ccb6c286d570791738734ace0f17050f0251c1e9ae22072bd83c548c29f60ba7177952c1e12921dbb040385f242e2a16d10f7c5741e2ece1ce70bad8276c16b609bb0f5d9d0e2f20f743d16005641e3be21658b483df0e43b221d30b883d8fec2e2a2536b083c734c3b7617bb0e6d8276c58a215e73b615581e2c0a1e36b303c72443861460784dd876ecb40f175b0e6d9f01a940f08cd3b3d5c81e3f6e1cef1e3882bba840f4c070b245f01e3ef617673603c5a9cea194c07a66282522e80f09493cf8875c42f9144078402858143bad5807840082fa42fd239d6b803d2c3493f60a48b003c2014395d400785b485622fff73a8f042057fee382a1dc4b7fdc736c29b626e6bbfdc5454144957fb84a48767417ba0b5d0be4875c4d5467e9cb9fdc2aec3c8e637ab1fdc252439a61dbb0f9387b9c2f92215305ee557ee129222c3192882d7410ba17c8b4fdd87ec2d0949fb84a4828245a625e98b0fdc75f4130941fb8a698754c16a64d810ed985c8aedf70ab5058655bee115a146d0e2451bee2802143d0a6d853ec3c8e16a70e3e89eec2c861d0d0bba82a0c108215c10e1c553ee396e58fb247d9e3ee28aa787aac7dc762410aa1788a47dc8f44171570fb84a49ceec39a560fb8b0299a8cb0d57f7b8a0082524c3b26b592fac8736c149216490edd875c42ee24b7b8be4870241081537b8bba82102c6f7707b0b24829243ae264cab6bddbaec11a54d7b84a48734c3b761f270f738c9443fba1d9d05ce98eeae2f7707b3b3d545ee29a61fff05d6876b41766155cb73dc284c38ea0bacbb3dc2524687635db203d859241492)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa30f9c85ce42e361f1b0f79857cc2a961c2b23488786c12b6450f0bbc829744ec20a7d0e31822cc2efa1f1d051a87774164e17270f9385d6c11b61cdb0e5387d1c3f4e1e470ee189eec129a16bf0e3e5a2be280214d30f418260c170668b11ff58206c28360a1b0f79857cc17e6080b05558796c3a960a2b0e2d87fcc8a1e218104bc8297410661f390f2a8714c11661f1d0eee82c9c3e4e175b0e6d82d6c15761e473f275f8beac9e1e830a219a2c43fd6081b0a0d8286c3de615f305f98202c2e161e4b0fe582aac3a960a2b0e258716c3fe64e4f219a960bc2f7e61ceac17c7924287a14d30e69851f4126616bf05c791d3cb0ee0ba50e18855fc3ea21751380785b24efee1f1d0e4e878a42882083d041982c9c3e4e16150bad8736c3caa0b5b04dd82aec598214a50f9297cdc3f5d61cfab7b85004287a6acf040c850642a9e14cf3f1b82e9439b614fb0e1c5ab3e10021e4923a7870c43ea217510b649dfdc29ca14410b2082904df3209290e3c87c743caa083d0e9287c94164e1f270bad8736c16b61ca70f238b304da6e16eea3a7c200428021e4922fb822443922450f0f4085b2414ba0bc10410828543fba0979059387c9c3e72175b0e6d8795416b60abb0f2387494fc9f08410b248270416194e4f84a49493c39a5564f99b58b98448222471191d82a8c2e361ef324275493e3a3a0b1d0ee785bfc13fe08bf05ee82334164e1f270bad8736c16b61ca720475213e10021e490fff8552c38560beb042d8ef843e3615f304158786cad1e45f70448872448a1e1e810b648297417820821050a91a4465ce21810bbc90cd42e721e5d13b087f742d5a1c63059387c9c2efa175b0e6d828d4108e1e471c7d55a3e10021e490e1887d442ea216c93bfb85394ff91528f85a185d5c2fee142f0ecf87b7c15fe1bff04c7852fc3dd208cd365b82e94911f62773f1b97eec39b6408f8f2390cdafe1f6b0f0bb98e5ac9e1f171b0e4d87bcc1016084b0e458fb0c99ed6b0fb1878956c679668b1123858c3e3ad23ec31c159743e38966d0f85f98506cd161750f93b0859e412fa1cb8a287c20043c921c31044887244d01e1e80a887c20043c9224111f619c83c3de6154b042d8ef843e36089b0af982fcc1296160b2a075c83e10021e490e058792c2e363be10a2d857cc3a96540fb807870c411221c9105b09a03e2d921fc1335d5c03e3c921fd10fa885d442d9277f70a72829c4125177f7840087a0461360b60a3fbc5a9c866d7bf78bfd87fec2eb608db0593856ec2dce4f46a1fbc506c14360bf304058712c3fe645f6aafbc58c4146245f7840087924392208911eed527de10021e490a0d8286c17e6080b0e2587fcc2d9231a10f4055bde3a1e158f05078223c119a44f6b57bc7fac28360a1b0f7982fcc1016158b0e2587fccbf4d4cf78b18828c4392208911ded513deb96e7fb6bc7bc5004287a0abb0bbd853ec2d4e08e72d4392e6414921c7d0469820142bfa1c3904508709415b15b778fff9e5dc2bd21e4f05e7820bc2c5e08cf0e078210c2e9e08cd0f0e85044174a4676bcbbde9dcd1621fff05a78287c39be16df0eef8597c161e084305d28717c119a1411233bd89dcff6d7a778fff9a2c439be0b0f042191f5aa4ef1cd5313bc5b5458020ae70f739b1de2eb61cdb05239df5aa8ef143d0e698538c3ec6338aac3bc5674396a083d05868b3cc3e4d60778eae82d74f68d7fb7846697eecfc6e6cb70e6d8791cda6d67b78a1e8734c158e0bc70e5382b9c3b9a1c7d31a3855b42ec63572aedbc734c11a61f530fb1885caab6f09490e698757416ba15330be487d8c83a171b79de5820043c921feb0a0d87bcc17e6170b2d5b8712c2c620a311af587a02b56f170b2d235aade2b3a43872be35cade2b3a1cb50f9658ade39a614f30fb9854cab96f5937365bc536c4e9a1cdb0edd87b9ce1f63250bc5bc534c2e36089b0f7982fcc10b60b9b2525502de396a3e7b36cc57cde3b4a4206b79bc5c6c3e36089b0a4d87bcc2be60bf30bf98212c16560b9b04d5929643ca543378a1e964dcc22a6d378a00850f4161a1d0d055a85ad4f26f537b0e3e564def7ae1400b49bdc1ec119a14db0e6d9f8dac26f09490edd9fb1afc6f1dbb0f9387b9cee8e3250bb1bc5004129258370e2f9e0dcda8e77c721c69181c39b60a490b24878ec384e1f27276c95ab438120b21301c85f22f06f0843241b560de159a47072215520defe8e52c6b81bc210cbdd550378e6987c9c3dce26c6bfebcbb04bfaf1cdb37ebc791cefad4fd7aadd85002efaf62c7128b55f5e153a08b2b3ebc5a442d1947d78f0e8717af7af0ae105f082102d7af1ef30b8599e62e7af57071ce854f5e3dd2369b38bd50f5e164e1f270bad8736c137675d7855d9039aabaf08010f24828c42c62149105488f76a93af1e491cd089c442c6161d78566878da83af0b5b0a6d87b6c2eb61cdb04ed85d9c3dce1ea7375d97d6411a6754731a39169aa5af1fff0b278507c9eae169eae6bc257c399e40d6a66bc2014c1ad74d797a5858c2a9af09bb0edd85eec2eb61cdb04ed85d9c2d4e15e72be35835e63ae178ea06bd3d5c4ce97f579a4285c6abeaf14bb0bdd9039a9eaf16d9058f9ed5aaeaf308b160059d5e16960aab25485ed5e11ee4b56adabc7fe43cc254faa5abdb49cc1ce16a10b8f93e5c2bf20ad50b6a823547296160504029101c6b3616d70f9b852dc3a6e0a170aeb8b32c48221ed719b58548c2ee669e7055185c6c3e36089b0f79857cc17e6154b0f3587dac17d6091b042d8556c3ad61ceb0ef58786c12b60b9b2574824dcb5520a1d0a5287c9417ae17d736538c1029f2f71970b6b87cdc296e1d37050b870dc2bae1773267387b5c3dd20ba505fc9806458020ae70f738579c2eb61cdb04ed852ec2f7640e731f45c65e13d214f70bb99625c3a4a0ba50ad29e25c100269e726738783c391e16350ab182fd416a614210ecd9939c2be60a410b2082cac3b0a54e70eca8a0dceec978978be69639ab12f143d0e699779c2f9a5317043e82e8c10c6) (ReplayFast.packedGroup 6 0x89b0f79857cc17e6e600e980c2235c6019301d280b8c0617f2c900d180c534cbbfe6af705a98903c2cc6083326288716c2cb61ef305f98202c2b161df30b2597e9b4a03088d0ea68215c9eadf9018a5e872f43eae1ff7200e977fc3b1dc9018e678534df4021f3d0eab877dc147a153d0f698574c7e86098f21dd85c6c3e36089b2eff87bcc2be60bf305a98754dcc0316f30f4d85a6c17162342fd00f10046a6e0b5b0bad82c9dc402088f0fbb8597c2f2e63ff2effa9003c4038201046f85b7dc001820184a48734c2f7ee0010e8e82c742cae1ef70e3f85a3c3bba5dff05f69c9ac3afda401bc9a82d4b88030b170f5b82d3c141e5dff05a98598c12c65cd110b48da1472ca2d051fc492e9bc00314db0e6d821fcb43e095f042b8523c3d7e0bed04df823dcfbfd47ff8bb6857b4ff62158f05c785a3c141e7a46b1ffd67fc1022637ebeffdc9acbbff159b0fcd8d65c3de6080b0f3485bcc3f165bd0acffc753493fd69ff840887d3a93ff0811041f5c7fe29a636ef15b78792429a6159b0ecd82e6c3f361ef30af982fcc1016084b0b1585cac12b61eab0fc58a124d1fe08330e0a8704c3caa1f650b64827c4171258ffb38387712d1ff1e490b318239411660a9d2342503fe2802437f0a1e57dfe3eee1d4d05bb53dfecca21663047282d4c2b361d9b05cd87bcc2be60bf3042597d42c6ff4fb10fef50dfe283226c2bebfdb5fc10015d7f8a118dec2daff28490e3893c44b7a20b890b208d26af2ff174d05a687f7ad2ff1e490a6985d94a26a14150e0a85b2410661c9d1b79539feb8be71bf1c45559fe14c61ce51f2e519fe16e21571322585d6c170e0a4739a5549fea37e5836b13fd0a0cc17d427fae3f951faf8ff284922dd571fec17e69830a089e8eae8ff14110a8b551fe28ae14f7040087924dd7e3bfb12388f04448227b5f3eaf93f2cd30608ed0b769e8ec139e1f5f0fbf875fc29fe1c9f0f749c6fc2a6e4fef1f619275c2d226a03055185f043ea21f1b0f4085b242be61e410a4e90d6ae37f1605345f546fe39aa2c01103982924dce20ae6b75fc557c159e7abf305f823b4100a16aebd5fdb2fc3dd2563b305f52afe12921cd30edd87c9c67421d1d058e85772d97f171f043f9c2fc917e50bf305f827b4f47668bf85d29cc7a917f7f1f0fbf5c2fefe3e1d7ea85fda60cc17f28653eaf502fe81621caebf9fd4f7ceba225d72f8f9a9c2ee7f0a630e729fd42ce7f743d2a9f824242c1208411e3385f24137615bb0bad8236c29761f3b0a239f52c2c91553f8e6982924458614bb055d875742eb61cdb0a99826ecabf5413f8a00850f4161a747b0e86538fea87e663f04329777acc7f723f251f93fbc6f8e3ec32bcf528fe106e5ddeb91fd777c2c0a09490e698799412ca1d0f05d28b344efad543fa7279e0fc2e3e6cb6bc1fd777c10ca7bdf044f9ed7c6f8e3bfb142482cbc866e635f04028729c106e175b051d8975af7bf159d041e82c9c2eb61ca7205b54f7e4bae6c1126b88ecc2fbbf61cb0a005777e17f26edf056a85b5411aa08050b029393cb9de1daf0f9b82d5c17ee082f0acf85b7c2ffe4cdeb76fdb97c2b3e17ff2b6fd637c15aa16d5046a820142c0a4e4f2e77876bc3e6e0b5705fb820bc2dbe4cdf9e08891c448223ec312ad9e37e79e24feeac6fc5efcdcbd68df9e08891c44822475ea86fc7e4417222600a06fc500429b614fb0f23828e43a1a0b0d0e509d8d28ebf3cf1388f5ed7e13da7d5eadafc7f74107a1f9d0be485c54ce3d635f84f69357cfabf0b5305318798ceec94d5f8acd82e6cc2be1ef305f9851c43f6216f304458ef6c79e20a30b0afc566c71ca7e5f8f7985bcc79e16e5f84a48734cc4be1d1d058e9297c9c9e1ddd0e6a9d87a94bf1ed50a6a9d87c2bb9625fae2f85354a5de33a0ae2fda27c28796c5f8f7482e941491745f845f85afc397e14af040282e94c4ee4836a42fc553c3b9e1c2f04978533c141e1f8f2d0f82e94100a5ab0abcfc50f4d93e0b9f0a2f8747c3a1e0b2f05d282014953e0a490b249c67c16b61edb0bad8276c3ef60a470f539107438fa15433b7d5c67edd3e1c9f3f8f8227c2ee26a1f38cc5ba7e280241eb0a8482424113e14ef042082dc4ca3e146ea54fc52ec2d76175b0b6d82d6c394e0947219b5b27ea93e09ff2b8f85a3aa93f143d204f8563c171e088f344fd687cd03e1cdb0b218550c6285409f843f95c7afe3f54cb055157c7e3f3a083cb78fc25243fba1fa91add55c7e2f7e471eb38fc51a43df1471fa98f822fc295e0ba504029cc7ec4ee7f46a98fc252439a60ba52e7787474163a1eaf0eee82014ec3d651f8ab182a8cde6e78b6ac8fc736cb43d691f9243933da923f08cd2b0f5c47e3c920a311cd085d442d9249f718d09a2c47bd9761fafeb87c9aac3f6cb72d0f8736c3c8e47f6ad0fc7b9ce3dd6a1f8a00850f4148e09470aa385d6c2db609db05ad8729c2d760afb04208292411426115051c5a07eff6e6cb7160082b9c3dce175b0e6d8291c2d4e6d36a7f7c74e4efdf14010a1e9fc3c2d42528f28f7820d4286a1d970ebb8587c29be09df0bef8797c2e1e08cd0f74997be3c1a0a470f2385d6c39b60ae738f7cb004fc6d51efafb78fb0c85de14d5056a87ba4156e168f0e878563c171e0a0f04478545c674208cd2977c26ecd8ee1dbaa177c53dc28ae6ceeae77db2dc911d6cef8bb99f8bc39aa16d50e79823ccbede50ef27b78510c5cc2323aa877c5c2c48e21ef30ff59a2c2bedf1c4b3687890429edf43350400879242f7e47af3837870c43ea217510b649dfdc29ca14410b2082904cade0aa31563859e47f79656f8a008534c3d060b83345887fac1036141b0f79857cc17e61e4b0fe582aac3ab61c5b04948ba0411721f1d1d72820cc38f21e550429821cc14ba1ddd059387c9c2eb61cdb05ad853ec3c8e08410e86872841471706f8400879242e221fd1044887244efee16c905e082084142a4baea3d7c734c2a9e1dcf04979ca12975f7daf345785a3c3a1e0b8f313b5f6be287a152319b58b98465ce))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ceb0f5582af4142688e10569874cc14c6557105b2952442f5a16f12448851242d921db10e4e878b311c308010a69820ccb9a29e61673078386100214d3053ea25843cc6153505a9bb5842b361d9b05cd82e9477f61ef30af982fcc3dea162b057582fac10b60b2b04ad87aad92c20ad31846859043d021ce50fe09524411661dad0bd687f345d621e1314d99b244d3f5ed618a1e8798c2a6a148f0e5782d4cc5a21d9b0e6d857cc29f616a70f0d871f57cc29961850c9d9a3d2c34fb154b0d3d5c167dc96192048534b12c316f30ff987bcc1016171b0acd8286c3aa60b531cb78b9637cc30ba516b877987f942088ecf30c70543c0608210e2c7398629a61cd32e68820cc9a6a0a5d0ad99d9c34cc333fb39358decb0cc38a610acd82e6c3de60bf30ff58226c4ec21f22c530c534c3aa60b530ab18298c5f6616130e098d61b04c3150f33ab82874103a1ef30bb987c7c293e1feb25c893aeb68c30b1f523075186287a1ca70ad3bb28348c31ccf423071186776614b8c230c2efdbf41f8618bb990eec7e86171b0f8d8226c3de615f305f985bcc3d36169b05c582e6c72121d5311a182d4b7f437f57045177e8610ae1fbf71d07be8628e21d350b169fc1c6aca14eadbd0c20043c921773200e8ea142b361f9b1c7287bcc101616f3042587e2c50921f892153823fc17dad5c104bf78e87bd42083ed1d0c25243e620a3b049d85d6c2db609bb0e3d8789c15ce1587045385f754b4217c93fc98f64b4b4309490e3487ea47ce5f9a18a008252439a60b5b04dd871ec15cefea1042085f242a661d0912f0786863e6208b160d0c2e443f22fea18a00909c41291dea1e55082e8414c208f704af820043d0216f30ef987fcc3de60bf304058566c38b60a1b1e058b6ec6d0ae72105a972a87454208f704af85dcd6f82177342c078a86387a38d8d150c22358e41c2a18fcd8a3c30543a501059f7f2863a9a4f56de50c5565b94315150b12672862f4a4e38f650c5a0c38f9aca18b6a8b004fece1730fa50c72843a19b4a193c185ebba943171b044d87bcc17e6084b05c59f1fbf14308750b7e85933b143e8a134e8662862f4a638cf450c7d1d514324e1041e7228628e238e550507c2862b3a141d0e5a822b4614a3250d050c2d4c3cc60a632e688e5937e431feb0a0d87bcc17e6158b0e258c5931e431e473def7dc864f0608aedb90c893c751e35373f9f79c8671b20abcd390c2cfd8e431d4d2e6b61c86d96e35375d90c2524107a2ea505938229c2eb616db04dd824eda6431f310458873447151a321dbe087afb8643094905ad8536c2eb61cdb0ba3876ec168e17c90fce87c3465e5b5218a6d853ec2d4e74f11e509f39c14718521840082ae42a8214b8ec90c5bcc3be61ef305f98562c38967c7ef890c20043c921f2321dd85c6c11361ef305f985bcc10960b8b0424b57043f11ae218ac991ffd618217cd5d108595c3dee15cf046f82bfc3dfeb2210b476e88724420b4305ab82fdc105e16df0bff8563d6443a5010552a3f03244390c104af8733c1002f8210fab87fdc803a1d8f0acd87e6c71ca1ef30405851c43f6216f3042587e2c6b4283c10f407e08629a6148f5010b40842e861d570efb852fc3a9a61872733740874a021f770bcba3f034043088d4be08d4dc29b61cdb0f73bdf0411ae080f0dffa3f0617f2b7c0fbe0cb005cb81b7c18400aef043c9197c1840087924162e1eb70a1782fe57783fdc105a98566c3f3638e50f798202c28e21fb10b798212c3f161e810b64a0f065092248afee0c20043c920a630f319734442d236851cb28fe245a0ad5c18a38a57063f6237b8f2e0c252439a60b5b0a6d9b2dc2eb61cdb05c385d1c3f8e0b270ef3876ec168e1ee70a8eb13043e3a1f9d0bce85f242a661ca90ad982efd15821c550eca8f9743c9214d305318798c1066085b0b2d87bcc1016158b13f68592ce16208570b6462b0629a6f4c105a98754c14c61e6304199734410ae08f7042d885a43de60a031cb2821ac285a17f4fa60c79242b361ef3042b823dc109679bae260c252439a617dd05ae875743e1a17c90a998cbcc17ca32f1043a6c3078502e0c14860c2a94291de0c1e9a0852f4397a16a30fab87fdc3c5e1eff0bff825fc803a1d8f1a9b8566c3f3638e50a6d87bcc10161cdb0b798212c3f161ee7142487e24580242a726bd82fb411fdd34184008792412921cd30e67ae9043baa0bd50bea87a5c3cee0b4f046f85b7c3bbe09010f1e8757c161e17f51a9b821ac28d60a6b05ad8536c3de615f30bf985d6c39b6084b0b45875ac2d36178b0bcd82c9c3b761ee714248212416a62c010f3882d8c3f9208290e14874cc2f92153304c685d747c2e165edd20c523c287a1cd37220aee043f7a0b430a618730c158616c305fb879fc6a6ea50105ad8536c397e175b0e6d856742e8e164d0fc882fe4960e27830ed77910612921cd30e8e82c742cae1ef70ee782bfc2b921c7f0ab78d4dd4a0215a505ad87d6c2eb608db059387cec2a0e1ddd0bee82fb416aa1d7f0f84a9a056f01f781a15387e236f031d5319fdb2a043fc61def0efc854942ab21eaeddc0c2efd4a02c18165c08215dab01cb8184008792439620ab10f5b8203c39ee58fb1a9b8562c3f166cb70f798202c17da1f9b0b7b82d4c3aa6141337d87560617f2087f62c082b3c6a6dc581b65ba16077302ca8170c06e6062b361f9b1c7287bcc101616f3042587e2c50921f892153b86063d7e0bed04df706062e7e1f770a6785afc2f2e35370a6d8736c3dce2c0126bd82fb43e7e0bf96540a9a062b361f9b1c7287bcc101616f3042587e2c854e3a04e540c2d4c3aa6141305098d23c42d22849127e8e363850314a57c80b7204399edf00ee40c20043c921dd505ea87a5c3cee0b4f046f85b7c3bbe1d5f058785fd46a6e086b05358536c3de617f30e6d8212c2f161ee7142487e2410922c010bd8935ec2d920bed0af885d7bbe0314d3498085d0c3aae1df7051e854f43da615d304c7977fc16a61d536980852fc3a9a172330c385c6c3e36) (ReplayFast.packedGroup 6 0xd4b1ac9b820fb2963f7312c9b9e5fdae61c4b1b0038d9c5e162d73105a69e5fc3cbe35db203d8736d9e61f0b1ad0f8736c3c8eaf317058c5004287a08350a1a8783414bdbf318402852bc169a16913a6b6bcc680f6083ee798d687c7116d730fb98c7b6c52b6331aeb98c91c44ab597318be8a4744159eab30e398c566c3f361ef3040585cac3f168fd1264c6acc63c92d9310e64825dc3bee1ff705bb82b357a621cb70ff09031ce37dbd318a449e3ed5a621d2558e86b4c62c0a081158e896d6439b614db0a7d8791c2d4e4f11581882865a8621d0cec98c5004287a1fbf7518820d4286af131bfc38297c2c0a08111179784c612921fe10f0688bcc148e16470f238251c11aa0a050bad8236c39b616db04dd82b9c17b61e3b0f938c9442d761fdd0b2482ca47c15ea31fae88749411aad0310566a48c364631ea50487748c611ca5e24c918c20442802143d2dac8736c29b614fb0f2385a9d6062ac31858687435a86215c10efe9e4dba86314016c18850e439420840e218ccfec3c26733afc18c20042c82249aec18c50f560620b0d0e86850e42b6a0a830e3e6c0c6c22a143ce818c787c3c7e17735be882e943d4a15a50f8782bbc2cdef7d176e882fe4e3fd8fd1844282e23efa31df927bf6df462d4287d10457877e42fc227830f8761f46174a1ea50ad287c3c15de166f5180977fc38aa284905a99c9ace3fe37c70ab1870fc3fbe154d5b906f7463be62d11666867747e3a21e1ef6e8c22bc3fbe140560e863747e3a21e3efae8fc744107db5d18acea1c83aba314db0e6d9cf5c73a21f1514736174629a617430fe9859fc131e177378906a7469af61cdb0a6d9cfebe3a30acd58e8c581410227fd6c8e8c2bd43f7efed0d0e8c7334b43dc1d18e669b2dcfe7dfed185dfb3b437da314b94290854633da30a950acaa14847fd5ced1e168899d31da35dff566882d4c5092e2a10b31a9b46b9a23f88e368d931c803186d1beaf96aa3f5a31cdb5d68c536db5a314fb0b53b8b43d5a316db04f36ab46c56e09d4e568c252415d208e90be46cb463c761dbb0f7393b1bc5a30a393e73858e385a309e94e6885534399a085754b06734719a282a0f668c545447e5acd19c84a8c0399a3f1510a6963346111ad9510e92853dc2e3ee0d0f268c50f416b61f5b0f6d85d6c11b609db0fbd8281c2a0e1ea74868871f43eb26ce7051c6434724a2143cf068c5efc10fedd510b6a82bcc11e61cf30aaf8500412921cd375a8854cc3dce1cdb0a6da1d443a220b11565061d4736a217e11a9bb6d46154a0a0ecda8e29450ca1eb5184a48734c3a3a0b1d0f2b8773c154a14a50f9285a3c2fc2611713e1820745f65dd518adfa4304291214570ac9852943e4a155f0bf082b3cc1f617e12d4871546b23e3040c2a8c7b0c83a1f9518a0082c844261d951842b8515c29ee8950d4a8c7e943891c9518bd29d43312a30bf97f287c5462de61ff30f798202c2b360a1b05a9962c46b89fe518adf82c7d50a215730e6a85b5411e61cf3792885a842e3e8a5163288557d0ca1c6518bdfab1430ca3094905738579c6886175b04ed828ec2f76d320c528c70bc8f5df251847bb494364a31d710a54749462e3ea250c928c22645b2e1638d128c557d78a21c2f6e2891ebb78a39c516e28c5f85ed219c518bdfb514558a3087f16007314628020a4933e2ad14611420ad8ea28c2b9c2bce3443205f85d6c13b62783051d852ec2f766de70a476a147b32216a16ac8b7e4438ee154f0b0f858142ee689611c848743c174ae690efc8c557c2f7e14010a1eaae44103214190497856f42f7a5a1f0e6d853ec174e15230b028f52c287217a50ea16ae4610fe6cb72d0f97eec39b614fb0b028500576427f3f7cc887e7417223b31042087cc42e429ca10bb98e3159522148eeac8ed18577c19591aba39d0e3cb2316050bd2827547a6e98a0fcc8c22c46486bb20ecc8c564c2ee6d6910b8fbc6442abe9190f8c8ed1842b1e1605424864646159e16057b48b7a44107a159d047ba3a43bd230b27045385d6c2db6093b70d063a474642148efb48c7b843ec2ae20eb48c52242e3efa90f348dc99c2d0e0987270b8561bf52317bf0b02a92442abeb4910bf0b2a462802143d0a918c30439b614db055d853ec174ed4910f5e876f43a860ba5362f828e42c72164904509a61b6923092f207f7524776420ba50fce961ab49238491042ba9c8309230acf043f8523c2abe08010a1e82474143a081d0f5f85f84174a896104df823dc10aea6610acd8766c2f361ef30af985fcc3fd61e1b0535a0c4428820b910f40822c414ea0a3b0b1d878ec2fea175b046d8736c2a6a1d470e5387d1c29f60abd0f8686ff44ce21c7cc188c20042802aa114108853742f3aa6110f98822c5fd421f8d0bad852ec3ef60b070b43b44458642084112eb82f042e421caf0f4087f648f221d354cb074446280209490b688734410d20ba904208275428921f5b24188211411b60b051863af98416f60ad905a28becb4c230949051d9e5c42eb6095504ddbfa847df617c8d508c7e4411620a3b0b1d85d6c11b61d470bc387d1c3e1aa7e0c108c500412921cd34808bfa842eb60a3b058385a1c164e08b10bee851a42f9215bb0edd8236c39b609270a6d82374ff2608410a19827542e420b211863920c32023140104a487cc547420a3b0b1d878ec2eb608db0e6d82d6c13761d3b055d821042f920af10e04851234fc3143d0fce87e45f14232f2ddf0c5a8410aeabe1048e8523b57c382610bb9acf842f7eb9e0d9f0c20043c921cb1055887ac42e921cb7050e8207439ee16f764f08566c3b361ef30af982bac17d61feb0e759b9eca2f60abd0b7a89d0b73c30acf043f8557c2e3e14f748f07278629a60b530ea993aec14c65c6ac8f0c56fc2c0ae9617f7082874291dfee18f5f8523c103a09bf110b9532dc1c286610e57902fc936262d10e6d82aedb5c2353b0ff98da1476d5dae18f248534d4cc20ba50acd8766c17367e390f79857cc17e61ef504fa8532c15d60beb0ff58246c10b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x159b05cdb1b263de6d5b0c364c534d50921d25616487a8c2fa61ff7045b8763c2b4a176f0bb982d4df2027e5f0acd70b261002f0c90bfc87fe438aa0a550b4a87f5c15ae1ed70b9b87a942b4a17d705eba0e257ba24f115668a8c05f0621fc1041082e258e620a8505a97c3276292154d4dd88736c29b61e470b538523c10021e4905dfb1d2439620ab10e6487adc12ee0ad7598482ddc169a43370fbb71d27ea921fd70e1b8575c2ee6c3490f52856942fae0bd744b089e0ce3fe8ed10b1b90cdc146dc3498b5087a942b4a17d705eba2584e3fe39090b1b9717c146df54985b482d342e9ac9490b508f3c5c1621df305f98716d67e2994984a78787c866e151ee4a4c2c7c2ee6f149c4b0b3123629314d3772485d0c3bee173704c78228dc0920b690b8d8d215b511ee49f324851dc3fae150f05b4ad92751120aab3f2fa7223cc93a4494124870dc2bae1ed70bb9a25846f8e28490f52856942fae0bd743c49c7fd59a216a10b1bb9124146d82498a4782da56892f4495f5887bcc2de6cc49d180a1e245d7df449c4b08f3c36893c5891e788812c7815e44984669717b489308010f24872c415620ad70e5b9e3edd0930b6969846a127f612154d63c4823ddc0920b1f0fdfb7e23c09314d30ba185cdc131e1ff95fd08f3c3bf131e370ffcb9e24291daf898f248534c3caa14150e0ab5e262d9257d7041979e266b363cf0d3c4d0cd4107dc78985fcbb6230f1308010f24a0e2410921f890ef8827c43d020bb10b648212c3de6159b0ea982d4c2c266280c1c4c7e2c10161f9b0ea9a57c416a5ed89847ba36243f7ef988c6c4c534c2e861fd30b9b8263c11460b6955587162678163eb95f587e627dd1208550a2a8523c114a0b1f0f1ba2825a311f1898fa782334299dd189ff44820fb2313359b4f4487bcc2e1637c72aeb7fa26866a359b35eba7a261096a1b0f744e3a243c6dae898402a8a239d1361d7051b63a26291e0b695d4482334163ebeb10f798216c78167489041f6ea26163ef288ed44c226c39360bf3040582e2c3916e488f944efac43de616f30425a86c4167da2898bb38539c2eb616db0e53873edc5a19c89855587aac13561ef305f985fcc2de60b8b0a45b92263f12eb090424712263c3e52d70a8f7e2277d621ef3042d8f02dd113aab105516a2263c9214d30e328c4ebe113143d0e699788c38e67639046e826cc1626086d0ec6871f43e5a1ca75784c5d6c138dcf098e69856743ec674e505ee9d8e4c26e15330b3982554c08dfb09856782c7de611db098b538239cdaf5eb098400858c414620941115e7cc2611eee308d984c5d34b6add3098552ac1c41711e309fa0487e5410aa14550aca82a943dae1d8f04c785c3cfe1291090f8785d35bcc230bb3dfb8583c2a2a08050aac91fa42d427fc70ea8827e42f861ca32f54959a4b0722046c884c20050fe2088f05a6b5824100aba090b079418c2d226a030ba8859e47f7a16411ef6758274c1296098e6d8536dbfe1a60984c387c9c64a2da090fee6e827ae62bf30ed04c252439a673d71ce8879cc76cd8a098400879242e9a48271b388bd2c91f62bab0b1885524634208292e4c870843d0214d13556827cbe8131fbf0a69a9fc42e861edf0b9b8263c3ff20b694ff8ba025a0121e3ef404c5d341146089b102382fcc64ca2146e804e17442ee6278326bd856bc39b608056ae8b7fc6b26e6fd6cff8c5a8479e21e610b79878fc3de65c5f0b8d852fc169a08a2d3f8f6fc4291dc7f18ea09c49b0fe35fbb5818913db77e33ec32aeb76fc7abe21e370ffc8f3c43be60bf30e2dacfc678168960e9f8c736c3c8e16a75ef891bed606215b505866f7c6280214db0a7d8791c2d4e62c70420ac0c5e9421c38eaf8c2fe5cbe195f18b0993883cbe308010a008534db762c8f10e008510565e21c370bb989e0d12c2c8a158388775c126e4d7b0e6d8536c3a0e084158b88534d460208490fc482f5c176216f168b887924129242a70b64854dc395209f10beb8545429b215250a499101c41e65b870be46cbc616d2c2f0e978c79242d921f110a68820c385e308010f2485dcc4f06b071042487e241682094105d8be3c43de6084b0ae585b243c721ea91b65820c3f1e31e490b85820c43d5214d12d5685b2391e308015078870dc16d2df710bb989e0d76e1a0f1c2b882da5bee217731901bedc3bee308010ff58506c1436bf210f7982fcc1016170b0ac58712c3fe61f8975b887a03f6e308015db8e25843d02b07145b87adc63c921ef155d885b2316e308490fc487bc43be2a3015fd8b75c43de6170b0545aaec43ce1dd718f248534c109614ab0b64850a55762088b0a4582fcc2fe60b9b04d58bf9b0ae308010a6985dcc4f0689610eeb87a041782b0717738ac5c65092d17184258712c2c961ef305f98202c2e36159b0a0d8596c7addee718a00a8c0410921f8905eb876c42de20bf10f78877c42a6e17d71d478545410821e49220387c642ab2cc710ff58506c3de60bf30acd8712c16a61d530b648518c3fc61fb10a928ec0c126dcc718a1eafec4126e4d7b0e6d853ec3a0e16a7041c85495606215030ff1828dc9b221d535150829f442ca0abcd838c562c3f1650910f798202c3f360b533788936037f63afb10fc5942441016c2a0d7d8c792410921f890fd887bc42d92084b0f798566c57ca1d53055e8200c7f11dbb1f5d8878db37635a1f1c457aec616d2d3b0d5d8c20043c92082905d888af41061d3b1cd588557dee62c1b11e75afac43de616f304258216c7816a1b13a44b96c4bf4e0b8b6ad8c2fcc11164cf6f2d8c50f42cde1fdf2fdd9687c79421cdb047387d4c11a66ab70e71850fc38fa0b130e1fb52841545a1b197a59575b836309492c9b9b31cdfadbeb18400879242e16158b0b18828c410921f8904148250438421ea91cf069ac62b160b8b0f7982fcc1096088b2aeb66ac78962d2b130036aac62e361c9b0f798202c39164cf6e958c5004287a36717a58820d4286a0a5f05ec85835ae621e4705a68736cb43e1e5efa58e52c4d96e) (ReplayFast.packedGroup 6 0xb695838a8c0410920a6f0ed8bc2842bc61d44e54cfd465d232b298f94cc54a4dae1b299c94c8d4dc3c6d9299b13b878dd23a2083ee14cc534dde321ea304d182f4c2fa61ff70f1782f7c3a7a09d30b298566c17361ef305f985bcc10961d1b04458226d113208b748e8bc7442a7d88998ffc8fb0cbed6e6c90a9f85a8479e21d8f581885925c5a20a394f8cc9f0598a1ef19847bb5c635e33348705b4a74641545f719858c85c64df45d7198a69a34642e861fd30a1787b7c2e46171b044d87bcc17e616f3042582e6d5a3217d10ffc8fb0df8521e3f4e8c8263ce0f6743d33e290bab3a330aa51e78b6a235a33173748e8a37431a330bf96a8c7d466280285190a1e754662802143d560caf06532328519841a850d4386e91d17898664671232e9198aeba4744d3fe47aec48cff8642d425937408cbfb45823226e70f6b70466154ac6d0c08ccd4dc146dfe19f30c85224e87a5f372073bd86523a2961959f47d86617ae09370a52989fb2c330acd293f7986774321ed748e887c3c159a6276dd0cc2a9512c2b0711be38a1256432390932d3949a364339219041f7486612061622c90cd875cc4ede21985668945d60620a393e738775b7833094f0e0f87f5d23a29dd0d60ce6064129e1c1f720c8543c16d20aa55b24790664dce16493a1e97cdc81ceffa90ed89322b3033c7e97374b7fa42abec0197bf4b5ba5c032e1e9050778066b26e26e70f877006616d20aa544b0b6a241545dfe98aafb9fa47a968fe9057aaafa31fd3b3e97bf4cbd2c690e8e691f61ae5a3cfd30b690552be2238fd316a176f48557dcf129de959f48f52d57d3f3e9044782334866df3e9d3c49a2fb67d31f4f0f879d0f4cf8a5f37207382bbc2cde143f0592989fb3bd3348711707b7a6da4e359b14328f3c48f5e155f0a47850042c920a492603a67a44a2eb0310f609391333d34b830b377a7a72e6286c90a4487efd1b92155f0567b7ba323d35ab15304787a63e9e4fef0a089217b03d31e5f0a08afba6119a65eeef74e4da4177e0bf97fb4823dd65d20b1f0f1bb5ba7cdd2a788cb74f4bc43d01e6e99acdb2ba42caa3c0b042d8596c3de6080b0b858592cabadcae9b813a462315d30ba50a08a03a365d316a10b6c82c7c174ace8953c48223501d2c4e90bca859547816085b052d87bcc2fe61fcb0b8d82f2c2d22c9a92618713a610021e490402872bc48e224110b488fb0c15461c310f8d85f043ea215f33bfbbeaa42d91c0e9a7f7adf2301d34da736e37fda63c6e080163b48568428c208f70f40a3da62de61df30f7982fcc2e361c5b058f8a22b8ed308f7058fbada45e968e691f619a47bd6d316551e058216c38b61ef305f9877cdb2d19369dee4a31a42d42ca6976b485044146ea2a16734858dbdad3e969042a8515552d2c5694d3489b9d23126cb70a0887f7b8ad334874d348bd2d72d339a57d34765a62e16086b7d347a5a7a2d2a969937385044d96e0b7727ab87ddba2d39a690bb982e95b4d2e3c913738536c751e1cdb26bd8504484fe143ee734db2dc4dcd8e6984258712c2c961ef305f98202c2e36141b0b2d8b9abf4d3080d476487fd3b4d3f7311373669a64dce1411365bb122394d314d30ba187f4c3bee17377e148228c3c7e171b0e4d9a4dc3de6080b0a5f85bcc10961c8b5df8631a6174ad22973d4851dc133e1fd7423482234a0a584698a8f9687c39b60abb0f238592414921db15034bfea42ee6efa90f0f9031c9c7da0698ace9d01c71de083cffd4c7c94294a08ef1820821bbdf531f1f2baa8fc1c2ae251ab0a4f6dea6135617f30a4d82a8bcf5314d37f14a16a42e861f430461877dc147a153d0b9b878fc114640c754e89fd1c2e361f1b044d859fc3de615f305f985dcc10561d6b05cdbd6a4bbbe14befad4c2234100a15af3009a7b44cfae082d05a9616a611ee1e376854b0aa4111a359b0bb9b46a393531691350182ae42cf208a2e8d4f6aa4db8e083f54e8820153d5224111f61bbaa574119ea9b05f82abbdd5308010f24890442d226a03055185f043ea21f1b0f4085b242be6faa98b2085394c791daa98f249c5ec9b4e08050457890447d86db293501853946775e2a9a6ed8255467adc2a9de5487f7c818ed128de54d7eecb43e1cdb055d855ec29f608e70b2485dccadbee8a936e382014115e3bfb3eafa9004287e1f710b377a2a6794208d30fa9bc724f1ee1ce37d94742a6287a08550a2a856542db2832938bdb6ca43fbe5fbb2d0f8f28439b6215b3c7b82aec2af608e70b5e859243ea6f1c97d94c544cc20e5f36ed94c2004111a91891acd9369c100a6a032831822bc2f82e3298b3c87a042c8264a4c194db71d2a5208050f9285294115e72070b379ac3c60821cdb26bdbe4a32a53a9d12e77b44a52312d3f17c94c7c9c64a21fdd0f8e82974c00e14790f5f872bc48e2510ee894d3fbce8bd91298b3782bbd8aa21fdee094e46246b36323aff14c2bd5f852b829047b850f5d0526dc76314a94043e4a14a50b1b85f5d8aa20bd6e314cd9c4da4e9a290e6d9687d6f919a29855d85924149208052e848529416e2152ee914c252416b635bb13a685d6c3f52783cfe14c534c2e861df70b9b8228c2e36089b0e4d8811c3de60bf304058518410961c6b0e459efa41019b829847b850f5a792e829d7e4a94042c6e5fbb2d0f8f28439b6215b3c7b82aec2af608e73de685925e3921f5305228dcc35f936d271e38b5f249b4eb7c98402852bbaf935fbb2d0f8736c1576157b0a7d8239c2c92f1c92f9b826ec2f76175b04ed82c9c2bce66b0e9e4db71d4792e3c98bb99b623479344071dfd85dcd0da2c6d0dee4c57e47ce20ba55304b574439b695c8c6e4c553537621cdb0a6da97232b9326e739c69b71b4b93d9c90f1b717263b4aa9d10b24919fc1491d9c98ba6aa72333930a5f0a08b82c353930ba50aaf82b3d3d91f1c98a00850f4b50e1c051e509e3dc3ea616bd0e41870e43d821698cf64ebb24e0f6083ed764c20fd9d935cef1c4563b261002163163f8828c3ad93088b0e25957dbcd93))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9db0e538739caf8dfcf9febca73e580f22c00ce7cc2e9589f294f8d67cd5d1d0ef21f5b0a6d8ea3c3aba9378ca7cc9b9c2fc2c1790a6d713e62b3a26e705ad8536c2eb61cdb059382f7416ba1d5d407c7c3e629a608bd0ba187f4c3bee173727878228b01f309490e69876ec28f61ee73f1b85f242a661d716d9c82e344dce0b5b0bad852ec138e56fac3bcc734cae8e0b5b0a6d8ea3c2eb61cdb0a9887eec3b761ee76d9c854cb26f308db0e6d824c414f635e148bc7f5e78af21fcf051787b3c2ee608430e76a8a84119eca790b6a823cc39e6d278d2bce5ce5fcf1c579fcbca5ce5bcf1f979ccbcba5e5b2f349eb6f3c665e6a3d6de78f4bcec5e42ae616d50479873cdf8f1b179e53c85f85fcf1917984a4876ec3e4ebb38e0bcc736d02f3152326537f9e73cf2d0790f9f779e61086c258cf3cc210c9eaed7394b3c8b3eb1cf31d9d0e6e91c9412aa0a68cb3ce84e477961feb0a0d8286c3de60bf3040585c2c38961ff3793c729e6111a159d403c7c9e645c2bbf0d93cf0b443e6dd2798e69b09e5f8f21e4f703c709e639a60a1f703c7f1e7b8f2171f6cac771e612921cd30b50ac1e410ca1d650e3b8767c10be1c9f0421873b5f0f2c2d1041b7e1e678e22907241382cbc29de1d51766889b9c83621ffad83ce81e439a5d0798421873b584b1e079ecaca81e62a66c079b7fd87b9b00f3e9b90f41a7ee4108696b8cfdcc515c2f7e155f0421bb6e5af724e4f051f75ee7e3720b97048f8717c16ee153f0f1f8787c2e9e80b9051b82e94b6ee1feb0a0d87bcc17e6170b0e258fb0dbb72a7891928b02e52171ddb98b50b66e33b736ea705ee7b6e63e9ef1890a08961db1b731feb0a0d8286c3de60bf3040585c2c38961ff31f6188b85b3730a3121fb858c3d37308570adf8515c2e3edeb8f8dcc2334107a0b270f9385d6c39b60b5b0e538791ce0f640b6ef5cc5004287ab0b94c5ca5ae5b57208350a1aa07a414bd96b98a1e8734c17461fa30e9f9cadc119afd38ed5ce2ae555721e2f595c6aae7657284b90a9f62ae62bd294b90ba76cae62802143d7c5c87adc129e0b4f0ac0876042f7a1f4f78c4872d464a21cdb0e23b87a42bae1cf57098652e6119a693719288736d1e4184b9b49bb9123f1730ba5041f8233553a198b98a1e8734c29860ac3049f82335b141b0b98bdf8733d417190b9b65b89b9c7575a0b984afa3ce381731cdb5034602e6399aa1d1739c8736d76420abb046aa81a42c918f39843fadce3ee73af0904836dce6a036c258eb9cc73b42ded97398e768527bce731ccd2ba392f34107987398f0fb5ba4146dbb3994a182f73b67309490e69850cc3b3a503705ae85f2417cab250e99cc534c3d2a1c15347f820cb867315ed7f6860ce688b241eafe9cea2842b8dbd3984a482d6c29b6175b0e6d828ec3b761f31794c822c3aa730b5b1f089bc7bca7308050f57694e653864ab0e29cc7ffc2c7e0a7f0bf682dfbb27309490e6987ffc3a3a0b1d0e7f874dc147e0acd0eee644e6287a1523690c684e7cdd2359b1170604e62e9a9e3905d2b78e62bda148ecf1cc57b43c6e4fb1307d8523b1c731c4b1f61b5b236c73b9596cac9a60b2c731f710b24798e612921dbb0f7d8201c130e1c270f938599cb82617c8d51cc2ebc43c22890c51cc2bd53071f2398aa6823ddadd1d2398a00850f429b60abb0fc38711c3c8e16a76d849ad642c920a49375db90e4108214a10a86827f428e9e4398a00850f4130209c10a868520c39e9d83985a08dd0b3073159305fc85b65ddb2dfd9781cd717dc7b20ba558e88e22bc0735c5f71ec82e9563a2151f05a687f5bbfb399d90446bdf65c7b20ba558e89414befb351cb71ec85224174a68bf313bac74553a2d1597cac82efd57b2c4e965746af66126e08ed313f82a8d8ab21f1b3fcab8d63c7b3094966ec8736c3b761f270f738b0049af61fdd303b958eb9bb314010a1e8536c3c8e16a75818904fc3a1a0b0d2b1d87ad4136a7936ececcf3c5cd9199d9e4eca2764bbbe0abee4ecd777c2a3d89d9aeef852fc3eeee1d92c6f82cfbc3b308d52e77ac744100a16370a578d21cf1be6b0ef76cc5534159a08cd506ca4b64a0a6ead90b1b852fc3eee0abf040287015add2e7893bf7852bbd5b30bbf28e5823dd1ed21e3773748f3c589d192d98fdf82efcc3ae4335047b82c7dcdd28f691e78a2ba4291dacd98f248534c392a0a150b0ab5e23a9b351870b1c6536629f616a7128bac0c4a30d84d984a4876ec130e1f270f73827544ace0b650be48795439520b5d048a856cca06da0d98e6a85b5458020ae70b7387b9c2bce175b046d8736c13b614bb0fbd82dec29b616a70bdd82efca0a61fbf6dac6ed669fde14aeedace3da4c3ae08f76b74ac0c479e2f359f168828e4291e9f190b2478d66148e09470bad85b6c137616bb2f9b82f5c2ac6d2313c5b85f5cc97209a50524755662fae64b904d29d0f4aa7dc5598a0099cfc1291f959e8acb856372b31cd53c837656639aa2c01057387b9c2bce175b0e6d8276cbeadd1598a6d95d5da451e15984a4b1965ecb214bb055d8fa842eb61cdb05738b00553a2607729417d9662c920a4925ec94a0d53a25757207371966137615bb0bdd85d6c11b609db0a5d8291c3e7614470af38592414922c0154e89f77ca505c259f4f4855cc16aa1f550e6a85b5458020af30479873cc48ba0ae70b7387b9c2bce175b046d8736c13b614bb0fbd8291c3cce0b7b0a838536c2d4e17bb614c85535953217d10ffc85d34169aa9997058823dc177e0acf73cc87c94294a0aa5313ba44a43e1de7998fdfa2e64163e89611e78b3b243e1e743d33e29039cbe6ebd98c5cce652560e289617acc85224e87a67c5207397cdc9cfebd99bc2a82bbc287e166f64f08885cb9d6697efaccc50f59d921f0f7b9082da50f121f896d6882bbc2de215590a928e35c3fb1a9998b50a8664159ed4b0f8ccc5045b6a1b1998400b22843d02df715fd8686662802143d041a850d4386a09770e0f87b7c17be09bd052fa67243cbe160d0b8787764154a) (ReplayFast.packedGroup 6 0x87c50b9b8263c3cc20b690f76871c41092beb1636482e2b114b140104a4a5c94136215b10b0b829dc2eee0af7043b85edd52a23bcb059282adc14361eed0e388202cbd0ebf20cb92c792429a6083f1de587fac28361c1b050d87bcc17e617f3040585c2c3a5614eb0e25823ac3fe615cd5a928219428ca0a650f8f823bc10de87c505928543c38e20984da92f64942d421df50afaa14947212b424c292c225c38ae6a875a1276497524a2c915de28705b524bf1255a1289b9c291df1259424aef15fc4a91258beb82f5c126e17250f769abdbfc4bdd451cd86f89610ae88250b50a1894123e1c5f0a9f878fc3c3e17775de2b6014146ee7890f8761897e44a15770a0f8287c2bbebbc55102b601459960b0ef912e0895f84a140f042fb0964bb4ed8057fe2608962feedfc4fe12eb09414eec9514c12b9e24ac0dac25fa1287985778a1e36fa12ee095684b3ca15de2a88143ea60b133c7b87b5c5456160edc12c2195b00a150ecc12c5004129209b10b2482adb104b14f704afb7f156f8a085f0a9fb0964bb4e87c57fe2c25fc3dda1d8eefe2c767c3c7ec2592ed3a1f142cfe1eed04c76df17cf8a171f53e2b0963cf8bbbc5439c69f17f78a148f43e2c9b9db009fbc58f76a6f13778b35370b029d433378b5da70f5f7af164dce14db1d478736c3dce2c0126bd9a60b278bcaf95b1cb0963478b0af5042b8257dfb8b89c504878545c156e150f0ec78263da18a1ed74ce28736c29b614fb0b53964dd606262776a6c82b55221199c58edd87b9c67422c014884627163dd214115b628535c281e176f612cb4564b9de627754e8b172412fe16bb047685b6c11fe094762ac6db1628ae96c4eb62d17c4147196c58a7bb1b13cd8b0b4d1be3ba1138d8b14d3612caab1411865cef781cac744fae5aac5f16285f45a58ae0392e779414ba58bf039313ba0ca3c58bb1d1313baa744126e08ed6aac90a0bb98b9839612c673162de6269704f96b316394e16a70f5385d6c39b609db051d876ec3db63326e262c200416d247db232382123b18b1ff905b4b9223d18bf0c50b2493e9dbc0a45a6f862c52ed670a16bae862c27a5e3a190c58bf8885ebc18b14010e9085c23818b09bb0edd85eec2eb61cdb04ed85d9c2d4e15e72da363d171472c258fba2c7fac4d2e081aeba2c2d6c3db6175b04ed9809b8e8b0843619c61d162ee60843578c6ed16114a1c715f58bbe84109233b10f798762c77b615f30fb282cac1309a3458af8876a3868b0af90ea885f0cfb1239b0eea2d17dc2c619d4584a48734c957ed545530463516165e1eaf255f9687baa8b1d1d041e655167942a288f2a2cf92d4f11a545d222ba51479e216f30f7985c2c2e368704f4a2e91142d22aab10a51858c42ffa170b0f8582af43de615f304beba8142b961e6b042d875ac7d962c5b0f1c63917ee32143cfb22fc914d162ca44eb22c26542f2a14551e058be6c38b6165b05f98202c3be6164b1e78957db948b359b1e78a4623e48b1feb0a0d8286c3de60bf3040585c2c38961ff372226f116132a17950a2a8f02c5f361c5b0b2d82fcc10161df30b25b911679e255d6d222c7f2c10561ef30af985bcc3e163cf1267b7a1162d22bf8578228510d8251f045c3c287bcc3fd6085b34588bd2d750aad056d82aa8137f0b08010aca872950f0a1ef30b798572c3fd668b150d89418cd40617c17194878e30f0b170b5a42aea13770b14010a1e820d4286a14df04ef8797d7dd20a5ed9c2c5d6c2db61ca70e7db5813470b09490e6985f25cc72171527539d78c610e0bdd0f5999f2d2c7217e4dac2c2d6c3db6175b04ed87dec3d4ed604c2c2c2524287a1cd370c28730c2d861cbf04669037c39b61dbb040387c9cb6bde18584a48734df50a1c330b5f8233481be1cdb0edd87bec100e1f270b33824e4107a1fdd0fce85f242e2a146934737ea174f12b084dd42c2004386216310be09dfdc2c821e416e4287bcc3f96156b0e5c99f5c3c7217cb0b868202c12d5dc858ae5879ac3c721cb90a158202c16d6b804da42c20042e161fcb0b8d8956c386214a30ba8859e4efee16410e5c7a216d1621feb0a0d97dbca1deb704d842d89ddac11d0858a4a9be1b210b08052e87abc14395dc0858ff58506c3de60bf30fe58772c3c721cb8d782da2c4a1de1feb0a0dadc163de60bf305558716db60aad050f2a61c162d2214a33a87870c3b60b1e490e4a828542d921c915182870c438f21e79055c8def42945a3058f858722c2be6080b04158726c15720a790a516b4163c9214d30e7285394106616c90a1187d4438621f392ba8be41649ca14a2dc82c534c15a60a63221d82453520b09490fb4873a42f91f1059d728528b620b14d30bb2879542c2a081504199b2442cc6334504c277816d35ad6050fbd873ec2eb616db05ad85aeca871d6058a1e910749ca21638d302c212c38961ef305f985c6c283668b105517a81612fa16b8d502edea43ca9ca0593e0ad143140b09951cb57c816e9da1773042193933240b1fbf0adfb0813440b08055a9070817100aa4050579b901584b208053be3997348c0e0a490b2487afc97b21f6d04df790171b723bcad202c210d84b2b63904029b71b700b170d33eb76017d00a69ad1e507a016e87a69ad2e8396d1b100b08577802c5c7c2f7efcf96cac8210d37f20ba5040090f5cdb8e17557dfcb6fe594f287f953fc877a417d217e90b2785dcc99ada7f9e12cbabe54af187f98e5eb65e3f7f308bd4cbcb6fe62c0ad5f8cdfcc7e9487aec3f8d5fcc5bcd1c71cbf99f4d8534b17f314bb0f5d85d6c13b61ca705738739c968dc3f9a9539535cebae1cdb04c38709c3dced2f920f5b29e49f4e1605797c757e6100a743d34d6a0ce488b214bb0e5d82aec2eb608db0e6d8776c107609bb043d85e1c2b8e096705f38531c9af681790a0082524287a1cd30ace82f7416ba1d5d0be4877442a661d71331e8aa2caff6146d0fd68210438fa08d905507abe61086caf8d57cc56750171caf985d285814db8df2f9aa6bb05e4ebadd2f98a5d87aec2eb6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7d5e862820fb2fab1e1f686287f5b4fab1ff905df9a2c43fd6141b0f7982fcc3816170b0fe58712dc7aaa3d50f0f9fedd0da9e3d5c0ea8200347abcdd505bb822bc7d86e845744287c94294aa789489473756ff6eb5d50fbbaed636bab08f76aeacfb0dd08995d58a3c820fda18a7fb705df82004d1621feb0a0d87bcc17e61c0b0b8587d2c3f961c4b0ee5878dc3ff2ded540eac28042a020b61164877b563ff2ead5436a878e50b0a08010b4882ae5810a0b950bb2854642c02f044c36ac792429a614650b328b76c2a3dead58f248534c2b2a14a5696a859957da1d2d58f1cafb4325ab16a10bf0828dc3ff23ec36c4a7f356108679ab612c773561086c2590af685bb4126e1c8f0bf0a4f1369ab88050a477535616ba0b09473c82f7349ab08f752d28736c2fb61c3b0f1d876ec2cf61efb040387c1c150e09870a638709c2a4e1f2704338599c3dce17e70a0bba7942ece1f670a738739c2eb608db0b6d8276c16b6173b0ebd8211c158e0bc70e538569c12f615c70e7d87aed312a1e830a7b8252439a6dd5504328799412ca1697484a775570f8a0b1f674a8215d9f2a1c5f0a9f878fc3e1ec555051b87fe5f4a9c5558e668d4dd2a8a74f16a6c98f6d1c8aa15505eeb855522f21d9d05ce85f948e49e1558ee6a055342ab0b5d0eaebf59302ab1cd30e6ebb9542a661d137af27b956280209490e69850cc10ba1eb331fd827542f5208693dd382b057e29fa558a9185f4416d21ecd04a4850f439a6088d72a2822bd2a8a16a17c2a856755bca0bdd05ae87574ab6eaab16b2285f242a661ec30ec68528c38faf0890f9685f0c16b21fad6a307e156280209490e6987735632a15330bce82f7416ba17c912b3827542a2ae0c54fca82d64f69a08390a60821033f2b143d0e3e99edd0aa1cf958fdfbce543ff20bbf0a478798416d2095f1de587fac28360a1b0f7982fcc1016170b0e2587fcdfc49f39585fcb8e5412bec5950a4778e5629a61743046185cdc6a6e9545271c9d3c5a9b215af0f4c82864c7b617ef05b7820542ecaba150abc7165677961feb0a0d87bcc17e60aab0e258716c50923c0b48ca878db632bd36505119ab1b232b35374aa29d3c5a9b263db0e57879bc3dde1765040a822943ca9ce958400879242bf216050402a32542f061583794a852043c221d570fab8245c382e39b11de58bec42e15f2958fdf8257c3c6ec2950b078263c6175c2958a698798416d2cc950461856bd55628a05186d732565c961caec64ac2e5c38be153f0f1f828dc3e1e306b05b4b59154f12b895f922a9513b12b55d753c46625612921cd3042ba025410ca1e6504b2859dd212b0a1f042f8247dcb22e064c04ac53dc17f2d714df8ac50f4e9e24e390e98855442e321c7d058982a0c3ad9d7158a69bb854297a1ea30ed185f4c2a7ec25943e28f2843b1e1eed04bfad4546a6e160557449d3c49c72d4d905d782864c7b61e990ff7820542ede17250bb287a14dc9a2f1ada8ac2524287a1cd3045ba05e43cc20b690aceab79554720bdd0402aaac416ba1d5d2adb85f242a661ec30ec68228c38faf0890f9685f0c16b21fad0b417b85612bec2597d0a85a850f8a3ca1574482c7c107e86151c848523b0c2b3c110e577e857b42aec14dd0af11843855da158a6985d0c1186cbf91e5085c6c3de61c2b787c858146a6ea289271cb53642b5e1e990bf7820542af1ec158a0082524287a1cd30a91a3f950e7287c51e50bed9502f25fc70aceab79417ba0b5d0eae956dc2f9215330f618763438fa43a70f9682c4c29e21cf10fd6821042d3208d9041c85a0c100a0922c7f2e5644107eb36504a4aef94a06e0b5d0be4858146a6e5986ddf2c500439a614330e898757417ba917905ce82255f342097304c0850f42c0a3537271c8f285a9b29545044182b635bcb1cd30ace87d8c42cdf5e584a4850f4a4961dcd0f648da2c2adad3650fba87c0c2e120b1504b97a79629ee083f04af8215df1ca086504cf85e7dae8a5ec743e28729c154e150f0bad8236c170e09c70a2385f1d85ca1f1f0f76b09643d063bcb0fa98234c3fd60a1b0e8987c4c3de6080b0477bae942e16158b0ff985c943fae39096c6270b9628021cd36272854cca06e1f630ece976dcab6e175304a1821b43e5a14ad0ec6827043f69c4e58e89990e5fcc9f8e58e69b09943d063ca104a18290c394e0aa70f5385d6c11b609db05c38271c288e17c70f6dab59576cae06543e2bed95fcca15332a3b940dd02f21d9d0ba9821b4ab6e1d8d0f967ed97374a148eddb2c5f44399a16051a9ba4744e4ce69ad6eb2acd969e0e148ee9b2c50043a261d5d0f36855b4294214f4feb2c2525a10a17c8eeb2c252439a615236cb26b59612921cd30a918217d0f8ac2590ec787bb412feb6650e66858146a6ed965ff32854cca8ee50370ece85d4c16ba55b7043685f2417861f2d59689ba74bb05fe658e89875742ea60bdd48bc854b4c04a1e6d0e84853d36ccb1523045b87fe43cc20b69551c82015d4ca1d130f66b3c242ea5ea6584a48734c2a6681792a3b940dc2f3a175305aebc2242f91c2658a698734c3ea608d305898744c3e26146375d2bc1942b461da3042f822ddae8a87c52a3b854cc3ff21d8f04bf8238c3cc20b690f76aed142eddf065f032b5d150f8adfa50a47781963b3e0837393387fe4100a3e4b059777e9639a654770a998238d374a0bbf1de58506c14360bf304058712c3fe628491c84a44943ff271b6cdd2d3c1d84b1eba58a008734c2c0a72676ba297b1c2a6635370e538238c156617630e5985d6c13aa72a50f3d87dec292a0a390b1c9371c29f216990560874c34b4b14db055d853ec2d4e08e705fc82004287abe250f419791c3ea608d3058987c4c28c61c7d0e71a1a943baa1fd50abb8287c38be1d5f0e77871bc164abbc543e2850dc161e1e6105b49821b0d4b14d35e528568c3b4617d30fab8503c10be153f04bf85dbd778a87c5045b8763c3cc20b690f76aed13794b14d3445287f4c3aae17f70ecf878fc2cfe17ef05b782c95778a) (ReplayFast.packedGroup 6 0x1ef30a5565e36159a081118d3872bb8f1bee0d0f6b8583c159a08111f7966e378b1aee0d0e5b82c3c122e1e496ec6b78d42c1eecd153028bd2c3aa216c91f619981bbb1b1e49431a9a2c42c1e1feb7668a98143de61d510b648fb0c2e166606e2c6c2da410021e490552a7315ee8a095f34588215d7d1a1cb10558876dda612ecd117a585db530721d5128136fa36d1623cf160bab5ba53a89ae8d84a482755396a1fe50a8a874543a6615390be487f2410baa08d6e46afc343e2e1db70bc785cbd791a0aa505b4bd914295e08cd46a285075aceaa1f505576f237e91a160eee46c775c286e1c1704eba52343daef48def1a87a0d501a8634ca46c2a95611a3bfb3daf824dc283a1cf1041eb7314295208cd05f082835501a1e50d846c2e0cd1623ae57c8287fab411b0acd686285f743fda7f92df86c20053a1a1e8358188215c3d4e09db0f6da9c3417d217e90b5b8b39b4e1bbb0d05b48257c11eeeff4dd86c200428021e496f1a872dc161e5f6f28778fb0c2d9239a10fa8870c42e221c410a549dfdc11e22886ce86ea0359a1a095f60867343610021e4905f485fa43a2e16b70f0082c04b00e3a270f798fb0c2d921c0b0b8587d4473422b6105b0828ac154a30b70af98516d5a09c10df206ab83410ae5f6f1f61a7836396eee0dc31ab78d35c1b8c0d2fb7943bd4c1a1cb7527a878750c6a4836d306c200428021e490a1e85b24e23e1f510b50870c42e221c410a549dfdc2ae208f105e0821042d220b5b0f6d8223c2eb609db11a987dec3d4ed6c4c606c20043c9216110f08943bc3861e40d84008792416d208f777fa858443c2250ef24cc7a037712aa3f4d406c252439a61d1905dc85ee42a5214b30ea28281c2c0e175b046d82d6c11f6593721c87bfd6154aaff5f4429a37b9febf7f5742463fd6424a68b0fbfada2c4424a0b88ebfac233593e997f5855587aac3de60bf30b7982e2d77eb3cf1626276fd6282a16c90e4882ae357eb17f1040a8a7c41711f3f58edd8261c3dcea905556878fd6bb326ebad1fac2d3416d2ca44c1fac2015c5a1fdf5942482bb410961ef30acd82d4c3aa6141305098d23b6beb0aed1e7891f6d7e42abb11475717d63c761dbb0a00825243e6250df31217a7d63e62c1a13121727d62e3ef1f4c4fac7a0d1e89f1f5e8fa82b54dcbdd1f5f0fa9393cb8bde1f58b6a9b97b43eb09ed345887fac14361ef304058562c3fe63cf10424851c5bee1f6f5aeed8286b6deb177344ba75bd616b67299052485925aa7216d55e9c7ebd63bba1ed50aee76bd6164e175b05ad964db55eb095f517a857a4136e1e4f0ea7a4bd7f2eac9752e2f68bd62abe82f4e17ac2044386d82f5f5ba874943f2a08550aca82a94394a1f250a52a13d551eac4f5527abc6654789a4f58a08872db89eb14110e87613d6280209490bc0852c43b9216177ee26a3d6159ed0f551e2872dc3dd25ceee87ac500412921cd30f32825942aca09c905198743c29de146f254f87ba4d8be16491820878242a120b710e6d821042a4e1f27726885b5411ba1fdcf5bac5c7d26e9ab75840082bb560e2896123ed8f3c5ba6993758567a15d429eec574e1bac20043c92c8a10424a57043f119d7584258712c3de60bf30b8d8566c28361d5305a98798c72dea6d0e2bac215d52e985758a7bbe5d6b96e1ed5255fa65d639b614db2c9b6a5d7b98ac975856a9897b12eb09ed7a24827b512c2b198c8baf9b143f2de1758f748523b42eb707b6e62705d62eda1e1d5838a25859cea93b505c78545dace9ce7585b48fb0c956222175a5a759d62eda141d0ff68787560e289614d3a8585d276a0ab6cd3ac20043c9290750b088784412220b170b4b8265c122e1c57052bb4ed593c29ab50acd82e6c29aa33a10f7982fcc13761dbb0e158222c2eb61cdb041887dec29b616a70b50b2cd56062e2d10e4b828e43e2e1e99040a8c60320eb93b50e8785c3c141e4ab15a5a8885d93c2159b0f798216da76a94b50a6a8ce8413761dbb05dd85d6c39b616db0fbd8536c2d4ecb352c9bac0c4121e163931ed9a5fc3c1dd3b5856abf6d3276b080123ed8f3c56332dd3528587f6d610aeadb505b48733de66acab4d6dac7924399ee4b5612ca94e5996ac9e1110b8566c17363ec30f7982fcdc36a155b0f558c1adf16a14130a11858543caa96b50439786d784b21e1d529cb32d593c254cb0acd8766c17361ef30af982fcc10b6095b0bb5b9ad32d6b165d19e279ad6100a160f635acefecaf22ee34fd5acb0043dce1cdb659a66ad7796a08577e5ab2ad61002b07144b0b09648fb63cf158ccb92d4449edd350e1f7f2d7da6a174ede5ac215d5969dcb58bf897feb396b1cd3293cb2cd3596b1ccf799a732d7696a1e1d040e870fb696b1f0f0ff682a3b296b14f7525a792d62e9ae3c8d25afb4d4399eeb35612c7e2d63c9214d30f878207453861c3f2a658885d93c27f1f0acd8766c17361ef30af982fcc15d60beb0e8d8216c12b61eab0bb5820cddc6a1ce50531822ccb8f632172a4887274100614030b64922442f59eb35841faacd63c3a148ee59ac536cb26e94d8f99ac200584b2b07144b091f6c283a1fed1e78ac66428fedd3585f8b0bc43d01ed358e67a94d35a6b1cd305ad8536c2eb61cdb0b4387b9c58022ea6d29ac257c10aed9355f1a7e4d6154a8961609a764d62e9aa6051a43823ddc269c93585ab82fdd64f2174d53028d21dc26b3ec31170ba223826b0aa57f1a604d723a20ad6ff1ace4256f81be35c8e8878dbbc6b14110f0e9b71bdc6b14d30fff820ccee7e1ce52e3d959fc3e9a08230e4e890f4a26986358f418210c1706aa350f0e820fbd46b773f78826a8d7c86a1411137382ddc172e1c5f0a9f878fc3c3e14db34588736c3fd6141b050da98243de60bf30405855342e161c4b0ff9a4b53c86bf0350aa687efd1069843585ca8fb0c10960a4b0f7985fcc3f960bcb2618620d612beafd4f81ac50054c12d1590e6d82aec2ef614fb0b53aeb44d8be1649051cb53659409afd5caeaa9f55afaa0a375bead875d6109)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ee70a0bb98e5470ab585786293e9b303b16d954767a0761292dded0e67bcfb55fdaf7ed0b569d0f549aa553f26ed8582412aa17c9374a826ec2cda4c78d7f6c5535c552797f29ad7dfb7440a4607380399734ef8ee0ed0e6d97cdc2e2a1efb040387c1c3e4e16674c50af5b47ccdf3ed84a487b24cd461e837402af7b579daa2050e6da23b37bdb1d717e76777b6129253d72503b7bb5ebda1ec932517d7b61292eeed3fbdbc7b42c920a4968f6870242f921dbb0bdd8736c13b616a76d848579cea8df1ed8a5db8fd517f1d1ed8a0085dc410820b5b20eb85d6c29765a0b052477bb6d35a6ebb74027bbb7cc721cdb0a6d82aec2d4ed2390b2482924dd76c0c525ec71bb6399e087f797685754169ec1d12c1b8597c38be1d4d3b1b7cbb6159ec2ed5176960dd21daedd0d176e43b57709c2ed84468557d31d9fcedc5fc8592379db09490f7282f943a5216490a5d872ec15761ebb0bad8236c39b609db05738259c3e4e1ce72f1190e0b31db16d94074aa3b62ee61d39431a623b62a4ef3f50f8a9fe4cc7f590ed857aab5b3c1db140104a485f255eda1dbb0ec082e0439b6a204f7b6dfe1ce861af6d84a485f24137615bb0bad8236c29761f3b04449b17b8edb164b1be38202c2cb63c0aedb6c2524116231a70b94b2cb396db0b551600823cd5a6a1ee71a9bbeb43c6db1725045287ebb86db17257dd6afc83fadb08a52fd36f5b612921cd305f287acd3b71ad6d8ac985dcc10861ccf4ab66d5b62bda0bf9769a655b629a61fff593685a8c3d4609a30be987d5c29ae1ff70a07878bc10be0bdf0f7f85ffc3bfe8e6d0ec787ba55cda08b748e885db493d6906d3cf66b9b63ff2174d5616639b6154a15ed1d42900756f42159b05cd87e6d84b21ef305f98202c13d216f3044587e2c116e174d6c626c9b629a61fff7fd682d0c3fa61d570bab877dc2fee142f0ecf87b7c15fe1bff051e854f43da615d30affa61b4131e0aa50af6a1eb5f0c21ff90b9b661b629121ee9503685f4523a2176d3a76947ad20db9b2d567ca4f1340db17370ffc85d350059ffadf7d687ffc3b7e15bf6dd67beb629120aa50af6a1eb43c6e1ff90ba682da410ae48fb3858a1d130f5b17d163a27eeb63f121471188d76eb6107ee17579d67aeb63e4a14a53f84b4cb43c1df3ad8b8f82fe4291e14570a7ba5cb410fe08574ed6825dc383eb6acced6f46b428ee094f0acfa16b42e9a1d4d0feb8547d85a2176d7b569a7b30b5b81ad0febba6b584b2880534f67a6b62eda0a1d040e87c7c293e3a870551746b76d5a1eb705fbb7ab5c45a81ad8be8b0b442edaa4acef56c5d34befe0ad7409a85db5be5af6adcd96aabe36d5b155f5c56be2b42eda16ed665685f452cf23e4b7956a201449f61e7f05d2baf152409f2ad8a00850f42a4608190a0c870bc2b7a17bd0a6787e3c174a5a1f04028736c82cdccad8a00850f4174ac4ad525685064385e2050d256e2015be59c4ad849b8575de009f8ade49aa52d3715b174d505685db5b65a28b0d456c534c1036141b0af982fcc3ab61c5b1454820cb415b0acf0bdfb09655e5ab639409c77cb7b9aa1e7f0b76ac9e35e5b17bf612cadcb42fc22cfadb96cea3cae8e1e36cb96c553410ae087f0bdf82c7c159e155f701676cb62fa2c2d0cd96cb0056c725f470f7372cb6129255711b0b9adc42f91d32d8adfaf4b3265b1ee90f0e82f73465b0acd0466874ddec8a08bede96ed7342ee608576316859a43aaa33a104f487ba42b760bbb046d85b6c3ff609fb041f8210d025a16b705178275c381e0aa50af68798461ae15590e9c824e5868aecd0c096eb8b4297a1ff7045b8763c154a9eccd716e38b5e79a0b0ec716f58b5f85215ed04c7758b7bc72a5010a4782a953059c62d8400bdf35005ae22d0b40828bc2e9e08437916857b5f969f22d8e07bb4d42edaf00532f6788b6107e14d30421a90b4297a1ea304d187fdc116eac2de3e68594c2b360b9b1e2387bcc17e6146155fc690b612be902d0a4482a942bdaa5014c16f20b5f26a5aa9608c720b610021e490e5882ac566120ad6c816c523dc05b94b50bb6bc015f9a9802d8f9e822f43c7ef2050421bf0a42eda15ed78028263bef9b17d105df8733d679a08430fdfb6f338f9b176d0af69e7b5100a1d8eede6e4f35e79a0b0f0bf09b71c2edaed34f9e6c57b4e06db3cd8a9f8717d279b083f0421b1d1585a2176d5a6ab73537b9b168704c385d6c39b60b5b0e53853ec6a6ed4d8dae6c2bd5966a1cdb0bed878ec3b76147b0b3d87bec27f6080704c38709c2a4e1f270f7385f9c6742b4cd7f6687f3c145e177364667fb362ee6cecd0fdfb23333d9b401d0acd8d215b3b1cecd8f9e8755c3bee17371cb585c6c39361ef3040585bcc10961c8b1f61b7334131e1e1d6f1a85045dc1a1e830b728746413aa9cb50b1c8545457021539540677336154a3cf16d449575c2eda14bf0466a7513699b09497c6682755396a1d150be4821754119f8cd84a48734c3dca09e50be48a945ea99c8cd8f248252439a6ae8d05b2825542dca1ee504f2824e42f9215330e5485d742b66c24d6f26bd53413ae1437056b8705cbede16c97da6bb8343dadfb4d85528a124c3ae08014ea285f742eda141d0ff687c74126e15370fd89fc7cd1621feb050d87bcc1016158b0f2587fcc1712236f13157d536159ad0c5040887cc439a208b10bee850743fda7ae362faba7d43f1a1f5b0f6d85d6c11b609db0fbd8291c288e1ea758188243414721f590e7a77936399eae4d042bac9335c9b08010f2482a0439620ab12877a7834154a0b6967fa85db413da0aed4ea2873dc2dee08cd6a6a87ddc3aa27754d926e4935dc1a148ec926c2a9416d2095f57fa709361002e44d0ef485fa43a2e16b70bc7bb3442ab20af90b6885f0c13ae23c70a5179137371ac78d6426ba135b09a0aa5682676136286ef04d0b977a136382ef04d0f8b7213615ae1db77826c2b34102234f2e826f0134d162141b2818bdd13809b978d0eeb8556415f2a6055bd485f0c50921ca30f2a85c6c122a) (ReplayFast.packedGroup 6 0xca7d553e9a2c43fd6081b0a0d8286c3de615f305f98202c2e16158b05858712c3fe6e07cd53ec2da4880dca7d840aa49f4172a156935239a2c324fb92bd425e789f6d1620b830ff58206c28361c1b050d87bcc2be60bf30bf98202c2e16158b0555853ac1536159b058587cac38961c5b0a95823ac3fe628490ae6b81f4102a1e55495e878151179e07da203a81f68fb63cf10ef8827c5a5e2df70efdec20043c9268b105c187fac1036141b0e0d8286c3de615f305f985fcc1016158b0f2582aac29d60a9b0acd8796c3e561c4b0e2d854ac11d61ff31424aa6f43be217f104f887a042b9a16c905d8afc843c82c5bd0f2aa4af415ca1e290e16ac2f38b7b14d30e4a870542d8a236f041982ccc12a5a9bd8400879248fb61f8905c485a8414821e810410aaaf4392a14150b6487ec42f621e052d4c8784c3b26af8953c485efc10fee6bde35ebbdb4386dc6bded5e8893c167e681f041f76af699621c3f248f87cfb557b92bd190d72af6159a081165b6a0cf3657b1c710bb2aafd3257b1e490a699a2c43fd6081b0a0d87bcc2be60bf30ac582aac2b361f2b0e258716c3caa38410fb2820cce96216c8c25eda2c410361c1b0af985fcc3e56152b0f02b9cf3117ba0bd0e72ac2f629a6083305b18704c12a5a0bd84008792586daf73d0fe082a2413e21e810b64879043c521c2cfb9ec200417124c990a388a86bce7b17f10f098aa438e7b1c270a9387c9c3dce1f3104588b0057a7a1ec90b949adc53969b33d8a7d85a9c4a2e0a390f8c82264c0e1833da4d8946c59a79bd3d84a485f243a2a14697aa6827539a7bbad10e6d878ec3b76db6cea9ec2b342c0a08116862ba4f43a4a89f4fc9ec736c29b6d93d8a00b44f42879e93d8a00850f410222ec10e6d8536da27b14fb0f2385a9d5861a13d840085fc5a61214710e3887a043c0a082162186b8f62946fa3d0e728eb93ec7b1777051b858150c79963d85a6af0f3cc7b14110f47698f613e27aace31ed2afc9af5863d8ac9bb0f3f47b08010f248534c3caa0a150b0aab3642d9208330b3e87a44153a2e810494b60e42b19823d85b4ac973f87b1691421a6f0f629dad9215358aefd3d87b9add0b50a2774163e08010bb9ac0f42d021d4f487685d3dd3ba09d70ffcb58242a9a08cd04678e7ac16d214110e076c0f63f7e0bbf401e8257d21b9a03d8f24b6fd43ca9803d857a82fe42802143d75ee85754106a143504cb825dd4fbac2f5654e850442e1da7dd8f2f8233555eaa6090f418736c3c8e160cf5eefa77410ae08010f24b777415021cb1055882b5d49ead60905529001d1feaf238eeeefb7754f12d608f6eec78dc169a095f73749a2c43fd6141b050d87bcc17e6080b0b858712c3fe6bbf0eceec2bb5ef020848f4eec2b349fae2cc55304627762802143d0fc0857a410321419058b87adc129e0b4f0a17878bd21da17730fa782044282215d70507b6d45953a14cf78c4badd54c121e830e6d853ec10719addfa6e857a4162e1eb704a782d3c285e1e2f487685dcc3e9edcdd0ffca47a4159a15d6ee6ee47a42a9a0acd78c48575d953acb1cfa6ec733d06baa35d646ea4374283e0adf0aef850dc38be17730421ad5b595f20b0ee46ec5f443ff2177375aeb6d7521bb90ed041f783763d0668b10b1c87fac28361c1b31ed87bcc17e617f30b37874ac15561e5b0e258716c2a56b104d3aeda37ca1de5f6f388fbdbd4d161db5dbb83bcf3438bdeb5df9ae9dc1c161e78370e2f7cd7721da1e3f0a9f87c3d303adbacd1aec575521da0a5ec1aec2bd59f3ad25d7cae85754132e09770e0f87b7c17be1f2f5dc2a09743bf20b4d0bb9a1576beded5d4fcaef457592baa95d048b960dc382da95d8bb9bc57392bb14372c1b82c3be2bbd49d652eb9273a2bb1ff90bb982c7c177e0801532e852043eae50c7345887a0c28861feb3fdb87bcc2f2e1c0b0b8582d35c7a9a65d84af87efc2db2b0850aa6ba9743a729e0cf52ee29742c1eca5dd4769b71b14bb5f6f6aea93fbb64bbbc457406749762ee60aa5042ba71756faa825d8a00850f4106a1435754e671763ff20b69722e8575412ee1c1f0f6f82f7d953abb84f22ee7e7412be8f450f419fedc177e1fbf345887fac28360a1b0f7982fcc1016170b0e2587fcc11eeca9d1e78852bd610a154d388f67e76283e099f0bcfbae739f3b147969ce82a5c283e1c1f04cf85e7c2ee6bb9d4bea87fe5d739bb9d8a879b71c3d06b61cf5cec2a9416d28f4554449a2c45f620aaae9cec20043c928e9d0540872c4156216b10a64825dc3bee1ff70e80b42742ee61cb76a4e82a951e8ad0c50f418260cd1620ad75d6887fac10361ff905b48736c3de615f367fa82aac39961f2b0e55827b415da1f930b2c873dc2dee5a990fdb8545509b18e9d8a00850f5a53a15d5041a850d4132e1edf05efaee142ee6b29d654ebaa76386e7f87117972a763ff20b4d05b4bd913653b9f1d0b8774a76177ed09d0fdf8215d493a0b0f0bb9b92743ff2d49d5842b91242a9a088f75d6a4c75b989d49d8e528510db989e49de86287b5b493b849d624ef43143c6d849d8ffc82da5513a154d05a6b27d4167da89d84afa2273913b088d64fa62277c8920b3f5e22bd913a13b148936e3a6c743d06163d3fdb85dcc2886db1d721a67c77363a1f3d045e850bc3dbe1bff0ac99b71c2ee690ed0f418510c3c7eee0d3fdbb6c772c3abad0cd8ef1bb410fe0acf698e72c762ee6931d63b68fb0dcd89d31d8aafa0c73263b68b10a0d82fcc3896d5d4c18efa074db8e1e834c0e8200412921cd30b40877a417d217e90ff48275c3ff290ed0ba79fedd75a208cf0e6d870ec3b761efb04038261c384e1f270f73bf075043a1ec91733824e5e43a16910a99872e43a660be50fe5827543de627d6db0edfedc2db2fa1ccb0ec736c3b7609870e1387c9d0439fa1ddd688736c3b7609870e1387c9d043a1773431a7c87612921cd30f8a82754a88608a90b39a4cb3043bb58574627f07775a21cdb0bed870ec3b76167b09fd8201c3e0e09870e1387c9c2cce)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa323499185bbda647773f7b1164c8f966a3a517f1168c8e3ffe088d0fa660c8f7a46653104b76f48e3c92094964f08566c3de6154b0b15a84f5024665310fd7b2cd439b61e3b0edd8261c384e1f270f98822c57a7a1d510f9485ca43f92962304ea85b2414ba1fe551a26048efafe2ebeff11f2cd439b61e3b04c38709c2a4eb4cce711eb3156062cabcfb11c534cbafe0832eb11e43b4146d96238edd87c9c674217dce311c5a3c3c3a95c2fd11c7ffc3d3e0b9f0a2fb208bd4471e3b0edd8cc9b9447087f5fe182c7c3f7e0bbf0bb9ac08c17f21457042b899d429eec89d6411b2e0c399e095f04008792561861cb1055887ddca4ee863d0e92b54f55b86d64305d282da5c7b2cff4e411c71dc3c9e0a1f4ae16c08e2bf20857047b8733c12be14f77fe16008e154aa1f4ffe1c515d1785bfc38aa6853dc17f20b1f7de1b1f0c4ce98fc38edd82eed6f871cdb0b6d85a9c4a2eb03131ed71f0e159a0a1756e17ef0e3f7e1ccf79e18215c12be0bbf047ba2f0f2b862674f9e1c7ffc38221e170acb8555c2eae08cd0bb987e5d953a931d48bab1db47d85adc384eb850dc382e0ad7045b85cdd2b8715bf72e1c5c7c2ee6b0c30aa6820fc119abac30e9282154394a15930552852943e4ac1c330ebb03a5f5868642e0e1efb0c121efab575d66fb0e3dd2ec3d160082b9c3dce15e70bad8736c13b614bb0a6d85eece0f65f3733e287ebbf5875f6f74226eb0fd5861ee95e618523bd5879cc35e618523c174a1411431ea3d14d162141b05f98712cc3ae3ec348426f30e29128c4376c16730e39aa16d5160082b9c2dce1ee70af385d6c11b61cdb04ed852ec3ef60b7b0a6d85a9c2f76c8c30a44b830b9187b0312c9bbcd63e1871e8362016c30f41861489041fb830f18869d82d061efd0c29aa1ee941c187c3b7e87fd435ec187f7c3e1e6cb72d0f8736c29f616a713738564db75a0ba572a187a0cd16283f50a0d822bc17e61c4b1f61b0d0dc68616d51600bab45c1b9e343e46e8f3ad2109c3438a5287c952251fd438b6c8564db286dbad0f8782e94d162141b05f98712dca860b4d6aea7950e146ef63d0bf085815adea3fb328df7650faa7ab6430f6b85044174ad159313ba0d7553a24407049ba050c43869e42c0a1e85d410aa15950f92b1b133c8768b105c187fac3de6171b0f2dba8d36c870b4d63217590f34868f45631e87a0df279c643c2aea190e2d22fc3d5302afe15e0899a438a6987494174ab2310ad2a3d14391ee3d90f079a2c42ac61feb0a0d87bcc17e6159b0f2d8716c12a6d2311ab36310e3f7ef7834021b910c2e3ec49cf221c749411aa14d50b8f85dcdaa7a1737478185a84b26e17d905ad8536c2eb61cdb0b4382c9c3dce61d778816010e12921cd30e8e82c743a6e09e90566ab00dd5061ddcfbc1c2da5f7060aff6ec1822fc119ac9f56d7aa880bf70717730b8face0d170614bf0466a4bd3970714d541c162e0e169af1831cb56ce0f953aa75d0aa6b0e0c29aabd82e1c1ef60d07070ad54b04af00b7b07491f059f7760e169a823ccec1c2a95db07155f0fdf8534c2e3ea7037b4185d0c15fe15af0402b3a0c2e6e1ff905b485dcd0306e4490a5f82d342946f1838b8d8726c3de6080b0b798212c3916e444c0c1c53546742be838edd8736c29b616a75818b6b439d0709e90bb9b54f3ed0709490e69af20c3a3a0b1d729cbca0c2ee6ca830e9bb64e55806ea838593976656061ca83e54eb5fd4117df2838b34827a494be1d370aa6823343ff208bf5e22a8cb379070bf90bb9aa20c29aa0ad519d0826ec3b76175b0e6d87dec29b616a77c41b8864dfadf883b7ebac0c4119abad1654e852bb5107a0837224a3d143d06ca9d620185bbc3d4aa49cd041d101d1e06d0c5431e8775c2ae62c0147a287b9c3d06fad0c781c7a942ee6dcc56a9e87a0d880617d6d381c5a841022bb02c381efc843f6228eadd81f4c0c15aa4407729ca2c0c100a15aec581c5dcd953a491f5be474c0eb26e0b5b0a6d87b6c2eb61cdb04ed85a1c164e1dbb0f7387a9d6062f1030aa68233417f20bbf6281856fc6741c5038adf8b0050c7a1ea50bb9a240c2c6e16ef6201b5ba31207ca9d0f1b7c40f7806a20313a68ea3c64a26cb71600a6ec5b412c63d0ad287a950c061ff90e2a829542e6e17d70a9b824dcac76363b19f59a2c30c07aa030b9b85dfc2cfe14bf05b4a58f3540717732b1dbb924d162c4035f90827bc38e21faed101c252439a61d1d058ebebd378071ed5255f7700fa67292bcce01c7714b20e15c4d601c2044159a16057d7a82c9c3e4e175b0e6d82d6db279c4038f24b83f42eda144334588260c15da09ed0a2987e4c3fd6081b0a0d8706c14361ef30af982fcc2fe6080b048585c2c2b161fcb0e9582aac3cb60b0b0e6587cac38961dcb0e2d854ac3fe628497a7e878e545faaafd78fe877c413e216891fcd85b2593faaf890f2a87d14130a17bf5afe852dc386e0a370b1b82335f2eac9f4dafec27a410fec5fd51aeb0bd57709c5fdea9e822bc287e166f0fef85694399acb6d5ae8727f6392a1f651c9d7c7f61002fefd0e4a877142f8a67070b2c820842b11fefd8a69abe243caa1c150419908c43c0a5a990b2c82f054f1217bf0f1b827a410fee6bd0a00820443dc20a5f3ffd870fb55fb3cf1597ea80f4392ae2fcd97ec20043be209f14b7478bf6b1fe4006d17ec792429a64407501e8539439ca17650b64820cc3c0a09f12ffd7d3f6102a1e49345887e4c3fd6081b0a0d8706c3de615f305f985fcc15561f2b0e25854ac3caa17650f02909845521e0fd8400879253cfa16690a6a82b5413d233a10edd8736c29b6c57d040a9a2c41706927d495e87fac1036141b0e0d8286c3de615f305f985fcc10160a8b0ac582aac29d60a9b0acd87cac38961c5b0a95823ac3fe61e550f0285735417ab0bd057285b2413e21f8905c4829043ce1c57dd0be9a2c43fd6081b0a0d8286c3de615f305f98202c2e16158b05858712c3fe6a07cd0bec7cdc296e1dd7051b870dcb26edad0cf3ef7ef5c4fa) (ReplayFast.packedGroup 5 0x83305318c41b20271ce51d72ba98b40271c7117237004e39a61fff0b34bef8c3c6608d7040787e7c3bbe13ff05c7b288c13d2141d0bb6852dc2afe802364317ef8e3ffedde30b2b87bdc153e08df0e7f85a3d2b8609e90a0e87fb42ee60aa50e9b871fc3afea1f555ba7778e3ffeca230bb6b678c10ca16970e3b8287c3d3e1d0f04f485074154ac863041ba87d4113dd9e38400879243ffedee30540872c415621cc90afb9e3ec396ee86304f482edc15ae08a567fa77b8e3c9214d30fffb2b8c28ca1c65054b8507c2d3e150f7431827a4283a1fed043787f5c3e3e149f0452a5fd45c75cae38fffb038c12ae1cdf0f4785dcdc9c60bef0b92bd38c3adec8634c71a4af4166e08156568afa0c135df4e38fffa3f0d95a294e3cc7182cdbc9c71fff659a8736c3b76cad1059b82a9531c7c86350fa9a2c58a721feb050d87bcc101690e38b858562c3fe6b5f4e071c2005d0c633a104f4a060c283a1fed04dd876ec2eb61cdb0fbd85a9d966ab031051c87a65c6c6e36d75b1852042ee6a362f5b1c5dcc1002ed6305ea87f5566c7172f0bafb098c39dde363848bbf98b46c7e36d76b18715c14ae1f17044bacaf4392ded63e431bc30ca57617d6c6b1c5004287ac5f50e6daccf32ac70949659aaf73439b61e3b0eddb1cf372c7b1630e6987ffc2c6608d7040787e7dfcc613fed8b1c5efd82c616570f7b82a7df0c5c163e511878744ce9fe638a47878742abefa6365118237d44c5ce63ba3fa218dc4c686636331a618c2abeab354ae17198e28220b0ec331c50442b1dfa6384a482f242a2e1e1d65117a98e3c9214d30f2a8539439ca16c90419859755159e2638a0882e3b44c709ff7c317098e102a17f1486282bac2dd61eeb0f79857cc1016158b0555878ac11560b890f2a99c1dce79c4638b6aaac8c5801f8638fff827dd8c461cfecc31c7ffdcc79e863856aa3f0c6741c8638552ac18b10c71411055b7c18e2abe95c2d831c5dcd21dab07144b0899d521ba143d0e69a468c10fa0ba30bd187e8c10c6093365d1b2a7479e20b695b7ab05d42d7e878978a4ad2842afe081f5e50bdce4e56dcba38a5b8204413d20acd0b02b288c3fda141d0a7f855fdfbea9d752a65b278586ea159b0ecd82e6c3de615f305f9858ac10b6095b0bb5a84f4103e1ea568d185ebd794215070e838236c39b61f5b75117468e3ffebea2c8d1c557dcb861fed0a0ea7a8d82ea1e36df51cef85a6461f4ccf51c252439a617d10b028204413d20acd5c51825942aca1d6504e4828cc393e089f7efaa75d4a996c9e161ba8566c3b360b9b0f79857cc17e6162b042d8256c2ed6a13d0a7787a95966a1cdb0f1d8201c2cce1f317251b1ad4165de4a38aac82be415a2913912058b42b714717730552ac1c512c21ebf4eba8a12586ea16a10b02bfc8c39aa2c015591994c43cddff23c191856951f86ce2304dfb27842b361d9b05cd87bcc2be60bf30b158216c12b6176b509eaac8d26461d2f45919fc7b56471ee75be18279b1647))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x90b0fe5874ac1556159b0f2d8732c3e561cab0e258772c38b6152b1424b3a4c3c0a146f0ad2bc64c29de84bd0f09a700db96aa63d5c82820cbe327cb3572688736c3c7608b121c887dec11f6175b046d8241c5d6617597ca8828939d27a01377899b243ed27889304afb218de2260b830ff58506c38360a1b0f7982fcc2fe6080b0b858562c3e961fcb0e9582aac3cb61c4b0ee58716c2a561ff31424b224c283a1fed78619b245312609370a9b85f5d40260bd76231af4b43a46ea630e4ab204da5a99893e54ea87d56beadabce449c7ffd29c588938be8ad44d5626c863788987a0c3fd61c1b0f7985fcc3a56152b5389899d3de2714d36e01a4af4392a08150e0a878e410661663211869c4e283a1fed0566bc30cd92295630fd7bac4f402609eed589c20043ffe1dd50fea8737c120217012958871bc38e215630b16853ac39d61ef30af98212c14161d8b14249bb1b6a271fff47e1aac8d822628490a258712c2be60bf30b758506de2261cdf0ff6b604d6225f113b458b218b6227080105ea87f542ebe90c50e777044e10021fff7b0982f543faa1cdf0ff682b35b026ce2359b17d84e29a6c8630f4182e0cd1621feb040d8506c3de615f305f98792c3f960aab0ad5855ac2e361e5b05158712c38b6b813133a850743fdacabd0566bc30c13de1d2f0af78a02c2eb60b5b46b185bbd5c7a773f0e91820cc2c2aea62dc09c99d5b027c46349916604f502690130f2a6a04e392ac8138a699a91c2c2a) (ReplayFast.packedGroup 3 0x80b0ac5874ac1556159b0f2d8712c38b6152b0ff98a124d922ce53572985814880ed6230a0e87fb4126e98130a9b6b94fc8a6d652e729c7a945d7e0aef0a0ebac4baca7f453402982bbc2cdec8535ee685a85620a08af5d68855642a2a1cdb051c87b9c3ef62c010bad82754280e090705b285415b9425b3135d387f8c2de20953054282e23e8a70bd76b11bf5b42d42f692f229c569550a6d6230a0e87fb5ed2609370a9b85a850e05a853c029820fb90a708015f9087e25b3ba1c3f112787ec428e23ff32d5d6014e1022f692ffc9c252429a61cd30f32825942aca161f048fbe88c106e141d0ff685db41022160505668227c393ec863788987a0c13061feb040d8506c38361ef30af982fcc2fe6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfe635cb187a3be1a714890552856fc177e1ccf133a85b6410ae087f783185db5e226141b05f98712c5092cb537ea987b5429aa0ad504f4827742dba0add041bb588c386e96234cbab004b96a7176d6431bc44d43ea1feb050d8893c3de6080b4871932c3faa7ff930aafb970c2edac863788987a0c1706f0c30ff58506c38360a1b0f7982fcc2fe6) (ReplayFast.packedGroup 1 0xb1f056782fe43f7e0bbf0a2b8733c11ee08570bb98564c12be90ed0aaf85efc107e14f7786987ffd9cc6))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103)) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b54 : f 54 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [45, 65, 78, 90, 99, 108, 113, 121, 169, 193, 206] := by
    by_contra hno
    have : (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 45 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h45, h65, h78, h90, h99, h108, h113, h121, h169, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b32 b39 b45 b49 b54 b56 b60 b84 b96 b103
