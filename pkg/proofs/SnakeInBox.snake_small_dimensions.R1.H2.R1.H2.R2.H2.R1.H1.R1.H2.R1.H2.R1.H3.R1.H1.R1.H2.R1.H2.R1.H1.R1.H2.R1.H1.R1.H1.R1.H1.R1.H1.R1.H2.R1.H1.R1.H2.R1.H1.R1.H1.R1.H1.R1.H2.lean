import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (.fork (leaf 4496351235) (leaf 4496384003)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 108311358775427) (.fork (leaf 108311895646339) (leaf 1105927)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567))))) (.fork (.fork (.fork (leaf 1122313) (leaf 40133315338247)) (.fork (leaf 40133315338245) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 25840603766799)))) (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44531361898509) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 119309428007063) (.fork (leaf 119307280490633) (leaf 119309428007049))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 6107144219)))))) (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361555) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 10671579283) (leaf 10671579275)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 103914386186381) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 125906229436549) (leaf 126943852662114104741478532)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 88859811120685952419553314) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 31338833174565) (leaf 57727112241189)) (.fork (leaf 57728185999399) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 25841409253391)))) (.fork (.fork (leaf 61026049810471) (leaf 34637770743823)) (.fork (leaf 61026049810447) (.fork (leaf 34637770711055) (leaf 61026049777679))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097)))))) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 132504104607919) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 65425170161703)) (.fork (leaf 65424633159703) (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)) (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 135801968418967)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681115943859833552900)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907840311429)))) (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 57729796874311) (leaf 48933703852101)) (.fork (leaf 57729796874309) (.fork (leaf 57730333810761) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128107668906183)) (.fork (leaf 128107668906181) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131405532717199)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 132506252353743) (leaf 132506252353741)))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 51132995625029) (leaf 64327672045651))))) (.fork (.fork (.fork (leaf 64327135158341) (leaf 46734814781461)) (.fork (leaf 64327672045637) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 1761367))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641470535) (leaf 65426781003847)) (.fork (leaf 47834326425623) (.fork (leaf 65427317907527) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426865737)))))) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556701) (leaf 105181121531399715726983244))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125)))) (.fork (.fork (leaf 1826911) (leaf 69825364418591)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 122609976598687) (.fork (leaf 144476007398866557538582686) (leaf 144476007394360208863641758)))) (.fork (.fork (leaf 123710025212121) (leaf 123710025179297)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))))) (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 64328477483107)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 134705544192197) (leaf 146289027247455171178430628)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136905372803273) (.fork (leaf 147498100627510491568734376) (leaf 147498100659037338361987240))))) (.fork (.fork (.fork (leaf 147498100659037338227769512) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 1941613) (leaf 68726792429613)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 139104127590605)))) (.fork (.fork (leaf 1957999) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192074417) (leaf 132507057856689)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 112434676557187077582389300)))))) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729562424653919393857718) (leaf 2039929))) (.fork (.fork (leaf 66528440393785) (leaf 66528440295481)) (.fork (leaf 70926621122665) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (leaf 136905775554777)) (.fork (leaf 136905775456473) (.fork (leaf 136905641238745) (leaf 136905641238713)))))) (.fork (.fork (.fork (.fork (leaf 136905641107641) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16980598971) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 2072701) (leaf 70926889607285))))) (.fork (.fork (.fork (leaf 70926889607277) (leaf 70926889607261)) (.fork (leaf 68727732084845) (.fork (leaf 68727732019293) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 115457138711701987074490430) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 116061638510497148659695712)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4260103) (leaf 4276487)) (.fork (leaf 4309255) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4325719) (leaf 4227421))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4260191)) (.fork (leaf 4292959) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4276581)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583)))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))))) (.fork (.fork (.fork (.fork (leaf 4292975) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292993) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456839) (leaf 4473225)) (.fork (leaf 4505993) (.fork (leaf 4538761) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4407723) (leaf 4407727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (leaf 4407743)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))))) (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063)))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4407775) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4473317)))) (.fork (.fork (leaf 4506085) (leaf 4407783)) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4555241) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 1204235)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (leaf 1138723))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))) (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206)))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 15033171987) (leaf 15033589856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))))) (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))))) (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512)))))) (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))))) (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 12550848566)) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 116560447045686)))) (.fork (.fork (leaf 12214558774) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825957966) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))))) (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 13690953804))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956)))) (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606)))))) (.fork (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606)))) (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e7186e78d9c618de26718b378e9c619de2a7192e08365264e31fb71138c32dc78e30b491638c5e3468e325311238c58ec70e31e3b1438c34ec60e337811038c81047f630a2b17d8c58ac6f630d2b13d8c5cec77630dfb15d8c35ec6763165d11d8c2f747b630c3d16d8c23746b630cc512d8c78b47363173714d8c59f418c531b18fff821da43630db11f58c7ffc5d6308f11b58c33c44d6308771d58c7f8455630de31958c79244563178d1e58c58ec59631e3b1a58c28ac4963162b1c58c30ac51631f6b1858c26ac41631f5b1f98c23845e6316971b98cecc44e63233105204ecc62c4a2b3184928ccc61a2a0c6e9198c37447a6317891698c22143e6d35318bff859da4a631e6b1c98c28ac5263163b1898c5b8c2f19213184008f8c64da22e318b808d8c62f4a26318b708e8c664622a3184248e0c264630c4d1118cb84478633e911618cd3444b2134318bf8890c659c21e6a9c18c2004506326d11818c5c04406317a51fe8c5b445fa30ae11be8c20844fa31f131de8c224c57a30c9319e8c2a4c47a317e31ee8c204c5ba30a131ae8c584c4ba316931ce8c35cc53a3090b18e8ca34443a317f31f68c28445da31ee51b68c34346a0126d186a18eb4617c62ad186098cb4669c222d18bf18f34614262cd185be8ae4269a30a131268c5dcc71a30d0b1ef04a346136230d186a18834613263f518b398bd4615963751850889d462f863b5184718ad462d7a33518ffc88d463d063d5184a28b546129635518ba589546191239518bf18a5462c26315184f9885461c163e518fb98b9466a021ee49b28c584c2e9526518bff8b64274a308cd1528c7f2415d132518400889461a863c5184d48b1461152345185e0891464822385185098a1463da630518b398814615963f9185448be461a1a37918be189e4611c63b918ffc825125723094b19c8c2b2c472317c31ec8c238c7a212d91850e859da6b231f631120496462dc234a09cc8c5b842e01299186268c6461a16219185a58f8427d230ba51748c7df46d232d611348c350c75231fff1548c5dcc65230bf31148c7a2c79230b4b1648c7b9469231e6d1248c5a0c71230a831448c3574612308e31048c235467413f1184008bc46189a3711860989c4614663b1186858ac462e023311857488c46145208cc9e88c5af43d052d1186268d44612a6251185a98e4462fc6291185098c4461296211186858f84679c20a829708c26c46c230c4d1308c3124742335e11508c2dc464230ded1108c7fb478230b531608c233468230a130685490461002381186098a0463fa630118bb9880461a163fe195f08bf863f5237e18b8089f86174a3be18b9287b9257c30c4d19f0c5e9447c30ba91ef0c7b945bc30b2504664d786136225e186268e786189229e18f228c78616e221e184a98fb8616a62ee18bf18db86142626e184a58eb861a162ae18b418cb863d0622e18fbe8f386137a08cc9670c28ac468134e185f189386484238e18bf18a3863ec630e184a585a0a41c30bbd0fac4fd8615622f619ab085ac26ec30c0d13b0c797476c3178d15b0c245466c33d210f1d48d86143a0ce89eb0c28cc5ac30a131a504d5863e8225618b988e586148229618fc68c5867f420c2a90b0c7e347cc316b11730c24ec6cc3092b0635499863f2a3a6192308a9863cea32618be8889863f1a3c618bc48b1862c763461851587daa48c32fa11c30c359450c30d311830c216c40c31f8d1fd0c28ac2c752fa18fca8de862f1227a186b28ee8619d62ba184958296a6743093511d0c5f0c7b430b0d16d0c332c6b430813060549686100239a186268a68617c631a18f598868610e63ea187058ba862e0236a18b2c89a86119a3aa18fa88aa8611fa1fd89950c7e3445431e431e50c24ec5943092b057d4d286136224a184c98e28616a630a09450c5d8416e130a185b8882862ec20c109f90c20045e4309b11b90c78c44e4316311d90c5a4456431e911990c23446601232184f085e227a43162b0fad4b4863cd635218515894862c76392184fd8a4862f1a312185628db0242430db11f10c30ac5c432a210f154d8861b6226218b9d8e88611762a2185158c886125622218b1d8f0861ad63e409610c356419b1342184d287c5248430d431c10c2f8c50430c131810c5f8c40430a131fe0c252c5f830acb1be0c2a0c4f8316bd0be14ef062e4a2bc185b08cf06168223c186088f70616262dc1840987a4a6b830cd10b18497061b6239c1856d8a7062db631c18515887062c563ec18b1d8bb0612d63e409b60c5ab44d831ead06314eb0618422ac18f1087e5265831fe11160c2654798317951660c34842fc134c18b3d893063cf638c185158a3062c5630c18615883062e763f418fad8bd06148237418f1689d0614ba3b418f528245256830a5d0f164cd0616921f8c91a0c58ec68813d4185f08b506190a0b989aa0c34ac1a75254184d2824527283173b14a0c28ac6283167b10a0c59743fb93e418bf88b9061a923641850685e324c830db11d20c2d0c54830cf91920c5be43d312241847185f0a78830d8305014b10611c21f149a20c30342f19244186d88e1062cc228418f3085e5260831ee90f4c481061b623f8185238be062ece17f09bc0c36c44f03082f1dc0c791c570308e70bf84ce062cde2381856e82bda7b030b3716c0c2b74136d35818400896062ffe3981841b8a6062fde170098c0c237414dd21818ff08fa0615622e818f588da063e1226818fe88ea062e820ba09540c347465031e1d0f1648a062ffe3c81845b8b206143234818ff4892063f92085c9c40c5cec51030a2b1840c58ec7801208184008fc0613622f018fff8dc0613ae270185978ec0615de2b01859f8cc0616e223018b808f40616a62d0185098304a6a030c4d1280c5d9472030b251480c7cd462031f7d0466484061af63e0186958b8061a763c009b00c7ad44c031e751d00c7f7c540308df1900c34d44403176504ea4f006181a084c9600c2004680309b11200c2f8c700309531400c5c04600316cf1000c5dbc16e1) (ReplayFast.packedGroup 6 0xbb918dcc211443730c451f5cc29145d731e851b5cc2e144d7317b91d5cc5ae4557309b9195cc5c0c45730d031e5cc2adc4e712cb986d88d2e63cd624b99e008e2e6127628b984958c2e618d620b98b588fce63d622f3985e88dce614a217f0939cc2a5c76730907159cc329c66732d39131c48ce614563d398b9d878b25a7308011a9cc31344a730ded1c9cc7fb452730ca1189cc2a84427308cd1f1cc5c045c73170b1b1cc244c3c25263986f68e8e63fda2a3986268c8e62ffe223984668f0e61c162c3984858d0e61a16243985858e0e62e1628398bf18c0e61026203985098ff662c262fd984898df662d2627d986c98ef6613a62bd98b998cf6615e623d98ff98f76613962dd98fc98d7662da625d986f98e7663f1629d98be58c76616a621d985658fb6619e62ed98f098db6660d226d99d8c8eb6669322ad99a6c8cb662cee22d985718f3663ffe2cd99c6c821da69b309b1126cc90641a8538d986838836251b30c3d186cc8d64107920d985a48fd661b622f5985a18dd667432275984fa8ed66121a2b5996ac87ada66b317230be148d6614ba3d59846e878b25ab308011aacc32dc4ab30aa71cacc22dc52b3173718acc26dc42b3170d1f2cc32345cb30bb71b2cc91644cb30a591d2cc2cdc54b32ef1192cc7b8444b30c111e2cc2a2458b30b611a2cc5b442e012459942c8e16614563618942cc26c460b30db1102cc350c7f3317ff17ccc79ac6f3317f113ccc7fc47733080515ccc294467330a0d11ccc5c8c7b33165d16ccc2dc46b3317c312ccc30f47333176314ccc79ec633337490bae48666134a2c409f4cc7b8418212e9986d88da663cd626998bf88ea66141a2a998b2e8ca66187a22999d04824527933092b164cc25ec50d134998bff892663ffe38998bf38a2663c2e30999af8882662dce3f1985a48bc661bc637199d0c89c662e1a1f669d8cc9464563317ff198ccb46446331e9f1e8cc315412bd2d198b2a8d4663caa0d1e928cc5ffc72331fff148cc59fc62330c9f108cc295414bd3e198b808b8661ac20b709b0cc59ec50d126198fe88290274330ca7150cc9944643309b1110cc350c78333e29160cc32dc68333819120cc33d47651381993748a066198a3019852c880662d6e3fe98f5b8bfa63f6e37e9868389fa6154e3be98b4b8afa6116e33e98f9b88fa62e6e3de9859b8b7a6499235e99f74897a6145639e98b1d8a7a63f1a31e98f3a887a647920bb69f74c36c45dd31e6b1b74c7dac425126e984d88eba61a862ae98fff8cba63f6e22e99fb48f3a6130e2ce98fcb8d3a6179e24e98bd88e3a6118628e99bd48c3a6101a20e986aa8f4a27ed327690f5b4bda63cea37698618885824ed30db11db4c8da456d30a6119b4c79847c11236985a18f5a674d22d698b168d5a62e7a25698f9e8e5a6199e29699bd48c5a6127e21698f3a8f9a618622e69855a8d9a63f1a26699fd082f6a74d316b71534c2a9c64d316971134c7cdc78d317371634c8d2468d30bb71234c79d470d321011434c5974187930698400881a613623fa98fd08bea610c20c109bd4c36c44f5323c91dd4c78945753092519d4c359c47531ecf1ed4c373c5b5308ef1ad4c33bc4b530a4f1cd4c7c3c535334a918d4c8d0443530a2b1f54c79ac5d5317f11b54cb9044d5308051d54c2cec555324c91954c5cac45530af71e54c366c59531f050be24d2a6136224a984448e2a6489228a985b88c2a615d620a99dc48fca61a562f2986708dca63db6272986ca859ba765309b11594c350c665316f51194c7ec47a530dd51694c7b546a5317250428494a61b62392985a18a4a611f23129867c85f12425324490bf84f8a61b622e2985a18d8a6133a262986ce8e8a61a462a2985918c8a61b8e22298be38f0a62c2e2c2984578d0a6117e24298b4f8e0a62e9e282985ee8c0a6169220298b3d8ff261af62fc985158df261a5627c98f358ef263ed62bc9869d8cf2648923e4091e4c32dc7b931eb716e4c5edc6b931fb712e4c25dc73930d0714e4c2a9c6393090710e4c22dc7d931f371764c5cdc6d930b491364c8d2475930cc51564c296465930b371164c9324799334c91664c22245de134c99a18836c2499309b11c64c7fc451930a511864cb90441930a0d1fa4c2dc45e931e3b1ba4c7b844e93162b1da4c30445693176b19a4c25843e11234986d88f52616862d4995c48d5267092254985158e5263cd629498fb58c526489221498bf88f92614a22e4997208d926100a26498f1d8e9261a762a498b158c9261a562249848d8f1261af62c498f6c8d12613460c3c9224ca6241361384984008a1262c7630499504881262f1a3f898f148be263c82378985fa89e262e4a17d49dc4c9a2413612b8984d88ce261b92238995048f62614562d898f358d6263ed625898b9d8e6267912298984448c62617a2218984428fa262f122e8985b88da2619c2268985088ea2618222a8985728ca2614122289840485f5279130db11644cec24691317f11244cb90471131e3b1444c34ec6113162b1044c34ac7e131eeb1784c35ec6e130c3d1384c297416513b0986d88ac26125233098f1688c2654123d0984db8b42614563509846e894263cd63909841e8a4262fe2310986bd884266a822e409f04c59745c130c0d1b04c30f44c1317151d04cf4843cf52a0984d88c8261a8622098b1d8f0262cf62c098bc68d026187a2409841e8e02617ea28098bce8c02612ba20098f518ffc62c322ff18be18dfc62ec227f18bb18efc61a1a0b7095f8c7b8467e3170111f8c5e947be316d104104b7c63dc20b709af8c20044be309b11cf8c244453e30d1118f8c2c4443e317351f78c7d9417a92ef184008dbc6136226f185b88ebc63fe22af192c88cbc62e0222f18f688f3c62c822cf18b928d3c61ac224f185c88e3c6182228f18b088c3c62faa20f186708fdc610aa2f7184728ddc617ea27718f9a8edc6121a2b719a988cdc614ee237184bb8f5c643622d7198d88d5c61bc625718b4b8e5c664e229718f128c5c6124a217184238f9c61ace)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x263599c0820f2746b09b1151ac350c646b17ff111acdf54786b27d5161ac35e4686b1687121ac7e5c706b0aaf141ac5ebc606b2d65101ac2f247fab0a5917eacab943eed37d584fc8f7924fab09f915ea4ef5618460b4295eac36c467ab0b4311eac5ffc7bab24d516eacb9546bab08f912eac33e473ab1e8714eac215c63ab16af10eac2ebc7dab1faf176ac2f246dab2ae5136ac23dc75ab0a59156ac5f1465ab1e9b116ac266c79ab092b166ac34ac69ab0d7b18aa493561b6238d585a18a3562ffe30d58f7a88356118e3f558f6b8bd563d7e37558bdf89d5610fe3b5584268ad5617923355849d88d561a763d5584958b5561a56355586bd8955662aa3955852c8a55655ca17f698aac30f442ab083d1f2ac29744cc92e5586268d9562ffe265595ca8e956492a2a558fe38c9562fda2255860e8f156119a2c5587058d1561a1624558bf18e156142628558b998c1561316205586998fe562ffe2f958b918de5610ba279585e48ee5655ca311495cac36c4672b0b4311cac5cf47b2b1e2716cac2ffc6b2b3fa512cacca84732b08fb14cac33ec632b0afb10cac7bec7d2b0a2b174ac58ac6d2b092b134ac5cac752b1e6b154ac7eac652b093b114ac59ac792b084d164ac2834692b27e50bf84925642023895908a8a256124e309585e488256189a3f158bf68bc56183a3715957289c56119a3b1584878ac561c163315868588c5614b23d158bf18b45614263515861e894562e66391586998a4562f3a31158b7482062422b0c0d1f0ac59745c2b084d1b0ac30f44c2b0bdd1d0ac78ec542b093b190ac3314442b0a591e0ac58ac582b092b1a0ac37ec482b0c631c0ac21f4502b2665180ac281c402b09971ff2c2f2455c92fe584958df9612763c0093f2c262477cb0ab115f2c5ac467cb1f410f2848f9610260c329ef2c5ffc5bcb169f1af2c7a7c4bcb0d9f1cf2c311c53cb1e5718f2c2e7c43cb0bc91f72cb5945dcb0a591b72cab942ded26e5843e8eb964cca0bdc9572c200465cb0c4d1172c5fb479cb0c1d1672c7a8469cb08cd1272c382c71cb170b1472c5f8c61cb09131072c5a4c7ecb083317b2c5ccc6ecb1e1313b2c7da476cb08a915b2c5c0466cb0b6111b2c30447acb1e190ff44b5965cca356584958959615f6396584a18a59644ca3165861e88596107a3e6585d6899925ccb093b1b32cda1410992665845d8e99615f62a658f168c9963eda1e429132c2d0c78cb097b1632c35ec68cb092b1232c34ac70cb0afb1432c34ec60cb09431032c368c10993fa585a18be96167a37a584a182ffa4f4b0b431dd2c2674574b0d9d05ee4ce96134223a5860a8f6962e4216b096d2c790c6b4b0a2b047d496962ffe39a584dc8a6967e0a31a596c888696604a3ea5852c8ba96143a36a58bdb89a96116e3aa584838aa96166e32a584fc88a96594a3ca5960282d4a594b09b11a52cb914494b17051c52c2414514b0b051852c2dc4414b17611f92c350c5e4b1fff1b92c90944e4b3e251d92c5f0c564b08cb1992c2b2c464b17e31e92c284c5a4b1f531a92c2ecc4a4b1ff31c92c26cc524b0e091892c7964424b20e10ffa4f8963d7a2e259d128d8961c1226258bfa836da744b1f531512c334c644b17e31112c284c784b1eb31612c7ecc684b1e590fac490962f220db69c12c7b842d312825850685fc2604b30c51012cad145d893fc585c48bf162c1a20409be2c218c168527c584d88ef1617922bc5840c8cf162c3223c59b6285ba27b8b1e6b16e2c34ec6b8b17f112e2c2834109939c585208a7161b4231c58b5282852438b0a2b0b3d4fb161b420a409762c9b14668936c585828a2824d8b0a1d1d62c29dc558b09771962c5a5c458b38811e62c8404598b0c3d1a62c20f4498b0a5d1c62c78b4518b08dd04db4c3163d6a20c58f3a8fd166e0a2f4585de8dd167c8a2745910288d12768b0a1d0fdb4ad16143a16b699a2c28743d6d234584008f51613622d4586a18d516143a254586f68e5164ff2294585db8c516120e2145969c8f1127c8b0a1d045b4b916128a36458539899162fc63a45870589fe2548b17f11922c37441481224585be85f0a788b0e0b1622c242c688b0d0b1222c2c2c708b170b1422c5f8c608b08131022c284c7f0b161317c2c244c6f0b0bb313c2c29cc770b094b15c2c224c670b17d311c2c2d4c7b0b0acb16c2c36cc6b0b1e1312c2c320c730b0b7d14c2c33f4630b17c310c2c79647d0b0bf91742cca141289368585a189a1612f63a858bd1830f2550b0d0505b84ca163eb222858fc88f2162f222c858b808d21616e224858b688e2162f4a288585708c21667f220858bd4820827e0b1f851782c2c0c76093705850e836da4e0b09890bf84ec1613622b0586a18cc164ff2230587058f4164c0a2d058bf18d4162ef22505845b8e4161766290585e485d62620b16e10b4c48416135217009f02c31345c0b0bed1b02c20741199260586858e81614262a0585658c8164b722205850e85eda780b2c1105654b01614263405868589fe2480b0e0b1c02c2c2c500b17e31802c584c400b0bb31ffcc36cc5ff31e590bac4dfe62fc60e0a93fcc313477f30ded15fcc7fb4119933f9862688fe63fda3df9969c8b7e6119a35f98705897e61a1639f98b858a7e62fc631f98509887e612263ef98fa98bbe62e6636f985a989be615963af98f098f9e255f30801197cc26c445f30d431e7cc7ffc59f33e791a7cc251449f33fb91c7cc5fe451f31ff9187cc2dc441f317c31fbcc20345ef31ee11bbcc28444ef30c111dbcc239456f30ae519bcc2d8446f30be91ebcc5c045af308511abcc22644af30a991cbcc275452f30bc118bcc2d8c42f31f3506aa4f9e610022e7984d88d9e61a86267985828e9e62d0a2a798b828c9e66942227985b88f1e62f862c798b708d1e61a3224798bfa8e1e62ec228798b808c1e63fd220798f20838227f7309b117dcc350c6f73094513dcc5fe477731ff915dcc2dc4677317c311dcc7b847b731e6316dcc30446b730be9054c496e66b220d429cdcc22e45373) (ReplayFast.packedGroup 6 0x3ddd86268b776146635dd8685897767c0a3a509ceec313453bb0b5318eec837443bb0a131f6ec7f245dbb0d0b04664db76109226dd9c6e8eb766bc22add85a98cb7668223e04916ec24ac12f53cdd8f158b37618d634dd8f2d89376674a39c49c6ec26c451bb0849186ec312416e120dd84a98fd7616a62f5d8bf18dd761426275d84198ed761a162b5d9f0282ba266bb0cb911aec24147abb1f2916aec33a46abb083312aec5f8c72bb1eb314aec21cc62bb16590bec485762fc608329f2ec58ec3f192e5d86268d9762ffe265d93f68e97643da2a5d9bf68c976143a225d84278f17613fe2c5d84938d1761a4e245d869b8e1762f5e285d8fd78c176123e205d843f8fe7615fe2f9d90808de762fda279d860e8ee763d422b9d9c408ce76119a239d87058f67612162d9d86858d6761616259d8b858e6762fc6299d84098c6761426219d8b098fa7612262e9d8b498da761b26269d8fa98ea762e662a9d85398ca7615e6229d8ff98f27613162c9d84498d2761566249d86f98e27616a6289d85658c27619e6209d8f098fc762ebe2f1d946c8dc762e8a271d86628ec7614b22b1d84878cc762fbe231d988e8f4761a7e2d1d84da8d476429a251d94a68e476170a291d85b48e4b2623b0db1108ec5c347c3b1f8d170ec93246c3b163b130ec24ec743b0a2b150ec24ac643b1e6b110ec7dac783b09db160ec2f6c683b0c6b120ec5fc4703b0b55140ec5f44603b0cb5100ecfd847fdb0d210bc44bfb6111234a09bf6ccd14173d27ed850e82ffa77db0add041e4afb67bda33ed842788fb6143a17369ef6cc9345bdb3e2d1af6c87b44bdb0a1d1cf6c249c53db17af18f6c7a845dd921ed910287efa7ddb28a1050c4bbb6189a36ed8bef89bb61a7e3aed8bf68abb6183a32ed846688bb61c163ced84858b3b61a1634ed8585893b62e1638ed8bf18a3b6102630ed8509883b62c263f6d84898bdb62d26376d86c989db63ea63b6d8b998adb614e6336d857988db63fe63d6d84c58b5b61126356d8559895b618e6396d86f98a5b63f16316d8be5885b616a63e6d86998b9b61596366d86d9899b619e63a6d8f098a9b62cb2326d8baf889b67e5a3c6d9a368b1b6429a294c9a36c350c48db17ff1c36c243c50db16e91836c5d7440db0add1fd6c20f45f5b0d7b1bd6c34ac4f5b099b1dd6c34ec575b172319d6c3014475b0c0d1ed6cdab45b5b17c31ad6c5f144b5b178d1cd6c7e14535b168518d6c7c14435b090d1f56c5d8c5d5b16fd05674dab61a8626ad8bff8eab62e462aad86028cab62f8622ad842e8f2b62f8a2cad840c8d2b61c0a24ad8f828e2b61ad228ad84a28c2b6159e20ad853185f627e5b0b851796c2da46e5b17691396c2004765b09b11596ce4b4665b16e91196c7fa47a5b17611696c2d846a5b0b711296cebd42e01392d84008a4b61362312d86a1884b62ffe30cc9f16c20045c5b09b11b16c31344c5b0d431d16c5ffc545b0a591916c2874445b090f1e16c5f7c585b0d3f1a16c249c485b17af1c16c7efc505b17ed1816c3074405b1ea11fe6c23345f9b0e0b1be6c242c4f9b0d0b1de6c2c2c579b170b19e6c5f8c479b08131ee6c284c5b9b16131ae6c244c4b9b16931ce6c364c539b1f5318e6c5ccc439b0a731f66c2bcc5d9b1ff31b66c262c4d9b08931d66c2acc559b0df31966c2d4c459b0acb1e66c33cc599b1e131a66c8534499b294d1c66c2e14519b0b691866cf534419b0c111fa6c58645e9b1ee11ba6c5b844e9b085d1da6c5a8c569b0b7119a6c5c04469b0b9107044f53610022d4d84d88d5362ec2254d85b08e53657e20b7094a6cabe4629b1f8515724853610023e4d8be48b9361ad2364d8b80899362dc23a4d8bd28a9367be225909926cb234449b0a591e26c5edc589b08b71a26c241c489b0db71c26c35dc509b0b371826cb4e4409b27f91fc6ce6e45f1b0e0b1bc6c242c4f1b0d0b1dc6c2c2c571b170b19c6c5f8c471b08131ec6c284c5b1b16131ac6c244c4b1b16931cc6c364c531b1f5318c6c5ccc431b0a731f46c2bcc5d1b1ff31b46c2acc4d1b0df31d46c2d4c551b0acb1946c33cc451b1e131e46c96e455f12c8d86a18d2362f6e248d845b8e236120e288d86db8c236176e208d86bb8fc365a722f0d93fc8dc367372270d87058ec3612162b0d86858cc361616230d8b858f4362fc62d0d84098d4361426250d8b098e4361226290d8b498c4361b26210d8fa98f8362e662e0d85398d83615e6260d8ff98e83612962a0d85598c8361be6220d85a98f03615962c0d86798d0363c26240d92dc8e03667ea280d8f3d8c0362c56200d86fd8ffd62e462ff586028dfd6181a27f58b2e8efd62f862bf59efa8318a67eb083d11facabe47b013df585be8b7d6197a0c829afac36c44beb0b591cfac8bd453eb171118fac7c4443eb17671f7acabd45deb17751b7ac325c4deb0a1d05534ebd615c223f0957ac2ac465eb2fe5063548bd616863cf592d28b3d67cea34f590ba893d677aa38f5959a8a3d63d6e30f58b5b883d62d2e3f7586068bdd642023775842689dd612763b7584958add615f6337586bb88dd616863d758bff8b5d61286357584d1895d610fa397593328a5d617ba167698bac32342db921758bba835da7ceb0db1173ac31346ceb17ff133ac7ae474eb3735153ac5dd464eb09ff113ac249c78eb0d27163ac5ebc68eb1faf123ac21fc70eb0bff143ac2e7c60eb17ed103ac30747f6b08cd17dac382c6f6b17e313dac5ccc776b098b15dac5d7c676b2f3511dac59ec7b6b1e7b16dac35ec6b6b0a2b12dac58ac736b0d2b14dac79ac636b1f5b10dac2dec7d6b0dfb175ac34ec6d6b1723135ac3034756b165d155ac2174656b178d115ac3234796b17f1165ac2814696b0c63125ac79f4716b17ad145ac7c54616b0961105ac27e47e6b0bc90b0c4bcd613f230949b9ac2d0c4e6b3bd51d9acf4d4566b1e23199ac248c466b2b9506cf4f4d62ffe2d359d1a8d4d62f0e253586378e4d63fde293590808c4d613f2213585e48f8d655ca2e35857b8d8d614b2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fdd13a9c954c76a71f8d15a9c58ec66a70a2b11a9c356c7aa70adb16a9c58546aa70995068f4954e1002395386a18a54e168631538ff08854e1a3e3e5386468b94e2e1a36538b8f8994e176a3a538b918a94e2f46325384268894e2c763c53949e8b14e1456345385098914e175638538bf58a14e3fd6305386ad8814e15b63f9384c98be4e159637938f7489e4e2c2a3b9392dc8ae4e2f8633938f4c88e4e172a3d9385be8b64e2fc2359386708964e2d0639938f608a64e1822319384a58864e16c22bc29f49c2f8c2e012e9386268da4e71ba269385a98ea4e41ba2a93853c8ca4e1426229384478f24e1a162c93861482332692708011249cf58c712716ad1449c7ab461270a791049c21e47e27088f1789c593c6e2731131389ce374762709531589c2d4c662720dd1189c5f8c7a270a131689c20a46a2708331289c304c722717011489c2aa419d131138b918844e63c63e138b068b84e17ea3613858f8984e3f6a3a1394098a84e1a3e321386468884e40823c138f358b04e145634138b3d8904e3fba381384ae8978a50271f8d1809c58ec40270a2b1ff1c79ac5fc720411bf1c22244fc709b11df1cc8f457c7293d19f1c27e447c70b711ef1c284c5bc717611af1c5e4453c525e3856e8e78e6dc616f694f1c334c1c1131e384268878e18c63ee38f1d8bb8e2c560dfa9b71c350c4dc7163b1d71c7e3455c7090d1971c5c3445c7171f1e71c2c7c59c726d11a71cc8f449c7293d1c71c284c51c709931871c334c41c708b31fb1c5acc5ec716731bb1c2b2c4ec71fcb1db1cf9e456c717c319b1c96e446c73fb90bb14f58e2e3a2d638f168d58e17762563851585cea72c73fc506d84a58e3c92316386a48810242c70b4911d14f98e2fca2e63860a8d98e1182266384d08290274c725b90f414a98e11ba3263841e8898e2cf63c6386bd8b18e1456346386958918e3cd63863869d8a18e3f1a306384268818e191a2fc49fd1c78b45f470c5d1bd1cde0c187927a3843a8ee8e13221e3095d1c96e4128933a38f3c82e7a474738c31ed1cdd0c5b4737831ad1c7adc4b470c591cd1c7a845347332318d1cba8c173d21a38bf68fa8e183a08cc9751c2d0c6d4730a31351c7e347547084d1551c5e8c65470da31151c30f4794709431651c2964694708fb1251c28ac71471e6b1451c31ec797930a38b1d8828e12763f2385158bc8e125637238b9d89c8e15f63b238f168ac8e10fa09429991c2004464709b11e91c350c5a47323d1a91ca4f44a4738dd1c91c284c524709931891c5acc424716731f11c2b2c5c4725b91b11c8f0c4c470a591d11c5bdc54470a1d1911c5c8c444717c31e11c5c14584709451a11c5fe448470b711c11c7b8450470c111811c2d8440470be91fe1c5fa45f8708991be1c2ba44f8708a91de1c20cc5787170119e1c5f8c17c523c397328f70e187a2dc384958d70e117625c3862e878b273870a8b14e1c5f8c1ae531c385aa822d2438708011f61c382c5d870d0b1b61c5c2c4d8717e31d61c284c558709131961c214c45871e131e61c58c4598717011a61c270449870d511a504e30e10da28c386668c30e2e4620c39bc18fd0e10b22f4393a18dd0e72fa1eb693a1c7adc7687204315a1cd00c173d3343852c88d0e19ba083c9ea1c350c5a873ddd1aa1ce7744a870a131ca1c264c528716b318a1c59cc42870acb1f21cb00c5c8725b91b21c5f0c4c87083d1d21c2964548716f71921c5c1444873fb91e21c5a0c5887094b1a21c5d2c488717e31c21c584c50870e0b1821c58cc7a79204385b28fe0e668a2f838f508c60a6f07167b13c1c35ec77070a2b15c1c34ac67071e6b11c1c34ec7b071f8d16c1c21346b07160d12c1c810473070c8d068f4a60e5942097a98c1c26c443070d431f41c2d0c5d073ddd1b41ce7744d070a131d41ce374550709931941c5acc450716731e41c2b2c590725b91a41c5f0c49072c031c41c2f745107083d1841c5e8c41071fa31f81c29645e07084d1b81c5bdc4e07163b1d81c78ec5607093b1981c5c1446070a2b1e81c58ac5a07092b1a81c25144a073fb91c81c79ac5207176b1881c32ac42070c6b1f01c27e45c0717f91b01c223c4c07335d1d01c2dc45407164f1901c2224440720411e01c294443012c03846e8347a68070db11201c2d0c7007377d1401c23ec60070cfb1001c2bec7ffb1efb17fec28ac6ffb162b13fec24ac77fb172b15fec79ac67fb0a1b11fec5c6c7bfb1fab16fec7bac6bfb091b12fec24ec73fb097b14fecb99463fb166b10fec7e347dfb084d177ec5d146dfb0cc5137ec368c75fb160d157ec5e8c65fb2041117ec2f7479fb0989167ec7db469fb08ed127ec2ac471fb16b1147ec7ce461fb1f41107ec35647efb1e5117bec2ca415b1377d85a189df63c863b7d84a18adf63eda337d92be88df617ba3d7d86bd8b5f61a56357d869d881924afb09a305a14e5f61b62297d85a18c5f61772217d8f5c8f9f619722e7d85cf8d9f6111e267d8b278e9f65b7a2a7d8bfe8c9f63c86227d99508f1f611f62c7d857d8d1f61456247d84958e1f63cd6287d8b8d8c1f61276207d84bd8fef65cca2fbd84268def62e8a27bd8b068eef62f462bbd90208cef617ba23bd84c48f6f611da1f3896deccaf46b7b08fb12dec2bec737b0a2b14dec24ac637b1e6b10dec31ec7d7b093b175ec25ec6d7b2e65135ec7e34757b084d155ec2964797932bd863e8250a457b0a7d0f164f2f616862cbd8fe18d2f62c1a24bd8bd18e2f6408228bd98ba82f72617b08fb105ec7bec7e7b0a2b179ec5cac6e7b0c2b139ec59ac767b33a5159ec2904667b0da1119ec59443d613d3d86268b4f615d2353d8674894f63f92393d865482332527b0801189ec304c427b0a331f1ec342c5c7b3ddd1b1ecf8144c7b0ae91d1ec33a4547b17c91bee4c8f61002223d84a98f0f616a62c3d9cee8d0f641ba243d8bf18e0f61426283d85f68c0f62f92203d84198ff7618262fdd86748df763d52170093eec28cc77bb0d0b15eecf77467bb3e0511eec32a419d1) (ReplayFast.packedGroup 6 0x3c5b84368b16e7b36345b8b418916e1ac6385b85be8a16e2efa305b9fdc8816e2e3e3f9b8b278be6e2dee379b8b8689e6e3e0a3b9b8bc68ae6e2f8a339b859d88e6e2e560d9a9ecdc31345b37094b1acdc5d2c4b3717e31ccdc584c53370e0b18cdc58cc74a1219b86268fa6e1a862e9b84198da6e2c66269b8bf18ea6e2c262a9b87058ca6e1196229b8ba58f26e119a2c9b92dc8d26e2f86249b855e87a0a7137164f144dcfcac2ded309b85098826e3d063f1b8565896e25e3708491b8dc79d44e37354b0b8f4ec6e16862b1b8fe18cc6e2e46231b9fb58f46e3fba2d1b8b3d8d46e3cf6251b86bd8e46e1456291b8b158c46e1a56211b8f358f86e14362e1b86ad8d86e15b6261b851d8e86e2e762a1b8bb58c86e1236221b85bd8f06e1bf62c1b84cd8d06e1a76241b8b0a8e06e3d6e281b862c8c06e41d6201b8be28ffae6fd62feb929582c7a6fd723eb13f5c5e3477d7160d15f5c810467d720b3068f48fae1b623deb84c68b7ae171235eb9b60897ae18c639eb90208a7ae3c5a31eb865e887ae16da3eeb98758bbae172a36eb867089bae3cfa3aeb85288abae3e1232eb84b088bae18223ceb8b498b3ae132634eb8bf1893ae142638eb84658a3ae16963a629875c79d43d1920eb91a582d0a7ed70d4317b5c25b46ed71eb713b5c316476d733cb15b5cf1ac66d71ef911b5c30147ad7088f16b5cc8f46ad7293d12b5c2f2472d738dd14b5c284c62d70ae910b5c59cc7cd70acb1735c58cc6cd725b91335c5f0c74d716131535c251464d7174b1135c358c2d053c6b90958b1ae7ac6346b9495891ae17ea386b8b068a1ae163e306b9295881ae1a3e3fab856e8beae2dee37ab8f3a89eae2e3e3bab9f958aeae2c9e33ab955588eae2f8a3dab854d8b6ae145635ab8f35896ae3ed639ab86f58a6ae2e3631ab8fbd886ae40823eab84018baae17a236ab8bc489aae3e723aab84f0879a255570e051955cc8f44557293d1e55cb10c59570a131a55c264c495716b31c55c59cc51570acb1855c96e441573fb90b414fcae19fa2f2b8f948dcae66ba272b86748ecae42622b2b85de8ccae1866232b8b928f4ae3f222d2b8bea8d4ae102616f29295cdb7472571e750b8f4a4ae2f1a312b9f718db0242570db11f15caa045c570de51b15c5cec4c571f3b1d15c22ec54570a2b1915c58ac4457092b1e15c2a6c5857163b1a15c5b6c48570a7b1c15c35ac50570b5b1815c5f144057178d1fe5c58545f97160d1be5c81044f970d891de5c321457970d950b6e4cf2e131a23cb8bff8f72e16ca2dcb9eb18d72e125a25cb92658e72e3df229cb86028c72e111e21cb991e8fb2e527a2ecb9c6e8db2e142626cb86998eb2e11662acb8b398cb2e171622cb85658f32e10ba2ccb92dc8d32e4f8a09449265c36c4719736c11465c27ec61970dfb1065c28ac7e97162b17a5c28ec6e97169b13a5c5f1476970b8915a5c79d4669733730f4648d2e10c63d4b85028b52e4b06178c9aa5cd784163d254b85dc8e52e2eea0b9e94a5c2d946297384b10a5c22e47c9721631725c7adc6c970bb91325c2e7c7497308b1525c2d246497173b1125c22ec78970a2b1625c24ac6897163b1225c35ac7b05384b9ac58a12e7b16304b85a489e2a409717231fc5c31745f171e2d1bc5c21b47a85278b97328ee2e12562b8b845d8ce2e7f46238b95318347a7b170dc516c5c5b144745358b84f68962e4da6398b8f5b8a62e18b2318b93058862e3f123e8b9c6e8ba2e12a6368b85a989a2e2fc63a8b85098aa2e1066328b868588a2e69163c8b852c8b22e7a7a16f69a45cec2c49173f0b1c45cc22c5117323d05cf4c22e123a208b8b0e878b27e17173b1785c28ac6e17163b1385cdf1410993b0b991e8ac2e173e330b848e88c2e2c3a3d0b8f168b42e2e76350b845d8942e1456390b84958a42e1536310b8b1d8842e1ad63e0b8be28b82e3f1a360b9cb1821324c172dd31d05c2e7c54170c591905c2d24441737831e05cc4cc58170d1f1a05ce9cc48170c8d1c05ca5cc50172f731805c28ac40171e6b1ff9c356c5fe70adb1bf9c81044fe716151df9c818c57e7084d19f9c78ec47e70b3b1ef9c58ac5be7172b1af9c5dac4be70dfb1cf9c366c53e736c118f9c5f1443e73d631f79c38145de7096d1b79c2db44de70b951d79c338455e7293d1979c284c45e709931e79c59cc59e70acb1a79c304449e725b91c79c258451e709451879c7c2441e709f91fb9c2944111d2f7385a18ddce2c76277384268edce2f462b738fee8cdce15ba23738b7b8f5ce527a2d7396218d5ce1426257385658e5ce4b7237d294b9c2d0c62e7086310b9c28147ce7084d1739c81046ce7163b1339c28ac3cd53a7384d88a9ce2ffe32738fc6889ce2c763c738f1d8b1ce167634738515891ce2c5638738b958a1ce3cd63073850d881ce1ab63fb3856d8bece2e7637b3848d89ece1bf63bb386cd8aece2c2a33b3945988ece3c5a3db384968b6ce2e4635b39a59896ce3df239b386028a6ce140a31b38447886ce40823eb3991e8bace527a36b385e489ace11123ab385098aace16e232b3845988ace17163cb38bb08b2ce10ba16189a59c5f14496720b31c59cbf146d8128b384b68c2ce16da09949059c36c47e6708891799c22146e670d891399c3564766717951599c25b466671e2d1199c36b47a671ead1699cdb046a670ad91299c2fd47267088f1499c9f8c163d3133852c884ce13ba3e338b7b8b8ce527a3633868f898ce14263a3385658a8ce4b7232339621888ce6fa63c338fc68b0ce2c7634338515890ce1756383386ad8a0ce15b630338b0a880ce2f2a3fd399608bf4e19c22fec9be9c350c4fa7170d1de9c5c7c57a7172319e9c2ed447a717c31ee9c2df42d052dd3848e8d74e2c3a25d38f168e74e2e7629d3845d8c74e145621d384958fb4e2c762ed386b58db4e52c63d829369c5b1475a71ec51569c2d1465a708c51169cce8c79a70e031669c7adc69a70c591269cd24c71a7086d1469c5db461a7096d1069c2db47ea72e9317a9cde0c6ea7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x271784148a05a762f0b43158bc7f84662f165d118bc218c7a2f0a05168bc30f46a2f167b128bc79ec722f0d7b148bc28ac622f162b108bc34ac7c2f1e6b170bc356c6c2f09ab130bc7d6c742f0d3b150bcaf9c642f1e15110bcf824782f0915160bc2b0411c134178f8685fc2482f08050bf84e05e6bea2bec940bc2aa42e013017841e8805e2cf63fe786bd8bf9e145637e7869589f9e3cd63be7869d8af9e1b6233e785a188f9e10c63de785028b79e2f1a35e7864685fc24bcf1775067f4e79e46ce29e79b738c79e55ce21e7854f8fb9e56ce2ee7846e8597a6dcf1f1f1373cad9c75cf08dd042f4ab9e61ce32e79e7388b9e5b8e16569e73c939c59cf3f671a73cb71c133d24e796e382f3a71cf0a991473c284c2d6530e784378839e63022b669fb3c36c45ecf25271bb3cb71c4ecf0c471db3c2d9c538d2b678f2a8cd9e4202083c91b3c7ffc7acf0c7f16b3c79fc6acf16c712b3c5f9c72cf09d714b3c2cbc62cf0aef10b3c2cfc7ccf0c9f1733c7ffc6ccf08771333c316474cf32a71533c25ec64cf092b1133c2bec78cf2aa71633c35fc68cf0bb91233c7a8470cf0a1d1433c313460cf0d431033c5ffc7f4f1fff17d3ca4f46f4f323d13d3cf66c774f0a1315d3ce374674f0d3311d3c22cc7b4f167316d3c2e2c6b4f0acb12d3c96e4734f094514d3c5c8c634f0c0510d3c5f0c7d4f1e8f1753c358c6d4f27c51353c220c754f0b2d042e4aa9e764e0b429953c7ffc714d22a784da82b7a794f0db11653c7ac4694f16b11253c34244e0938a7908c8a29e3ffe30a7841e8829e11ba0a5e9f93c2d0c5e4f165d1b93c218c3e2927278bda8ef1a764f0ba304a14ac9e16863327857d88c9e12563d2784bd8b49e3f460c3c9a93c2414128925278b888e49e3e2229278bb38c49e3caa212797328f89e125631c69713cb71c6c4f1f1f1313c2a7c744f099f1513c367c644f0c471113c2d9c6b8d3c2784008b09e6db634278f188909e2c62382784a08a09e11a2302786528809e2e023fc799e1879ca5f8f3e7915d14df1e1a5627c7869d87e32778f0ab91ae04af1e2fa217f099e3c5944148123c78fda82b7a7b8f0a4716e3c795470d135c78b2b8971e179e39c784378a71e6b0e23a298e3c31ac156121c7840482dc27d8f0a2b0ff54bb1e1afa17c29b63c37ec18c526c78bfc82dc2758f20c71563c7ad4658f358714a548b1e1a8217009e63c2004598f0c4d1a63c20a4498f0c291c63c5c04518f1ea904664c31e43460c4c9063c9e1c7e8f0b9f17a3cce1c6e8f1ef913a3c2314768f0cc515a3c2b14668f37ed11a3cd61c7a8f294b16a3cf36c6a8f0d1f12a3cd91c728f083d14a3ca4f4628f0a1310a3c59cc7c8f0acb1723cf11c574536478b3d8991e1af63a4785158a91e1a5632478f358891e1a7620ea9e23c350c588f0add1a23c5bdc488f170519ac4e11e195a08cc9423c2004608f0c4d1023c32a47f0f08a917c3c23346f0f0a290b8049e1e1a3e3b878b2a8ae1e2eea294a99c3c380c470f33451ec3cc61c5b0f25871ac3c59541a3d258794a58e61e457629879e838347a630f09b110c3c350c7d0f0a591743ce41c6d0f16f71343c2ec4750f17f91543c5d84650f323d1143ca4f4790f2c431643c284c690f09931243c22cc710f16b31443c59cc610f0acb1043cd2847e0f25b91783c5a0c6e0f1e831383cfee4760f17051583c3464660f17c31183c2a8c14313d0786c68b41e131a35078b868941e540e171e9c83c26c4520f0a591883c5bdc420f2c431f03cc8f45c0f293d1b03c2dc44c0f0a131d03c2c1469552a0786a18c81e2e462207921d8f01e400e2c07852c8d01e2dee240796218e01e527a280785098c01e159623fa9003c876c7bf53ffb86a18bfee10a637fb8f2989fee2fc63bfb84898afee119633fb8fa588fee4b7223d29efdc79d45bf7243b1afdc5c7c4bf70b1f1cfdce4ec53f726d118fdc347c43f70c8d1f7dc81045df72afb1b7dc28ac4df7167b1d7dccdcc10792afb86158cbee143622fb86ad8f3ee15b62cfb8b9d8d3ee2c2a24fb92bd8e3ee187a28fb8f3d8c3ee12f620fb86bd8fdee2c562f7b84958ddee1a56277b848d8edee16f62b7b86fd8cdee18d6237b84cd8f5ee2f8a2d7b87028d5ee53762e7a92bdc317472f71e2d14bdca4f462f7086d10bdc284c7cf73d9b12b94b9ee1002367b8631899ee197a3a7b975d8a9ee3c5a327b8f3e889ee14a23c7b9ddd8b1ee3e0a347b8b7b891ee7f76387b85208a1ee2c82307b8b80881ee115221309fddc25945f771fd11bddc2e544f770c2104584eeee2c9e2bbb86ac8ceee19fa23bb866c8f6ee15062dbb86e48d6ee2e9625bb85748e6ee2c26163294ddc237463771e2d10ddc31747d770c63175dc59f46d77088f135dca4f4757709f9155dc284c65770acb1fad48aee16863cbb85a48b2ee3cea34bb921d892ee2e3e38bb858f8a2ee43b630bb9d1d882ee72763f3b8bc68bcee17ea373b8b0689cee2f463b3b90208acee187a333b86bd88cee1a563d3b84cd8b4ee2f8a353b8442894ee190a389a9c9dc79ac52770d6b189dc28ac4277092b1f1dc59ec5c7708bb1a1d4d8ee2cca263b846e826527477163b151dc34ec64770a2b111dc34ac7877173b161dc35ec6877204b061e490ee189a383b8f3a8a0ee14f2303b843c880ee2e3e3fdb858f8bf6e111e37db8b2789f6e19fa3bdb85de8af6e150633db84a588f6e2e963ddb8bf18b76e2c2635db87058976e2c6639db86748a76e15d231db8b548b24a43b70b491f6dcf36c72952edb8fe4823326db73f21136dc5d442c613adb84298ab6e48861652996dc584c45b7163306744f36e1c062cdb978d8d36e71b630da926dc5ab47ac538db85a18a36e3f463b1a986dc216441b7335b0f5b4fd6e4b722f5b84a28dd6e6fa6275b8b398ed6e14260b4a95adc96e42d05335b86a188d6e16863d5b8b918b56e7636355b8b568956e2f46395b991e8a56e527a315b85098856e13263e5b8b598b96e2ce6365b85658996e4b723a5b8be18a96e16ca325b9eb18896e1a3e) (ReplayFast.packedGroup 6 0x178d1af7cec5c4bdf0c631cf7c32f453df09a518f7c9d3c43df1f151f77c78545ddf16951b77c2a544ddf08e11d77c323455df09991977c242445df09971e77c83bc59df08b91a77c210c49df0d371c77c287451df27dd1877cb10c613520ef8be28fdbe19b22f6f85428ddbe1b2e276f84ec8edbe3d722b6f85e48cdbe13f2236f92028f5be618e2d6f9e9e8d5be1066256f86198e5be2fc6296f84098c5be3d66216f8bd98bfe27cdf1e2d1737c2d246cdf178d1337c36c474df3caf1537cec5c64df0c631137c5eb478df167d1637c21f468df274f1237c7c5470df3d8f1437c256460df1e151037c5a547f5f0a9517d7c32346f5f170d13d7c5fc4775f080315d7c2424675f1f6111d7c7ba47b5f0a4116d7cdabc6b5f17c512d7c86bc735f08b114d7c5884635f17391757486be16423eaf8fe88babe13320a849b57c2d144d5f1f311d57c2cc4555f08791957c3664455f16690f904f2be1b622caf8ff08d2be2e2224af8f888e2be110228af8f408c2be2ee220af85d08fcbe11622f2f84628dcbe18c6272f8bd68b102765f2b6906d84acbe3eba332f86fe88cbe107a3d2f94c18790a5a5f25b906414d4be62ae252f94978e4be3d420aa69497ccf3c545d312f90678e1a2425f1fb506a34f8be14562e2f84958d8be3cd6262f92c78df92745f090505434a8be169238689917cb4e4445f25b91e17cd384585f1e831a17c3134485f0d431c17c5af4505f09bd1be74c0be189a202f86a18ff3e406e2fcf8f5e8df3e5d8e08cc93e7c2d24779f1e79147a4af3e177a3a6299e7c7ad4479f32cf1ee7c22e45b9f22cf1ae7c7a844b9f17b71ce7c79dc539f080118e7c2a84439f0ca11f67c5c045d9f1e791b67c79d44d9f0d771d67c2edc559f28cf06db4cb3e699e22cf8f50822da799f0a2b1667c79ac4b1d34cf98678933e10b23f4e9c67c8ce42cf528cf969c89b42619f1ea10bdb4833e631e258e9fa7cad3c5e9f16251ba7c24944e9f165d1da7c303465312b4f84008cd3e1a86234f8b508f53e3d422d4f85508d53e1942254f8b808e53e17c6294f86098c53e2fc6214f85098f93e12962e4f85a98d93e1596264f9c6e8e93e3cee2a4f86838c93e1692224f8f3a8f13e2eea2c4f9c0b8d13e176e244f86bb8e13e4b72284f9d8b8c13e2e46204f8b2e8fe3e181a2f8f8be18de3e187a278f85be8ee3e3cf62b8f8f818ce3e2c56238f865e8db1a7b1f091516c7c5e346b1f08950f0a4963e1b62398f8f248a63e1a9217f098c7ce1643cd5218f9c2c85cea7d1f086b1747c31ac6d1f0a2b1347c24ac751f173b1547c25ec61ed328f9e4788a3e5b8e1e569e47c36c4591f25271a47cf71c491f290f1c47cf43c511f370f1847cec3c411f1e551f87c7c7c5e1f099f1e074dc3e147a270f86df8d83a761f350f1587c7c7c661f169f1187c267c47453d0f84778b43e143e360e9a87cb7dc4a1f08bf1c87c23fc541d290f8f678c43e179e210f84578f83e135e2e0f8f2a8b7da6c1f2a0f1307cb71c18dd3a0f84958f372541f340f1e074c83e1426220f9f8d85a0a781f169f1607c367c538d340f8f2a8903e5c4e380f86d88a03e4f4a300f8b3d8803e1af63ff785158bfde1a5637f78f3589fde1a763bf784268afde3f1a33f78b8488fde2fe23df786468797a5bef21011afbce20461ed25f786d88e7de168629f78fff8c7de3dea21f784fa8fbde3dae2ef786778dbde2e7e26f7855f8ebde2f7e2af7844f8cbde3caa22f78bc68f3de2c762cf7869d8d3de145624f786958e3de2e7628f786bd8c3de3c5a20f7852e830f27eef0db117bbc2d0c6eef1fff13bbc373476ef0bcd15bbc5f3466ef1fcd11bbc21b47aef0ccd16bbca9dc6aef1ef512bbc27d472ef173f14bbc227c62ef1e5510bbc5e347cef0d3b173bc34ac6cef0d7b133bc20f474ef08dd062f4a9de3ffe32779cf3889de57ae3c77863f8b1de3cfe34778b63891de3d8e38778bf38a1de3fce307784eb881de165e3fb785778bede167e37b7864f89ede10b23bb793eb8aede168633b78fff88ede2cba3db785d18b6de180a35b78502896de3d1e39b784008a6de136231b786d8886de189a3eb78fff8bade14be36b7846e89ade14aa3ab78bee8aade564e32b78b3d88ade14563cb78f358b2de3fd634b78bf8892de111238b7843b8a2de3d7230b785e4882de70ce3f3786bf8bcde12ea3737852189cde187e3b37856f8acde15da33378bfe88cde7a823d3786a78b4de3fee35378f94894de3ed2393784198a4de186631378519884de2fc63e3784098b8de1426363785f1898de3e263a3784a98a8de1c1632378589888de7a9a3c379c6e8b0de16e234378466890de4b2238378bc88a0de164a303785a085c02406f27f91febc96e45faf0dbd1bebc26e43d0527d78fff8ef5e3d42087695ebc36c467af25d711ebc29847baf1e6116ebc291c6baf1e551f044975e1b6239d785a18a75e3fc231d796ab8875e2ece3ed784408bb5e2ee236d78f2a89b5e2cba3ad784318ab5e187a32d78f3d88b5e2c563cd784d58b35e2f3634d78fad8935e11c238d78f8a8a35e16ea09a4986bc28ac2e3520d784688b0027eaf080117abc382c6eaf170b13abc5f8c76af091315abc214c66af1e1311abc58c47aaf08d10b804b55e52ae3557868f8955e11ba39578b2a8c05a52af1e551d8b4c55e3d420ab690abc5dd42f5d3e57845682ba25caf1775044b4d95e2eea0936932bc5dd41a7d3a5784008a95e189a32579c6e8895e12a63c5785a98b15e2fc6345785098915e1066385786b98a15e1a16305799cb8815e119a3f9798638be5e7e223797867489e5e15d23b978fe08ae5e195a1ee499cbc5dd41bfd23978bba85d7a7b2f085316cbceb6c6b2f17e312cbc382c618d39978489823ca532f1e4518cbce374432f16831f4bc254c5d2f17e304a54da5e2de6269784098314a752f1631154bc78c4652f1751114bc5a4416e13c97845485c02592f08531a4bc794c492f17e31c4bc244c512f0e0b184bc232c412f1f4b1f8bcf81456b52f1785748dc5e19d2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66c1862691b0614927ac1a7c096b06137a6ac185de92b06a88272c1846694b067c0a62c1bc6090b062d527cc186749730610666cc18b19933062fc674c18b09953064b4264c18b29913063d221e30bc60c2004b18376413460c5f8c918317933860c27cca18379413060ded0481830ce93fa0c2ba4be831ea937a0cb0049e8309d13ba0c7a44ae830d4133a0c58c48e83369704ea5ed0610025b418b199ad063c664b418b099cd06122653418b2998d0611e643418b189f5063c625d4184e89b5062daa4d418be087b92ea8308bb2aa0ce204ca83092b22a0c35ac4b1d79418626965063efa6941859a9250611a27141849a94506580261418b36905063d227e418674979063c626e418b19939062c261652bb20c2004ac830c4d3320c214c8c8308333d20c58c4b4831e313520c33a494831e913920c29b4a483166d3120c7aa4848317013e20c7f8cb88308133620c7e4c98830df33a20c24d413a154418400991061c1644418b859e1062fc6584184899a10610a6484184199c1063c2650418b18981063c6240418f489fe062e025f8185e09be0643da0ce8a7c0c2874ef035e812bc0c253ccf036b8123c0c23f4f70316a92dc0c94fc5cfd6b8197bf92e065cfe7381b6c094e062fc66381842990e0610667d818b189760617b20ce8b6c0c31349b030be33ac0c382cab0308cd32c0cc3fc8b030c333cc0c58ccb303081334c0c584c930316f338c0c594ca3030dd530c0c58c483031e913f40c7d4458015e8184ec9ba06e9024e81bc009da0615d25681841999a06186646818b199ea062fc65a8184099aa062c264a818b259ca062de652818b2998a062e96428186ea9f2062c625c81973f9b2063d224c81906b827f2e9030c4d2a40c21b4c90360812240c5f8cf10309f32c40d3c04d1031f7d2440c24d4e1032e7f2840c59b44a7d608186269020610667f0184a597c0619d26f0185368b9fa9e0308013b80c3134ae0317933380c32cc8e0342013d80cb9fcb6031e833580c29b496030c6d3980c3614a6030ce93180c30cc86030a333e80c58ccba0308133680c284c9a0316133a80c5bccaa0309933280c594c8a031ed53c80c58c4b2030d253480c2744920309c13880c2d94a2030c113080c5a648203085f3f00c2584bc030bf73700c2b749c030a593b00d8804ac033d633300c5ab48c031fdd3d00c79ecb403162b3500c7d6c94030dfb3900c3034a4033f271b605880667be2a2ea100c5d2cf8031f4b2e00c584cd80309132600c58cce8031e532a00c33a4c80316312200c7aa413a178018626960064bfe68019dff92006119a70018656940063daa60018579900062de63fff8bf18bffe102637ff8b2589ffe1a9635fe9dffc382c57ff090b19ffc5f8c47ff08131effc252c5bff1e4b1affc27f45cfd25ff86268e7fe4dfe29ff84668c7fe1c1621ff9fab8fbfe2fc62eff8f488dbfe10a61e30937fc313475ff0cad157fc28a465ff1ed5117fc2bcc79ff16f3167fc5f8c69ff0813127fcb00471ff0c53147fc23442c6130ff9cbf8200241ff0c4d1fbfc34b47cad2f7f84008ddfe189a277f84a58edfe2e962b7f8bf18cdfe2c26237f85f18f5fe1c162d7f8b198d5fe119a257f9f028e5fe19d2297f85748c5fe1552378690bfc2ef47cff3a7f173fc320c6cff0a83133fc98147c093a7f86268a9fe1296327f8ba5889fe2fc63c7f8b098b1fe1c16347f8b19891fe119a387f9f028d97a50ff0853183fc794c40ff2c971fdfc5f8c5f7f09131bdfc382c4f7f08cb1ddfc7d2c577f3e0519dfc96e4585d23bf8b498f6fe13262dbf8bf18d6fe142625bf84658e6fe16962d2e94dfc96e4637f17e30465486fe177221569f5fcb0bc2d052ebf84aa82cd26d7f0ce9135fc2ba4757f08a9155fc5f242e0132bf842488afe188a3cbf8f3a8b2fe16de34bf9708825ba497f3e9905b84e2fe482228bf867e8c2fe1b522990905fc254c7e7f0b53179fc5d4c6e7f17e3139fc284c767f0913159fc252c667f0d0b119fc7b2c7a7f27f91d314b4fe704a0b709a9fcf5341821253f996d85d2a727f2d61149e4a4fe1076313f9b47830ea427f173b1f1fc871410792e3f86d88d8fe2cc2263f8f308e8fe2d022a3f8f238c8fe1aca0b94911fc7aa4787f22c70f724b0fe10a6343f8b29890fe2fc6383f8b098a0fe17c6303f8705880fe2c663fdf98638bf7e15d237df9423833a24fbf17e31defc5b847d252bdf986382ba267bf0b4311efc7f0c7bbf165d16efc30346bbf3b2f12efc30f473bf167b14efc79ec63bf097b10efc35ec7dbf0a2b176fc58ac6dbf092b136fc34ac75bf0c2b156fc7cac65bf1e6b116fc37ac79bf17eb166fc7fac69bf0a1b126fc5c6c71bf0c9b146fc356c61bf173b106fc36ec7ebf1f7b17afc26ac6ebf176b13afc7bac76bf091b15afc5e6c66bf1f5b11afc2dec7abf0dfb16afc32ac6abf0c6b12afc266c72bf0d3b14afcbd3c62bf309f10afc7f347cbf0ccd172fc2d244cbd365f861482ba24cbf178d1d2fcb17c54bf08c5192fc318c44bf08431e2fc29e43cf92c5f86d88d17e60be245f84408e17e2ee2285f8ff08866260bf0db1102fcec5c7f3f0c6317cfc5f146f3f0b8913cfc5fc4773f399f15cfc2904673f09a511cfc9d3c7b3f1e1516cfc2a546b3f219f12cfc360c4d3d399f8fb08a67e3e2a319f8b6087c22433f09651f4fc7bb45d3f0c691b4fc29a41509269f8f3e8ea7e14a22a9f8f848ca7e3ec2229f85948f27e14822c9f866c8d27e12ca249f86ac8e27e1472289f861c87bb2613f0801104fc31347e3f2a1f178fc20946e3f0c25138fc259c763f0a57158fc963c663f1e2d118fcec5c7a3f0c63168fc59f46a3f087d128fc5c3c723f1e1f148fc26e4623f0859108fc2adc7c3f0bc9170fc28746c3f0ae9130fc7b94743f39970f194a87e683e321f86338887e3f2e3c1f92c78b07e6cde1e2c9a0fc36c4483f1fe11c0fcf9bc503f0ac9180fc5b24403f1ec91ff7c27245fdf08a71bf7c5b5c4fdf1e371df7c320457df09cd19f7c5a5c47df258f1ef7c31645bdf) (ReplayFast.packedGroup 6 0xc8d3068c265481a317953fa8c27841ac95f5186d89bd461a8a4f51aba89dd46f6a217f0aba8c36c4cea30b8923a8dad443cbd7b51850696d46733e2540b5a8c36c496a32e4139a8c5e54a6a30d890bf858d461b62435185069f54616121714aea8c36c4daa30b4326a8d1944eaa308f92aa8c33e4caa3085722a8c373cd2a17951854d9654669ee099ab4a8c2d2492a317c538a8c2a6ca2a3099b30a8c28ac82a30d2b3f28c5cecbca30d7b3728c30f49ca3083d3b28c2974aca31e2d3328c2374105d465186d89e94616865a51ac489a9463dea4a5184fa9c9463dae5251867798946d0a2425185c69f1462c765c51869d9b14614564c5186959d1462e76545186bd99146187a4451841e9e14614ba58519d3b878b2d0a30db12428c2d0ce0a31eb52828ccf7cc0a31ef52028c27d4ff230df52fc8c2bc4df230b4927c8c97dcef23178d2bc8c58eccf230a2b23c8c317cf7230bab2dc8c2b6cd723799125c8c2374658173918b8094e461aa20b70b1c8c28748723323d3ec8ca4f4bb230a1336c8c264c9b2308b33ac8c5accab23167332c8c2b2c8b2325b92d485e64615ba5991841e9a6462cf6499186bd9c646145651918695986462fd641918ff59fa4615b65e91869d9ba463dd24e91a2489da46132a56918bc699a46698246918fa29ea462dda1e98ad48c26c4d5230d432548cb10ce52316832948c7a0cc5233fb92148c5a14f9230b052e48c5c14d9230b712648cd284e92317c32a48c5d84c9230d1911835124615ba789186f085e52b12362013448c7ad4545d489185a19c2461a4650918591982464f4a409192c79fc464ce6167aaf88c2974de230aa5194c53c461b6277118b3d95c461af66711851591c461a567b118f3596c4613366b11869d92c463f1a7311842694c46141a63118bf890c4617127d11924785f12ba230dc510675b446180a4d1186068a6c2ea23165d137255446538a651185209144613427911853296446142a69118552878b292230b61060c5c446545e511185ba98802c2230c4d2088dc844fc2377612f08c96e4dc231f632708c232cec230acb2b08c866ccc2317e32308c284cf4230ae92d08c2bccd4230d0b2508ce11c3da97211840094846189a621186a190846137a7c118b5e97046119a6c118705930461a1674118b85950462fc66411850991046122678118b49960461066681185399204615e6701184a59404616a660118565900463c267fe1867497f8615d26fe19c6e93f864b7277e18be195f86b54267e18b4191f861ac67be186e096f86128a6be18bf48304297c3080139f0c26c4a7c30c4d31f0c350c87c317ff3ef0c7ffcbbc308f536f0c33d49bc30af53af0c5bd4abc31f4732f0c331c8bc30be73cf0c5b5cb3c30d2f34f0c23bc93c30b3f38f0c7cfca3c308bf30f0c5afc83c309bf3f70c36fcbdc31fb13770c29c49dc30cc33b70c7c7cadc30de33370c79548dc366c13d70c2d24b5c321ed3570d4c8495c36d613970d4a84a5c31e453170ddd8485c309bd3e70c2334b9c30e0b3670c242c99c3170b3a70c5f8ca9c308133270c244c89c308333c70c2bccb1c3094b3470c37cc91c31e4b3870c784ca1c30ce93070c2ba481c316833fb0d6a84bec309fd37b0c2f049ec31fc1069a5dd86189a57618f4199d861296476186a59ed862e965b618bf19ad8610264b618b099cd861c1653618b7998d862c66436184669f5863daa5d61865682ba2dac30c4d26b0d4c84eac352a12ab0c253ccac3087922b0d8984f2c308332cb0c30ccd2c3163324b0c5f8ce2c3081328b0c584cc2c31eb320b0c382cfcc30b932f30c5eccdcc316f32730c5d2cecc31e592b30c2334ccc309bd2330c7b54f4c30dd52d30c7a0cd4c30cad2530c2294e4c308512930c7e142eb16261840090986189a7c6186749718615d26c61bbd0931862fc6746185f19518617a6646184f9911861c1678618b2596186119a6861942392186137a706186569418610d260618f6a9018617827fa18fe097e862de66fa1869a93e86102627febbd0c2004af43169333d0c364c8f430af33dd0d4e84b7431ed535d0c375497430d4139d0c2f2410a153a1840098e86189a43a184de9f686177a5da184669b68612164da18b859d686102655a18489996861be645a18f099e686b54259a18f609a686180249a185e09c6863f8251a186e09868610a241a1869a9fa8614225ea18fef9ba866c024ea1842f9da86186256a19bf299a862e1a46a184959ea8618d63f60ad50c2004d54348a12550c5c04e5431e4104ea54a86100262a1a79090a8619d27ca185749728615526ca1a050932862fc674a186c99528615e664a1a450912863daa78a184ea96286177a68a18f2082142914308013850c3134a1430d413050c32b4427140a186269fc8617c65f2187059bc8661fe08cca790c3134ee4308332b90c30ccce4317e32390c204cf6430e0b2d90c5bccd64308cd2590c26f4e6430b250f6a54c8610da6321bc9090c862c667d218b09974862e966d21b2909348611fa7521ace095486177a2e7eb290c253c8a43087928105e4861002592186269a48619d2492185749c486195251218536984862cda41218f549f88617ee5e21852c9b886a8424e218bf19d8861ae65621b110998863cea46218fef9e8863dca5a21849a9a8861a824a2186f99c8862e025221840987f8ac44321012110ce204f8432a2f2e10c78b4d84316ad2610c7f74e8430add042f55086100264219600910863c82782186a09608613aa68218b79920861026702185b987b92a04308013010c20cc80430c333fe0c5f8cbf83081337e0c5e4c9f8309f33be0c5bccaf834bc133e0c7f7c8f831f7d3de0c2cd4b783093535e0c5f043da14bc18f3a9cf06186253c19bf298f06125643c18f159f70618d65dc185589b7062d624dc186489d7063e8255c184ea99706148245c18f609e7062e4a2c00ace0c23f4d38316a924e0c33a4e383083328e0c58ccc38317e320e0c584cfd831eb32f60c21ccdd83174b2760c5964ed8316832b60c36142fb1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8132aa4c284cca930be322a4c7c4cf29317b32ca4c264cd2933d4d24a4c2364e2930c1128a4c5e445be1614984a99052616a67e498bf19792614266e498419939261a16764998638f4f2ac9363913324ce77471b9464985719e926ebe27488ad24c78acd4931e5b1f315292619fa217eb924c7ffca49374893124d2a24849360493e24c35fcb8930a1d3624d41249893083d3a24c59eca8930d7b3224c28ac88930d2b3c24c79acb093099b3424c597490931fff3824c8f1cd21150498fff8829ac0931e792024c7ffcff132b2f2fc4c5974df130c3d27c4c59ecef131e7b2bc4c25eccf130d7b23c4c28acf713162b2dc4c24acd7130d2b25c4c30ace7131e6b29c4c326cc7130adb21c4c28ecfb13176b2ec4c7d6cdb130afb26c4c9994eb13099b2ac4c790ccb130ced22c4c2ff4f31317fd2cc4c297cd3135df124c4c36c4e31317c528c4dda24c31317f120c4c5a34fd130a852f44dfac4dd131f952744c378414817689b7e8836c2ad130db13344cf5048d1309993d44c5fc4b5130de13544dfac414814a898fff9ca261172528985dc98a263d72428986bf9f2263d1e5c89995e9b2262cba4c89a2e882beae9130b432a44c7ffcc9131eb52244c7f0cf113165d2c44c30f4d113167b2444c79ece113097b2844c35ecc1130a2b2044c58acfe13092b2f84c34acde130c2b2784c79acee130c9b2b84c2b6cce130dbb2384c5dacf6131f5b2d84c37ecd6130afb2584c266ce61365092984c22e4c6130bb92184c32e4fa131eb92e84c35fcda130d4f2684c7a3cea1317fd2a84c31f4148565098fff91426b412790986bf96426143a69098fff92426bbe27109a3049442610f26109853c904261a9e7e098f47978265efe6e09ab04938264336760985e482ba2ac131f633304c5df42d0546098be29e8261c0a72f0ad04c36c4d4131fff2504c79e4e4130a5f2904c2374c4135df12104c5f14f8136bf12e04c2224d8130c852604c2214e8130b892a04c3624c8131ff72204c353cf0131f952c04c7ca4d0130ced2404c2594e0130a432804c2904c0130c7d2004c5904ffe31e8f2ff8c2f24dfe31f6927f8c20ccefe347f12bf8c5f8ccfe309531c6e51fc610027bf1841996fc64fbe3d60b5f8c36c497e317f139f8c7834a7e37eb131f8c318c87e30a413ef8c360c433d5df186d89b7c612924df18b2485fc2ebe31ef92af8c2314cbe30ac51fbb517c6618e0ce8bcf8c214cb3e3165334f8c5f8c93e3161338f8c382ca3e3163330f8cc31c814141f18f508241afde31ea1063b57bc6119a6ef198638a9429de31e9b3b78c266cade3092b3378c34ac8de30d7b3d78c20f4b5e331553578c2374472d4af1858982d02e5e30c3d2978c59ecc5e31e7b2178c28acf9e3162b2e78c30acd9e31e6b2678c5face9e31feb2a78c5dacc9e3179b2278c7d6cf1e30b652c78c2164d1e31fff2478c21dce1e30db12878c2ee4c1e30a1d2078de5c4fee317f12fb8c7fc4dee309b127b8c7ffceee31e0d2bb8dfac4cee30a4123b8c7b04f6e33f112db8c284cd6e3099325b8c2d4ce6e338dd29b8c2dc4c6e3342121b8c2584fae30c112eb8c7ba4dae30ce126b8c7b84eae30a5f2ab8c7fdccae308dd22b8c31a41331797184d8965c61a8669718fff925c6111271718442945c6190a617186a7905c63fee7e718f94979c62e466e7191b0939c6106676718519959c62fc666718509919c612a67a718465969c62ce66a719c6e929c616e2727192dc949c62f86627184a2909c62efa7c7186fc8cd72b8e33e8f3638ca4fc98e3165d3a38c30f4a8e3167b3238c79ec88e30a2b3c38c58acb0e30c2b3438c79ac90e317eb3838c7faca0e309db3038c2f6c80e3173b3fd8c7decbf63176b37d8c7d6c9f630dfb3bd8c78b4af63085933d8c2d948f630db13dd8c2d0cb7631fff35d8dacc497635b3139d8d5cc4a7631fc331d8c21dc87630bb93ed8c2874bb635eb136d8c29049b637eb13ad8c5fc4ab63088532d8c32148b630d4f3cd8c7fdcb3631f2934d8dc2c49363236138d8c7d8ca363177d30d8c58cc836336510b415fac63c1a399eaf58c36c4dd631fff2758c7994ed6364b12b58c5fc4cd631e0d2358c318cf5630cbd2d58c5eb4d56320bf2558c7c54e56338dd2958c2424c5631ee92158c20c4f96363912e58c22c4d9631ff72658c3084e96316212a58c2b74133164b186d8912c6110a78b185c4962c63d1268b18601922c616aa16b4b858c2874a1631f293058c8d84816308333f98c58ccbe63219b3798c5f8c9e6316133b98c23f4ffa157318fff88f1ace631eb12398c2ac4f6630a21052056cc63ffe0a5eb598c7ffc96630c3f3998c2ed4a6631fff3198c297c86631fff3e98c30f4ba63167b3698c79ec9a630a2b3a98c58acaa630c2b3298c79ac8a630adb3c98c28ecb263173b3498c5dac92631f5b3898c37eca2631e2d3098df8c482630bb9043b5f8c61b625e318fff9b8c6efa24e31843b9d8c6143a5631ba18998c62fe2463186d89e8c616865a318fe19a8c63c1a4a318b469c8c6733e52318631988c6148242318bd69f0c675825c318fba9b0c63e2a4c31848487ac2e8631fff2a18c2214c8630c852218c353cf0631ff72c18c33f4d0631f292418c8d84e06308332818c58ccc06317e32018c584cffa308cb2fe8c5d2c56b56fd185c493f461b121f94bbe8c36c4afa31fff33e8c2b748fa31ff73de8df744b7a317f135e8c783497a30c6339e8c32f4a7a320bf31e8ce37487a36391043b5f7463ffe5dd184429b7461a9e4dd1867e9d74610ee55d1850e99746532e6390a2e8c8b74187979d185b296242b3a30db134e8c2d0c93a30b6538e8d7544a3a3082d30e8c267483a30d9d3f68c2e74bda30d233768c2c8c9da309ef3b68c2b34ada30dcd3368c9e948da348913d68c59ecb5a31e7b3568c35ec95a30a2b3968c58aca5a30d2b3168c79ac85a3085b3e68c2b6cb9a3176b3668c5e6c99a31f5b3a68c266ca9a30d3b3268d7d4489a317c53c68cca3cb1a363513468c79d491a317f13868c797ca1a3) (ReplayFast.packedGroup 6 0x5859232cc7fdcf4b30a592d2cc20f4d4b3167b252cc79ece4b30a2b292cc58acc4b30c2b212cc79acf8b317eb2e2cc7facd8b3176b262cc7d6ce8b31ee92a2cc5974c8b31e99222cc3514f0b31f452b44561661002685984d892166dad270599572941662e0260598bfc9016616c224bebfccc3134bf33083337ccc30cc9f330a333bccc5f8caf33081333ccc284c8f330be33dccc254cb7330cb335ccc382c9733178b39ccc2c4ca733099331ccc59cc873338dd3eccc2334bb33092d36ccc78b49b33173b3accc28acab33167b32ccde6644281459985b099ba2f33308012cccc26c4d3331fff24ccc2964e3335b690ffb5466617220adeb0ccc313483331fff3f4cc380cbd330a1d374cca4f49d3356493b4ccf66cad330a13334cc7fdc8d330acb3d4cc2964b53325b9354cc7a0c95334619394cc2ba4a5330833314cc5f8c85330e0b3e4cc2334b933092d364cc78b499333d63109f5d2661002549984d899266189a449986a19e2663ffe589984369a266199a4899aff49c26613da50998b0e982661afe4099a40c9fc6671ba5f19949e9bc667b364f19ab249dc66142657198f6999c661a66471984599ec662ce65b1985659ac662dd24b1992dc9cc662d0653198f4198c668c32431985749f46610665d198f199b46643364d198bf19d4661226551984b1994661ac6451985f19e4661c16591984799a466128a491984669c4662ff251198596984663e5a411985b89f86618325e19a4889b8663dca4e1984f29d866102256198b80998662f820a88a30cc2004f4330c4d2d0cc7f24d43317c9250cc2334e4330e0b290cc5c2cc43317e3210cc244cf83308332e0cc79ccd8330d73260cc784ce8330ce92a0cc5c04c8331fc1220cc7b94f0330ca52c0cc2354d0330ad5308852066189a701985a99406641ba6019905f9006614267fe984568bb72bfd3504937f4c7ffc9fd34c693bf4d6fa4afd338dd33f4d85248fd31ff73df4c2964aed15be984009afa6189a4be98fff9cfa6acd253e9abb498fa6178a43e98b629f7a614b25de98ffb9b7a6c2924de9ab249d7a61afe55e9a374997a63f9245e98be49e7a6119a59e987059a7a6121649e986859c7a62e1651e98bf1987a6102641e985099fba612265ee98b499bba614e64ee985599dba63f1656e98f0999ba6dad21700a374c7ffcf5d364e92d74c2ba4d5d31f692574cab94e5d317292974c7ca4c5d309f92174c353cf9d31e8f2e74c5ff4d9d332bd2674c7bb4e9d308fb2a74c28ac1b7564e98626913a6106678e98619963a6146668e98bf1923a6102670e98509943a617c660e98659903a61c167f698bc597da616266f6984c993da62ce67769b3b482332aed30ae3395459da61002476984d89eda63ffe5b69b6b49ada62e024b6985b09cda63e4a536985a098da618224369856f9f5a63dc25d6985c882dc2dad30d4326b4c5ffcead308a92ab4c9644cad316e122b4c2c14f2d30c112cb4c5a64d2d3089924b4c2fa4e2d30b5d28b4c598c128961698400905a63dca7e698f92979a62e026e698454939a64b2276698b708f7c2acd31fff3334c36948cd30ced3d34dcea4b4d30d7f3534c7b8c94d36c693934c5b14a4d31e433134c2bec84d3092b3e34c25ecb8d3165d05ee5b1a6ebe26048a634dd8a4e8d30da53fd4551a6189a646984a9911a616a678698bf1961a6142668698419921a61ae670698685941a6119a60699863901a6572e0ae8bfd4c3134bf531fff37d4dcea49f530d7f3bd4d1aa4af5338dd33d4c254c8f530b533dd4c5f8cb7530a1335d4c20cc97530d0b2f785cea6189a53a986a198ea63ffe43a9850e9f6a6527a5da99ecd9b6a614be4da985099d6a62cca55a98565996a6187e45a992dc9e6a62d0659a98f419a6a616fa49a990cd9c6a62f8651a98574986a641fe41a98b5e9faa62f925ea984669baa61c164ea98bf19daa63ce656a986b999aa6194a1ee4a354c7ffcf5531ee32d54d4aa4d5531ff72554c2964e55375f1392454aa6189a62a98fff90aa67b2e7ca9b0a4972a615be6ca9a114932a614be74a98b32952a6187e64a9bf94912a6106678a98f19962a62fc668a98489922a61c1670a98479942a6119a60a99863902a6164a1ee4bf94d3f24be5308a93794d44a49e530ae93b94cc31cae532ae53394c382c8e53090b3d94c342cb6530b0b3594c5c2c965309f93994c5f8ca65308133194c284c865316133e94c244cba5316933694c364c9a531f533a94c5cccaa530a733294c2bcc8a531ff33c94c2accb2530df33494c2b2c92530cf33894c784c529951298400984a62f92412986b49f8a691425e298b809b8a63dca4e2994e182f8aec531fff2b14d1924cc530bc52314c3314f45316c52d14c2964d4531ff72514d5924e4530d7f2914d8524c45338dd26e4508a63c627c298b18970a610026c2984d8930a6189a74298f48950a62d22642990e1910a616e278298466960a6618e682986a8920a63f9270299de182ba2a05317e33014c284c80531ee13fe4c2f8cbf931f1337e4c264c6a7d4fc986749df263ed257c9986399f26121647c986859ef262e165bc984099af2614264bc984899cf26112653c98f0988532c79336390b8050f2618667dc9a3f89772610266dc98be49fd229b9309b13ae4c36c4ab930b4332e4c7ffc8b931fc33ce4c5974b3930bdd34e4c59ec93931e7b38e4c25eca3930a2b30e4c58ac8393092b3f64c79acbd930a1b3764c36ec9d931f7b3b64c246cad930dfb3364c2bec8d9309753d64c2b7cb5930c3f3564d5d249593097d3964c5ff4a5933c413164c353c85930d593e64c318cb9931f293664c7834999317f13a64c2224a9930b713264c5d84899317f93c64d7d24b1931f693464cab9491930c333864d1fc4a193335d3064c204c81931f913fa4c5c9495e15f498fff9bd261b924f4985e49dd2615b21e8eaba4c26c4ce931fff23a4c7bb4f6930a432da4c5ca4d6930cbd25a4c31f4e6931e8f29a4c2f24c69309f921a4c7da4fa9308332ea4c30ccda930a3326a4c5f8cea93))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48458fff9c11614b250458ffb9811619524045a7029fe16c2925f8584199be1618664f8585199de162fc65785840999e161426478585f19ee163e265b8586599ae163e664b8586c59ce16132653858b3998e16c30a43858b809f6162dc25d85b1dc9b6163f4a4d8586089d61669425585852e99616104245859ea69e61615a259858f169a616187e498586a79c6162e7651858ffe8b692c30b09b120c2c350cfd0b17ff27dc57a163ffe6e858f5a93a1612ea7685861f95a1614be668585d291a1614aa7a85bc4296a1614b26a858ffb92a1619527285a70294a16c2926285841990a1614667c858f19972162fc66c858509932161226748585f1952163e26648584c99121611e651b8bc42c2004b10b28693442c59ec910b0a2b3842c30aca10b173b3042c78b4810b0a5d3f82df5e4be0b1ea53782dcde49e0b0a413b82c35ccae0b08f33382c7b048e0b17e33d82c244cb60b0be33582c78cc960b76050b805cc163ffe5305b28298c163d6a4305852f9f41614aa5d05843b9b416e9327938a682c297cea0b0a2b2a82c2954e9f165058fff9141610ee7905908c964163ffe6905a57c924162e8a7105852c944163fee6105b0a490416a80a7e05bc9c97816a7f26e05ab0293816da7276058be482ba2ac0b0c4d3302c20cc8c0b0c333d02c28ccb40b17e33502c204c940b0a133902c2f8ca40b0cb33102c382c840b178b3e02c2c4cb80b09933602c59cc980b08cd3a02c7f24f33154058400990161362440586269e0163ffe5805ba4c9a01683f24805a9fc9c01619d250058419980161866400585199ffe62fc65ff984099bfe614264ff985f19dfe6196657f9870599fe62f1647f985899efe613265bf98b399afe6119a4bf9b6b49cfe63f926b68a9fcc2004c7f330c721fcc5b94fbf30e0b2efcc242cdbf30d0b26fcc5c2cebf317e32afcc204ccbf30a1322fcc244cf3f316932cfcc29ccd3f30ab324fcc7e2ce3f31e1328fcd16642c2161f985b085c0283f31fff3f7cc5ca4bdf31f29377cc353c9df317fd3b7cc790cadf308fb337cc28ac8df3171b3d7cc7ce4b5f30c31357cc8a9c187d4af990c79cbe6c5f252f986669b1a2c5f31e2d217cc2974f9f30c3d2e7cc25ecd9f3092b267cc2bec564574f98b3d830f2a9f30c4d327cc7ffc89f308493c7cc3124b1f31645347cce37491f30953387cc2d4ca1f317e3307cc284c81f308333fbcc342cbef3577937bcc23349ef308773bbcc307454a157798fff99de610ee477998639ede68be25b7985749ade63d524b798be488202e6f31fff29bcc3494c6f31ee521bcc5fb410ed7d79babc975e619d26d79b73c935e6afe20832babcc7ffcaaf3172932bcc5aa48af30ca93cbcc353cb2f31ff734bcc7c1492f30a5938bcc2b74a2f30c3d30bcc59ec82f30a2b3f3cc5facbcf31feb18205b9e610024e7984d89d9e61a8656798bff999e63ffe467986749e9e610665a7986199a9e614664a798f199c9e62fc652798409989e61426427984899f1e617c65c798f899b1e612a64c7984999d1e6196654798469991e63e66447984b99e1e61b16587984c99a1e62ce6487984799c1e63cf25079ab5c981e614b240798ffb9fee6a3725fb9b1dc9bee62e024fb98be49dee616c257b9860899ee63dc247b985b89eee62ff25bb98b0c9aee63fd24bb9842e9cee6114653b9868c82512c7731fff21dcc7e94fb7316e12edcc3044db7334a126dcc2084eb733d4d2adcc2c14cb730ad122dcc30fcf37316992cdcc353cd373095d24dcc7ff4e3733d2f05ee546e6100261b98fff906e6d1727eb98b8097ae62dc26eb9860893ae67a9a6738bb5cc2a4416e156b9840099ae6187a46b98b3d9eae63cf65ab984bd9aae614564ab98b159cae6125652b9861598ae63dd642b98b5d9f2e615f65cb9a59c9b2e610fa4cb98fd69d2e6128654b9a45c992e6125244b985209e2e63d8258b98b809a2e63ffe7b38a45cc2004e1731fff285cc7a3cc1730d29205cc27e4fe7316412f9cc5c04de731fa5279cc7b94ee730ca52b9cc9cb4ce730975061f51ce63f2208d8bd9cc25d4b6730adf359cc9f84187d4b398fff9cce61b92533985e498ce63f5a4339853e87a3afa7316992e9cc5f2473216d398400934e67a7a75398674954e62e166539845498f228a731f452e385e4e616ca5638ac9cd4664168169398400924e612a6713985a9944e6a8d261398bf1904e614267e398419978e61a166e399863938e67e2276398fe0833a2ac730801331cc31348c731fff3d1cc2b8cb4737ed9351cd7f6494731fc9391cc5f24a47308cd311cc382c8473090b3e1cc342cb873170b361cc5f8c987308133a1cc284ca8730913321cc297c887316933c1cc29ccb0730ab3341cc7e2c90730b53381cc784ca0730add301cce374807317013fecdb5a43fed5fd9adec9bf6671ba4fd984a99df6616a657d98bf199f66142647d984199ef661a162bdeadecc7ffcd7b30a5f25ecc2b74e7b31ff729ecd8524c7b364e921ecc2ba4fbb330c72eecc382cdbb3090b26ecc342cebb3170b2aecc5f8ccbb3081322ecc284cf3b309132cecc5a4cd3b30a7324ecc2acce3b31f8b28ecc784cb0b161d98419907666ff208ccbf6cc2004bdb30c4d376cc7ffc9db361993b6cc35fcadb34359336cc37248db31fc93d6cc2f24b5b317c9356cc233495b31e8f396cc382ca5b3090b316cc342c85b3170b3e6cc5f8cb9b30813366cc284c99b309133a6cc5a4ca9b30a73326cc2acc89b31f8b3c6cc2d4cb1b31e13346cce37491b31701386cc7b04a1b36d69306cc7fdc81b30a593facdbd64beb3394118455bd66107a4f598b3d9dd663cf65759851599d662c56475986159ed662e765b598b5d9ad6614824b598f169cd663d4a5359852e98d6614fa1faca1acc7ffcfab37f992eacc2ba4dab31f6926acc27b4eab330c72aacc5ca4cab30e0b22acc242cf2b30d0b2cacc5c2cd2b317e324acc204ce2b30a1328acc244cc2b30a5f20acc5a4cfcb30a732f2cc2accdcb31f8b272cc2d4cecb31e132b2cce374ccb3) (ReplayFast.packedGroup 6 0xbdd25cac2574e72b1e6d29cac25f4aa11639586d890e563fc27d958b499765610666d958b99936561ae6759584c5956568c2a6595bb8a9165610da79958bf696656174a69958f169265611d271958f72946562e7661958f9d9065611767e95865d97a561b926e95869293a56145676958b1595a56125666958b9591a563d567a958f0d96a562eb66a958b3d92a5611f6729584fd94a561156629586b590a5616567c95861e9725617ba6c95995e93256198a7495863e9525618c664958521912563db27895afa4962563c1a68958b28922562e6270958698942562c7260958bf89025614827f15847097c5613c26f158f9093c56192a0b14bb8ac3134ae2b0d43338ac5ffc8e2b1fff3d8ac2334b62b090b358ac342c962b0b0b398ac5c2ca62b0813318ac284c862b16133e8ac244cba2b0893368ac7e4c9a2b16d33a8ac37ccaa2b0c0b328ac7e2c8a2b1e4b3c8ac2d4cb22b0acb348ac33cc922b1e13388ad0f14a22b3d4d308ac5d0c822b0c113f0ac2d74bc2b1efd370ac7b849c2b16e13b0ad6094ac2b1ed1330ac2c345d7d46158fe49e856183a08e8ad0ac26c4d42b17ff250ac7f8ce42b0c13290ac204cc42b0a13210ac2accf82b1f8b2e0ac2d4cd82b0b5d169f53056189a74158fff950562e52641586549105616d2781584b49605611526815bbb292056119a7015b7b2940561b8a60158ba290056198a7fe5b7f297f96164a0adeb7f2c36c49fcb74e53bf2c28acafcb167b33f2c23ec8fcb09fb3df2c2f74b7cb095d35f2c237497cb1e2d39f2c7ceca7cb08bb31f2c32ec87cb162b3ef2c24acbbcb172b36f2c23ac9bcb0d6b3af2c2cacabcb172332f2c31f48bcb0c633cf2c290cb3cb1e0d34f2c25f493cb17f138f2c2224a3cb0bd130f2d6b9483cb17e33f72c5a4cbdcb17333772c35cc9dcb53c53b72c2794adcb0c133372c284c8dcb34a13d72c20447ac95ae584009ab961a864ae585f19cb96119652e585e598b962e0242e58be19f3962c825ce58bb19b39614824ce5848688c82e9cb08012a72c30acc9cb173b2272c36ecf1cb1e2d2c72c2374d1cb17fd2472c7bb4e1cb0da52872c2594c1cb1ee52072c2904fecb0d732fb2c590457856f65861e93d96e55238cebbb2c382caecb170b33b2c5f8c8ecb09133db2c5a4cb6cb173335b2c784ca7894b6586d89cd963ffe5365866698d96125a4365853e9f596838a5d658f5a9b59612ea4d65861f9d59615be5565852f99596acca4565861e9e596f2a259658b3d9a5963cf6496585159c5962c5651658f35985961bf64165aef89f996180a5e6586319b9962f8a4e658f069d996110a17f0ab32c36c4cccb0c4d2332c7ffcf4cb0dc52d32c5d14d4cb0cc52532c2964e4cb1ff72932d6a94c4cb0bdd2132c59ecf8cb1e7b2e32c25ecd8cb0a2b2632c58ace8cb092b2a32c79acc8cb16bb2232c37ecf0cb0afb2c32c290cd0cb097d2432c5c8ce0cb0c632832d7894c0cb1e0d2032c5fc4ff4b08892fd2dee94df4b0ca927d2c2334ef4b0d0b2bd2d6094cf4b0a1323d2c7c6469417ba5862696e961a866ba5bad292e962fc673a5870594e96151663a5846590e96119a7da59863976962f866da585d2936961aba1e6cbad2c3134ab4b169332d2c5ccc8b4b0d733cd2c262cb34b56a534d2c2334934b090b38d2c342ca34b170b30d2c204c834b0a133f52c244cbd4b16d33752c2d4c9d4b0acb3b52c784c878956a58bf699a96174a46a5b9bc9ea96967208e8ad52c36c4d54b0c4d2552c7f84e54b095d2952d6094c54b08cd2152cc31cf94b0ca92e52c2e94d94b62252652c28ace94b0c2b2a52c7cacc94b1e6b2252c7dacf14b17232c52d7894d14b08e92452c3724e14b17c92852d4494c14b17e32052c35ccfe4b73792f92c7eb4de4b16bb2792c7aecee4b09bb2b92c58acce4b092b2392c34acf64b0cfb2d92c36acd64b08db2592c2fece64b0b1b2992c290cc64b0c632192d7d24fa4b1ed92e92c7834da4b16392692c78e4ea4b16512a92c5cc4ca4b17f12292c2384f24b0a412c92c2784d24b0b152492c5e24e24b08950f90544961002612585f19049619667e25988285c02bc4b08333712c30cc9c4b0a333b12c5f8cac4b08133312c284c8c4b0be33d12c254cb44b0ad33512c232c944b1f333912c362ca44b099321e25889615764225847d9f09614865c2584be9b096bc8a4c258f369d0961a4a5425854599096967244258bf19e096106608e8ac12c2004d04b0e0b2412c242ce04b0d0b2812c5c2cc04b17e32012c204cff8b0a132fe2c244cdf8b169327e2c7d4cef8b17332be2c262ccf8b089323e2c2accf78b0b532de2c34ccd78b1e1325e2d4f14e78b7d39139654f16100263c584b48ed92878b08013ee2c350cbb8b17ff36e2c21749b8b17c33ae2d1714ab8b1ee132e2c343444b145c584009e716136259c59a509a71616e249c58b709c7162ec251c58b80987162f921618a0e2c36c4fd8b0c4d2f62c7ffcdd8b1fe12762ccaf4ed8b08fb2b62c33eccd8b0afb2362c5becf58b1efb2d62c28acd58b162b2562c24ace58b0d2b2962c5cacc58b1e6b2162c7dacf98b171b2e62c26acd98b1f5b2662c37ece98b097b2a62c2aacc98b095b2262c59acf18b5df12c62c30f4d18b0bdd2462cc2f4e18b17452862c3314c18b0a592062c2574fe8b1ff72fa2c297cde8b172327a2c318cee8b0bf52ba2c7834ce8b0adf23a2c5fc4f68b0bd12da2c2ac4d68b16b125a2c3244e68b165129a2c2e84c68b08e121a2c3084fa8b16212ea2c5e24da8b1f3926a2c2a34ea8b0a952aa2c25f4ca8b0c3f22a2c2c54f28b09b52ca2c3494d28b5e4524a2c2334e28b0e0b28a2c5f8cc28b0af320a2c312cfc8b1fbd0bea5791619526e458bf693916174a76458f729591673861e6cb322d53e48c8b085929225e9162ca65a45bcf89a9162c264a458bf69c9162d5222daa922c3134c48b1e792122dcc14f88b086d2e22c293498896c458fff88462988b1fff3a22c21dca88b17ed3222d7a14888b21193c22da114b08b218f317c5a1161002)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x172938c6ddd94a31b08a930c6c25a4831b08cd3f46dd234bd1b17013746c2f8c9d1b0c133b46c5f8cad1b0a133346c5a4c8d1b17333d46df234b51b34a13546c3044951b08893946c2584a51b17f13146c2944851b1e0d0f845f2363dc25c8d8f0c9b23641024c8d8bb087fa2e91b0db12a46c7ffcc91b16412246c7c94f11b0b612c46c2904d11b1fd12446c7ce4e11b097d2846c2e0cc11b0ab12046c3244fe1b0a512f86c5c8cde1b0b412786c2b7cee1b17f12b86c344cce1b3bc12386c5f8cf61b1f192d7256c361b626b0d862692c363ffe730da10694c36119a630d8fe490c368c2a7d0d84199743618666d0d8519934362fc6750d8409954361426650d85f1914363e26790d84a9964361626690d84c992436ac1a710d9a50944361822610d8444904367a9a7e0d8bf897836187e6e0d85289383612ea760d861882ac2ac1b08013306c5b848c1b17013d06c5904b41b1f253506c2d84941b0b293906c2d04a41b0c913106c31f43db1420d84009f0361c165c0d84859b0362e164c0d8bf19d0361026540d8489990362d26440d84199e0361566580d8f099a03611d2480d8be49c03673225af4a806c3134c01b1fff2006c2934ffeb0ca92ffad6dd4dfeb0a4527fac7a14efeb0b852bfac7ae4cfeb1e8f23fac297cf7eb09b12dfac36c4d7eb0d4325fac7ffce7eb4af529fac2f8cc7eb1fe321fac304cfbeb17e32efac204cdbeb0a1326fac5a4cebeb08332afac2acccbeb17cb22fac2d4cf3eb0acb2cfac23a4d3eb5af524fac3384e3eb1ee128fac2dc4c3eb1ff120fac5fc4fdeb0bd12f7ac5e24ddeb090d277ac2a34edeb0c3f2b7ac5c8ccdeb17c3237ac3574f5eb0afd0bb156bd618226af584f48226295eb0801397ad43d4a5eb0a13317ac324c85eb0a333e7ac23a4b9eb17c9367ac5c0499eb1ec13a7ac5b84a9eb1fa5327ac208489eb0a413c7ac79a4b1eb0951347ac594491eb1f39387ac2e0c156150f585a9983d6116640f58b599fdd617165f7585659bdd62e464f7586a19ddd62ffe57758be199dd610ba477586ae9edd6704a45c4adbac2004d6eb1fff25bad8524e6eb4e0529bac20ccc6eb0c3321bac28ccfaeb17e32ebac204cdaeb0a1326bac2f8ceaeb1f132abac7ccccaeb0d8b22bac264cf2eb16732cbad8614d2eb170124bac7b04e2eb16e128bac7e94c2eb082120bac79a4fceb34a12f3ac2544dceb16d1273ac7ce4eceb1ffd061f559d6189a66758fff919d6cf6a7a758526969d642326a7586a1929d63ffe7275abda949d614be6275ab6a909d63fee7c758654971d619d26c758419931d6186674758519951d62fc664758409911d61426787584a9961d6119668758f99921d61b16707584c9941d62ce660758b2e901d63fba7fb584ae97ed62e466fb58be193ed62e0a77b5b0c294492af6b1fff35da59ed63ffe47b5bf9a9eed63fee5bb5aeda9aed63d724bb58f479ced6bbe263b4a9dac3244156163b58b2e90ed61b627db5863e9f992bb6b1fff36dac297c9b6b0a553adade4e4ab6b48b532dac7f748b6b17233cdac2004b36b09b134dac3134936b0d4338dad8524a36b4e0530dac20cc836b0c333f5ac28ccbd6b17e3375ac204c9d6b0a133b5ac2f8cad6b0cb3335ac382c8d6b178b3d5ac232cb56b0b13355ac7ccc956b0993395ac59cca56b71d5315ac2334856b6d693e5ac5f0cb96b0ce5365ac7f24996b17013a5ac5c14a96b0b61325ad38d4896b0c113c5ac7864b16b1ee1345ac9b1c3fd148b586269c2d63dba50b5a1ac982d69c0a40b58fe498762fe6b1fff3d9a57cd63ffe6f3586a793cd619727735bc1a95cd6e86a6735b59a91cd63fee7b35852f96cd614aa56d4b59ac3134966b1fff399ac2414a66b1f29319ac33a4866b08333e9ac30ccba6b0a33369ac5f8c9a6b08133a9ac284caa6b0be3329ac254c8a6b0cb33c9ac382cb26b0b13349ac264c926b08cd389ac297ca26b0a55309ade4e4826b71d53f1ac3394bc6b4e35371ac7f24ff314e3584d89d8d63ffe563584ae998d6a24a46358b4c9e8d62c825a3585149a8d610224a358f709c8d61682523585b8988d61652423586489f0d61b225c358f479b0d618fa4c35860287b62e86b1fff2a1ac2964c86b1ff7221ad8524dc0978358626960d63ffe68358526920d62d5270358674940d6106660358619900d614667fd58bf197f5610266fd5850993f5617c677d584a995f5610e667d58f9991f561b167bd584c996f562ce66bd5852f92f5614aa73d5a1ea94f5614b263d5b6ea87fda87ab1fff3eeadb754bbab56d50ffb5b756120a4dd584009d756189a55d5b0c299756a24a45d58b809e75618da59d58b709a756107249d585688d282e3ab080128eac26c4c3ab1fff20eac2844fdab16112f6ad5b54ddab1ff7276ac7b84edab16e11f0c55b5615ba2140b36ad99148dab08b93d6ac2114b5ab0c45356ac291495ab1e85396ac2e14a5ab1fff316ac21dc85ab0db93e6ac32e4b9ab1eb9366ac353c99ab1e8f3a6ac5974eea954d5860e99356164a44d58fe49e356155a58d58f859a356111648d586459c3562fc650d5840998356142640d585f19fd563d265f5586199bd5611664f55a9e291852eeab1fff2baac8464ceab1fff23aad2d94f6ab75552daac30fcd6ab1fff25aad3554e6ab765529aac7fdcc6ab0a5921aac30f4faab6f652eaac59ecdaab086d119c535563ffe22a6baaac25d4aaab1ffd32aac30c48aab32bd3caac23ecb2ab0afb34aac28ac92ab092b38aac5c6ca2ab173b30aac25ec82ab1e2d3f2ac30f4bcab0bdd372ac23b49cab17450f9c5d956136256558626999563ffe4655852f9e956982a5a55b1ca9a9562fc64a5585f19c9563e26525584a9989561c16425585459f1567a9a5c5598639b1569f2a4c5584669d1563f925455a30a991561866445585199e1561026585585099a156162648558f999c156132650558b0c98156182240558b969fe563dc25f9585b89be56b27247f0a7cac21b4ef2b0ba52bcac78b4cf2b173b23cac28acf72b167b2dcac23ecd72b) (ReplayFast.packedGroup 6 0xb8d2a4ecb484c93b093b224ec963cf13b092b2c4ec31acd13b0db1244ec7f84e13b084d284ec2454c13b1f15204ec58ecfe3b1e3b2f8ec28acde3b162b278ec356cee3b09ab2b8ec7854ce3b0a95238eca4acf63b08c52d8ec2c24d63b08e1258ec3304e63b17410f5854c762cf6631d9e6788402863b175b3e8ec7d6cba3b0a2b368ec58ac9a3b1e6b3a8ec78ecaa3b258f1e005947617c6451d86099e4763c26591d8bf19a4761426491d84899c4761296511d8565984762e16636ca08ec2ef4fc3b3cc72f0ec382cdc3b0d0b270ec5f8cec3b0a1337b655876122a661d8b8a91876158209a4bd0ec2004b43b1e31350ec58c4943b1e91390ec2f042e01521d8fff9887618fe421d8f3f9f0762d8e5c1d8bf39b07613ae4c1d85979d07615de541d8b7799076167e441db2a69e0761afe581dbab69a076c5da481dab989c07685da501db3369807613da401d843b9ffb6d88a5fedae7682b7adfdb083327f6c58ccefdb17e32bf6c584ccfdb0e0b23f6c232cf7db174b2df6c96e4ab596bed84d892fb6527a73ed991e94fb6179263ed84fc90fb614267ded9c6e977b61a666ded8459937b62ce675ed8565957b62dd265ed92dc917b63fd279ed84a2967b62ec22a84b4f6c200493db0c4d38f6da6b4a3db4e0530f6c293483db1fc93f76c20ccbddb0c333776db5a49ddb17e33b76c204caddb0be33376c2c4c8ddb17013d76c5904b5db0b613576c7c9495db0a413976c2d04a5db083129da58bb63ffe4130a176c7ffcf9db0c59043b573b610026ced8626933b691da74edba4c953b619d264ed8574913b6f27278ed8f54963b614da68ed9a708aafa91db08333876c58cca1db17e33076c584c81db0e0b3fb6c232cbedb174b31b65bdb61296209aa7b6c26c4eedb3f572bb6c5d44ed71676d8b2e87c528edb08533db6c794cb6db17e335b6c244c96db0e0b39b6c232ca6db1f4b31b6c96e47d7d436d86d89f5b62d625d6d8f589b5b63fa24d6d85e89e5b2eadb1fff2ab6d04c4d2d9656d8418915b62fa2796d8520965b618a217f0b4b6c7ffc92db594d38b6c2f8ca2db0c1330b6c784c82db17e33f36c284cbcdb09133736c252c9cdb0acb3b36c5c2cacdb5dcd056f599b6bb5a466d93eb9e9b6eb5a5a6d84e29a9b6168a4a6db6229c9b6c75a526d8fff989b6478e426d8fff9f1b610ee5c6dba4c9b1b6f2724c6d852f9d1b650d2546d8b3d991b61456446d8bf59e1b63fd6586da0369a1b646c2486d8b949c1b61952506d8ffb981b615ba3040a036c7ffcff5b08332fd6c58ccdf5b17e327d6c584cef5b0e0b2bd6c232ccf5b174b23d6c96e4f75b1e832dd6c5a0cd75b08fd25d6cc0bce75b0d4f29d6c7ee43d1d63ad8fff90eb6143a0876bed6d5444b4915dad85e29b6b62d8a46aca6d6cf2643cb575ad857191ab2ab5b1e8332d6cc0bc2d0545ad86a8858c2f35b16732cd6c2b2c574569ada702926b6527a71ad991e946b6106661ad8509906b671ba7ead8bf197ab613266ead845993ab62ce676ad85c595ab6159666ad87059f4b28d5b08013d56c26c4b55b0c4d3556c7ffc955b712d3956c5e64a55b0a593156c21dc855b1ff73e56c2ee4b95b1ea13656ca4f4995b323d3a56c2874a95b0a133256ce374895b4e053c56c264cb15b08b33456c5acc915b16733856c2e2ca15b084b3056c2b2c815b08333f96c96e4be5b17e33796c2f8c9e5b0e0b3b96df4b4ae5b0a4d3396c7f248e5b6d693d96c5c04b65b0b613596c3044965b1ee13996c2dc4a65b17f93196c2514865b0d190ff45f4b6189a5d2d86a19b4b6c30a4d2d84669d4b6985a552d8654994b62d0a452d8ffc9e4b6a24a592d86ae85f0ad25b16512496c29445489712d8fff944b610b2612db6e6904b63fee7e2da3e6978b6199a6e2d8496938b610ee762d85dc958b6839a662d8b3d918b61af67a2d8515968b61a566a2d8f35928b61336722db622948b63d42622d850e908b6aa9a7c2daef8970b62f8a6c2d8f7c930b61002742da702950b6527a642d991e910b61066782d8509960b671ba682d8bf1920b61326702d8459940b62ce6602d85c5900b615967fcdb0c297f3617c66fcd92dc93f362e0277cd84a295f362dc267cd85828e4fa8f9b165d3de6d8f34b79b1fff35e6c21dc979b1ea139e6d4124a79b7acd0bee58f363ffe43cd8f169f7369a0a173aaee6c7ed4645d6dcd8fff9373610ee75cd85dc95736dd9a65cd861591736165679cd8515967362e5669cd8b3d92736197671cda0e6947363c5a61cd908c8cd0a839b1fff3f66c2974bd9b2119061e5bb363ffe4ecd8f509db36859a56cdbd6699b3614be46cd852a8efb2f59b1fff2d66c59ecd59b0a2b2566c5cece59b1e2d2966c21b4c59b2119395450b361b627ccd8fff97336199a6ccd852e9333614be74cd852a9533615ba64cdaaa691336187a78cd8b3d963363cf668cd8515923362c5670cd8f35943362fd660cd8ff5903363eb67f4d982097d362e526f4d91b093d361066774d851995d362fc6674d850991d3612a67b4d84c996d3671ba6b4d8f7492d361b32734d867094d3617c2634d86f090d3618227d4d8bf89753614826d4d84b0935363d4a754d8f0687c52aa9b0d45229c595361c06454d8f719e5364fae714caca6c2004d29b0aa124a6c32842e01714d8fff94536cdaa614d84f6905362c3a7e4d984597936123a6e4d8b9d939363e76764d845d959361976664d843b9193614567a4d8b159693612566a4d8b959293618b2724d84359493616d6624d8b75909363c367c4d854d971362cf66c4d84fd9313611d6744d85f5951363e36644d86b5911361656784db3c6961361092684d862492136188a704d9c6e9413612a6604d85a9901362fc67f8d850997e3610666f8d868593e3615d2778d862695e368ef22edab3c6c79e48f1b08013dc6c36c4b71b0c4d35c6c7ffc971b5f3539c6d59d4a71b0dc531c6c5d14871b0cc53ec6c2964bb1b1ff736c6d40349b1b74353ac6c2914ab1b1e8532c6c2e148b1b1eb93cc6c7a3cb31b0a5f34c6d6c34931b))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d038bba94c72ba070e033681d4cf49a07090d3a81c3234aa07170d3281d12f48a0756fd3c81d840cb20709ed3481c287492077b3d3881c329ca2070907169c5840e1002410386269f80efffa5e0385509b80e19424e038f509d80e194e560384839980e176e4603ab9e9e80e2e025a03b37e9a80e17c64a0386099c80e3c2652038b8e9880e2fc6420385099f00e12265c0384369b00e12964c0385659d00e2e16540392dc9900e119a4403b4019e00e3e06580384de836dad0070d432401c2df466b1700386a19400e2d0660038f419000e16fa43dcbffec2004bffb09b137fed6df49ffb4efd3bfec3804affb087133fec241c8ffb0b473dfec3164b7fb0bb935fedcff489f94bfd8bd68318ae7fb1f7d29fec2e94c7fb51fd21fecc1a4fbfb0a492efec7914dbfb168326fec252cebfb174b2afec5f8ccbfb161322fec5e4cf3fb09f32cfec58ccd3fb1f3524fec8d84e3fb16a90f68547f62d2661fd84c9907f62fc67efd850997bf611966efd85a58ad6a9dfb573d3b7ed2cf494f956fdb39e87eeacdfb0db1237ec2974f5fb09ad2d7ec7ab4d5fb1fdd257ec59ece5fb1e7b297ed4c74c5fb0a2b217ec58acf9fb098d2e7ec79acd9fb1f5b267ec37ece9fb1f152a7ec5fc4c9fb0b090631513f6100278fd84d8963f61a8668fda33e923f67bba70fdad3e943f616fa60fd8509903f643367f7d845997df615966f7d857493df62f86777da30c95df63ff2677d855191df63f427b7d863082862b6fb080135bec26c496fb0d1139bec2c44a6fb0ca731bec5b9c86fb0c593ebec2ee4bafb757d36bec7df49afb497d2d3e5d5f6166a557d84f9995f61be6457d8bf19e5f61026597d84a59a5f619962b5aa4bed19f4e2fb0b7d28bed79f419cd617d86a1905f62ce67e7d85658de42bcfb0c4d373ec350c9cfb16bd3b3ec26f4acfb3c050be1599f653861ee4a33ecf66cf4fb320f1eee569f67b366a7d984d8f77294fb0db1393ec5c8ca4fb165d313ec303484fb1fdd3e3ec59ecb8fb1e7b363ec35ec98fb531d3a3ec28aca8fb162b323ec34ac88fb0d8d3c3ec30acb0fb1e6b343ec5fac90fb1feb383ec5ceca0fb176b303ec5e6c80fb1f5b3fdec37ecbf7b0d3b37dec5fc49f7b2be73bdec7fc4af7b7eb133dec318c8f7b36c13ddec2904b77b0cbd35dec78b4977b342139dec7b04a77b086d31dec5db4877b09613edec7ba4bb7b568936dec21649b7b69bd3adec2ee4ab7b3f1132dec284c8b7b0acb3cdec96e4b37b3d9b0f415a6f6136249bd86a19c6f6176e51bd859b986f6957a41bd86229faf6148a5ebda89e9baf616e24ebd8f709daf6182256bd8b4999af6132646bd8bf19eaf614265abd84659aaf61696763ca55ec26c4e57b0d43295ec82fcc57b38dd215ec2dc4f97b1ee12e5ec3044d97b1693265ec8efce97b17e32a5ec2df4c97b08cb0be1512f61b6278bd8bd0962f62cc268bd8f30922f6100e70bdab9e942f6be7a60bd8b15902f63eb67f3d8b2e9e0f2be7b0c5b379ec5b6c9e7b2e3f3b9ec2db41729573d9a9798802ce7b092b239ec25ec42817b3d865396242b67b0a49359ec5ee4ac794b3d84e69ccf63f9a171ca99edf4f4c67b2441219eca50415b57d3d8b2e974f63fba6d3d8606988f29a7b16253a9ec2494aa7b1ecd329ec5f348a7b171d3c9ec5eecb27b162b349ec7d6c927b165d389ec30341229513d86a1984f612a6413d8ba99f8f62fc65e3d84899b8f612964e3d8f659d8f6448a1f02ab1ec2004cc7b503d04d8518f62f367a3d8fad95872b47b0b9b351ec5d6c947b167b391ed5874a47b0a950fee588f62cf6423d86bd9f0f614565c3d86959b0f63cd64c3d869d9d0f64b1e178caa1ec5cecc87b0a2b221ec5d6cf07b0c0d39ee560f62e76683d8515920f61736703d8bad95872a07b651d301ed1db4807b16313feec78c4bfbb1e9137eec5a449fbb17013beec5f04afbb0d5133eec2dc48fbb09533deec82fcb7bb17e335eec5b5497bb0d730f725cf761b6253dd853098f763cc21714a1eec2af42f857dddbaa097776a63a6ddda18e9377610b275ddaa6e95776545e65dd86e291776198a79dd8b62967766fca69dd8b4b92776125671dd8f159477618d661dd860690776109a7edd8f1d97b762c566edd84d593b762ed676dd86fd95b76b5ba09b6b36ec36c48dbb16893d6ec27847ec15add8ff09ab762cba4add86319cb7617ba52dd846e98b763c5a42dd8bd69f3763e2a5cddb58e9b3761b624cddbf589d37612126730aa6ec27b4c9bb165d226ec5a5cf1bb2a812c6edca74d1bb0dc5246ec5d14e1bb0cc5286ec5b14c1bb0a59206ec2774febb37e52faec2cdcdebb092b27aec32aceebb0c6b2baec27accebb161b23aec346cf6bb089b2daec7e6cd6bb0ddb25aec7f6ce6bb1fbb29aec5decc6bb739d21aec3034fabb084d2eaec58ecdabb1e3b26aec28aceabb162b2aaec79accabb0d5b22aec2b6cf2bb176b2caec37ecd2bb7e5d24aec7854e2bb171528aec2454c2bb0ac120aec26b413497e5da5ce9797610da6e5d8666939761ada765d85b699972acbb170d045a599761002465d85aa9e9761b6e5a5d8fda9a976ca3a4a5dafce9c9763f2a525d845a9897663c6425d86709f176176e5c5d865e9b1763cfa4c5d905f9d176bb3a545d9c6e991763e6e445d84829e17619fa585d91df9a1765322485d86089c1761426505d85b0981766942405d8b809fe7664a23830afcec36c4df3b0c8d27cec5fc4ef3b7eb12bcecc78ccf3b0b2923cecd084f73b1e7d2dcec2424d73b5d9d161052e766d821e2cb9cec5ae4a73b09b931cec7cdc873b17373ecec3034bb3b0db136cec21349b3b163b3acec78ecab3b0a2b32cec58ac8b3b1e6b3ccecb2e4b33b09ab34cec5dac933b4e9d38cec5c74a33b176d30cec35b4833b1f393f4ec2f44bd3b0931374ec86042fe14e9d86d89da763fc2569d86d699a763d5a469d84d69ea763db25a9d8f8a9aa7619824a9d848482382e53b1fdd294ec25b4c53b1e2d214ec26b4f93b09b72e4ec3034d93b0915264ec2a54e93b) (ReplayFast.packedGroup 6 0x69a32b09c5e34cc27163b2309c78ecf4270a2b2d09c58acd427173b2509c37ece4271e2d2909cdb04c4276d112109c7be4f82708592e09d2f8cd82768132609d1f8ce82716712a09c79c4c82708972209c329cf02709a72c09c2ee4b145681384009204e189a701384129404e184a6013855b9004e3c3e7fe38b8797f8e3dca6fe385e493f8e177277e3847995f8e15d267e38489878ca8fc709b13df1d7b8cb7c7097135f1c35c4cd454be386269cf8e1a8653e38b1e98f8e3c7a43e3869e9f78e1bfe5de38f3b9b78e2f1e4de385dc9d78e179255e38bac9978e150645e38bd99e78e10260d4aacf1caa04d3c70be524f1c5cece3c70a2b28f1c5d6cc3c7163b20f1c2454fdc70a950bc657b8e1b626ee38ff093b8ed34676e3842c95b8e2f1a66e38b1d91b8e3c767ae3851596b8e2c566ae38b9d92b8e135672e38fad94b8e1bf662e38f1690b8e125a7ce384d69738e6d826ce3b6889338e3e2a74e38f7c9538e140a64e384b09138e11c278e38bf89638e2c8268e384449238ef6c670e3b0719438e2f6e4d62b071d358c81c717ff3fb1c7efcbec7168f37b1c2f249ec70bb93bb1ca4f4aec70a1333b1c22cc8ec70b8b16595ed8e13625b6386a19ad8e3ef24b63845b9cd8e437e53638bd798d8e1a1e436385e49f58e527a5d638ff49b58e142608b2a6b1d318ceac745632ab1c7ae4cac70bb904275158e2ffe7963a3319658e121e6963b0a49258eda7271639c6e9458e1066616386199058e14667e638bf19798e10266e6385099398e17c676638f999598e1b166663842e917128cc74c2d3d31d628c16ed5a638f359a98e1ad64a6385159c98e125652638bad9898e117642638f169f18e135a5c6396909b18e152a0914a631c36c4e8c71fe12a31c963cc8c769a32231c5e34f0c7163b2c31c78ecd0c70a2b2431c58ace0c71f6b2831c5cecc0c709ab2031c7d6cff470dfb2fd1c78b4df476d1127d1c26b4ef4736c12bd1cdd84cf473d8123d1c35dcf74717372dd1c7c54d7470d4525d1c2814e7471e9529d1c26e4c74708e121d1c5fc4fb4716412ed1c5e24db47080126d1c5f44eb470bd12ad1c36dccb470bb722d1c7cdcf347651d2cd1c8414426169a386d89268e191a71a3854a9468e2fe261a385029068ebd467ea3ac1e878b2bd4709ad3751cdb049d4709153b51c5fecad470d2b066d59a8e100246a384d89ea8e1c025aa384389aa8e124e4aa385839ca8e3f3262a2a951caf9c6d8162a3b05190a8e13da7ca384839728e7ac66ca385dc9328e914674a396909528e4b1e64a394959128e180a78a38f839628e179268a3b7f682ba29147090d3851c5c34a1476bfd05a35828e50d240a390679fc8e762e5f238b3d9bc8e3cf64f23b11e9dc8e145657238b1599c8e191a4723854a9ec8e2f365b238fad9ac8e1bf64b23974c9cc8e97fa561ca991d5cf4c6471edd2191c2474fa4744232e91cc22cda470c812691c2604ea4717752a91c7f84ca470c0d2291d488cf2470a2b2c91c79acd247258f2491d0c74e2473c012891cdf94c2471e3b2091c24acfc47162b2f11c32acdc470c6b2711c7e6cec4709ab2b11c2e84f44566238f729188e2f821700bd11c79e4b4471eb13511cd08494470db13911c7f849539522385cd9888e2eb642238b1d9f08e13f65c23b2119b08e2f1a4c2385c69d08e158a54238bc18318ac8470a952b0e5108e2e767823845d9608eea82682385159208e125670238bc19408e2c76602384fd9008e1ad67fc392c797f0e181a6fc395f38318a9f8717813be1c5e84af87080733e1d5cf48f871edd3de1d50f461155bc386d89af0eba064bc3bd819cf0e810653c3862c98f0e3d4243c3a8e19f70e2f025dc38bd09b70e2cc24dc38f309d70e100e55c386939970eae7a45c398459e70e3e7659c38b159a70e2db649c3af9e9c70e2e1a2440a8e1d7c0cc387508320e1c34dcfd8709272f61c225cdd875d832761d0e0ced870c452b61c7a14cd870b852361c36e4f5871eb92d61c32e4d587084f2561c2d24e58757433e9e54b0e12a662c386a990b0e2fc67cc384099730e2d266cc3855996bd2998709b13a61c350ca9870b713261cf53489870c113c61c5a4cb1871e933461c5f8c918708133861c32cca18708cb3061c234c81870dcb3fa1c2264be8717c337a1c38249e870de93ba1c5b543d455743840099d0e1362474386d89ed0e3ffe5b4384869ad0e191a4b438b869cd0e1a7e5343ab7e98d0ecdfa43438b8e9f50e10da5d438bb69b50e2e464d438b2e9d50e181a554386029950e3fba45438b3d9e50e3cf6594385159a50e2c56494386159c50e3cd651438bf59850e2ed641438bcd9f90e3eb65e4386fd9b90e2fbe4e438bf89d90e3dd2564386319990e3fe246439ccf9e90ead125a43865e9a90e68424a4385209c90e121e524384b09890e3d824243bbc19f10e16e25c438f709b10e18224c438b499d10e3d26544384c99910e2fc6444384099e10e1426584385f19a10e15a648438b799c10e101650438bb99810e2e02404385449fe0e101a5f838b929be0e3daa4f83851a87b92ef0709532bc1c2d4ccf0717e323c1c284cf70716932dc1c20ccd707173325c1c262ce7070c1329c1d4f14c70746153b8a50e0edb067d83a98e88502bb0729410ff55b60efa7a4d8384d89d60e1b62558386469960e131a4583ab7e9e60ecdfa59838b8e9a60e10da49838bb69c60ed27251839d2b9860e2cba41838fee9fa0eb47a5e838f3d9ba0e14564e838b159da0e3cd656838bf599a0e8c7a46838bf89ea0e3dd25a838b4a9aa0e3fe24a8384cc9ca0e16e25283848798a0e10024283a7029f20e3dc25c8384199b20e14664c838bf19d20e1426548385f19920e196644838bc59e20e132658838b399a20edad24883b0fc83042e1077a4513935420e2cba6083be8187f7281070d073f81d9c0cbe07083d3781d4c749e0717753b81c249cae0708972b9e59c0e1aee47038b4b97d62f60709ed2d81c20f4d60763032581d5cf4e60717a12981df40c124d6303840390c0e112e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b12805dbfccc01747f32005c2c04ffe716712ff9c79c4e6e56ff3840093fce136277f3868095fce12e267f386b899dca8fe717b73df9c22dce7e55bf3ab9e9afcece064bf3855b9f7cae7e70ab729f9c2dd4c7e7573d21f9d9c0cfbe71e772e81577ce10026df38626937cefee675f38412957ce184a65f385c3917ce2cce79f38b67967ce2ede69f38f77927ce103e71f38480947ce1a9a61f3a7d9907ce3c3e7ef385dc97bce16ea6ef3ab9e93bce13da76f38f7295bce1ae666f38bb991bce3ee67af3847996bce2fc66af3850992bce2c2672f3848994bce12a662f385e990bce19667cf38465973ce13266cf38b39933ce2e9674f38f19953ce71ba64f392dc913ce46c278f38b41963cec1e668f38434923ce7f7270f38582943ce2e3234a0b079c5df481e70dd930be5fdce13625f73bdb99bdcec6e64f7384b89ddce1ae2577384e399dce184e477385b296f0af6e709b12db9c59c4d6e71e7125b9c205ce6e70d1729b9c2dd4b7856373bab990dce13da7d738bba975ce16ea6d73ab9e935ce143a0cfebab9d44ccaae74fb332b9d5ecc8ae70db13cb9da1ccb2e7394134b9caa0492e7083d38b9c833ca2e74dad30b9cc63c82e7167b3f39c79ecbce70d7b3739c28ac9ce7162b3b39c34acace70c2b3339c5fac8ce71feb3d39d80ccb4e7176b3539c7d6c94e70d3b3939c7ba4a4e7178d3139c323484e717f13e39c5974b8e70a053639dfac498e756893a39c2904a8e70c693239c319488e716213c39c78b4b0e70aa5040a5a1ceae7a4873aec19c1ce16925073b019981ced866407386669fece2eda5fb39ea09beceafa67d3ca7d9c35d4ef675f592b9e55ece926667b385ba91ecea1667bb3840096ece13626bb3862692ece1a8673b38bff94eceed6663b386bc90ece16f27db38fbc976ce3d5e6db38638936ce158675b38fbb956ce9c0a65b3bf99916cea6a679b38419966ce149a69b38fe4926ce142671b38bf1946ce116661b38425906ce17c67eb38ff497ace16ba6eb385b093ace792e5124bb59c2004ad670c4d3359c350c8d675bc33d59c58f4b5671e3d3559c59349567094d3959c37fca567160f3159c2a0c856729973e59d4d4cb967094b3659c284c996717e33a59c264ca9670b533259c22cc896716b33c59c59ccb1670b8b3459c212c91670be33859d8614cdd150b390df982ce177240b386ff9470afe6709b12f99c350cde6717ff2799d6f0cee670d792b99c2de4ce671f792399c5ec4f66708c32d99c7ddcd66753532599d3814e6670a132999c20ccc66708b32199c5accfa670b8b2e99c5f8cda67085d2699c2f8cea670e0b2a99c2864ca6708192299c2d84f26728472c99cb004d26716e1044c524ce1a86713385e19a14aa2670c4d3099c350c82670a9d3f19c5a74bc671e9d3719c270c9c670dc33b19d98ccac670bb912f3598ce8866463385ba9e8cea4665a3385099a8cea6a64a3384079c8cec0666232a919d2d4c13616233b619908ce199a7c33be9e970ce191a77d2b619c597498671fdd3a19d88f4a867088d3219c3634dda5443384449e0cec0665833a4199a0ce8066080ea419d4d4ce0670b052819c7b8471cd603384c69f4f2806761d33fe9c3334bfa70b7537e9ddf4c9fa7623d10a05df4e1b1a57d3ade999f4e3cd647d385159ef4e2cba5a3cade9c36c4d7a717f125e9c5974e7a71fdd29e9d68f4c7a71e7b21e9c35ecfba70a2b2ee9c58acdba70d2b26e9c30aceba717eb2ae9c7faccba7176b22e9c7d6cf3a70d3b2ce9c7ba4d3a72be724e9d5a24e3a7399f28e9c31a4148161d3afa99074e111a7ed386c697b4e16ea6ed38b2e93b4e3fba76d38b3d95b4e3cf666d384bd91b4e1af67ad3851596b4e2c566ad3849592b4e1a5672d3861594b4e3e5662d38f3590b4e1bd67cd38bf59734e3fd66cd3850d9334e2e3674d3864d9534e1ab664d38b9d9134e3ef678d384d59634e3eb668d386fd9234e195670d386359434e133660d3869d9034e3c5a7f53a951899babea7623d37a9cd8849ea72b410fee5dd4e11ba5753856e99d4ef32647538b2e9ed4e181a5b53a2899ad4e8846308aa5a9c2d4ce6a726c73ea954d4e10026353860990d4e146636bebea9c26c4baa70b5336a9c22cc7dd94d5384d89d54eca3a55539af09954ed2a6455385099e54e16a6595393639f94ad2a70c4d24a9c342ce2a738bf28a9c2334c2a71f7d20a9c2e944d217e5385a99794e19a66e5384599394e2ce6765385658bf1aaca708013329c26c48ca70c4d3d29c7d24b4a708c93529c332494a70c073929c2c9ca4a70b973129c335c84a708e93e29c20ccb8a70c333629c5f8c98a708133a29c254ca8a71f333229c2dc488a717613c29c5fe43fd1585385be979f2d0a71fbf2429c237ce0a70bb925f05414e1362605386a19014e2ffe7f93b0a497e4e9c0a6f939c6e93e4e16e27793841995e4e18666793851991e4e2ff27b938bf196e4e10266b93850992e4e17c67393846594e4e11a663938f9990e4e1b167d938b399764e7cf26d93a2e29364e128a7593845182172ab270ae932c9d047419d145939bf885862f32717232cc9c5974d3270c0d24c9d144ce32709ed28c9d698cc327258f20c9d678cfd2769a32f49c5e34dd27163b2749c78eced270a2b2b49c58accd27173b2349c7d6cf5270dfb2d49c78b4d52709ad2549cdb04e5276d112949c7c54c5271ef92149c2584f92708592e49d2f8cd9277f132649d07c4e9277ef12a49c8b3cc92731572249c7a84f1270a972c49c5edcd1270ca72449c35dce12717372849d6534c12709b92049d94741b6d7f13840097c4e189a6f13a58993c4e822677138fa495c4e11926713866491c4e152e7b138ff496c4e11d26b1391f287cca96270c4d3989c350ca6270a9d3189c7a7486270c773e89c33fcba27098f3689c28649a270bc93a89c2ee4aa271f333289c8f9415d1451394349e44ec14659138b3d9a44ec47a491385159c44e152a51138b9d9844ebe221e2ca089c26c4fc2709ed2f09d698cdc27258f2709d678cec27) (ReplayFast.packedGroup 6 0x53eb8b8598fae2fc643eb84099f7ae14265deb84899b7ae2d264deb8fa99d7ae2e6655eb8539997ae131645eb84499e7ae156659eb8fc59a7ae16a649eb8f099c7ae71ba51eb90a6987ae723a5858a0f5c2adcfdd70b372f75c5dd4ddd71e752775c35dcedd70db72b75c2edccdd7536b2375d8dacf5d738172d75ce6e4d5d70849170852bae189a72eb86a194bae16fa62eb848190baec5967ceb8be1973aec6966ceb8bf1933ae2d2674eb8b99953ae1ae664eb8579913ae139678eba625963aeb89668eb8f51923ae2dc270eb8bd2943ae3dca60eb8592903ae2eaa7f6b846697dae12166f6b868593dae1026776b850995dae1be6676b85a991dae69427b6b844496dae2da26b6b869a92dae121a736b92648d322a6d709ed31b5d61ac86d726d13eb5d89acbad7796b36b5c5a149ad709853ab5c3614aad7170532b5df94c8ad75e7d2f355e5aedcd6596b85be9a5ae19fa496baf3e9c5ae417e516bb165985ae71ba416b92dc9f9aec2fa5e6b9dad87a0adcd708012735c26c4ecd729972b35d47f4ccd72d112335ca644f4d70a132d35c7b4cd4d77e532535d85f4e4d717f92935d571416e1626b8400909ae189a7c6b8526971ae3efa6c6ba6a9931ae532e746ba8fe951ae3dc2646b8582911ae1822786b85b090172b0d708013435c26c490d70d433835c3114a0d70a453035c7a1480d70b853fd5c5ae4bf5709b937d5dab2c9f577fcb3bd5c7c0caf5709bd33d5c5af48f57732b3dd5c2e94b75754ab35d5c5f0c97570d5d39d5d32aca7576eab31d5c5f8c87570be33ed5c5e4cbb57095336d5c27cc9b570a8b3ad5c2f2cab57170132d5c79b48b5717633cd5c2d84b357241134d5c343493570a1338d5c7b44a3570b7130d5c334c835717353f55c2e44bd571f5507045baae10024eab84e99daae2e6656ab86b999aae131646ab8f729eaae2e4a5aab8b809aaae3fc64aab86099caae3c2652ab840998aae142642ab84899f2ae2f965cab85a99b2ae2e16508aa655c5b84e9570ba92d95552ae119664ab8665912ae159678ab8b65962ae3d9668ab8bf1922ae102670ab8509942ae2c2660ab8489902ae2d267f2b8fa997cae13a66f2b8b9993cae1ae6772b84c595cae1126672b860991cae16667b2b8ba997b2ab6571e6d3595c5a64965728e70f455ccae189a532b8bff98cae119a432baf3e9f4ae1c165d2b84859b4ae1a164d2b8b859d4ae2fc6552b8409994ae1426452b84899e4ae2d26592b8fa99a4ae2e66492b86b99c4ae1316512b8449984ae2da6412b8be99f8ae2f965e2b85a99b8ae3c264e2b842e9d8aeb456562b8b70998ae6942462b8b689e8ae1a1a0a88ad15c2004d45709b12515c5c04e4571fa92915c2d84c45717252115ce4b4f8570c112e15c2864d8571ee52615c7904e8570ce12a15c7b84c8570b192215c3694f0570b712c15c5d8cd0570e092415c2434e0570bf52815c7e54c057178d2015cfe8415b57fcb840097f2e13626fcb862693f2e129677cb86a595f2e169667cb8ba591f2e2fc67bcb840996f2e14266bcb8b0992f2e17c673cb8f8994f2e12a663cb849990f2e1c167dcb85899772e11a66dcb86e99372e3e6675cb86c59572e132665cb8fb99172ebd9679cb84669672e164a69cb8f729272e2f4a71cb8b809472e16c261cb8b149072e18227ecbbeb482d02bd9708013765c31349d970a4d3b65c2e94ad971ee53365c5c948d9717013d65c78a4b5970ba913965ab2e3efa4acb85be9cb2e120652cba9a598b2e100242cb84d89f32e189a5ccb8bff9b32e11964ccb86659d32e159654cb8f659932e2fc644cb84099e32e142658cb84899a32e1ae648cb85799c32e156650cb8fc59832e182640cb86859fd2e48225f4b8ba99bd2e16ba4f4b84669dd2e2d32574b859299d2e3dc2474b8b709ed2e3dca5b4b85b89ad2e2e024b4b861a9cd2e17220bd4a9a5ccd641a85634b840090d2e189a7d4b8bff9752e17c66d4b86599352e1c16754b8bc59552e119a654b85ae9152e3f3a794b85929652ebc96694b8b809252e16c2714b8b149452e2c32614b85569052e11667e4b85098322abc9708013725c30049c9716e13b25c5e94ac9751253325c2a648c971ee53d25c9044b4970b733525c284c949708133925c264ca497088b3125c3044849709e905565f12e151234a0ae25c2004d897504b0b805312e1002744b86a19512e16c2644b8b929112e3dca784b861a9612e17aa684b8f6a9212e3c82704b8b5185862a0970c4d3025c7f8c80971e133fc5c204cbf17091337c5c5f4c9f17170b3bc5c7ea4af17688b046659e2e189a478b86a19ee2e83e25b8bbf789ae2e459e4b8b98ab9ce2e9a16538b8bba98e2e3cea438b8f509f62e2f6e5d8b8f3b9b62e194e4d8b86db9d62e176e558b86bb9962e166e458b86509e62e1542598b969c9a62eb29a498b85f19c62e3fc6518b86099862e3c26418bb28e9fa2e2fc65e8b84099ba2e14264e8b84899da2e148a568b8f4299a2e170a468b8b5c9ea2e13725a8b84e99aa2e2e664a8b84c59ca2e1296528b84e598a2e2fa6428b8be59f22e16a65c8b85659b22e2e164c8ba8459d22e3efa548b9a179922e16fa448b84669e22e3f52588b8be19a22e3f3a488bad0a9c22e2fea1ea2a845c26c4c1170c4d2045c350cfe1717ff2f85c7c0cde1709bd2785c5af4ee1708cd2b85c78a4ce17085d2385c5f0cf6170d5d22c956c2eeea66b0bba8592c2e83e2730bbf7894c2e459e630ba68590c2e16ea7d0ba6059742e3d426d0b8bdb96fca9a171ea1054b5d42e1002550b86269942ed816450b84649e42e172e590b866b9a42e17ae490b851b9c42e152e510b862c9842e2eea410b86a19f82e126e5e0b85dc9b82e143a4e0b91b09d82e1066560b8b199982e2fc6460b8b099e82e11965a0b8ba59a82e4b724a0b8f419c82e2d06520bbe059882e16fa420bae0585f0af8171e750fab5702e2d7a0b56b605c2164b0154c0b84009d02e1362540b85809902e2ce2440b8f389e02e1a2e5bc2ac05d77ccd0170c772405c2004e017))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62fb20fddcbecfdf70db92f7dcf65cddf76149277dd08a4edf716312b7dc78c4cdf70a4d237dc5fb4f5f71e912d7dd414cd5f76d39257dc3544778572fb85db94bee2cea0d76b17dc5ee485f75b3d3e7dc9fe4b9f70e0b367dcfbfc43854cfb86dc9d3ee7b2e36daaa7dc2004c9f70c4d227dc350cf1f71fff2c7dc2094d1f70c25247dc2894e1f71e4d287dc3534c1f70ab7207dc36e4fef753bb2fbdc2874def71e1f27bdc59d4eef70d6f2bbdda5eccef7095323bdc354cf6f717e32dbdc204cd6f7085325bdc2bcce6f71ff329bdc312cc6f70df321bdc302cfaf71e4b2ebdc58c4daf727a326bdc9c9ceaf717512abdd65eccaf7174322bdc2c34f2f71efd049a565ee3f7a599ab4bdc26c492f7617b38bdc284ca2f70a531d4b585ee1362417b8bff9f9ee19a65e7b8f699b9ee11664e7b8b399d9ee1716567b8565999eeef76467bb23d9e9ee16e25a7b8bb09a9ee2d224a7b8f189c9ee1c12527b8629989ee2fea427b84099f1ee10ba5c7b8b799b1ee14964c7b8b0c9d1ee17aa547b85e487ef2c8f70d43223dc7b84f0f70b052c3dc5d44d0f70945243dc58c4e0f70a89283dc314cc0f70d0d203dc204cff7717c32fddc5bccdf771f2327ddc328c3da977bb84d895eee1a8667bb8b4291eee2ff27bbb8ffc96eee16e26bbb8be192eee3dc273bb8ba89e8aaa77709b131ddc5ffc87771ee53eddc35ccbb77177336ddc7dcc9b7708f33addc5f8cab770a1332ddc584c8b7709133cddc254cb3770cb334ddc5e2c9377099338ddc59cca377165330ddc78cc837716313f5dc78c4bd770ae9375dc5a449d770b713b5dc7b84ad770b05335dc5d448d770c113d5dc35bcb57709e9355dc5fa495771675395dc2a64a5770945315dc787c85771f6305ae5f2ee10025cbb86269b2ee83d64cbbbf0d9d2eeba7654bb8412992ee184a44bb84809e2ee1a9a58bb8f729a2ee2eea48bb86b99c2ee2ee650bb8fb9982ee11e640bb8f0f9fcee2fc65f3b85099bcee2c264f3b84899dcee1772573b84a999cee17a6473b86599ecee11965b3b84c99acee2ce64b3b8ba59ccee3c66533b9c6e98cee4b72433b8b419f4eeb1e60ce8ae9ddb8ecda770bb9269dd14ecea7709f72a9dcc8f4ca7738dd31c8514ee1002793ba476964eeca3a693b8674924ee15d2713ba702944ee2f92613b8b80904ee3cea7e3b8f54978ee89fa0df6b71dd9fac9c7757eb3b1dd046cac770801331dc31348c77775b3d1dc2934b4770ba5351dc32a494776f5b391dd236ca4770a45311dc7a1484770b853e1dc32e4b8774bdb361dc284c98770c133a1dc324ca8770a33321dc5dcc887708e93c1dc7b94b07717c9341dc5c04907716e1381dc2084a07716d1301dd4b0c807709b13fedc350cbfb73d4d37edc2dc49fb70c113bedc5a4cafb717e333edc232c8fb751253dedc3574b7b717c335edc5fd499854bdb84d89cf6e1a8653db84c998f6e16a643db86699f76e11665ddb8b599b76e14164ddb85c59d76e159655dbb26d9976e3dc245db8b709e76e16e259db8bb09a76e85b649db85f19c76e3fc651db8bf19876e102641db86b99fb6e3f265edb86f99bb6e2d164edb8f729db6e3da256dbbd6d99b6e2f8646db857e93692f5b70d432d6dc7ffcd5b71743256dc5fd4e5b70b0d296dc3824c5b70cd5069a50b6e10027cdb86a19736e2e026cdba2e29336e9eea74db85c89536e2d460e08b26dc304489b75af53c6dc23a4b1b70833346dc5f8cfeb548dbb0a49c36e9c0a50dba9a99836ea0a640dba814820cafeb70be32fadc7c4c7a996f5b842493d6e188a5052bbadd9d6caeb70c451d2b59d6e1002475b84d89ed6eb2b65b5bb49c9ad6ec5064b5ba7029cd6ea6a6535b85b898d6e1066435b85099f56e2ec25d5b8bf19b56e13264d5b8b599d56e2ce6555b84259956e17c6455bb6b49e56ec2361700acadc3134d2b70d4324adc2914e2b71e8528adc2e14c2b70cb920addde0cfcb7619b2f2dc2f8cdcb71fe3272dc304cecb71e132b2dc5f8cccb70813232dc284cf4b709132d2dc20ccd4b71733252dc35cce4b70af3292dc7fccc4b716d3212dc792cf8b717cb2e2dc2b2cd8b7170b262dc2334e8b70b252a2dd1854c8b71fc9222dc7b94f0b709e52c2dd8e6cd0b74f9b242dd5354e0b71f9d282dc5f0cc0b7599b202dc20d4ff370a352fcdc5d8cdf371f193e2553e6e189a779b86a195e6e2f7a679b859691e6e2f867b9b8b0c96e6e10326b9b840892e6e1232739b9a5094e6e1a1a1762b1cdc313487370d433ecdc7bf4bb37163536cdc30d49b371e353acdc5d0cab37599b32cdc2cb48b3716193ccdc2044f895599b84d89a66e3ffe499b85ea9c66e3daa519b860482032c337080120cdc26c4fd370c4d2f4dc350cdd371fff274dd6c6ced370a132b4dc5c4ccd370a33234dc5dccf5371ef32d4dc342cd53708cd254dc2c94e5374615294dc7f24c5371ee5214dc22a4f93717012e4dc2d84d9370b41264dc2e44e9370b712a4dc7b84c9370c11224dc5a4cf1371e932c4dc5f8cd1370813244dc232ce1370bcb284dc7cccc137080b204dc5864fe371fe92f8dc2cb4de371f9d278dc2464ee3717c32b8dc2034ce370d0d238dc7b54f6370c350bb156c6e10026b1b84d892c6e1326731b845994c6e1716631ba9e290c6eee2a7d1ba30a9746e10666d1b8f199346e2fc6751b84899546e3e26651b84799146e7a9a791bb0b49646e1822691b8bd29246e3dc2711b8b809446e16e2611b85c890f22823717750bef5f86effd65e1b850e9b86edfd64e1bb3f59d86e2fda561b860e9986e618e461b87059e86e12165a1b86859a86e2e164a1b8bf19c86e1026521b85099886e1226421b8b499f06e2e665c1b85399b06e13164c1b84499d06e1566541b8fc59906e16a6441b8f099e06e71ba581b84fb9a06e429a481bac2c9c06e3d0a501b85c29806e1972401b85b49dc52ffd717752ff5c28743c3d6feb850e93faecfd677eba3f595fae2eea090eb3f5c79d44cad47eb98639efae2fda5beb860e9afae1c164beb84859cfae1a16) (ReplayFast.packedGroup 6 0x28810f355c39ec1ce50e7a7b3836dac1cf08b92073c5ae4fecf436d0f9b57d9e3d6a6f67b8b3826da9ecf1fb5328e5dd9ed25a0db0abb3c59444c316767b8b38591a8ecf71670baf5ed9ed2ce1682adb3c5cecd6cf0a2b043552d9e1686736784ce94d9e1b3a1fdcb1b3caa04419d436784188cf1afacf0db12eb3c35acdacf093b26b3c2134eacf1f8d2ab3c2834682d65678bff9159e13c6796786f1827fab2cf2a813ed65a59e189a4967b8018c402e2cf5b0b28b3c5e64c2cf0dc520b3c3314fccf16c52f33c2964cccd6e6786a19399e2d0676678f419599e16fa27c0b333c31348ccf0d433d33d9e2cb4cf48673533c2d3494cf174d3933c2a74a4cf169d3133c7a7484cf09c33e33c370cb8cf09c73633c205c98cf0c773a33d58cca8cf080f3233de19c88cf0a1d12f35e19ea6a65867a4199a19e14265232a433c2004e0cf0c4d2833d069cc0cf1f492033c2324ff4f0c072fd3c2c9cdf4f0b9727d3c335cef4f0a372bd3c2a5ccf4f1e9723d3dae9cf74f1f692dd3d35e4974d6ba785dc8d95a974f1f6939d3c20cca74f0a3331d3c58cc874f17e33ed3c284cbb4f161336d3c254c9b4f0cb33ad3c232cab4f099332d3c59cc8b4f174b3cd3c5dd4b34f093734d3c2874934f25b938d3d594ca34f168330d3c2c147f7141a784d89fa9e1a865ea7b3939ba9e1af24ea785bc9da9e3ef256a78b4399a9e3f4e46a78b679ea9e3d5e5aa784619aa9e116e4aa78fbb9ca9e437e52a7840098a9e2eea42a78f3a9f29e2f5e5ca786179b29e2c5e4ca7850e9d29e4fba54a7a7029929e142644a784199e29e3c6658a784599a29e2d6648a785c59c29e2fc650a784899829e450240a785f19fc9e1c165f2784799bc9e16c24f278b809dc9e2dc2572795f082262ce4f0c4d2393c350cf64f51272d93c7d34d64f163d2593c78f4e64f16c32993c309cc64f0d172193c5934fa4f094d2e93c79dcda4f160f2693d149cea4f0c452a93ce95cca4f0a1d14cb5149e1002792799cb9649e143a692785dc9249ea6a67127ae5982a0aa24f08013093c26c4824f7c273f13c2c04bc4f1e713713c329c9c4f16a73b13c5dd4ac4f1e753313c225c8c4f0ce73d13c5b9cb44f0a1d3513c2ee4944f48ed3913c33a4a44f0ca93113d69f4844f5853233e5f09ee84e5c278bb79b09e2f6e4c278bba924cae84f08012a13c3134c84f41872213dca1cf04f095d2c13c2774d04f6dc72413c2094e04f0c252813c2804c04f09012013c3534ff8f0ab72fe3c33dcdf8f7bc727e3c2124ef8f0c492be3c2924cf8f2c0123e3df86cccf97bc7aee396f1efc366bc78bba92f1e3dca73c78f0f94f1e1ae663c78bb990f1e11e67dc785dc9e41abb8f54fb0f375b71e146261c6a6e3d571ceb8f71fb29435571e99f67606b2e3c78b48b8f173b3ce3c28acb38f0b9b34e3c5d6c938f163b38e3c3034a38f7ee32b0e5871ec30e41c7859b9fb1e2eea5ec78f3a9bb1e1aee4ec786db9db1e176e56c7bd7599b1e189a46c786a19eb1e2ffe5ac7a1b59ab1e188a4ac785229cb1e3d0a52c785c298b1e2d7242c784dc9f31eff965cc78b9b9b31ef68e4cc785269d31e3efa54c785d29931ea95644c78f819e31e995658c78b5e9a31edd5648c78be19c31e2fc650c785459831e179640c78f369fd1e2ec65f4792089bd1e1a1a4f4785099dd1e6942574785c599d1e3c324747842e948caf68f08012da3c3134d68f758725a3c5f8ce68f0d1329a3c5a4cc68f0d9321a3c7d4cfa8f09d32ea3c5cccda8f098b26a3d8e1cea8f08cd2aa3c242cca8f0d0b22a3c5c2cf28f08132ca3c284cd28f091324a3c224ce28f16d328a3c5f4cc28f0ab320a3c5f2cfc8f0b532f23c34ccdc8f1e132723d3e1cec8f52472b23c5c04cc8f1e292323c5b84f48f272d2d23cd284d48f0bc12523c2224e48f4b6b05445491e1002624784d89091e18027c478b209711e2e4a6c4785b09311e3f52744785a09511e18226447864c9111e19c278478f709611e1bd2684785b89211e95d670478ff89411e1c1260478f819011e17ea7f87af3e97e1e7ae26f87848685d8a9f0f08013bc3dee1caf0f0c0133c3c79048f0f1fa913965ee1e10025b8784d89ae1e2e024b8784289ce1e2dc2538785d88d282c70f0d4321c3c26f4fb0f1f032ec3d2bacdb0f0b7d26c3d8b2ca30d758786269561e1a86658787059161e1196798784669661e137a69878f819261e95d6718785be9461e3f3a17c2b0c3df86cba75418784009fa1e1a025e8784839ba1e160e4e878bba9da1e3cea5687849399a1e128e468785a39ea1e143a5a8785dc9aa1e91da4a8791ee913f2e50f0a313e5d54a1ec29262879ecb90a1e2c627c878f189721ec10e6c8798639321e2fda748787059521e1216648786859121e2e16788790e19621e2fc6688784099221e1426708784899421e2f9259d8b043c2004810f0c4d3f83d4d4cbe0f4e053783c284c9e0f08333b83c30ccae0f1e333383c264c8e0f08b33d83c5accb60f16733583c2e2c960f084b3983c5f8ca60f08133183c244c860f0be33e83c25ccba0f08f33683d941c9a0f0a4d3a83d8614aa0f0ca533115941edad24507b1419f01af20f73fb2c83c5f8cd20f0a132483c244ce20f09532883c2f4cc20f0cb32083c232cfc0f09932f03c59ccdc0f1e332703c96e4fa757607b1fd836daac0f08013303c26c48c0f09413d03c2a44b40f1ee53503c2dc4940f1e353903c5d4ca40f16833103c244c840f1ecb12dc5f01e10025c0784d89b01e17c64c0784a99d01eed721700aa03c3134c80f08532203c794cf00f3ffb2c03c5f8cd00f09132403c238ce00f0e0b2803c232cc00f1f4b2003dc00c11997ffb862697fee149a6ffb85d293fee3efa77fbb9fd95fee3dca67fb9e1391fee3ca67bfb9ffd96fee12266bfb847192fee3e961682b9fdc35cca7f760310fb958fee100243fb84d89f7ee1b725dfbb0a49b7ee7b2e4dfb8b189d7ee3c6255fb8ba8997ee11a245fba7b69e7ee16e259fb98639a7ee152249fb9de193812e3f7080128fdc3134c3f7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d7784a8935de189e757784be955de3e520838b2bbc26d4145d457784d89e5de189a59778fd79a5deb3a2497785dc9c5de143a5177991e985de14b24177949e9f9de105e5e779c6e9b9de11ee4e7785099d9deaa765677b4d6999de2ce6467785659e9de176a5a7785269a9de4b724a778f179c9dec50652778b86989de16e2427797b49f1de2ff25c779a938313ad8ef1eb5263bc5dd4e8ef1faf2a3bc28bcc8ef0a1d223bc2ee4f0ef48ed2c3bd9474d0ef2361243bc2ba4e0ef411d283bc2c3cc0ef0a79203bd6744ff6f0a592e9d57ede1b626fb7badb93ede2e2277b78f8895ede3ff667b785f391ede142e7bb78b8b96ede154e6bb7862c92ede9b6e73b78f5a94ede16ea63b78bba90edeae7a7db7864b976de14b26db7850e974ea9b6f32f506585d6de189a55b786a1996de16ca45b7be4b9e6de2f3259b786629a6de2d8a49b7852c9c6dead2e51b7be5b986de153a41b78b4e9fade3d3a5eb784e19bade138e4eb785e39dade3fae56b7863b99adec92e46b784079eadea63a5ab79bf29aade12564ab7857d9cade9f2e52b7867f98ade177242b7850e9e19af96f6a372e5bc5e04d96f17a1265bc331ce96f16272a5bc341cc96f1707225bd98dcf16f43372c5bc349cd16f0d47245bdfcdce16f1eb9285bc221cc16f32bd205bcbf9415f57f37b0a497cde71ba6f378f2393cdeae6e7737a59b85d1aae6f0c4d339bc26d48e6f47eb3d9bd9d6cb66f0a4d359bc32a491b54b378b869ccde3f1a5337995098cde17fa30a2a19bc26c4fa6f0c4d2e9bc2ee4da6f0a1d269bda6b4ea6f27dd2a9bcc8f4ca6f1e47229bd54ecf26f0a4d2c9bc284cd26f38dd249bc2ed4e26f6283289bc59ccc26f0acb209bc5d1cfc6f0b712f1bc96e4dc6f170d271bc5fe4ec6f2f692b1bce8bc128966378f5a918de2eea7a37ae9d968de143a0d26b51bc26c4946f67d7391bc35c4a46f0a07311bc309c846f09073e1bc2c1cb86f4c37361bc7ad4830d4c37a98e9d0de6fca54378495990de18d64437857d9e0de2d625837a7cb9a0de128e483784939c0de3f6a503785dc980de143a4037a4769ff5e19d25fd786549bf5e3e524fd7a27e9df5e190e57d7861882d1acfaf699723ebd4c74f7af37e52debc24acd7af1e2b25ebc31ace7af1f9b29ebc2becc7af16b121ebc7ac4fbaf09512eebc3244dbaf779726ebd3e5cebaf79d72aebc35dccbaf17b722ebc79dcfbb979d7b8eb9675e3f7e69d7a4999275e3f6a08deb8ebc2004a3af0c4d30ebdc35c83af164d3f6bc2534bdaf0dff376bc583c9daf0bb93b6bc2874adaf5353336bc284c8daf09933d6bc2d4cb5af08b3356bc5acc95af1673396bc2e2ca5af084b316bce37485af61853e6bdb5a4b9af3c01366bc5c0499af163b3a6bc2f8ca9af0a2b326bc5f8c89af1e6b3c6bc20ccb1af436d346bc8d8491af1f2904675c35e1a8650d78bff9835e3ffe40d7bf2b9fd5e121e5f579e009bd5e2c764f5785159dd5e3cd65757a1b699d5eeece475785679ed5e109e5b57865c9ad5e120a4b578f949cd5e13f2535785e498d5ec29243578fb49f55e71ba5d5784199b55e18664d5785199d55e2fc6555784099955e1426455784399e55e2f6659578b399a55e10564957841c9c55e11b2515784a29855e14c641578f918338afcaf0bb92f2bc2874dcaf3c01272bc58ececaf0a2b2b2bc79acccaf436d232bddd9cf4af323d2d2bca4f4d4af38dd252bc284ce4af0993292bc5accc4af1673212bc212cf8af4c572e2bc2ddcd8af6bed0bbb5315eaa767457b4f69515e3f6a645785da87d7a88af1ef73c2bc9f74b0af323d342bd54ec90af0a13382bce374a0af0bb5302bc264c80af16b33fcbc59ccbf2f084b37cbda7b43f3d4f97ba888250aef2f16d72bcbc78dccf2f0c8123cbc2734f72f16972dcbc265cd72f0b4325cbcf004e72f1e3b29cbc58acc72f09ab21cbc7d6cfb2f4a232ecbd165cdb2f0d3726cbc250ceb2f0c0d2acbc268c684165978b44899828b2f0bb93ccbd54ecb32f1fb50bab5a65e3d6a4997a0cb9c65e2dae51978f1b9865ec30e1696a0cbdba5cfd2f1e772f4bd449c136d6e97a61393a5ee2ce769786af9861aad2f1625334bc24948d2f17873d4bc23bcb52f0def354bc287c952f16b7394bd8a5ca52f1eb530c358a5e78024297ac9e878eaf92f6c972e4bc37bcb1216c97ac489325e178e74978feb9525e625e64978f5a9125ee2ce165ebc4bc7ad4cecd589784509a25efde27096a44bc5b14545d70978f509425e154e6097bf739025e16927f178fdb97c5e2d6e6f178b7193c5e3d6e7717865b95c5e2ffe671784bb91c5e14ee7b17868396c5e2d2e6b178b3b92c5ea62e73178f2a97d9aa62f0cb7318bc5a5c862f1eb73e8bd1f9cba2f16e3368bc5ffc9a2f6a173a8bc5bfcaa2f1eff328bc7f1c8a2f16bf3c8bc5dfcb22f0ca1348bc2a84922f4117388bc78aca22f092b308bcf4646fc941178bff9f85e7a325e178bff9b85e6fca4e1784959d85e18d656178b589985e3d62461784ef9e85e41ea5a17969c9179ad42f0b43250bc7954e42f0823290bc29dcc42f17b7210bc79dcf82f09072e0bcdf94d82f63e7260bd6534e82f092b2a0bc2f8cc82f0c13220bc784cf02f1e2b2c0bc31acd02f17e3240bc284ce02f0913280bc5ac4c02f1eb1200bc252cffcf0acb2ff3c5c2cdfcf0db727f3ddd9cefcf17372bf3c83d4cfcf09b92ee651f9e2ffe7be78b6296f9e138a6be7853b92f9e120e73e78b3b94f9e3caa292eb1f3c79ac87cf0a2b3ef3c58ecbbcf55e736f3c5ffc9bcf41e73af3cf464780155e78bff9979e1bc61676a2f3c5ffcf3cf1fc72cf3cd604d3cf4f6724f3c26e4e3cf16b928f3c2e3cc3cf57670fa75079e3caa3c00bf73c5ffcbdcf09ed3773c25dc9dcf1eb73b73c29dcadcf16b73373c7edc8dcf0cb73d73c341cb5cf16973573c5edc95cf1e773973c241ca5cf16773173d653485cf0de33e73c7954b9cf0b493673d7d9c99cf75413a73cdf94a9cf308b3273c24ac89cf0d773c73c78acb1cf0c6b3473dc39c91cf) (ReplayFast.packedGroup 6 0x526fb4eb989bef8de65aea137c2194acb97c6fb237971be3f6a0ae6b637c5c3498df546f3a37ca4ac2e39546f846e9f4f2c8df0b652237c84bcf0df37e52c37c24acd0df1e2b2437c31ace0df1fbb2837d2cf4c0df1fb52037c2ed4ff5f096f2fd7c7d7cdf5f47af27d7c29e4ef5f08792bd7c2a3ccf5f6c0f0f2751ebe3d627baf8b5896ebe18626baf841892ebe3c9e73af852094ebe2ca263afb60782a3a875f75413ed7cdf94bb5f1e2d36d7c24ac9b5f16253ad7c7894ab5f1e5b0ff2596be168645af85119a6baf35f0a592cd7d54ec11ed69af86d8926be9d5e71af8b88946be3e224db6b0d7d6f0c835f096d3f57cdb042e395eaf86749babe969e0ae8a757c2d94ed5f6caf2b57c789ccd5f16cd2357c2f34f55f0bdf2d57c5c74d55f651d2557d23b4e55f1fbb2957c33a4c55f0ae92157c24acf95f418f2e57df59c127d6cafbb17932beca5e74afa797952be6fca64af8495912be3c5678af8635962be3f7668afa59e922bebe5e70afae17942be959e60af853c902be2d627f2fa1b387ac2be5f16c53797c2964e25d4f2f86a39dcbe3c8e572fb28e99cbe91da472f8b869ecbe19d25b2f85749acbe3f1a4b2fa08e9ccbe2c76532f844398cbe1456432f853c9f4be15b65d2f97b49b4be48824d2f85439d4be15ba552f8f9485c1aca5f762f2297d98bcf25f16c52c97c2964d25f712f2497d54ec2e0d712f9bf2944be1256612f8f15904be18d67e2f8fdd978be2d626e2f8f58938be967a7e56bb17c5894ac5f0925314b598bed45e462f86a39e8be2e8e5a2fbe278791ad45f37e52517c24ace45f1e2b2917c31acc45f1fbb2117d2cf4f85f4a4f2e17d740cd85f096d2617c2b74e85f1edd2a17d971cc85f0c0d2217c7ab4f05f31e32c17c2314d05f16b12417df95c3d61702f8553940be12ee602f8b5b900be196e7fcf868397f3e2f6e7ddcb7e7c7ad49f9f0b753be7c5dd4af9f1e7533e7df73c8f9f17993de7c3164b79f0aa735e7c25dc979f16b739e7c32dca79f0d0731e7c5a5c879f5b0b04db5f73e8b9e5dcf8bd09b73e3ff64dcf85039d73e3d0e55cf8bc39973e144e6766a2e7d733cf39f4c272ce7d133cd39f08b924e7c5b14e39f0a7928e7d073cc39f0daf38a75073e9d9e7ecf8fd797b3e145e6ecfa96782c3a9d9f654f3b67d6b3cad9f46cf3367d0b3c959d46cf85739eb3ea59e0da6ad67c2f7cd59f52cf0fc752b3e2f3e72cf864794b3eca3a62cfa4769564a859f6a4f3e67c2b74ba755ccf85539b33e12ee4ccf8b5b9d33e196e54cf86839933e2d2e6f66a267d309cf19f754f2c67c36bcd19f1faf2467c28bce19f1e2f2867c2ee4c19f651d2067d23b4fe9f082f2fa7c33a4de9f0ae927a7c5ca4ee9f444f2ba7c23dcce9f0a5923a7c2b74f69f25292da7c9904d69f3ec7054d52d3e1002734f949e94d3e2f92634f850990d3e2e027d4f85659753e3d526d4f92dc9353e7b366e66baa7dc53caa9f494f32a7c247c8a9f0d273ca7c34dcb29f0c9734a7c2ffc8ecd494f85dc9b93ae29f0a3d28a7c589cc29f171720a7c78dcfc9f0a1f2f27dc59c1abd6e4fae9d9393e14b2764fa9279593e949e664f856e9193ed49e7a4f849f9693e931e0bdeb527d34f4ba054a4f8bcf9c93e931e1f9ea927c7b9cc49f498f05735093e15ba1fdcbe27d9474b89f48ed3627d6f0c989f23613a27c2ba4a89f0add3227c5c1c889f0ca93c27c22a4b09f28473427cfc44909f0e0b3827c284ca09f17e33027c2b2c809f094b3fc7c96e4dccd5f8f85a19be3eb21e4f8f85169de3e2c5a578f851e99e3e167a478f8b9e9ee3e117a5b8f84919ae3e144e4b8f8f139ce3e3e2e538f86df98e3e3efe438f85e69f63e12ee5d8f862c9b63ebd1e4d8f8f5a9d63e2eea558f8f3a9963e4fda458f85ff9e63e127e598f85ef9a63e1772498fa4769c63eca3a518f91b09863e15d2418f84009fa3e547a44fcaf47db43cdd1f748f2747c380ced1f0c432b47cca84cd1f2b952347c23ecf51f0cfb2d47c7becd51f0a2b2547c58ace51f172b2947c30acc51f1e6b2147c246cf91f166b2e47cf29cd91f16d92647ddd9c2d61748f84d89523e189a648f85ff9123e4fda788f85dc9623e647a688f949e9223e71ba708f85099423e16be608f8b399023e15967f0f92dc97c3e861e6f0f8f0793c3ed35a770faa9d95c3e149a670f85da91c3ec5067b0f849f96c3e16e26b0f8b8692c3e2ff2730f97b494c3e128a630f84828333a861f0a593e87c2b74ba1f4f11041e5b43e11724d0f8f3c9d43e14f2550f843c9943e17fe450f8fc79e43ed81e0cceac87c36c4d21f0b432487d7edce21f08f92887c33e4c21f0af92087c7a1cfc1f0d872f07c299cdc1f08572707c373cec1f0d2f2b07c32bccc1f0daf2307c32dcf41f0c592d07db1dcd41f580f2507c22e4e41f1e792907c29e4c41f08792107c7ebcf81f0b0f2e07c313cd81f323d2607ca4f4e81f6bed2a07c27e4c81f38dd2207c284cf01f09053cd65603e1002680f86269203e8aee700f87019403e8dee600f852c9003e11ee7ff7ad7b97fde188a6ff78f4293fde170a77f7865c95fde189e67f7b77b91fde3c5e7bf7b2bb96fde145e6bf7a3f592fdeb2b673f7843694fde149a63f785d290fde19527df7a5ed977de14266df78609937de192675f78519957de11d265f78be4917de2e0279f78f60967de2dc269f78410927de12a271f78b58947de10d661f78515907de1bd67ef78b8d97bde3cd20938b77bc30c49def1ffd3b7bc5ac4adef0b39337bcc35c10d546f78be29ebde9de27950ad7bd8524d5ef38dd257bc2004e5ef082f297bdfddcc5ef30c7217bc3074f9ef17ed2e7bc382cd9ef090b267bc342ce9ef170b2a7bc5f8cc9ef0813227bc284cf1ef09132c7bc5a4cd1ef1733247bc29cce1ef098b287bc2accc1ef1f8b207bc784ce1657f77a70297ddea6a66f77841993dde142677778bf195dde19a66777845991dde15967b7785f196dde10e66b77851792ddeae6e73779f3c94dde3c5e63778b8690dde42c27d7797b4975de6542)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5fbf85dc9befee57e4fbfa22b9defe780257bf8b1d99efe3c7647bf85159eefe2c565bbf85d59aefe3cd64bbf856d9cefe135653bf8bb598efe3eb643bf86fd9f6febd7e5dbf8ba29b6fe198a4dbf84ee9d6fe1bba79beaadfc5fc4cb7f7eb122dfdb374684179bf8ff0966fea1be69bf8666926fe16da71bf8606946febf3a61bf9d60906fe3f2a7ebfb36e85f82bd7f1fe1375fc59749d7f1fdd3b5fc25b4ad7f3d63335fc30348d7f36c13d5fc26b4b57f0a05355fc7c54957f174104705cafe14b252bfab6a98afe100242bf8bcf9f2fe9ece5cbf8fda9b2fe91da4cbf86749d2fe15d254bf8be4992fe2e0244bf8f549e2fe8c325a7cac5fc7f84fc7d68bf8ff0922fe3d6a70bf85ba942fe2eea60bf8f3a902fe3e627f3fb99f97cfee29e6f3fad9f93cfe1902773f84c095cfe967a673f85d091cfe10f67b3f8b9585aaab67f4767359fdc59c967f0bb925275ccfeea7e7110a99fc27b4c67f653f219fc7ad4fa7f0b752e9fc5dd4da7f1f31269fdb5ccea7f0cc52a9fc2964d32d653f8ff0914fea63a793f9bf2964fe545e693f8495924fe2d8a713f8655944fe15f6613f85b2904fedc7e7e3f8640978fe13020ba0b71fc28749c7f0c1d3b1fc5fb4ac7f463f331fd3e5c1bfd463f86269e8fe119a5a3f86859a8fe14264a3f85a99c8fe71ba523f9afa988fe9f2e2e5ca11fc3134f87f0d432e1fc2a74d87f169d261fc7a74e87f09c32a1fc271cc87f0bc7221fc285cf07f1fd72c1fc32bcd07f0def241fc7dfce07f0c77281fc3164c07f6497201fd4c74ffbf75412fefcdf94dfbf092b27efc78acefbf1e5b2befc2beccfbf596723efd4f7cf7bf09ed2defc2874d7bf6c9725efc33fce7bf16c527cb54f7ebbbe63df867f90f7e3cf27ddf984593e5abbbf0bb936efd577c9bbf165f3aefd5b54cbbd55df852c9977ef0ce080ea2efd7e3cf3bf09ed2cefd757cd3bf09c724efc2f1ce3bf0a1728efc7f5cc3bf0caf20efc37bcfdbf1f7f2f6fc31dcddbf0c59276fd925cedbf531d2b6fdd504cdbf37e5236fcaa04f5bf308b2d6fc24acd5bf0cff256fc78ace5bf0c6b296fc2ee4c5bf3c01216fc58ecf9bf1e3b2e6fc28acd9bf162b266fc79ace9bf0dfb2a6fc5b7cc9bf1fb5226fd037cf1bf16c52c6fc2314d1bf165d246fc7f74e1bf096d286fcf58cc1bf0c0d1b605037e10027f5fb8b797d7e3d626f5f8b5893d7e86da775f851f95d7eeece675f85a791d7e19fa7b5f84c796d7e177a6b5f854192d7e1296735f8ba594d7e2fc6635f8b0990d7e17c67d5f8b198bc5ababf080136afc31349abf0d433aafdbf3caabf779f32afc28f48abf163d3cafc78f4b2bf093d34afc5b0c92bf0c2738afc589ca2bf171730afc78dc82bf0daf3f2fc287cbcbf1f43372fc79dc9cbf75413b2fcdf94acbf0c59332fcc22c8cbf092b3d2fc37fcb4bf1e2b352fc31ac94bf0bb9392fcf004a4bf163b312fc28ac84bf1e6b3e2fc377cb8bf1fb5362fc2a0c98bf094b3a2fc352ca8bf174b322fc5f8c88bf08133c2fc584cb0bf0be3342fc5bcc90bf080b382fc58cca0bf599b302fc33a480bf17253fcfc5c04bf3f0aa937cfc233c9f3f087921b65de7e1362579fb64f99e7e2f42479f86b89ee7e3ff65b9f85039ae7e3d0e4b9f8bc39ce7e144e539f848398e7eea82439f9bf29f67e18b25d9f95409b67e61164d9f84959d67e124e559f8f159967e18d6459f8fdd9e67e1772599f86069a67e109a499f8b1d9c67e3c76519f85159867e2c56419f8f359fa7e1bf65e9f8b239ba7e128e4e9f8fda9da7e91da569f867499a7ed53e469fb8b79ea7e2d625a9fb94f82d1ad53f16c5254fc2314c35d729f8f5894a7e86da629fbbb390a7e190e7c9f8f839727e2d524a48b64fd69bc993f589f3a4fc5e04a93f1f81324fc789c893f0d273c4fce2046115589fa88f9a27e14ce489f842b9c27e1b9e509f86979827e175e409f865b9fc7e3f5e5f1f98459bc7e18b24f1f8f3c9dc7e2e76571f865d99c7e1456471f8b959ec7e10d65b1f854d9ac7e2c764b1f85959cc7e3d62531f8b5898c7e4a52431f8fc69f47e14b25d1f847b9b47e145e4d1fa28f9d47e105e551fa48f9947e2e1a1e2ea28fc32e4f23f1eb92c8fc313cd23f576705875247eae6e711fb0a48e372a23f0db1308fc2d0c823f4c1f3f0fc2cf4bc3f173d370fc7c5c9c3f0bff3b0fc79e4ac3f1643330fc23ec8c3f0afb3d0fc7becb43f0a2b350fc24ac943f172b390fc79aca43f093b310fc59ac843f1f8d3e0fc2134b83f16b1360fc262450494c1f86d89d07ee03e541f84209907e1882441f8b889e07e3e22581f864b9a07e1962481fadb38c22ae03f7541280fcdf94c03f092b200fc78acffdf0c6b2ff7c7e6cdfdf1fbb27f7defbcefdf0b1d2bf7c3474cfdf1e1d23f7c34dc875d7befbb1796fbe1b626befbdb792fbe2dae73ef864094fbe130263ef84e690fbe3f9a7def8b4b977be1a6e6def862c937be3cf275ef8f58957be2d6265efb577917be2e8a79ef84ee967be1bba69ef86ab927be780271ef8b1d947be3c7661ef8515907be2c567eef8f3597bbe15b66eef84d593bbe3eb676efa51195bbef5de66ef8bf891bbe141a3420bd77c36c4b5df098932cb5abbec9de4aef85069cbbe2eae52ef86ab98bbe1b6242ef9e009f3bebede5cef8b1d9b3be136a4cef85159d3be11ae54ef8f358af1ac9df084d2277c58ecf1df1e3b2c77c28acd1df162b2477c79ace1df1f5b2877c355cc1df6f6f2077c235cfedf476f2fb7d4c8ca3856f6f86d893dbe2fa2776f84d295dbe2fe2676f848499db28edf09b50bab5edbe61165b6f8fdf9adbe1aee4b6f862c9cdbe82de536f8baf98dbe7802436f8b1d9f5be3c765d6f85159b5be2c564d6f8f359d5be1bf6556f8bef995be181a456faf379e5be136a596f869f9a5bee2de496f84629b1bae2df0db128b7c7ac4c2df656d0b58505be2d8a7e6f852c959babcdf61af3737d470c9cdf08c53b37c2b74acdf1eb13337c5ac48cdf0c913d37c2544e1ad5a6f87019a9bee05e4a6f862c9c9be1772) (ReplayFast.packedGroup 6 0x553b0f7b6f5063ffedd41853fa75063d8eed418ff3b96035a8337c706bd735061b628d418bffbd5063ffeb541dc20b5506b29a9541f120b9507b282a5418f78b15062ece85418ff3be5062c2eb941cd208245bb28317ff4ca0c7ffdd283d14154a0c31bd92830cef44a0c5bbde2830bef58a0e69043fddd1418400a45062ffee1418fffa8507d482c141853fa05062cfefe4184bfaf9063d8ede4186eba79062e5eee418b9fab906193ece41852fa390614aaf641843bad9078882d641ba4ca5907df02e641bc9ca9907c882c64185d2a19063efafa418674ae90615d2da41b9fd888fb34830de346c07a907a482aa4186f1b29076882f240c520ff604148df241853bac9063f6e8380e920c5ffd2483b4410b3b789061002a2418524b0906fff68241aa03bf107eb02bc418b18b71063c629c418bf1bb1062ea2ac418468b31061ae68c4184a5bd106ac0e1700da20f1105a883ef814a20d463dc88308335220ca6fd0081c4419c6ea1106532ef8418fbe9a4e370830be36c20c304d30831e137420c5f8d50830a136420c244d1083094b7820c2b2d6083170b6820c96e4f6cd90418b18b81063c62a04185e0b01063c821700c020c58cdff03219b5fc0c584dbf031f7d4fc0c5d2c2d05ef8186a1abe062ffecf818ba1a3e063ec6f78185beade067ff6d7818b41a5e061296e7818ba5a9e062fc6c7818b09a1e0617c6fb818b19aee07eb02db81d5c0a6e0615c6e380f5c0de6bc196dab818fffb2e07e7028b81a8c7821dbe703d38159c0d463c14edd3818bffa4e074702e381a8c7859db4703838161c0d463c3f6d838185a4be603fb030db15ec0c5ffdbb031fff4ec0c37c5db031ec756c0c5f1d9b03082746c0c2d25dd01f5818b18ad6063c62d5818ba8a560611a27c06f2c0c375d4b03172f62c0c5cfd0b03521d064f7e607dd02b9818f8fb6606153e998184cfba6061b3ea9818623b2606148e89818bb3bc6063caeb1818be7b460618de91818f5bb860618b2a1819963b06063d6a81818bbabfa064a96be8185cfb7a06163e9e8192958eb1bdd0308015740c26c59d031e554740d177ded03423f5b40e8205ad0317a14b40c7e85cd0308615340c31858d031ffb4340c281df5031e875d40c5e1db5030c274d40c289dd50309075540c3165950378974540d4c75e50375415940cdf95a503092b4940c78adc5030cab5140c31ad850309eb4140c586df9030d1b5e40c226db9031f9b4e40c796dd9031fbb5640c5ded99030afb4640d659de903d4815a40d0f7c124dd4818701a52061772e481f040a9206f92ec481852ca1206160ef88193eeae2061426d88184c9a62061166e8818b59aa20660d2c88184c2a22062f0af081854cac2061432d08184aea42062f3a0bdcf040de9fc2c8da081f380b02062f328081862cbfc06154ebf0184bbb7c062d6e9f01865bbbc061a0eaf018b4bb3c063cee8f01afb3bdc076c02b7019517b5c06ea8297019845835dbce031fe15380f0c058e030cc74380c589df6031f015d80c5a05b6030d074d80ee405d6031eb55580c5dd596031e754580c349de60317475980c351da6030a1d4980c2ee5c60348ed5180d9474bd5dc301d880a0c061b9efd018477af406143edd018b0fa74061502ed0186c0ab4063d9acd018be6a34062d6ef501c280ad4078a02d5018f5aa54062eeae501b888a9406bb6e091ee280c7f85720185018ff0be407d202b9019bf2b640612569901865593ffbd2031fe15480c2dd5920317754480c2e85e203473f0b8e6c4061686d1018511b8403220362f70400784072c02a1018553b040612ee81018b4bbf8063ceebe01eb00b7806a63a9e01baa0bb8066fcaae018495b380615f68e01db00bd80687be0d76db00c380ce05dd6018f5a9733b2c03a2017300c2f9d4c0316d76300c36fd0c03ba017d00c7ad4984dba01a98eb6806ea829a019bf2ba8061256aa01857db2807c4028a019517bc8062d8ab201c900b48069f2e1fbec900c380cd3ade20198459675b44030db16100daffd040308417e00c5c4578031f116e00c5c5d38031f177600c220558031e816600ddffd1803e0017a00ec00568030c976a00c2ee52803b8017200c2ac548030a796200c21e508030da77c00db03c2f4db8018ff0b600610d698018535ba0061456a8018695b20062e7688018555bc00655020ba0d800c79e5a003308b4800d6d9c1561e0018ff0a8006545ec0018b62a000615627fff853597ffe1a566fff855593ffe16ca0ba0bbffc7ad4afff177533ffc79d48fff0c973dffc2874b7ff0bb929275affe16864bffbfbf9cffe2c5a53ff851e98ffe167a43ff8b9e9f7fe2d9a5dff85e69b7fe9b1e4dff85af9d7fec9fe55ffaa7f997fe17fe45ff85dc9e7fed9fe59ffae7f9a7fe143a49ffb0ff9c7fe14f251ff843c9143ac3ff09b120ffc3134fdff430f2f7fc783cddff323d277fc9f74edff69ad2b7fc7f24cdff38dd237fc284cf5ff0a4d2d7fc22ccd5ff1673257fc2b2ce5ff6283297fc96e4c5ff393f217fc2dc4f9ff17612996573fe16ca171cb67fc36c499ff0bbb3a7fd63fc3f7554ff8f3c8590ac9ff0db1227fc23ecf1ff0afb2c7fc28acd1ff092b247fc79ace1ff093b287fc7e34c1ff084d207fc323450497f7fa99f97dfed17e6f7fa98e93dfeea82777f9bf295dfe1256677f8f1591dfe19567b7f863596dfe13d66b7f8b0d92dfe1a36737f844d94dfe3f36637f8fdd90dfe2ef67d7f857d975fe16ca6d7fac5f935feacfe757fac48955fe198a657f8b62915fe14b2797faf3f965fe7802697f8f1d925fe2c56717f84d5945fe2ed6617f8fad905fe1bf67e7f860696b72bcff4f97373fc357c9cff175f3b3fc2ee488ad567f9845999fef4fe467f86af969faf4ff6a7f263f569feb8fe6a7f8b62929fe7802727f8f1d949fe2c56627f84d5909fe3eb67c7f86fd97afab8ff5fbf363fc5d7c98ff3c013a3fc58eca8ff1e3b323fc28ac88ff162b3c3fc2eacb0ff1e6b343fc2b6c90ff09ab383fc5daca0ff1f5b303fc37ec80ff7dbf3fdfc2964ada9)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff5730c7ffd9cc3da614730c291decc31ec75b30c209dacc30de34b30c341dccc3fd815330c31658cc30a494330c2875f4c3c7415d30fce841a8dda618bffa69863ffeea61ce30aa986113eca61864fa29862d3ef2618f4fac9861b3ed2618bb3a49863caee2618be7a898618dec2618b2aa09861bc6fc6194a5af18616eadc619bf6b918338c317ff7630c7ffd58c3d9a16630e918518c31fe77a30c245d68c30de36a30c2d9528c326f57230c21657b41a4618bffb11863ffe8461c430be1862ddeb8618ff7b61861bc6986185b2ba1862d6ea86195a2b218618b2bda0c430c5ffde0c31fff5830e0185a0c30dd74830c30ddc0c30de35030c2d9580c393a10b4b601862ffeffa1cad0afe87af42dfa18f7fa7e862d5eefa18f5fabe879342cfa1842ca3e862ffef7a185baade865b22d5a0ebd0c378d2f43bba173d0c2d958f41a7a1852c9e6438f433b4543d0ef685f7430c590fdb6ee874742dba185d7a6e8616caeba1842caae86196ecba1850ea2e879a82f6c0f9d0ca1fd674348ed69d0de87419d193a1862cb8e86143abda0d1d0e76858743dda141d0c2165fb430b655ed0f3505b781dda193f6825db3b43c9a176d0dc59d5b43085966d0fd6851b430a1d053b7d68616ead5a0dad0c2165ab43cd4157e0656862ffee5a18fffa968614fec5a18b3fa168612fef9a18b97ae6862e7e521cecd0c5ffd33431fff74d0c315553430a550b3f72687f14289a1dd50bc6874342b1a18b71b46862ffe91a18fffb868615c6167ed0d0c5ffd83431fff40d0e2285fd4317ff5f50f0a85bd43f6a14f50c78fddd43cea15750c31642cedcea18bffa3a865b22cd40fb50df7756d430c596b50f1a852d432a2f7350c27b54d4356d57d5071a86143a86a1852cbea879a82a740dd50c2d0db54317ff4d50c7ffdd543099d5550c5dfd95430a7f4550c378de543c2a15950d2d9da543ffc14950c5e65c5430c0f5150d54ec14edc2a186d8a0a862cf6fca186bdaf2876942dca18515a72861a56eca18646ab2863cd6cca1869da32862fe2f4a192c7897136943167b6a50c35ed29430a2b7250c34ad49431e6b6250c34ed0943258f0fc67e2863faab8a1842cb62862ffe98a18fffba287e142a8a18b86b228614fe88a1a90e859fbe1430b435850c5ffda1431fff4850f6c85c1430d9d5050c2e758143177f4050c29fdfe430de35f90f5c85be4309ed4f90ebf05de4308655790c26559e430adb4790c9705ee430a2b5b90c79247cb9d72193d2a5c869122ad40f390c20054e4309b16390c5a450e431e9139c87ec861ad6bb2192c79f59bb64317ff4d90c7ffdd643bc215590c59fd964316774590fe485e64385215990c2195a64316e34990f7485c64337e55190c24ad86431e2b4190c796dfa430ddb5e90c7f6d8a41dd2192c7a74863c92ed218f35ab48612d6cd2186b5a34864242f5218515ad4862c56d5218495a54862cb6e5218beda94861bb6c521cb10830530a430a1d57e07e4878c42b9218666b6486135a99218b71ba4876f82a9218f8eb248610ca8921f710bc4864b1eb1218f24b44863cd6912184b5b84861ad6a1219090b0486145681218b15bf8861256be218b2db78862fb69e2186edb5883dc4337e55710c24ad9c431e2b4710c796dec430ddb5b10c7f6dac431fe54b10c2d55cc430cb55310c28847d89c6218b71a1886ea82fa21dbe0ae8863c5ada21844ea68861adaea21f110aa8864b1eca2184b5a28861ad6f2218b15ac8861256d2218beda48861bb6fc20f110cdf954443092b6110c376d04431fdb7e10c2d5484ddbc21c410b708770429c21a90ebb0861bc6ac21baa0b30863c5a8c219540bd0862ccab421846eb50861ada9421d210b90861b8a5bc2d210cdf958843092b4210c376df0431fdb18e16e086ccdad82186f1a6086a63ae821baa0aa0863c5ac821846e971a31043e0217810c27b56043666d6810c378d20430a1d3eee780877f82a02186f1b0087bf828021efa08a8bbff830a5921276ff06ccdadfc1868eabf033f8308a177e0dc25cead9afc18bffb3f078f828fc18b3bbdf078e8297c0dbe0c2eedaf833ccf367f65f061002e7c18bffa9f06d97e09dee3e0c2b8d0f831fff7de0f6f057783097f5ea076f061b629bc185a1baf063fc2abc1cce0b2f063dea8bc184fabcf061beab3c18563b4f063dae93c18677b8f06157ea3c18bdfb0f063ee283c1844fbf706107ebdc1862fb77063caa9dc18f3abb706171aadc18b1db37063c768dc18515bd7062c56b5c1856db57062e7695c184d5b97063eb6a5c19b1db17063c5a85c1852ebe706122ab9c18b8ab67063d4a08e0cce0c2d0dd383f1c154e0c588d9383838144e0d6cf417bdf1c1f0e0ac7062c2ed1c1c1c0a4706b67a0ae6f0e0fdb054383169f60e0c291d03831e577f60c5f3d7d830c6f6f60c7add3d830d1f7760c2c7d5d8320c76760c59551d83252b1c257db063caab6c1c560b5b0614ee96c18b1fb9b063cbea6c18b86b1b07758286c1852cbeb06aa760c0edd60d2d9db5830d7b4d60c34add5830d3b5560c2d2595831e750fc662b061b62f2c185a1acb074182d2c1ec60a4b0619f2e2c18b7ca8b0610aec2c186e7a0b063c5efcc18417af307d702dcc18b86a73063ceaecc199a0ab307198259aee660c25b43c598cc1856ebd3062c76b4c1869db5306145694c18695b93063fd6a4c186bdb13063d3284c18feebe306107ab8c18bb68936bb183e8c14c60f83058181e8c1c860aa3061b8ac8c1852ca2306ec5ef0c1857bac306ba76d0c1995f9371b21834d3d310078307be82ff40d060d733ce05dc0c1c1c0a0306b67a179effa0d740d7e830add4ba077d0614b29f41c1a0bbd071e82af41dba0b3d06925e0d06c7a0c5a5dee83553b04cb6dd06e2ced741b817a5d070702e741ad9e9d4eb4e83553b06fb71d06189a874185f1bed061826bb418f09b6d062fc69b418509bad061226ab418419b2d0612968b418565bcd062e16b3418674b4d064b7293418b41b8d063d06a3418536b0d0641fe08ccc1a0c26ddfa83) (ReplayFast.packedGroup 6 0x825184ebbf14617aebc518bebb7146106e9c51851bbb1462c6eac5186f1b31463caa8c51f5c8bd146a63ab451a685b5147d0a29451842cb9146625ea451854bb1146177284518fb4be1461066b8518bf1b614619669851850ea1e43d0a309ed5428c2a5d90a30c594428c2ee5e0a31f695828c20cda0a30a334828c58cdc0a317e35028c284d80a316134028c254dff230cb35fc8c232dbf2309934fc8c59cddf23174b57c8ce3759f2325b947c8e1e45ef23d7915bc8c7ed416add7918b41a5e4612aee791ab6aa9e463d2ec791b0d39594b0f230a597dc8c7a5d772356536dc8c7b8537230b05044c7ae47ca220956d5c8c313597230d4345c8c5ffde7231fff59c8f4645a7230b4d49c8c3275c7230a9d51c8c5a7587231e9d41c8c370dfb2309c75ec8c2f1dbb2308174ec8c285ddb231fd756c8c32bd9b230def46c8c32fdeb230b7f5ac8c7dfdab230c7f4ac8c2a7dcb23589752c8c378d8b231e5542c8ec645f32308595cc8d925db323531d4cc8e2645d323312f54c8c31dd93230a1d2aef6264613daf191b6ef831db63230bb9063b74646189a919186a1b86462ffea1918fffb0647b12281918fa6bfa462c7abe918f1eb7a463d869e918613bba461a2eae9186d7b3a46177e8e91847fbda462c9ab69184a6b5a462dfe96918f3fb9a46133ea691ac4bb1a461bc686918f2abea4610b2ba91cd48b6a4617721e76cd48e8a45d5230a595548c79dd952383814548c583de5230a495948e4a45a5230c7506ef64a461002e291850e9249b4523b8916148c200505232a2f7e48c27b579231e776e48e0e0539230a497648c29d559230a836648c252d1923174b7a48c7d2d692317e36a48c584d292309137248c2f8d492316336248c794d092323617c48e410415d1b8918f5a9c53bb12309b14c48c350dd12317ff5448c7ffd9123ac114448c25e5e1230d795848c2de5a1231f794848c5a1dc12309875048c7e9d81230c674048c7e5dfe2316cf5f88c7b3dbe230bcf4f88c24bdde230b2f5788c22bd9e230aaf4788c26bdee2317b15b88c31c5ae2308c34b88c2b0dce230de35388c79558e2322cf4388f1445f623a5115d88e6c45b62317993ce866c479622eb119517aac47ca221fcee588c2965162308b77988c7ddd6623293d6988c284d262308b37188c5acd46230b8b6188c212d062322817e88c2d857a23ad116e88d38153a2308337688c5f8ddc21ad118bffb344617da8d11840ebd44616bab511842eb54461932951186b482063ca231eb538b369446177208b6e288c27b50a239c117c88fb045722375416c88d0c753223531d7488c22dd52230c596488c2ee51223ce117888c296562231f776888d3815222353537088c20cd42230a136088c5f8d022308b37f08c5acd7c230b8b6f08c8a053c230b617708cb0055c2308a9349973847cc228e118562bd8464b1eb6118f35b58461456961184fdbf043cc231fcf5308d5b558c233c014308c7dddf4231e3b5d08c3035b423165d4d08c58add4231fdd5508c37ed9423096d4508ff045e4231e2d5908c3015a42309ad4908c343dc4231f155108d4d4d84230bc94108c2584bac5fc118b2eaf046c1bedc11e66087f7338231fb506177b046e2ce1fced608c200598230c4d4608ea045e82308255a08c3095a8230b874a08c599dc82309015208c3535882331574208c2addf0230c595c08c2ee5b0230a1d4c08ddbcdd0231fb50f376a0462ffec8118fffa204775c2f0118f08ac046100ed0118b93a404610cee0118f33a804616cec01186f3a00462fceffe1860baff863c2edfe1858ba7f861bc6efe18f2aabf871fc2cfe18f508329b1fc30ca77bf0c31656fc30bb96bf0f5b852fc3fae173f0dd5054fc3531d63f0e5b850fc30a1d7df0c2d2577c337e56df0c24ad37c31e2b75f0c32ad57c30c6b65f0c27ad17c3161b79f0c346d67c3089b69f0c7e6d27c31fbb71f0c5ded47c3d5e161f0c331507c30a597ef0c5a9d7bc327dd6ef0cb10d3bc30a1376f0c2b2d5bc325b966f0c7a0d1bc30cbd7af0c30356bc3165d18f17578670d295e1e8f0b978619cea5e1a476b178619d285e18fb3be786adaab9e1bd3fb6786ba0699e18b53ba78611baa9e18f6eb27863e5289e18606bc786b4c6b1e1a1b682e9ba3c30c4d48f0c21e5c3c30a7950f0c2e9d83c309a740f0dbfb5fdc30ae95f70c33a5bdc30c294f70c5aa5ddc308cd5770ce9fd9dc30d0b4770c284dedc30acb5b70caf3c19cdd6e18fda8339b2dc32a817370d225d4dc386e16370c3715fac186e1b1b38e1a3f5c371670fb36eb8799c2dae1d970a6b863d6aeae1ceb0aab861772cae18bdca2b8785c231b0f970c58ac3e35b2e18fffb4b8759c292e185dcb8b862f72a2e1843bb0b862ffe82e18b3bbf3861bc6f240de70c36c5b9c30b434e70c7bd5d9c309f505c66b387a9c29d60e670c7ffd19c308a17a70dc25d69c316c74fe07538749c294e18bffb93863f6a09ded270d5cc589c30b434270c378df1c3c3615c70c348db1c30b234c70c5f1dd1c316175470c2b3591c30dcd4470c5a7de1c31e555870f1d85a1c3ff614870d2d9dc1c30dc55070c2d9581c3171d4070db3fc3cbdff618b3dafd861456df618f35a7d864b1eef61c7b0abd862c7ecf6186da87b7b1ec30db17bb0c59ed6ec30d7b6bb0ed2852ec30a2b73b0c34ad4ec31f0d1ee271d861b62876193d2bed869122bb61eb90b6d862cf69b6186bdbad861456ab618695b2d863cd68b61869dbcd86109ab3618506b4d863dbe93618bf8b8d861b6aa3618f86858fb86c3bd6141b0c7ed419bdfd619d078df937ac30a7541c07758614b22868ceb0c5ffddac31fff56b0e05859ac308c746b0c5b1deac30dc75ab0c7f1daac358974ab0c378dcac3090752b0c31358ac30c5942b0c2875f2c3a1615cb0cc1a5b2c316934cb0c264dd2c351fd54b0c5f8d92c30a1344b0c382de2c308cb58b0c28cda2c30b4b48b0c96e5c2c3e3410674685863f12c1618524be60302c39fc17f30fb9857cc39e616f30c2d956b419e61850e826dbdcc3))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe871fb188243b50e3be516438f758510e3090f7838cf65d60e361496838e440520e3b6317038c21d42fbda0718518a0e0380e30b654038efac5ff63b2b15fd8e3ec5bf6309794fd8c261ddf630c6757d8c7b3d9f63092f78a863ec61b62f7b1f3d8adec617e2d7b1c1c0a5ec610ea0a2ef3d8feec54f630cef63d8e0e050f63087504b77eec73762bbb1c520b6ec610ea0d46cdd8e46c5d7630db155d8f66c59763f3b145d8c7bc50701f3b1d1d8acec6a63ad3b1baa0a4ec66116e3b1e5e88a8bb47630db161d8c2d0d07631ef57ed8c27d57b630df56ed8c7dc53b630af176d8ef3855b63163b66d8c78ed1b630a2b7ad8c58ad6b630bab6ad8c2b6d2b63173b72d8c26ad4b631f5b62d8cc22d0b63a7a17cd8eab4573634b910f16766c610ea99b18573ba6c619bea9b1baa0b26c6611689b19517bc6c61b8ab1b18b62b46c6966e81b0c8d8c317dc363f15150d8e0e05836308750573606c610eafeb18bda87d7b7d6309b16f58c5e853d6309717758c7fed5d631e876758c5e1d1d6308c77b58c271d6d630c276b58e85852d6330697358e0e054d63531d6358dd5050d6316937d58c264d75630db96d58cc22d356317e37558c284d5563dd616558c382d15630a337958dd924160db2b1de58b4ac612f292b184c3b8ac618cea2b18f67b0ac6125e82b18f97bf2c7b7a21fcede58f92c5b9630bc74e58c285dd9630caf5658c37bd99630cbf4658d4c75e96375415a58cc22da963312f4a58f2f442cbde4b186d8a92c7a3a2c4b1d798a12c61702f8b18fc0ae2c613e2d8b18b13a62c71482e8b18524aa2c63c8ec8b1e058a22c66116f0b18b9dac2c61456d0b18b1da42c67802e0b186e2a82c69f865bc2e058d880501630dc57f98c5b157e630a596f98d2cdd3e6317077798d8fec2e8daf31c1e8b3cc7ae628f318b8bbdcc61b5eb731850fb6f43ae630db14b98c2d0dce63ac315398c33e58e6316f94398c299df6630dcf5d98e0e05b6630a494d98c36e5d663c1315598fc4c5966308f74598c2965e6630add5998c20f5a663167b4998c28adc6630c2b5198c7fad866326414198c3665fa6317295e98c3385ba630de14e98c2905da6316415698e34c59a6321c322f8634c61002f53184d8ad4c61066d5318519a54c62c66e5318bf1a94c61426c5318b09a14c617c6f93184a9ae4c61326d9318b29a64c62e02e9318608aa4c63c62c9318b18a24c61aa221c6f898cb0fd62631e316898c58c5226396317098c5fb5426369394880704c613da81319845bf8c63e76be31865db78c62c569e318b95bb8c61036ae318595b38c7f4628e31847bbd8c6587eb6318f18b58c62c629631a702b98c6a50ea631b0a4b18c61066863199e1b9c83f46308015d18c2965b4630add4d18c9905d4630d995518c5ca5946309214518c3385e4630ce95918c2905a46308334918c28cdc46316335118c5905846317e34118c284df86316135e18c2f8db86334a14e18c594dd86345ad0b806b0c61b62cc31c9e8a30c7b7a2f4318f88ad0c61122d4318f40a50c70702e4318524a90c61b72c431cbe8a10c613daf8318b0eae0c66116d8318b9da60c63e76e8318515aa0c62c56c8318b1da20c62cf6f03185f5ac0c63e36d0319e00a40c63e8ae0318f62a80c61b8ac031ab6aa00c63d4effd18f34aff46587edfd1849ca7f463c62efd18b18abf462f4ecfd18f94a3f4616a2f7d18fa8adf4619d2d7d190ae9f01b2fa3620173e8c37154fa316c563e8c29650fa34b377de8c7a9d77a363fb0f7376f46a63a9bd1baa0baf466116abd1b100b2f461b8a8bd18b62bcf466fcab3d1b27fb4f4612564f96c9e8c5895c7a3092551e8c359d87a3431d249e60f46105efdd18b37af7461abeddd1d6e8a77466116edd184739d5035ba3620166e8c37151ba316c57ae8c29656ba3c1616ae8e0e052ba30db972e8c239d4ba31ef762e8dd5050ba337e57ce8cf65d73a361496ce8d4a1d33a3092b74e8c9e8d53a3422964e8c2bed13a30c8f78e8c21b563a322bd04a1747461b6291d185a1b87463deaa1d184fab07461bea81d18563bfb4619debed18fb8b7b4615e29ed1de70bbb462c76aed18f1db3b461a768ed18515bdb462c56b6d18695b5b46175696d1856db9b462e76a6d184d5b1b463eb686d186bdbeb466116bad1d568b6b463c5a9ad199a1bab4697220c5ed568c7f850b81cad1df28a2b463d6af2d1e968acb462eea087ee968ef94525a32e577168ef34545a30bc76168c285d05a30caf7e68c37bcc92dbcd186d8b73477ca29cd1e868bb3461702acd18fc0b33462f428cd184f8bd346130eb4d18fc3b53462c4e94d18693b93461a0ea4d1c520b13461aea84d18b3abe3461492b8d186dcb63462e8e98d186a3ba3466db6a8d1961fb23463c8e88d18b83bc34614b2b0d1856e96f0ba1a3be514868e8345c1a31775048f68347fea2c0d18553a0346196e5f66ffa8c36c57ea3be516fa8f35453ea31f1177a8c22455ea316f167a8c7fed1ea30c677ba8c259d6ea317176ba8c325d2ea3838173a8c35d54ea3167563a8c29250ea30db97da8c7b9d76a30ae76da8dc20d36a336db75a8c5e9d56a3085365a8c594d16a32c3f79a8c31e566a317e369a8c584d26a31ea771a8c382d46a3163361a8c296506a31f057ea8d17c57aa358916ea8c5ca53aa3308b76a8c24e55aa3f2e10f9d735477ca28d51daa8bd5462eea1faedaa8f9445aaa3be5111cb655477ca2e551847aa9546198ec55185f3a15462daef9518697ae54611ded951845fa65461b7ee9518f8faa5463f7ec9518f2aa25462eeaf151baa0ac546a63ad1519845a4546545ee15186e2a85462d8ac1519bf2a05461256fe51857d93e5b7ca30d436f28c7ffd3ca30e037728e99455ca30bc36728c279d1ca30cd77b28c5dbd6ca30b3f6b28d625d2ca317b77328c3164d3ada6518400b1946189a86518bffbe9463ffeba51d5c8b69462e929a518fa4ba9461192aa518664b2946180e8a518703bc946164eb2518f93b4946172e92518bcbb894618aea2518b2bb094615ae) (ReplayFast.packedGroup 6 0xab8957c4eee259f13c20947c4c31fdef131e7f5bc4c5b1daf131ec74bc4c5f9dcf131fe753c4c375d8f130b2f43c4c5cbdf7130aef56c46ee262ffedb898b7fa6e262fdeeb8985bfb4e23571317ff65c4c7ffd1713be5179c4c27fd6713c20906bf74e262ffe93898fffb8e271b12a3898b3fb0e262d8e83898f63bf6262fcebd898ff3b76261bae9d898597bb6262e5ead898b77b3626167e654cc6c4c5ffdeb13c2095ac4c7f1dab1308274ac4c785dcb13091752c4c30dd8b130aaf42c4c5abdf3131fef5cc4c5afdb313e8894cc4c27b5d313098354c4c7ab593131f8344c4eba85e31317ff58c4c59dda313d88948c4c78b5c313086d50c4c5db583130b6d40c4c2d25fd1317ff5f44e8a25bd130e0b4f44c5c2ddd1317e35744c244d9d13095f4744c20cded131e135b44f6685ad1337e54b44c24adcd13161b5344c226d8d13a4894344c2005f51317ff5d44c2ba5b5130ce94d44c31f5d5130b8f5544c2565951308294544c5c05e5130aa95944c22a5a5131f4f4944c283dc5131f05069c68a26189ac2898bffa0a26119afc8984efaf2262ffedc8984afa7227b342ec899bf2ab2261256cc8986eda32263fb6f48985aaad226acbad4898f1fa5226136ae489e244a92263d72b888e244c5ffd09130c7d7c44f4c24171db889863e82e3bb11317ff4c44e4824ea81e8898bffaa2272a12c889c904a22276412f089baa0ac2272112d089df2889f3b21130c597044c79e5411317ff6044c790d011385097f84c277d7e131e3f6f84c26d53e13087d7784c20055e130c4d6784c5ffd1e13be517b84c78b56e13086d6b84c5ff52e131f4f7384c31f54e130cb96384c2e3d0e1369397d84ce375761327d56d84f4c25361308cd7584c382d5613170b6584c5f8d161309137984c20cd66131e13178b74c26100293098592b8c261852a3098574b0c26106683098619bf4263c66bd098bf1b742610269d098489bb42617c6ad098bd9b342611e68d098f72bd4262f4ab50984fcb54268e721700ca84c7b15ca130dc55284c2d958a1317756c84614276412f909baa0ae427c4121e42ec84fa42532130b4944847a4262ffea90984a1b24272412b208c484c5ffde213095f5884f6685a2130db14884c2d0dc213b2095084cdf9582133c014084dd505fc13431d5f04c790dbc13092b4f04c58eddc131e3b5704c2ced9c131e2b4704c31adec131f9b5b04c28adac13162b4b04c5cadcc131e6b5304c2b6d8c13176b4304c366df413087d5d04c78b5b41326654d04c33b5d4132aa75504c5f1594130c0d4504c268de41376892adf6c82611f6d2099f1782beb2413d9a104af7882617faa209843e878b3841395514104eb025f8130c595e04c329db8130ab74e04c22ddd8130a3179206b0261686cc09df28a302765e2f4098416ad026185ad409864ea5026133ae40986cea9026173ac4098691a10261646f80986e3ae0262f8ed809860ba60262c2ee8098457aa02613dec809847fa2026159af00986e6ac0262d3ed009857fa402614eee0098f2aa80262eeac0098f2fa00261002fff186d8affc6189adff18ff0a7fc77ca2eff1e150abfc7ff82cff193d2a3fc696cef7f18607adfc613dad7f1858ea5fc61b8ae7f18662a9fc62d8ac7f1f578a1fc63dbefbf1d4f8aefc61456dbf185cda6fc62eb6ebf18b1daafc6ac3acbf18fc6a2fc6141af3f18646acfc62e1ad3f18bf8a4fc62c7ee3f184b5a8fc6923ec3f184daa0fc62c56fdf18622af7c63d0addf185c2a77c61972edf1acadab7c62f56cdf1862da37c62db6f5f18526ad7c61952d5f185d2a57c697b6e5f18509a97c61826c5f18519a17c611d2f9f18be4ae7c62e02d9f18f60a67c61acae9f18bf082e5353e30db164f8ef94513e30bab78f8c79ad63e3085b68f8c2b6d23e3c6f170f8c58fd43e350d160f8d247d03e317f17f78c32e57de31eb96f78c28353de3174f7778c363d5de3084d6778c29451de31e3b7b78c24ed6de3162b6b78c24ad2de3176b7378c32ad4de30c6b10c071bc7f64286f18b86bebc61256baf19960b6bc62f2a9af1863599b73d5e30a495578c36e595e32c3f4578ed8c5e5e308750f6f6cbc785e2d2f18b93a4bc63f2ee2f1852ba8bc63daea070e178c36c505e30b437e78ef94579e3a5716e78c28f539e30b3d7678c5cf559e308bd6678c788d19e309237a78c289d69e31e276a78c2c5d29e31f177278c26bd49e30c1f6278c7dfd09e30d9f7c78c2ffd71e309776c78e0e0531e31e557478c292551e30db96478e0dc511e31eb57878c59d561e3093f6878c2f7d21e370837078cdb6d41e30ccf6078c2d7d01e308537fb8c594d7ee32c3f6fb8c31e53ee317e377b8c584d5ee31e0f67b8c2f8d1ee30e0b7bb8c58cd6ee30a596bb8c2b752ee31f0573b8cc31d4ee345f163b8c2ba50ee317297db8c372576e33cc76db8c34e536e31f8f75b8c5c6d56e31f1b65b8c226d16e30a2b79b8c58ad66e3092b69b8c786d26e3096b71b8c306d46e30ad961b8cf504482d8371f6b8bf5c63d8abd7192c7b75c62c869d719ad2879abdae30b5f56b8d93fd9ae3164346b8c59e5eae30c795ab8c7e3daae30ccf4ab8de915cae327a305ef695c77ca2c571c8b8a15c6113ef971854fae5c6133ed9718623a65c6148ee97185b3aa5c62ecec97185e7a25c62f9ef1718437ac5c618ded17193c382e7b22e3be5170b8c795542e3cad160b8f19c502e31e117f38c201d7ce308676f38c799d3ce30de77738c225d5ce375416738d4c751ce3308b7b38d74456ce337e56b38c24ad2ce30afb7338d3e5d4ce316c51c34719c77ca28671e538be9c63f8aba718fc3b69c612ce9a7184e7ba9c63c3eaa71f9d8829bb94e3be514538f09c5e4e30d775938c2a9da4e316b74938c32ddc4e30d075138fcec4136dc271df28a09c780e2fc718bd7af1c610fedc718493a71c61a4eec71864bab1c63f5ecc71867fa31c61bfef471a98ead1c70702d4718524a51c61b72e471d438a91c613dac4718bafa11c77ca2f8718befae1c610ead871df28a61c6ff7e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9bc9863fbaf2614feabc98b3fb2f263cfe8bc984bfbcf262d8eb3c98f63b4f262fce93c98ff3b8f2613aea3c986ebb0f26165e83c98b97bf72615debdc98b77b7726167e9dc98b9fadb23db9317ff56e4c7ffd9b93c5c946e4f2725eb9309795ae4c219dab9317974ae4c273dcb93172f52e4f53242d5dc5c98bffa17263ffef9c986f3ae72615aed9c98497a67263edee9c98b9faa727a9921ebee4e4c5ffd13931fff78e4ef945639396c968e4c31fd23930a7f70e4c59fd43931e7f60e4c25fd039316c77f64c7b1d7d9317e76f64c7f9d3d9309d77764c375d5d930b2f6764c2bbd1d9316ef7b64c2cfd6d930c9f6b64d95341afd96c9f664b9b279592a6c9fd64b1b262cae86c9d564bc323f59317ff5d64f0825b593ab894d64c7a7dd593177578646ab277ca23656e564ef945159308a17964e0b25659394c96964f8b2525933657516478b277ca22e56d164cc55d859322cf2c4b60b26153efcc985b3af3262caedcc985e7a732610de7096f664c5ffd59930b176664c58dd199309af7a64c307d69931eff6a64d625d841194c9f864b93261142a4c9cc64b13279c9284c986f3be32615aeb8c98497b63263ede5896cc64c3275d1930c175464c5f5d919308af4464c27bce12df0c98bffac327c192d0c98beba43278412177ef064c5ffd4193be516064f1d25019317497fa4c381d7e931f276fa4c5e5d3e930c5777a4c2b5d5e93083767a4c24dd1e93ae497ba4c79556e9375416ba4ec8252e93308b73a4c250d4e9316c5189771d262ffe8749e104bed275712bb498413b6d26122e9b49861bbad262d5eab498ff7b2d263d7e8b49d724bcd272412b349baa0b4d26863a9349d904b8d270a92a3498f3cb0d26128683498b21bf5261adabd498f16b75262d5a9d4984d6bb5261692ad498ff0b3526181a8d4998f1bd526109ab5498f8ab5526140a95498f1db95262e82a5498b15b1526135608e0c2a4c79e5f29309435ca4c590db2930d6d4ca4c78b5d29316ad54a4c26b592930b4944a4c7f85e29337e558a4c24ada2930c6b48a4c3035c2931f1550a4c2135829331e340a4c78edfc930a055f24c58adbc9309ab4f24c2385dc930cc10f586b926197ac448e724c5ffd1c93e6497b24c785d6c9308376b24c2abd2c9317ef2c4b799263caaa649a685b192718928649f624be927c492ba49e524b692764929a4984bcba92610ceaa4984e79625b94931e114524c319de49309672c4b6c926ea82d249a98ea492764128248f124c7f1544931e676124c7b3cb12d8249df28bf12662aebc49ea24b7126112e9c498bd79625bd89308075624c261d98931f872c4b631262e4ef4498fcbad12614ae5896ea24cc22d28935d117224cdf954893092b7338711262ffe84498fffbe1277ca2b849cfc4b61262e9298498703ba1263e4ea8498bcbb212618ae884984ebbc126106eb049849bb41263caa9049baa0b8126a63aa0499845b0126ba2280499bf2bfe26625ebf898495b7e262d8a7510cfc4c7ffddf13) (ReplayFast.packedGroup 0 0x31f262ffe87c98fffbef277ca2bbc9f6e4b6f26cace))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 39 ||| neg 65 ||| neg 76 ||| pos 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 39 ||| neg 65 ||| neg 76 ||| pos 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 126) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 63, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 63 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 4 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 39 ||| neg 65 ||| neg 76 ||| pos 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 126)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = false) (b39 : f 39 = false) (b65 : f 65 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b86 : f 86 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b113 : f 113 = true) (b126 : f 126 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 73, 76, 78, 131, 153, 168, 172, 193, 212, 227, 253] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 39 ||| neg 65 ||| neg 76 ||| pos 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 76 ||| 2 ^ 78 ||| 2 ^ 131 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 172 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 227 ||| 2 ^ 253).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h253 : (2 ^ 253 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h65, h73, h76, h78, h131, h153, h168, h172, h193, h212, h227, h253]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek
  · rw [show 253/2=126 by decide, show 253%2=1 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b126 : CertH5.Sinz.extAssign p w 126 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b36 b38 b39 b65 b76 b84 b86 b96 b106 b113 b126
