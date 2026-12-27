import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))))) (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403)))))) (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 110510650499207) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109776551452418818180)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))) (.fork (.fork (leaf 8247209713667) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 43433863667727) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 79724190736521) (.fork (leaf 97316511015049) (leaf 97316510998665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 83418980840616371454885892)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 100615985488007) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 12550660251)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)))) (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 125736550106432867944038544)) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567)))) (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 1400875) (leaf 90068884532266470469812234)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898341) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941)))) (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 34637770711055) (leaf 61027123585063)))) (.fork (.fork (leaf 61026049777679) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766673)))) (.fork (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (.fork (leaf 33538661720085) (leaf 64325524299797)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 134702322573477) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 34638307581975)))))) (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322675) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953443865) (leaf 66524816023593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 136902151184567)) (.fork (leaf 136902151184565) (leaf 1531963))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))) (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 4362592317)) (.fork (leaf 4362592313) (leaf 8657575999))) (.fork (.fork (leaf 4362575929) (leaf 8657575997)) (.fork (leaf 8657575993) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319)))))) (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 1646665)) (.fork (leaf 48933703852103) (.fork (leaf 48933703852101) (leaf 57730333810761)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 128106595131529)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 121509793849485))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629957) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434569)))))) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)) (.fork (leaf 114912858317001) (leaf 123709085573325))) (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 1744981) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804653068439)) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48933972287513)))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699514015) (leaf 123710025212121))) (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (leaf 7718330435))) (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 135805190037703) (.fork (leaf 1908841) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642281) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 147497805479605312215908520) (leaf 1925227))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 140203773452495) (leaf 140203773452463))))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 70926084202605)))) (.fork (.fork (leaf 62129856946257) (leaf 62129856913489)) (.fork (leaf 70926084186193) (.fork (leaf 70926084153425) (leaf 111225898279995991999184944)))))) (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 68727329300565) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228)) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777))))) (.fork (.fork (.fork (leaf 136905775456441) (leaf 136905641238713)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615723) (leaf 8389615675)) (.fork (leaf 8523833451) (leaf 8523833403))) (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816731) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4227341)) (.fork (leaf 4243725) (leaf 4292877))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (leaf 4276551))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4211023)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4325721)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4596271) (leaf 4505989)))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4505993) (.fork (leaf 4571529) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4407707) (leaf 4440475)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4424093))) (.fork (.fork (leaf 4440477) (leaf 4522397)) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4489631))))) (.fork (.fork (.fork (leaf 4522399) (leaf 4489633)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (leaf 4506029))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4506031) (.fork (leaf 4555183) (leaf 4424113))))) (.fork (.fork (.fork (leaf 4506033) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4473285) (.fork (leaf 4424137) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063)))))) (.fork (.fork (.fork (.fork (leaf 4538831) (leaf 4407763)) (.fork (leaf 4473299) (leaf 4522451))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424169)) (.fork (leaf 4473321) (leaf 4424173))) (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (leaf 4407807))) (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 4522495) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 12080021515) (leaf 12080734260))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (leaf 1531915))) (.fork (.fork (leaf 1138747) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 116557896908816) (.fork (leaf 14698020880) (leaf 123154966773776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 11543085091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11544059948) (leaf 12080021539)) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))))) (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 116559775957036) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 11543666732) (.fork (leaf 100067638165556) (leaf 12080078900)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 109963242962996) (leaf 14698315828))) (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 116560447045686)))) (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382)))))) (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (leaf 1531971))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (leaf 14227767363))) (.fork (.fork (leaf 14228676692) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 14698578004) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x28a9a12c81d6e078603d283d790f6207b4a0c1048568a521190122e075903c283cbd0f34079da0c10485432f342c90a4605240292814980ec4076403c703d380fa207d203ec01f651f6c0fb703ef03ef80912048a03308198ca1b607d5432a0343c09f03ab7051f1443d0a94054d054f81544096010684dd481de91bfc8dff4380216406d1486ec03770377c16bc0b5f038501cd01d1e0e3f0737837780e34073207d7343ddd50d43890a92054c054f143b40ef485901b4522d7816be0fae42c990b499de8a37d06ef8385c0e34071d039001cc80e6c073803a48ea380f9089ff1d2983dfd0b820c8f1b5c0b56890b8285e7de089f704fb02d780b260b5f07d730b497df0237d06efceb2a47222d78814c8522029083dfd8c0a1f220ae204f8032a016e41a1e0a3e2869a2a7e72ad42ec6d26d0cf02cac2d48290814880f908f7f59edaa4c81aac86ac468b01a381ade06a0285f211e411fc040d425e8506847fa8b8111bc932e182c1fce436921a240d780a8e462f101dd0b2b18cea0f08b5e285723ada839d429d1d9c076e43b803b9c0b724fcc0ed3509c43c801e611e6c079e02dc81e4d183e4daf5f78013e43bb53f28a12e8fcf47eb01fb6830541f8a1268633283007fda84703fdc1f9c4fcc02db0fdea834941849fc4508167e6219790c280615030b03ff8176c05de027c4e59827c13bcd0b721fca0c2607e907ff81ff19f9805b90fe15066283a21fa41fff415ea0e287a903dacfc8a83721e400f3d415ea0d607fd07e75057a83423b9e82fc3f5e830541810c67417e10ee0758075b01db51dbe0ee6027c4ef3a82ba3b380f2007a903f283f390fd20fd79fed4fc7451b02a78153e055027e4140d51e6c0485427c136bd0c181fce436921b4d0da886d64290814880d120d1603460347c1e2e878a434f01aa80d7806b903520373c1a3c3cc90f2dc792820021219a02a882f043f811000924049303b721dc00ee207742467b406908b20cbe460f91c7008c28def437d21bb00de00e96073b82ebd47e817621d5e84f9032a0307c963e1da60bb28cbe67f91401d0c260c2f030c01ff10f0284f926d7aa2ad183e0b1e8e3b4ff56801b3c5109f23bfa0bb28cbe67fb231bc0c70066a07ff01e0d09f24daf5455a307c163d3dfa09f139921fee0eff427ccfeea7e513fb41fee04f82594cdafa7f32184c09f04daf460f81fc10b34ec7e9fc44fe343f6cfcba7f0cfd383f04fcb82eca32f90ae2488a53f2a375d0dd80e8f27e5a31b818de0ffe1c74013e26d7d3f3c1fbe07f2027c4e04a7e623ff809f13c1e09f1383609f13ba60ff204f89e2904f89f6304f8032f33ec49f764fbc4309818500c2a061603b803cda7c953eea6d7c1fe678a53ee19f6c1e629f6a87fc4687cfb2832a13ec91a1f3e1a0ca93ec20f651c6e0800848667a822c789f3484190234823580920049103cc23cd81e6e0f3e040f8104c9b5e8c16060f81e4d9114cf24964b065e67be93c509f188614030a818580ee007dc03f503ff8176c05de272c8ff78200336bd9f0e882f03ba4f16a7c201ff81f9f3c760bb28cbe6779a31b818de066a72b7487f0fe505d9465f22f5c0bd806130617030bc0c300cd6066b81dc40ff8cd1426d7a3058183e07f0451f07f390da486d3436aa1a241a2c068e035501af00d7206b61cb02b2911bbe1068439901ce00e920dfe432e21bb00c92072a11e901fd59450419e1f3d05d9465f33d110c260c2f030c01ff19b5ecf46060f87f0851f0a2ae4a8417659e284f3242f701dd01e7c0ffe11f9b36bd1d1e86ec06eb93c400f06cf3342b889f964454307c3f941001090ccf21420c812400f308f3626d7a3058183e0793678801dd90b3404b011109058982253c681fee0fcf26d7a307c1fbc8a3e912504006779a20bc919e8c1f051f4ef783b603cb81fde8ff69de74f0b476781e441f9e87ed9d034f0947ff3951a77eb38350cbc8614030a818580ee00f3603ee02ed80bbc4e531fef4ef5051f13bdc9cc80ff724490fde83b8122483b4c3cd9ca8c9f9243753ba51dae079603d681f940fcc07f803fd136bd183f320a9da8840c0259812d0096c075a03c201ea00f600f6724df81ea99b5e8c1e051f12be59620052203d1a1e854f82267e0cbcce8142f1818d00c6a063603b901e701f7e07ec24a001fc51a1e3a9c051f13a649d628b1e02c801e090960336542da8a0ac72bca6f7215522d7c1bbe054902a6027dc13ec07f643a4c640a742a2d7816be07f6674f212c020d084ae215ca164c8e4087825b6fa37fd1bbe06ee039b01d240ea9353a0b2642aa6169215241bbedb5a0a42052207cfa3e3974f004d35489a1a210d148d174344834580d18069e06b701ae40d4844581b5e21412159c16d46d2684b01cc587828242b39910814043d021f01d8c0ecc0ede26d7a307c0ed0ce6e02dc87f390da486890697022d8965a3aba163c0d0f02dc921a93f9c86d24344834b89bde045a9067065e670f217880c280615030b01e640fb807ea05db017789ca60fdf4687816e672a4a2fc83441656162415c40ca80d0f27102116409604e32458f0307c66ca85b51d47a9efc667ea4da145509bdc55eea58b14688377c0e72873a46fb81cd80e700749037601bb8971c0745038201d12179c307c147c063059b2a1b691b6c8db745af01a241a2c068c034401ac41aae04d24269ada94709b08c20f00859072814e1743c681f4c0fa84daf460f92c5c3eb538310ae24e0e2706a15540aac0aae02028307e6f4c205c183f36be9c08881726d7a28f83f9c86d2434481a7a0ba538050aaa498d0fc54df4460b137f40fc3238e1a1e05b9032a137dd153e0a3e95f30b2f1caf29369459d36bd0fc286540687816e66f7412c19c2428f895f28a9f05978eb11caf41f850ca80d0f02da937101dee84b0051f1317d3cb686e6434481b100aea8576458f02d7c0fc6b33f537b8a0ac4b1628d1157ba377c0e72873a439c01d240dd806ee038701d140e080711072b01d125ce416400aea86c44362a1b19480a8689068b01a301acc06e6034901a600d7c0db70f2d8117108ba8a3e14518a010447c1001090ccd3226999366d08320464046b012440eb0078603cc23cdc1e7c081f020981dd99b3813640f27057193c34d954259812d0096c075a03c249cb82ecb362917ae0edf03cd01ff10f02cd8c201907f082b88e571d8fd36140eda0f2f077fa273e58b535e91dae079603f303fd81dfccd7b45af123bd0ae324fa80652076090acd694232811980f1a0f1f03ce81dd51a1e4d6d45af016e491a41e4a9ad407924597c2c182c8416fa69e135109a9685710687935899a981e0e91dec04226af300c877b535300ef80b5f03bf2164c85a48ddf037a828f89aa48a9f1404388a94040e3590a94054d7ae33ab41f7e399882c81fb582eca32f9927ac93c4637818e00cd5282a0ec6076607730e4591d5c8b1e02c810b6c3b442d789a728ee691e14d3442b8925f992188590905b05b9927904599a5b040042432105809260eb7921b4ceb434001a0c0a8c1e5b43732373d0d12068c034f01aa81a2e06d4268e211900eb007863fab4d0a42b89007866ca8b5e2686212c09a268edf99e5487043b181d981dae0ee61c8b22c7a5f2c1db41e5eeaae99fc07fc03ff01db41e5e0f5e07e783fbc1fbcccff45af494aa181489292c7933cd0ec60766076b83b7c1dcc183503b4216e492c9222a99e2879a8085404243c683c7c0f2c079d25960792a672a11900f2c079a032a028fa62fc1001090cccb1420c811a008d208d60248012440eb0078603cc23cdc1e7c04b02660a15c47de08b5e068782d7c0f2a8a3e1d4e8176590dc8ddf039b01ce01cfc07491d49a14840a440f17636a878a8242a1e4d0b3405b9265a228d80a420522078ba1e29526435142031c89c868789f7952b81cf6197cccab466b01ff1147c0b2e98e90486465f332050b740b7605bb83b5c0f5a07e607f7a3fd809604c8242b88fbc116bc0d0f02eb21ce50e748e76437601bb81bbe0e6e039e81cd499148a360290814880f98c6d50f8705d945af83f994bd4ba2505efa19180bf2168e927c1fba98fe0a3e98e90b1e1c8b131dc0b2607fe03ed03f3c0b310c021ebcc9bf02cd07aaa63821e100f4c07b198d94c6b478f81f501fac0654984f4b6602eca32f90ca84c5f64c6230bc0c3007fc42580343c72ff1c76967c4b65262d212c81d6d2ada984e876303d301f4c0fa807da43f01263109604b6765b68343c16bc0b5f07d7add1115cc057202e088ead172e0739439d239d90dd806ee06ef81cb41cdc0745072b01d100e924c2a661909e590a42052203e4b1b543e042a7813ec09f7045f900e05c32058642b2aca99759227dc8e3e1ee2983a07fe03b683d781f9c0fcf2180326310ae20b5e93d704b0260aa15540f5007ed24c62343c16bcc07a0bb28cbe65f6231b818de0638077301ed01fae498c468782d787de2cbfa03f922d7c1fdc840051d5a9e790e748ade03770b2a50e6a0423021285a693f2a375d0dd80734074788fcd0cb485210291015e40fa08f8f54990d45244b52f350812040a24c62343c16bc4b5803b42ccfd505626f714550936855eea34c14688377c0e72873a46fb81cd80e700749037601bb80e8a070403a212e3816be42f30ed54b9b42ab02ab81a1e05b525e312cac3f0c15c4667ea82b137b8abdd469828d106ef81ce50e74873803a481bb00ddc070e03a281c100e220e5603a212ebd16be4b9c0fc705764362236390d12068e035101a800906a7db0477109990a92054c04fb027dc606815c8570c82259711d2cfe179d2db4806005b50687900c5667ea6f71455093681bbe0df7039b01ce008008486557ba8d3051a20739439d21bb00ddc070e03a283a580e080e5603a212dc1153c0548054b8148881e22d4b215d826b8172e3afd1654a108808c288af2bc9421942a48153217ac15c496ce84b3025a012d84f8f2be6927a8b5e93190485440b0205c122c078503c683c7c1e5e879d24c6212c01a1e0b5e96af05719657333f541589bdc49b40ddf163901ce00f24c02e45af81e510b8205d8439ca1ce90dd806ee06ff01c380e5a07450388839580e8842f881790b1e1c8b12ce9165c3cbe967084b2956d4b36459707da859701ff81ebc0fce07e790c0193188571241149eaa41acb2b82cd016d07443222a0a44052103e22f3903e6c10e10de88b9702b481bb01cdc2d5e080084864220011041a1e4af9454f8165565441f4e44bd2abd14dc054202a1829bc93a52c3e0a432be695ee855502ab02ab80f2007a903f283f390fd20fd703e52ebc40a424af903f0a96dc0aea86c65202a1a3009da069808b9057102dcc89282eca32f99222471b09b212b8117ae05ec06170186019ac0cd7079b81ff11f3c87f04687816e40b2a396046ef81cc80e7128b6957e4a71656da1e44927e3f3e080084866562211a408d40798440f8104c1e2ecab54687816e40a420438437a21bd90dd806f00386038f80e940a2e522d84ce832a124f892e28b5e240ec9ec82eca32f918de06380334819a81e7c07fe65054a6f83d4c71b8200212190832049103cc216e643f41765197cca4d430c92a6517ae05ec030c0335819ae0771079b81ec40fd207fc652784d900b2607f0432a0343c0b7328de951a840c0259012cc096804b6075b81e180f4c07a803d6927187af5281894da4a7142ab02ab8080a07e152db815d50d8886c54363290150d120d1603460315c0c4a0d66037301a480d3006be1d5d0ea8908ba888f451f2804a38d84d9249e43f5c26c81fca0bb28cbe42b89298d18de06380334819a81e7c4a0a0ffd4a5842aa81e400f5207d303f283f39935405b924cf926b24fcc1001090cc71b032a12939083208d602489278c3cc418ba416d26364f85274c93a4065402eca32f994448bd702f6030b80c300cd6066b81dc41e6e07e903fe24d901a1e07f042ca816e48084396046ef81cc80e700749051f0a2ad944a41c407cf328a00feaa3d25d80a626439541670166e065251f30a9f1d808ec443fad281894308556055703f5c943207e152db88c002bac15c6500d1c6c26c84a13479f127cc3c9c1765197cca074637818e00cd2066a03ff21fc91a1e059502dcc87fa4f9c93c820021219082c0493076748cfa4f9a15540f2007a903f283f390b72499f051f122490a4207ca5b2aa263924851c6c93d2079807e783fbc93bc49d4051f10c1644942d7a44941001090cc98d420c823580922081f0209816540b7249dc9115054620c2c82d821c21bd11bdc86ec06f3039b80e7a0729740b0b5e6d2549be4206012c8096604b4025b03adc0f0c07a603d401eb41ebc87b103da126fc0f548d0f02dc828f84f8f14920ae3007a932e855502ab02ab81d9c079003d481f4c0fca0fce43f483f5c935449ac42c807ec00aea9fa8801307e142cac9a98341bafe8687816e4933e0a3e2292a14840f94898e1c4dad958269415183cb6c8924373214840d1207ca435531cca4c7215183cb6a07d03732373d0d12068c0355403a851f4753a49fc897a4b8a15c492ea4984423201e617de013640eed048564bf2119408cc0f2f5f784020a38d925dc0ff807fe03ed03f3c1fdf0c0291de9364722f040803ac01db51dcd238a92c68758075b01d8c0ecc0ed703b6a3b7c1dcc07685c8b2343c0b73144a74423aba9292471b249e325710f30b6922482ac97a4ac23f3d1fac07ed927f05d9465f32535185e061803fe2343c6d240781425801669652432f992948669926d493e926d046403c281e341e3e07960797a1e680f3a079242dcc2dc82dcc763a44b8fefa3b1c81d87ef21f880fe007ee03c981fca471cda48592806542495a1f500fb487e0077b323bd66ca05b9911b492643ff21e0d9224336591fd491f247ab23c466ca0fcf218032452483d24481f9e0eff61802cd9460ac870046ef837784fca489142dc124147f3c12c248641001090c8416024981dc6467c1dd80f06077c2477a15c644bd222960c5180e4988a00b0238011b811be04835517b4e882eca32f991e285ee0637818e00fe485b9164b488a877fa1dd80f0607811b49a16e491c407e203f801f580fdc0f5603b41238d09f2077d4258016d5b49c16d6407cfbc091ac48d31c8f83bbc1d5c3920077f0164c0b6a3693427c3d75827c81640722c4d7e75761f8a090a846502334020820021219105c082f043b821fc08800441024901d640ec8076e43b803b9c0ee8081e0209016d409f04138458f122b50ae205900757a343c09603365547a2377c0dea2c3345af8fbe076b412150ed2c874432a0343c9132489a2301a14840a440761475fb018c6c96463514990796c8ed8a7ad7a010a3651970a9f051f45f582dcc81da3b62235c08e005a61fdd4603911507fc03ff03fbc90fc3f7a0fb487dd03f0483c82eca32f990fc8c6f031c019a80ee80f3e03ff216541a1e38ea72c10592243ca1d900f1c3bc30fb34874477381e781f7e42dc0ffb486a43b803cd877863fde090ac17380730cbe473b01d3067ba49e608008486642da11000882049203b732181153e055075ef485d42a9916c54294343d45a4a40c2ecd20e490ac0f2f03cc03d7a41bc1001090cbbc342348235809204846454f8154075eabd2a02ecaebd51bbe0e4f073f3b8c86878a1491bbe074c240fa15a44968a7b4439f21bb8737c1e340f4c07d3903b07581de1876d83ed03f39e8d416681d5e0eee077b83ab80eea078203c0481d82a1815140a8c1e5b50c80373d0dd2868c068f8345c0d4a42c6146c04f81455a47282b48ef2457bc1219197cc80f45bb81fb9165e4724439ca39d90dd80ddf073701cf41c9ee8168fc887d663f622c78776e8654051f012158fe446034290814880f9287c0631a8fb7d3f9c860c036921b4d0dac8689068b0347c0d3c06aa035e01ae41a3d1e4e0d061e5b462f116616c9605210f930d0f051f0a2ac1dec84b002cd0eedd608c9f9680840593216e028f88f66845923e92154c153e1068639021c091bbe06f2073f01d240e9c41427aeb28f146ef81bd41cfc07491404100c53f9c8d0f036921b4d0da886d6557ba1a241a2c068c068f81ce50d5406b90352034780dd80e9620a1214840a440f9643e12f326168c12150efa84b023c623058183c1fce43060343c0da486d3436a21b590d120d1603460347c0d3c06aa035e01ae40d480d1e199fa377c0e92478d2118a14840a440f9643e12f32411fe8478023c8123548a6f332153d1dbe6d26c7710242a19501a1e42314290814881f2c87c2631a9018c67b6a932035531db10d12046d047f023780d70048d4206a14e009920a8e4281051184fb91a0c3dd41971837406521f2d048560318cf6d52640d564356234580d1c0d6f773f040042eca15600ab2055a055b01f500fcc0fcf4208810540fc4c72803be2974809611d120cbcb3811b3c0795c5cde8c5f4355235590c4a0689068b033390da406b1052f3dc98243232f972a0b33f46ef8393c0e70057a432a0343c58e03a2313d3819b10b8805d8439ca1ce90dd806ee06ff03958092a858342e6822fc16ac86588c09045902c98d24169191c82090c8cbe42dd02dd9d804154d4904ce046cf0f76659481fc20b349152080085d944b7025bc097004b903ae03c381e9e07ae07afa3d980f6c0410020a017a017ac46ff45af11c04147c05b907ab2fbc05928350f1ddf0c1f02dc8f568242b1b753f9c860c036921b4d0da886d64344834580d180d1f034f01aa81adc06b9035203478841446cc451b014840a4407a443d12f32411fe8478023c8123548a6052c04cfa28782834164c8d988a360290814880f4887a25e80829bc131c3678080c81349151c86aa452b81a251ddc343c0ca846c5427b013e484e084b01ddf46a107ab2307c147c0c56235103bbd60a684b02104a27dc0f40a90142b902b985cde9e5713e8a1aa91aac9e5b06ef81a241a2c074203a481b481b5e0dae0309019750cb88639032489335f50c1641455c15c472bc8ddf037a81c801c9e07492348a152809600eef4fc7028f872a287a460c2c1c4a104a15240a9846676344214780a3807a25a1107a484e7919a5135e466f23290b9bd3cae367819c08f47d0d548d564f2d818980d120d16062fa1ab80da406b1061b030dc7b92b2880a03235b862b0116409f887184378039dd57bc1e8113ee10e2161c2af7473ba1bc00e300a3e232c81e8113ee0eef5ca8b061483881f8d0f490c5604d78273c09f88459122123059e8fc30583f9c865c436921b4d0da886d5432481a241a2c068c034701aa80d7806b906e781ad83cb706820b8205d8439ca1ce90dd806ee06ff01cb40e8a070403a22e478352297412d3c28d8153e0521029101f211efec6134307018303f9c86d24369a1b510dac8689068b01a301a3e0d2e034f035b81b3c06b90352034788c303a080ef53a2042d92909808e036af48cb369359edaa4c81aac86ac468b01a381ade06a006cf816c908e008ff60b2850685afba53883442708200212198b30887f02200110409240eb7076701db9103c04120687816540cbc8cbe62e5230584968873d473f21bb01bbe06f406f781ce41d1e074c021c212c008c289f705d7a17610ebc85c90f2b8d9e05cdeb3810f2d81aa91aac8689068b01b481bac06b11ee4a150414bc0cce433c0189419ee866c4324a437865f316bc8b64c5bc439ea39f90dd80ddf039503a3c0e98065c464f116d43364ebd90ad20b970397314f10ddc0e974beb0cbe433a0339c2c2cd7391bbe0e5e75ed0cbe62cf21cf50e7c8e7e437601bb81bbe0e8f039701d300cb8865d5424019100cd8867c0b1b3af943952395d0dd80ddf074b4527865f315e91a1e0686034203d780fb40fce033623a591d2e874c437601bb81bbe0e4e0737837780e640e7e13f2892d01dfea8ab458f0a050080085d9459b815a5d0241219197cc5116294a293c0a52052a048f0247c199e0595229ba1544172e056922aca92d10e7a873e473fa1bb00ddc06f0039c81bf41cde07331d8021704166e28f953da2194a16f4e6110b38453c4329115010dd80df6038501c401c6e0e4e039c83a381d1e3981222a815e97600865d4324215880b000581050b2139426241bf00e620e6e1d0e3515832e23a3d0dd8073107371f8f94ad21ce50dd8073d125a0a5690e728e7643760377c0e620e6e0727897a9412416547422d4724852a5f16b9d3a11500b099f46ab234581ade05951402a41a15240870246ef81bc81cfc24295ae721d3885b4063920a9a5ca858f42c187af01f681f9c4041218789f941dfea8ab42c91139514dc054902a510f418a0007cd622bc4a2829e81215090c9fce431681b490da686d44344834580d180d2e035e0359c0d480d5e05472194848528ddf038001255092c048d4228011694b2213c28910854c2252b13651c9c8728437601bc00e7a0e9603a5092d199ed11d5182c057902bc092d10c220610217f21cf91cfc8e7f437601bb81bbe06f00388038bc0e540743074781c341c7e0754070f01d301c6c06520200232f918ac444b065ba20d90844042422550f2d1135c04fc59c0827f909cc8645030c819b118be86207aa90cbe427d04d1c0b0c8674888f07cd622b90b7d08008c160fe721b490da686d54344834580d1c06aa035e01ae40d6c419e4324819711d1e86ec0398839b886ee08364219010c00af4856065030592223a3120c4fca44811dff0dde4f97c29aa23ba305888ea8e4e439421bb00de0073d074b01d2999ed0f410a9b11520ca510460f9ac30f13f283bfd5156c2df4fe72f3900da486d3436a21b550d120d16034601a380d7806b9035201ad809fa24b344c7029bc08f021c54547214b883b411e1234439393ab0ef460ac30bb687d63bd121bda377c0e120e1e038901d54139f111a8822b037525a2e52471fcf520336412150cbc89ae20e30d9e06702440a03e2310940f789e571737a1aa91aac8d574344834580d180d66036901ac40d303dc942a0814b814bc048d4667211400c4a045a4278226dc62fc19480800c41142bc815e049688610217f21cf90dd806ee071b81c341c7e3abf5e5a2c0dc0a140836421104e28200219711d1e86ec071f0c0dc86ee20da08008486432f232f9510443a40258a1288095010764296011b4151c8a760667219b40cd88c9f067fa188085ca0c5f43de218640cdc04e3425d010900a12883642152470874b23a5d0e98874d43a721bb00ddc0ddf037801bc80e200e4e038681c541c7e071a073f0a3181c3e070204ff092d00f88c37a144110ae07a3b0ed285c0c35303e22a20885703d1d21cba2a580a9c2835474b23a5d0e98874d43a721bb00ddc0ddf037801bc80e20070d071f81c681c3e070204ff0273c0800848644d70802c670243a4024aa128820ec846d047fa23b8145c8518421881944267412150cbc84960246a14e8151c8a57029681ef1199c844d031288dc8272d0e4d0e988ddf032924298243232f986f68ddf0380038780e24072321bf229b8151e053c029f014f4151c89ae03362125514ae07bc461f232382aa2295886ea2a3a1cfd0a720800c377218a0836820021095409c1001090c865e465f2802c67020a76029d0333920ec866d024b011b40cd888ff464f823b848528ddf03800383c1cae0755024aa174819fe84ac43100217c0b140c5f441b21864084b0bb2090c8cbe61978a3191bbe070003a601d400eaa433d4547814c80a620533024aa1ef10cd88678064f81748670242e519ff0486432f232f96d42853e029e819b1092ab3810336819140b90134521759faa820022a580a9c2835434303a591d2e874c437601bb81bbe0e4e071f839f84968431b42190c0dd0af485613f2f040042eca20d985d084250647075ec2bd410c4080085d942190217d457c375d1bbc86f143760377c0de40e8f03a601d00506ae7fa0a4207cd52d3c2fa829081489b5043f790ca8fbaa0e7a0e96125a0ef442bd4148879f01f120a92054c054f027d813eec0d258da3d2942a481530153c09f75c8106110af504220b0907bc430c8795c9cd41bd01c6e357c0871065e43100317d186e1e57199d07cd6031bd2382432253dd0e416541a1f0b06153e10685ae7290a50e049d594be322212039b5cc949025318242a1a780d5406bc047facf6d08f0047903060914c43e6099f5e65848d879b01ec80fd4395e46ef8393c0e640738073f360482002108c23b42a7dd0ec1af10d7c8689034601a212ea41215141e846d046f01235226486a3468b01ae5b57c19790ca8427042f1817900c680635031b01dc80f38427c03c130a3480ec1fc66b9ca4b1485305d9465f2375d0de2a433437601bc80ca20c9f074781d0017bea44c0cd9057102c80ea706d268a3e05af8db7d0fec85931aaa2377c0e9236ad12f523e7d458a3a880f7d27cd03f8a1664667eba9c14158377c667c873805af81fd980bce282846a423142aa81558155c0765078f01ea40fa207e8027c108e81deea7cd03f0a307c0b32333f526d0377c0e6c0738051f0273c55eea92914688b51d0e72873a473ba1bb00ddc06f003a283a580e080e5603a201be881e207e345af815d90d8886c645cb81a240d184038035101b980d7c1e5b543d045920b001f854b6e0c1f500104b203d281ea080ed00c209f0040042ecb02988432855802ac82ad80ecc421f1b49a164c8446301e6921355446ef81cd80e7100b6182c05931aaa2377c1c9e057a723d040042ecb065d12dc096f025c012e41d6c078503d901040082805e805eb0164e104c307daeccd5511bbe06f503900393c0e84074920f903d59197c8c56060f818486d26865c432ea2d7c0f58a5da474b2e88d0dd805c347a10571051f1010483968459021c107a9182c910a0cbc8cbe60e48abdd0e7486ee03888a409838833811b3c01e918390066c4336906640f40ae6f4f2b81aa9199c86890312829d80d5c0d66062fa2a39280c232b461b3288a0d7b06b9c464a57074b4327c0a7c28be0d4893873fc3098e1050106e809a4b64b20318ce040d54868903573770860b07f390cb886d2436aa19240d12068e035501af00d6d067a6e888c160fe7219710da486d3436aa19240d120d16034701aa80d7806b9035b106780ca41e92131c0a6f02892267d6d382a3a0a6a0c3e09c7414120b8a2c786aa88ddf037a8393c1cfc074920c1106290ed0a7cd1d5d4188525a416483c903f7c147d061218bcf08e7118b04382850459203801da00f240fdf157ba1ce50dd80e96051f0a020829436935e11b88a8242a119408cc23fe82a2407682af0a3e047fa1a791a7e8689034601b480dcc0db70fe71137823ca3bc9aaa288841bbe0e7e82b50b2f126d093b06aa8a4b406ef81d246b9cc06d4853076803c903f7c72a21df60bb2b47d197d27cd03b401e481fbe0a3e20a42e48c74b439f80e93050a667e8599126d0377c0e924137460b260382b8903c0826a41321c9d104e50f288b5f81b50c1f051f0dbc8820af6160b38410b209323b780f320c1f02c988df46aa88ddf038d01c800e64073803a4ba899d5a8121582348465023302338183e0a3e1b49ae2bd3cb6a50c11ff0c1f1b49a164c6aa88ddf038d01c800e64073803a4897a982082411051f0e4d9c3150111165c355446ef81cd81cfd03fa7556796e0bb2865212782ccd908f84080720330501828a1ce50e748e77437601bb80de00dfe0382039580e8806fa16a5adb2832f22c780b20355446ef837780dea0732039b01ce01cfc40bb206da18540c2c079903c02b51d183e32d3605ebab6a06c8307db49c2b9c0ae440ca059b82d7c0f280a3e18100e7f56702390c07cba17c03cb6098e6fa740bd051f0e3593cb686e646e7a1a240d1806aa068b81b50482207753fab405e501105c180a10ede07572307c5a8ea58b157bafbc167900739439d239dd16be06ec037701bc00ed48e960382039580e8806fa5b650485432f214900a4a052603b101e301e9c07d207db0198480ec07d5603d21670197cbab71b49a28f80b26355446ef81d244bd4c08403e42e94c1efe8c8f1d140e415193c066c52e33a2382eca99b90ca42455460781910191e23694eb0214f92e343eb916be3ab76d270b2f4c2d05951aaa288841bbe0e7e03a48d7394852a4b402eca980d0ca00e9645efa1bb00bf8073902bd216a05d7c1af10d7c8689034601a219f3cfbe00b8205d8439ca1ce90dd806ee06ff01c380e5a07450388839580e88040042432cf20172e09ae201c020d908440424201ba11855b8840320b26280a6aa905460f2da1b991b9e8689034601aa81a2e06d40fe71fd59d1104008200217650846042516ae167882c83eeb9c6b36938206100783d54e359a0d432f916be07e453d3900900bb085a3439ca1910f27432f90b8405c31d11866c824027f05f77c12c8096604b4025a812d80eb40eb703c201e180f4c07a803d683d790f6007b107b381ed0080805dd06878307e0034121508ba9059400b04f81fffa15183cb686e6434481aa92c7cfd287fc63fe2451f0963d0d548d5646aba1ab10d120d16034601a380d440d66037301a480d3006be06db81a80468a8590022ea11710c62a8a314023985851b27c7865f2fe301ddcbfbe458f028f84b1e86aa4344816d46aa8ad47557baa4a449b40ddf19e401ce50e748e77439901cd80e700749037601bb80de0258d474b01c101cac0744037d019b40cd8adb26e7b0a3e12c7a1aa91aac8d57435621ab50d120d16034601a381a3e0d6f0360036dc0d400d8f031922cb80b6a355446ef81cc80e7007491fcc02bbd15dc9bb34241a2b38157e88ee02ce011b8166e237111f687a3832f22d7c1eaea5ea51ada19b8186e0671079fa28380f42b3406d7105900268a1aa91aac8d57435621a241a2c068c034701a880dcc0692034c01af81b6e06a0022ea11710c648442022701864090a8a3e145183cfd7ebe3f6602aa21c850dd8073d1fb48fbf4dd9c2d7816be3f5a1eaf0485452b014c4491e8a8e449701298246c197914dc0a8e43388972c667417650aa88721439121c8d0dd806ee06ef81c380e28071112f52273909ca85fa191c89ae82eca15280a9a0a9f02a8812c020d08eee46ff237fd0e0087014381216400dd806ee06ef81bc00de40710074781c340e2a0e7e070f81d387e248b5e05af8980d1eae8a3e02692355d0d180698035f036dc7544845d4318a18c9089c04421451818800c320f3f4272a2739135c85fa1c3e813d517be84cd47bf0485451f01349376686aa46ab2355d0d588689068b01a300d1c06a2034901a600d7c0db703500ea8908baa8a3049739858243232f90b8405c33ab90cbe46f7a1be90dd806f0074b039dd9ef4e3d03c1c1165829c121508ca04661aab077582c9b9e39f7404d9077fc116466ca8b5e1f6a228d80a44052103e221f3567b6b64b149901aa91aaea5d8034481a300d5c06be1bb83d85851f0f619163c057205730f6347d8689f703de2b9bd1aae868c035f036dc7d880b5f1fcf059c7bb3040042432fa79152c054e141aa3a591d2e874c43a6a1d395d7486ec03770377c0de006f2038a81cb81cde074606ef0387c0e040b5f07f3af7ed112e0449044b01358106c849542e8bafd885a8dbb565101812197c8b5f07f3af92508b03e591f44a37f90e0486ec0379037bc1d1e0e9e03a70a5a108c288971838a2a3c14fef55a7d0c88971f3507bc865f211851bde86f8437ca1bb00ddc0ddf038a01cf41d2c0753072b03a7c0e9225ea5f390f51d6142bd4825d50486465f22a3c14fc0a7f024aa19b1171ef54e08008486422482258106c8495447b829f80ba204ac470721c210dd806f006f781c58615eb522090c8dd74376a37790dd806ee06ef837bc0e2a070011e6a1185112e089603de29665857cd9e067023dc21eec81ef1112e3e351f122375d1bbc86ec06ef81bd01bde07030937ab52108c2bd21022b04398243232f9151e0535029a0c72d092a8ddf0457897a908c28def437601d141d2c075315f1bd8e82ecaf7ed0dd8070e073703a58135c3e0a1e94a1be10df294e543770377c0e080e16038881d244bd484e542fd030f8755aa3eb46478f484262cf81008c286f946ef81d247be897aa08008486445781158092a883642120f4857228138a0800848646f781c0c08c288af022b3d77820021c380e5a074503a9826b857c63de4437c253950ddc0424074f820d97a840456722504004243211857b3488af022b01c4d092a8836437801c15e90cb9bd3cae06aa46ab21a241a2c06d20358836b81b7c3dc9452f0295c0c8224cd194437d3832f22a3914ec0cce461b8317d423842d61bfc8dff438021c050e04ba1a437601bb81bbe06f00379037bc0e200e8f03a301d501bbc2be3070f81d3846a289ae1ecd01ef15cde9e570355235590d120d16035701b481b5c377003e6a194849e08cb742ff018e582141001197c88970230a1158106c936f02120eab509c4864405478f550336432f90aa6054a02a68154460acb12c7ad1393b032f2ce206cf006324318a40d40c463d7a481b819c46dda672a0cbc8cce5b24a476841b2f48424ac154c0a94054d054f81544197cbd3b07ef2f5241dfeb05658960cd951bfc8dff438022d7c0dd806ee06ef83f9d1d1e0e9e038a81d180ea80e7e12f52f54457c63d54033622e39ea9c17413afc191048baeab60bb28cbe422c0f5207300066c45efa2e3922ec1641ca1c3279e8dc176573000bdf42b202fbc2c341219197c85d102e8012550cd88b8f4bd7292048342377c1bfc8702439901ce00e9206ec037901ce40e9c0cbe45cb817510b8205c46e7d1f904969040042432118908c688af022b1d9c83e6ae431e08c2e3c11cc91ce67060591520306a2524a86a482e83975832a0f444506a0a3e1e89a2a7c09f0f42a09f03c3279830e9643a621bb01bbe0e4e06ef039f9411428f879828522029081f110f9abce412d38f3e16c96796e11bc046d0206a1235099205381170214085474a4c867b6b06246ab2355d0d588d16034601a381ade06be03500367c0b648470047fa11e408f0040d5dcc90768fe7218300da486d3436a21b590d120d1603460347c0d3c06aa035e01ae40d480dcf068f0796c799208ff423c811e048a6107644cfa14b0143e2a3a090a88de023681035091a84c910fc2140c4cfce39c50a48ddf037c81c000e9807501e418ef2c78463c7c077fab1b5e58410010a308a2f421a84ce9e4081f3579323ca003290197149688610039f239fd0ddc06f00386838fc1c6c09fe7939048642a4814f4299691ea0a308a2f423e84ce820027ff1191c0645064787e5c0cb8a4b4439ea1cf91cfe86ec037701bc01c9c0e6f039982cdc790a28fc106d056c023e85ad8747ae3683a54f1fc4854f1fa13ee07bc5b3c389b8200212190cbc8cbe5de88e52150448611039ea1cf91cfe86ec037701bc01bec070a071b83a3c1cde0e360399815a415ec856002b102cdc106c842a1e2021924195c0652064f01f3513fe066c5b25819b4199c85391e2601f110a66050c450ba11d50988893e268b293219eda10350d548d5752daa1a240d18283d435701af81b6eddc2197c8cb745ab216b50ba008ee023e819b10f9a8645187c01f1167b6a00211ff055302a682a7c0aa238e714292377c0e000712072f01d300ea00a3e1de58f0897218796e77a239485411218440e7a873e473fa1bb00ddc06f00385038dc1d1e0e6f071b01ccc5024f0427136d95608008b3702b482bd90ac408365e04211f51f6412190cbc8cbe43e6a27fc6c963bf1065ba2d590ba004a80336212550cda0ce703228125809380cce43e2213146cbe09ce0f790486432f232f90c920cae064f019b10cda0cce429c8ef7016ae84a8024aa1258093a093709a2814300f78b65f0f89048644770253c0b5225b5024aae51967b6049d057f07ea83e2439390e5086ec037801cf40e94e7fa182c3948472721ca10dd806f0039e81d29301ceef4765c876303c681f4c09f0eede0f4c07ad06878ecad72bc8a9f66cd0486465f228f8765c849402918293c0a5407dc07df8247c1a1e3b891dca8ee854968873d439f21bb00ddc073903973b43948cac114727c1a8011fe8479023c01035091a84bd029602a390a1c141a1bae86f1437601bc81c9c0740125a015f10ac4a3c20af88af742b0a471854f8154471ce285246ef81c481cbc0e761db2230583f9c860c036921b510d12068c034f035b80d483948472721ca10dd806f0039e81d280cba865c431c8e5750bb28650032902f7d0f928c8e1d4d87c082ecaed0c5044a4b4072721ca10dd806f0037e01cc41cdc074a032ea19710c72395d42ce02cdc0ad2065013da2194817be847e45fb017f4191c042a027181f0148e007b842382925839ea1cf91cfe86ec037701bc01c9c06fd073781ccc72ba859c059b8da440ad20b9713da211f915ec85d442bf394686878ecad153ee87e090c8cbe5aefa16e80bb08739473b21bb01bbe0dd7039e8393d41141765197c8c2f030c0335819ae07fc5d89241a11bfe86ee0397015a4f0dc343d652414880a4207c647cf211c067b686ac43470a1590d400ddf02b4823fd0e6407380477351582e0b91d82eaa154c2ea428fdd78c100110be043104f3391282e0815802c1ca344172eb232197c8e7603a60e27093cc15540aac0aae076703c780f2007a903e981f941f9c87e907eb8eb610aa6106846ff21bb00e723ada42da02cbc4ca438eb0fc707e142d8babc9d6681f854b6e057543632363d480a868c068f81a600d5a9fda0ae22cbb45af016c00fc6bac642ca924e8ca0894c51bbe24da127601cc80e70a0860800b0371abe083692dba4a699b2877c832f21b113b641b1a183e1f56751e3f7e72741da20bb28c9e13b0a1971196e860502fc3aa6832ea9155d5341b991b9e8689034601aa9c834176518ac0bdf51d08612827c934e832e219750ca00c9e50b50b2e0eed0c1f0fe304854238023fd08f004790246a914c0a5814264bd4b92605efa1941ca3c2d7c3fa41001666c847d041b220ddcf941f71d22cdae01f1cba6b1d3c0134d09a4a913434421a240d3c0d6e036d018c50c648620030cb6d48355235590d588689068b01a380d1006a2035c035bc0d4036bc5b57a5c782a18e978522686aa46ab21ab10d120d16034701a880d700d6f03503a54834421a291a2e8689068b01a300d3c0d6e035c81a9040e8daf2526433db4355235590d120d16035c035bc1b7c3939446f023f8081a84c90a2305e207efae4dd6d268a3e05af81b691b6e87f4434481a304bd4868806ab8134d09a4ba3103e72e8b04ce21ef60800b336423e820d9106e4db20f9cb6b8026488ef03e2c17650c8a05336d6b05d94328244a93f78486842fb9128258336d827cb5d294292377d4904e86883441001086011fa1bfc8700438121bb01bbe06f20747839f80e9c980e20d0a92043812377c0de40e7e1214ad7390e9c97d646fa35cc53f2b36c925a282382bd210940ac2083645efa10c1228c92d1301c1765172e05931ae6293681bbe0bdf439901ce00ca0056e3f1f39f04344a29f8348834b80d5406da022e2117509a484d34447a215c09ba2d4043000630832f232f926c08635031b01ed41f7e07ec03fd03ffc1a1e0a3e060f8e62d16bc0b5f1b6fae5790fec8ddf02e081cd81cfc07491cd7a2a7c0a900a9702910176172668739439d21bb00ddc0e9603a983a7c736439b8033621910187c903e0bb285cc064f033fd189e104b0cb50cbe432c84d15cba432f96d5a25ea47cfa8b140f7c84fa1ccc041a00bb08739439d21cf10dd806ee037903a580ea60704074f81c945dc0389646d50cbe46ff237fd0e0486ec037701bc80e72075403a7017515dc0392d0cd935931a4422bbd0d121722034436679cb984859caea3ebd4fc839da50341002647017660bb28cbe4617030bc0c300cd6066b8343c72c095c972e3062919ff38480cd9048d5432088f820022d7c0fea8b9702e0817510e72873a437601bb80e5a0e56058b216150b048ade04278836824321c01ca9ca481478c99487d7c2cbc3f8412191a1e0cb74747a1d250dd80ddf06ff039d8524041b2147ca2ae080085d942ac015640fcc0fd61b4587e28377073e82c92919860705ad8200210cc086c2c5e1fee07fd07979fb5832f217840c280615060f9fb983fe9167860fb91692c1031fd243ca3d832f4796d5204364b0ef3065e431a019790c6c0f8e533a87be82eca17080c881276465ba17e4169e168e0bb28646123c05a6837601ce4165ca56a60a61e0660a63bda183e1f8a0bb28cbe4617018600fe08b2f591730530f070ede03b927748382a1bc0389c10010bb28cbe462b010c00864abb60dcc8dcf434481a300d540d17036a1fd59c80a32dd0b9a24230e930486465ba3a3d0e9286ec06ef837f81d2c0e76024aaa55d0bb085c30feb0d0f1208a2e5c0aa40a9e05d7a39d91bbe074947e705b059770ddf039c28f9860b065a82eca375d0de2a433437601bc81c9c0740125a015f115ee856103050bdf837601bc00e7a0728504504855c50a119408cc08ce048b81e640f38079246878e2bd163c05901478aa0ac0eea8ddf16a3a962c51a22af743a4815240a980a9e04fb027dc0e72873a473ba1bb00ddc06f003a281c100e8806fa05af8b91c3ca4e2940eeaa7d146ef82d7c0f28a411454f096004ac098560b2008ff434f24e0c69fcdb99c45432f947ba2d58155728fd05d7c29bc131c0a8e42970295d0abc32f9151e0a7f11b2291110cd8844d09a2a30f80b44a0ba67060b0e0b230485432f219501a1e38624292014940faa8b5f07d72e1e00ef48b2e70f9053c65d9253151be8377c0e92e1ce0b200a8e435e21af96d3635fa0ef485c102ec2aab90e72873a473ba15240a980a9e04fb027dc0dd806ee0378037f80e5ae1160cbcb746458f0e1310c28061605db017781fbe9d805b76816400db48db646dba1e010d120d160346090450d6209f76d4d37c045af816400ae4e11e0c529d864016338170830745038201d100df4b9020bb2b7f442f8098990d180d5e035f0373c704404d2435521a246ee0382e126d0a3c517be8ddf03a4b80382eca148449b41fd002eca936851e2b82045efa377c181e07490cb904c604c70176549b4282b1478a2f7d1bbe071a039001cc80e7007491c01a14840ca212765c0701df9662a997e0800b336423e011f4106c844916b6215240a982369428022df82eca1de51f2ea41158280c1450ca00b9702a482a780e72865c465ba1bb00c0acc5a6fa684c804c70263c651036ed02f2a134d4cb2a453041f099a411fe88ee1478adf611bbe071a039001cc80e700749199b019401efc8f6e47cbadae032e4a3c51bbe24f003bcadc547b7413490d548d575b76a1a240d1806230357035981b5e0dbf037301af818be86045bb80325d14ec30c7465737af42ff01320670204d243552355d0d12068c035701b980d7c28f15bb80377c1f2c852149e137951b768179509a684d2436921a241a5c06bc036501b600db4065e532caca20083a07ba5bcc2de6508b4861c44eb349b9b8a877d862fa189809d869de0be0377f0269a75f417ce369e59c18ce044cb226264ff081a2418be9fd5434601af00c4c068a46e7834580d7237650b2306aa46aba1a240d1806a2035c01b980d7c0d9606db8dd940efa98c4461b0dc543dd41979131c0a6f05472dd9c199ca35b43128501862fc406414bc87160bb2b502557ba93681bbe073945efa1cc80e700749037603a580ea6375007cb2263814de365545472295c186c846a197c85210328849d90cb8b748033621911989c14f80b9c4cee6e5e0fdf1b980a4446e78b6f40269275f5329c19b1166ebb6e0cbcb6ed02f2a13490da48689035e01b680c6486314bd8a275da4dc188db7e42d7c0cbcb714430a01858176c05de0ec02dbb40db48db646dba1b7509a684d24344834580d180d1f034401ac40d34364103c02ca8c0f7a89f765d536f40269a13496df629111b7e2dc000bca86d24369a1a241a2c0d7f036201b086e0637020aeb0420157f085e0313056885f3817d812fc20044fcf33810c6306000301826584816240502baa1080206c1aa92706355e0d10a40b50c421a240c005a520d548d57434481a300da40db70ec005e5832f219940fe28d0f1b6e21640139e1093089884164924c1e094fa2a41146ef81524153c07491333b36e8242adab11bbe071a038e81d244bd4b6ad1b5c03e7d13fe0f8e42648dacc081a868a468ba34580d1806b903520daf111fc046d48d308ff4507a11e00a58416e0bb28c8f0298849d90bf49672097404bd07c72323d21b4132408f2904e0a78999e0e00074c03a801d54508827614b3d32a30f7b0522029081f154f9c1f3a25d2a31a4b30247f1efd068803691fd5828084fd834481a300d1c068806ab81a6409a4b64109a70d0f6d190a3e6975040042b489ed108fa244515ed341a6c7f0b2f51bf0485424481f554c4236701b3b21a240d1036475b33a355d0d5a868c068f81a601b1e045d420f0aef835e2cdfc35f41a441a5c06aa036201175486a223e42f03667434421a240d5406c40269a2bb90978d7266c8e840d46aba1ab50d180d1f034c0363d1834121514ae09760269a87cc1aae848d4346029dceb7c75f035f4263809a486aa46aba1a240d1806ae06b301af809aaa48e0dcca5a51b9f0dcf434626268269a13496c828698434601b1930cc117551f011720cbcb5da451b0d8910cca079c03c1213e40a42052207cfa3e395684362d1489a10350d589e186a1b0688468ba82510d12068c023c01a780d48305720b704f81b01a2c786a048ddf072781cc80e700e7e0242ad8246c2a891703c283c7d6a9cd84c0ef4d7a60b2034ba47a701f480faa8522125a03dfd6af428141f5d07b203f501e010b200fdf525a2825832f2d7e90c28061503cc81e010c6086da4ac535d88242a19796bd68525029301e300a42052203e423dfd52642b420206a11e409928b826bba35e50290814880ef2b05e0ef13488434481a200da406e61aec11379427a936925a41e141e3e05935aa705936ba10b2f1ead0db7436ea1a301a3e0d3f034d0120d6b76121268ec35c66abb0e7e03a4a5328380039d80e98a55e0bcaa7b9430197aa8242a19790a480525029301e300fa40fb603ef01de909f2d6e208ba845c420e1ca39ac001f550b2024da1478a377c0e920a3e13108d6316b260aef45772d6850c920cae0329049d90f9085f002f2a180c4140144a196ea422431c817f80bca85f602ae0134d1f5c8d564647834581efe8d6f141d06c446c72363d0d12068e068f81a21753417650cba865c43248d59d0ca20c9f05efaa168191c0fae5abd0f7f8243228f86aec8ddf6a0304004211b19d8238012110d3c9354692d0e7e03a4890a54968065d4324818e46acea8c603288327c1efea85a07d7211c1977c17650f90b2ee423c897a80ca00fae45efa9308191c3dfe6aaa8f1f03cc81e700eea84f9051f2d5382c827b7851f354b8391839d824f28baf4243232f94fb892f6467f23359a92a1fb00f0484f9126d0a3c51bbe07491a9681fc50b203488434481a200d44353a1a98840d8242a5c8826d0937b4577a128c0d8c848d434623fc9a86a227c1a7e934a269d24b41214a197555ee8739437603a584962cdba0cbcb50e430a018540fd40780427c8d46c1fbea7e06a0505900318236dd4620868c0b912312859ba7b4835121a910d12068c035525a182c82777827c35048242a12110906885602168a8bd09a4892e1a4e8d579a5d01df1a7fc12190e000e764c1f048542ecab250401624c44241ad3340ef0b4c81a74220f808d808df10f9812350efc84781298a323c0ef28ddf093b2179927844db1081a868c034421a290d1aad9246bb81af80d120d1603470a91808dc0d36035401aa80d9a069d03660134d4cf28b360260a14c10bea05f633c7286315a1011c03fc22d924f5f042d023c8a8bd09a487794356219480d1c06a00242211b80efca5314647a3ef964a01215401624c44241ad29826d8a659034607f840d2606981a53ab649548c046e0246a223c0946116a6934d0f6090a883e020e011b009a6a1f30246a355d0946068c034c045a83388a8e8242a24b808d81ca308b5069e435021a240d1c06880356247f820021044082a28f146ef81bd41c9e043868f70485469701a7808ba845c42422120d125c041c042b0128c899432380c8a97b6080085d942ac0156415ec1f8a080085d944b7025bc0972078507a701ec80f6a0eef427c828f868c6854c1a2001e89498888d7149a8a169a2e8d1000f44a4c4446b8d08c50b42a3c687807a254318d1240f408534097b2377c0e40344b03d2228b911dc0483504a01a81269891fe4b4e293260b709760269a6ecd43e606aa446f01a24545206884f5f24c45005811c190c4a8bc206c1219197c85330298814c80f4092f646ef81ce05136859007ab2910455ee8495439ca2e780dd80e9603362802c09068569064f023b82d749f8c38ecabdd51e2873946ef81bb00e3a0720074b1ff282002116466ca3403420d01e141e9c07b203da83d590b340a3e027c0cb54161c340419c184db14cb2068c06e78164489bc10056454121567f28917078f81e640f38079242cd028f809f0b54e080085d959ba8cfb50ab2055a055b010544ba407e253e8a377d650ccf39146c0a9e19eba16686708cf960da40d574b31242b46ef837781c9e040056b62cde955741761175e85c23b8d04d24269a13240994914e1fbe09ee0290814881f2c87c252622263811bc80b6147c04f819daaced80faa0fdf678f2d4b5ed10599126d0a3c51bbe200b039c0ce0c49888b0e02c88459c22c80483447709eb4661c323e1f2d059a499533b059d92ce243eacb25167123f7e482289f719d62cb54ec04ce49163c339319d38ce0c2c8c189850a207ba432f2ce0418be8c37061b0795c65100cce4269229d80d548d57434481a3046b686be0b000a8e93f407d58242a19796716852405270198452083dbe671229010f75059a4fd106da46dba1a240d18cdf24f7e9f960d94b37f1b2d06da46dba1a240d18068803690355cfeac17140b02044909a10a3f857b41fb00fe2859a19b4228d809f0052119848f9f91bea7e586ef8393c1cfc24b4522b27bf13f2a7e886efa852832f215c465ce8633031a018d40c6c066503b903b9c0f38079e03da83efc0fd807fa07ff81ff50960333e427b01548153c09f703df216d4147c3309133a83e7d1f1ca7d146ef81cc80e7007491989a323cffe41665478c28f999dc19754962197209f00d0f02da890456610ccb20bb286521278232dd0cb88c0e122da16b513fc8c8f166f0b2e13f12377c0e640738073f01d2466120f9f5989ac14060a28739437601d14662a260b45cb8194865d82be3065ba19111c0414f40a7ccc4a166ec082090cb0501828a9718980c17654c168b970329091a9278429bd974415200a42052207cfa3e394cea07be45970cbf814decbba080084864477011e008f2295a439ca39dd0dd806f00ae421be8091c044a1771a1e694248a0f8241a9f20289c19485dc493c20b3208975ad9098e41b9065e594ea184c0c2a0616033303b780ee00799079b01ec80fb807ea03fc03ff81fee84b0027c32d3836d2a4246dbc273c6548868002a181518659605b502ccb2c6829081f39131c04d2502109de8200212194f7e28f4526d08d3055eea96f06ef81ce50e748e77439b01bb00ddc06f0074b01c101cac0744037d0ca990a92054c04fb8c0d0607e84604247011242b9088f7106d2e6a14cf87f4851f153b995004db10a847f8e12ee299242a204d3982981ff00ffc076d03b703cbc0f300f5f03ec81f681f9e0fef027c0c8e90aa4054902a602a7813ee07bc5941b28082640263c0bcaad400c1386d282a30ba68f2dc2cdc2d6c28f84988a00b174d0235c0ca831d6154503f9d64d807c4452b8237812ec046d09b6287cc20ec868c029d1d6f8242a1400191e323e03e6a1948196e8e8f43a421bb00ddc0e3e038e01435097404d350f981aa91aac8d574356a1a241a2c068c068f8120d0d1006b1036001ba80d7c0d8f047701469098c324442970297820ec84a34739048551c701235280a849804972dc9905e229bc131c046c42af31d4646d0bdf43140303c27ac195064023232451b3062851f0b2504eee8b1e19090a5a15d740def437c21be56142a835037601bb81bbe0719038e01d24401631d61545093111fce88d7190981f1111bc26590ff08120d5b249eb6191e91260aa6054a182b237f90e0086ec06ef83a3c1d3c200b18eb0aa2849888fe758a32c3e0171c96ea152e054d02a702a3c147c0594175d0c79d197ca96846f7a1bb01bfc27dd4243214cc0a6a053603e221ef1092a89760251087cc20ec846d376731d702eca32f952d08def437ca1bb01bbe0749121121971196e8605033a88e010ba019b259282a8a05b38fe784e781650147c3125174d0802c3cb631c94eef098e09a50897029a126f8243293110ca83062046b8aa281fce8b6718ce215380aa62835585083a591d2e874e437601bb80de40703071b838fc0e0431a8188601f350ca430371654a112408c288af122184958200214e814de048343e6ac5580ca4303703e22b2a5191e04240a1b065e465f2c5fc63248a760667219b4628c866c42a6b16982002c4300f9a865218c58c51961b6c4120cbc8cbe452b0153462a60cce433c019b10a6607c4446f075c09b6417651d2c8e9743a621bb00ddc0ddf0747838fc4bd4b170188601f350ca4266149e105d945378120d0f9a88ee032907d81278419790cf00c9e02e80333962a6853a0241ac5580f888c8f0299032dd1d1e874943760377c59a0844924df046d046f0a8bc804417656218312e03e6a1ef1112e05340298849bd1bbe242252f52303d1b4c32f96258066c464f01740627005544390a1c8d0dd80ddf03a989089267697aa60ac848346ffa1c0111dc06ee06ef839bc0ea824aa48450c371884a090874b21d390dd806f2039081c0860ac1552197c8a6e054781528152c2e9a10058796c4eeeb0dc032a0931111ae2a8a07f3a2d9c6208310c03e6a14f83ac0866c45c7812853fd03a5a131c202d5883a20dc0838c35e131c202d446f21c5832f219b461f00b8e06672189461e8861d02b2033bd169c96760ea10645032201f1108e03f9e61d407bc461f04d151d3c8751437601bc00e1c071320e905d95870217f84c7e0bdf462fa1cf50c3206ec074f0cef985ea10044cb21fcf41210400422101088112e07bc5654a10a8618c84c80311898fc09a48c5f43552355d186e0689034608d6d0d5c06be0a030a8e832f2b500617a84d3431283559199c8d160358901096a00134d0d548d574356a1a240d180d1f0241a1b040da40db706c7854802f2c1001613430a10230a1088595284311658027990aa884d6541aa387d0de01d361bde86fa437601bc01d2c0724141a8554820021765197cb0810230a37bd0df086ec037701c380e7a0e9616592395809ac0431027a2b2a50c500629021282f7d0cd8861d067705868200232f9088404221654a10c413cc84f5426a013590c522d3e070fa1f110de00533597d040046ff237fd0e0286ec037701bc01bde0715070f8118509ac042204f3210c5654c14840a4407cd43e22969c5264286312cc21ab10d1c06a04f5f046d0909048644af012b424ac12c0165cc11e476632fa090c8e9643a721bb00de40739038102ebd52661762147cc06a52b8375e1bbe0e7652b530411d2d24cd0bcb06ec039caaf7824321ce51cee86ec0378037f80df42be4092b04004218010c428d4a3c55056292914688abdd1bbe0739439d239dd0e4c0749037601bb80de00745074b01d4c0e080744037d2f158329096e5278410010bb2855902ad2d6397ea221dc0eb00eb603b181d981dae0edf0773013e00b6a28f154158a4a41bbe072603a48343c55eea8d1039ca1ce91cee86ec037701bc00e1c0745074b01d4c0e08071103a201be80800848657f28b5615a9609ae169d2117810be08af041b21255084a04230212017145b8804a1575228328200212190a92054c054f027d813ee204a570c8b91c5caa2e23422482258106c8495447b15c88200212195f3a2f69420c0106408c804680234823580920049103c703cdc1e7c081f02098343c5f5a889703c4227bc0b6a28f446ef81cd80e700e7e165e817655d341e5b153a82e5c26da079545efa17040ac816920b6a2fa7427b0a3d11bbe07385f4528f446ef81bd408722f8708c72cbd05cb816b10ca42cba1e2f04004243220b8105e087f0220011040924049303b881dd0594e2f70454f027dc0b6a28f446ef81c980e922f810230237bd0df486ec037803a581cee8d1a5eec86ee039d08d19205e0e96572581bb00e540743170c8584872b01d105c32058542c221705725c11851bde86fa437601bc01d2c0e7755dd04f85ecf2d2055ef0486465f2bd290b740b7605bb81e580fb00d0f05d721ce90ddc073502da8b2f45d34200b132c8796c3fc224c4446b8a9d409068fe656c909eb40b4a8c8f0f870485432f2baed0a460524029281498149c078c07a701f481f6e0fbe03318bb4d1a1e05b517490abdd4b1628d11478a93680e72873a473ba1cf11bbe06ec037701bc00de40726039901cd80e70074903a283a580ea60704072b01d101d3e06fa0392819505de62f1342a48153013ec09f717238b86572acb52c5cd40b3717258bc11151e2edb0200232f94b9e066c4ae424d8d0860044959530400465f215515d46083642190217c08c2a44f02210225c0cd88f6f570c817103f542d3e1eff0a9e0290814885a962e6a03e423dfd1f5c898e02380bb554140248743118144918fc909a10be1186196e84cc4cbf05d952f5232784ec28605484505d942e60327816ac865c46072422826928108baacbaf90aa4054902a602a7813ee04004243216d45d242af75478aa4a40e72873a473ba377c0dd806ee037801d25716cb5605d58100655dd0d0f5d3f0486474b21d393adc86ec0379037bc0e04aa960e728e77437601bc01bae06fa46a30e9643a721bb00de40def03812d48835001ab53e842a5d70cc1001089204230ada92a99748a1e140f1a0f1f02daad5383732373d0d12068c035501b100da82b8726d928d8090d0486465f2b9c5149e0529165e8b2505cf48a9e10058996449889fe1046b8a5690e74aa750241a1bb81f5ead9213d681c7161f49e590a44052103e021f2552642cb4423c81324eb9cb5a80b6ab9ae09a484d34861013216a04b251734cb6c96a3c176518ac2de742a481530153c09f604fb8b90d1ecc07b602f402f5851e2acbd06ef81d080c242a7512f207ac865f222fc117c2e4b1417217104ae8066c49c303279211410010bb28425123c856682e08afcd5c8084495bfb2cbd16fa8b85d71e48fcc5c322bf34224ae2382002121950aca95a46ef81ce50e748e7746ef01d240dd806ee037808fcc1bfc070403a201be85c322e23422482258106c8495447b95c882002121908c088af022b01255106c85c50250a10a141944534268e49da080085d9445f0a159172e0ddf05d7a39f80e920739437601cb40e8a23f31305aaf8c0b1c856e056f02f7d4844aca94ebc845340b5404233b73040051f98afcd084a0423141726271229a4d1e401624c4446b8a5690e72873a553a8120d0dd806ee03faa23b80e0805c15a95040042eca32f95bae85ed0617030bc0c302d47565e8a9d40fea85c115d621124084aa0ba0800adc343db01040082828f154948abdd1bbe0e77437a81bc00df404395a91065e461b013852c1a05f537cd053409c505d9465f2b51d5b748c6e063782f380bd22b8855f328f1557ba377c0e728732039c01bb0597ab6c60b82b60a0800ada4059b8802c26d8a659034607f84172e06be0241aa87911dca5c60b38200b09b621a3049888d5e035a01af81b9e048344770b648081aaa2f442b0125859728a6e2b910485434421a290d120d16069b01aa80d3a04d24269a4308131c04c8023d2914c121c11c60800848642eca3158559a844902b28108c505c846142c1a62714f540bf60457816240b1425f111c0230fd092a8a8f488904634eb92aae8200217650ab2055a07eb01fb40b6a2c7002432a4a451a20495445782e7858bc161917ec4d1e08e80565169d0739473ba1bb00de006fa59890485423281198119c08cf03cd01e74121e95c608b0b3622b90889609431682090d048653f4aa5a1481a85c506f7a2e78980425dc097840aa14ae09760269a7e6c4df41001090c8739473ba1bb00de00dfe039681be808c28449044b0b2a5092a8432021802e780b1c95c84310029b80a7a23d643b023599131c5eaa090c8458166c0b44d0dd80dfe039683a580ea62cd305d722e782996a6d20800848646f781ca81d3c0461422482258112e2ca94219010c459fa8e9743a6a1d390ddc06f0037901c541c3e07025545048642eca32f959c60bae42e702e780cd8849546ffa1c010e0286ee06ef81bc00e2a0e7e070f8135813ce89e642c4018a0151e0bdf49beaa96865f2174c0b880aff033622c5d14fe06290398213d50de438ba1ceeaa9b4378011240df41186090c8cbe42e9a9a5820021219197c8dd706ff038381d2c2cc0041b212550cd888f7226704624231a1124112c040051f0848683a6866c8200820dd6364273ceabc263901ac1979151c852e052f8135517b41035106eaf0a0e1c071452690721439221bb00de0070e038a01be957a475dc200415a564cc1548200ca7b608c30b9714ad215a53cfc1bf80e700b97147ca2d5d593286520457847e85cb88fd54ad415a53c649f9551f61bb63cb686e646e7a1a240d18069e03550345d3e8415a458bcb1bd1e941765197cac7c4637018e058fc23f343a421bb80e6a2837153c8fee82910ad087c7ca0ac49b42c72563b8a9e43d64931111ae08de0cbd2323c3d149f944968a3a2112c4b221cac90c10bb109f646bd05711633a796d0dccab8d1b9f2bc342a9015240a980a9e04fb027dc090c8cbe554f81950540c2c0c42e082dbc0bb08739439d239d91cee86ec03770377c0de00dd7039681d140e380735037a81d240df423f316198b0f0585a852910058121111ae08de03e02323c286410010bb2855802ad02ad81fac0bcf02d1a1910ef4c1001090c887f02200104808721182080085d9465f2b0850bda0c2f030c033581e6e0836422b0afa02c641001090c8cbe462b0b04916ec05bc079701eb80cd00836422b01635162e8adf0c55040042432b02508300468046b2b748242a197957bc3dda0bb28c5605b7840bd0e728e76473ba1bb01bbe06f006eb837f80e5a074503a101d240df423f315f9a17a017ac06124bc904004243298a1106c845615f18afa00b1c8b9e02e70971824ac1001086c04320ae42225823041765197c8c5603028ac49211425dc40161e570269a87cc0d548d564356a1a241a2c0d1f0dd9a120d1acc06c103588363c08d8041c041f840400aec848d4667215a1094604c820250d0f02eca32f9574085ec02f6830bc0c300cd6066b81dc41e6e2bac03faa237c0908869e435021a240d1c06d20356036395c3c10010b820b6f02ec29fa50e7286ec06eb81cb4106c84560219058c8200212195702887f022001248092607740230a37bd0df486ec037803a581cee065411a322dbc540c3b5a0d12068c035501b100da8ae1e0b82ac063afa04d3426921795084006030aed040042432ad8d0830041902340235809200491079f0195056e82a060f2b05d942e082dbc24f28ddf039b039f80b4a8c8f032301e2917bea863046f017f80bca84c0376704004243232f9569c85ba05bb016f00f5c07e605d721ce51cee86ec03780375c0e5a06fa041b2115808c48432162f2b40432a0a8181f5e8b6f0817a1cf10de4072513d9a14880f8088de025e9bb3820021765564a855802ad02ad80fda0bcf062b01950540c07e442e082dbc205ea8f1439d2377c0ddc0736072b01d100b46858342c121910112e30fe0800ab1143db01050563c07ac54aa2a0682432170416de05d85478a8d301cee8ddf037801bd40df404392d05067c0c5505d9465f2abe118de0638157ca8ff908008b9705b30a1591bbe0dde039c020d9086016b218ac0b6f02ec239d91bbe074203a48184832d4a9e87f74273d578c12190bb0a34c51a5046144f32225c26b4aba44760259002daa34682d7216390cf806080c550400432a0a818559a2ae0422b022bc106c9d795513295a4242a12190e728e77437601bc01bfc06fa0230a225c112c200b07bb21255090889770251011b143741001090c85d9462b0170416de282b126d01761469828d1041b21ce51cee84560218010c80dd806f003a281be808c28896024aa5721173c054802a0016394c0286050c55048642ec25a490e728e77437601bc01bfc06fa02312118d08a8532e09ac0495453f09e6858f895f44efe167515df0400439caaa550dd804302181061d0b050486439ca39dd0dd806f006ff01be808c28896024aa29f8ae44a81953ac12191bae8dde43760377c1bde072a039c81c00092a889602e28777508c28589175d24c554eb08df024221a790d12931e548c2a61434f234f90d408689068b01a380d1006d2035481ab01b1c040d4269a134948fe085e0260a15702bb41215090884834238011b8545e24c74206a44c90d12068d4252034d80d5006aa035d01af00d9a068e05472134d0d9805304260a2cd80c7c055c33c704855514812110906846e15178931d081a9132434483479094806aa035e01b681a3e0a8e4269a1b5809b80a5e025e0994062fc1215085a08ef0269212353f4e1aaa0d3c86a0434481a380d1006d203560103509a684d2425e24bd820021215090c85b514ad2a0ac4698073a473ba20d90ddc06f002248108c0e0806fa0230a22bc092a849602e2812350942853a479f0485432f2100411be055d0242260140d3c8d3e469fa1a810d120d16034601a380d2806a20357035980d820d97036901b980d2006920358835d80d9c06d006df01af81b6e0d8e02bb2a73c09aa29d002f2aa758091a888e029d01085151c85f50260014c10ce41686090a890e022988ee50b7c063e0b430bff3ae30485432f215a1166c29c345ff81681167c8453462fa19b8121c1702090a865e42b422cd80bb40bff030181681167c8c5f4337017010c80849a04bf90168243232f908b0046146f7a1be90dd806f006ff01cb41d2c0753073b82e5c175c85c502e2012550cd88a7e09ba95c8832f218500c2a061605db017780cc004f814b2a1a0c0a862970458fa9908270210744dfc121553061fe349b621a240d18069e035501a580d6804834861056d027841215080208df02ae893080908869e469f21a241a2c06940bd6a1b380da00dbe0229a1900121c7efe08642d5e527818c20800844e022b013c1106c86b4441b9d078231a118908ac8e7e090a8c5f436d236dd0d12068c034401a881a7ea5660dd8073902da906d82422a4f8241c1219197c85b54709048554a3819590dc286e54bc3a1a241a3e08df023701a200d4406a146f70485463b018f0479615044ac905cbd27c81588446f811b8aa9c1b691b6e8689034601a200d440d3f4f5128f50e3b04d613cd05c320e70688468f21a241a3e06aa036b0134d09a484be47ed070251a621bc80e9c401a14ae09760a130a6f04c708c8917d41219197c8700073b041a10b740b760ba9040042be22bdd0ac490720800a51a0bb304d24264a4678344234790d120d1f035501b680dac217c09a70689034601a201a7e0d574fa1275d4c8305fa0989135c50ef1fcd0f2b8796d31241189086820da0ac48e160ddc0e6f05cba477820e8215c206c18510bd4377d478c39d80e981006468d074c51b3040042eca2bdd0af88ad602b5015844b4020da509ea82b080323a590e9886ec06ef839381cfca04615ec8e4e4727a1bb01bbe0e96080327f386eba37790dd80ddf039c81c00836441a85d7c1cb50e5c86ec037701ce41d2e8d1a0a38051e03b0a3afd4bf005d9473f01d244852a4b4032887fd032ec37f90e00870243760377c0de40e8f073f090a50e9c24b44c0525f850a50ddf072781cc80e70a0960af484f542b0818a05efc898143bc1c510e2a86ec037701ce41bfe0e974d2b0485432f218c50c6489b7026f0137446ba2a3a511c9e5b43732373d0dd2868903460347c1a5c0d1703528117550f411724e34045d422e2a2203f9c26234cbd06d4436b21a301a3e06a4068f287a83732373d0d12068c03550345c0da81fce48ff048542228111115841171090a9059044f8a1b43f9c1fe10ca124160246c87cc246c12150da886d643460347c0d480d1e0246a4160206c128d0f3c1b490da886d6434481a301a3e069e0352034793d7c1765197c864603221f93824321c001cec24e40bb10e4f49b904865110a5148597893684fe6a82b06ef8393d408ca0b0242432f90cba865c43221db38243232f90b9805cd0336212550c888f3a090a84bd138d087cc08b89058365705c102b005a3865f21a180d0819b20b0ca82e43952756080341761243c161a465a34fa1bbc98cb46ef81c000e98257424f32814059b8a0642ecc92d1408ca0780fc6a4b4502905d942ce02cdc4968a066084611d60ad20b9702bd22d590ac2965a0ac005690af50560470b040042eca15f115ee856102b1095845efc377c0dea0400443b2103821d49369400c13a809da04ec464524b44c2f057543632363d480a868c068f81a600d5a045c451f27f4822e228fc09d8134a0e000e7603a609a5093cc3a590e9c86ec037901ce40e04758e165c903a44429f4e183e180843eb24c808010ddf4bd50ddf073b075853ee4377c1cfc24b44c170c9e0cd925b625ed04854291014840f8287ca42422120d08da575e49b88ddf038027b5826929f30269c12f5265c166938ec120d0908842d041f040d89a4069e8291014840f4287a3427c013450d54a3791aad0dd746ef21bb01bbe073903802611834401b493d0c13e52bfc75606f7c39d9308c2e5c5abc1219197c8a4f029405548241a1211090a846d046f155382e1019105a749e94241c32780b982d5a090a8484423707f0caa9c1795159e10364f1a2c5a0bb28cbe4637818e01fdc8b9702da849451d5c1219197c8a4f029403bd90aa88b9702da82cb91afc46c4396c1001090c8469046b01dd90f2a84b0059702dbc172e0d0f11d5a49405abc1b110d8ca405434481a300da406e606dba3fb936409afc4c421796090a840802048102810ee043e043f012300eb00eb603b181d981dae076d476f83b9808040406027c275e82e6029fc193c33fe147c9d6e186c04bc46a7273a43400796d0dcc8dcf434481a301a5c06aa036201b50249804d24269a3ab9097404b013a4013202f2c12f00bec04be03aea8ba01d7c8531029101664112e270e45af016e415de1da24de60768538d049301d5c84b00c1a89c954c4622e802da0343c4df8063246dba1a301aae04d3425f03af90a449c764e220d0f1387813490b72271d4290826383b049328444224dd20490d2e434c21a690d12068c068f81b481aae06dd44a722e84fe6a615933f06aa8960a17140bb08739439d239dd0e7886ec037701bc00de4070e038881be80e4a04e24230a911c2aa4186817ce04d3435521a251dcc1be9268486f002e2933e9360217680be0262303aea9b2116bc26da45f302f9c09a686aa46aba1ab50d12068c068f81b040da406e606db8363c0c62857551fd8568831927ec01b6e924c034603ab91aae04b00269a12f80b320897075f214881a1e131e45af8323c3b549b0c0c64980946dba17d8c54c2f9817ce15be15df26804d6d26bc45ff8180096d418c5480a0db7457721a300c064d0e4d54a6b3133f863185ff8180009a48d564356a34581a3e06c006c7a67682f2a1b490da886d5434481a300d1c069e035401aa81adc0d7f036201b681b9e06b602692134d0c648631534984c182ec295d05d7c19794d080aee4577a9a30199c8624226d065e4338819b8157e84700507a1201143c13fa16be0abf02baa2c3889b499f10db48689036926158319218c5186e5ec64128a09911c7047a93350aee84bb0295c09a6a489141d04d24269a1324fe242d7c1f5ca4f046efa531932005758290814887bf4176516be07f65278297a90ca4245546078323d1b4c17954c7e06324318a30dd32841b490dac8689068f81aa81a3c4daa131e10360b820b970ba90485432f217950c420600026921aa91aae8689034601b980d7c0cce429201494547498d930ac2d7c55fc1b691b6e8689034601a201aae04d24269a2658fe241b490dac8689068f81aa80db006da068f0134909a6863244c78103512ee18720b2624da4c030d570ebe936c930aa30d809784c8a0da486d643448347c0d5406c4068f0134915dca43540090593126d260b885a817950c6284c849570486459702ebd0b9c0b9e12db049585cb82ebd0e728e7643760377c1d2c0749032e297d432ec40bd4a62873946ef81bb00e920e96032e297c432ec377c1cec074c468d05d9465f232780ca092b60bb28cbe43230191017be864e0cd90644268b05d9473f01d240cb8865d4328104b865f294c547568ddf039ca1d240dd8065c432ea3a58193c06440cd906da46dba1a240d1806d206aba47f83be216683f144e1cfe741219197c853602501d65827c259383d0a3d5d08e0142211bc1036197c85c302ec21ce50e7486ec037703a581d3e066c429b0191048ba49da172e056e16ad21f41def2337197d06aa46aba1ab10d12068c034701ad40d7006be035009629151c88ff428104fd835121a910d12068c03550345c0da896620de29da217bf2589453f236d838d01c7413fe285e14fc125609a4a59547ed065017bf04d24ebea4cb881aa5e212c6c136826ac2cb91cd412cc09681342096804b546b70593469905390a270486465f21c001cec074c024aa76502eb414190bea283e3f9a8b8a0900a572034f234fd0d408689034601a380da40db706c7244682432933c65f41519277c94a00f28a54112a7894c51bbe255852b2817950da48689034f0482829101e25097c16850905056d106d05f0093b218e4191e0789425f014214912134e0904869e435021a240d1c06d20356017954a8a134e153e106851c421c010d3c8ddf034486ecd0da405e542f8012f80f128c8f24ed05fe129b22a7c20d0a388438021a791bbe0689121121ae1291490600904869e4344a527925a065d8243232f90e000e7603a6049e5175e85c202e1a4ce9271251f8243232f90d7025221289242283248194849103c5a49de04825285a1a79471a4d560af88af7456b815b017be8563106d0cbe526e2377c0e000e7603a6049e547042ebe2cc21b9a0904869e469f234fd0d408689068b01a300d1c06d2037301b380da006d906df036dc0d5805e54f2d8134909a68600062fa906c0b800b3f51e98640832924228f2da1b992cc28e22090c8e4e4727a1bb01bbe0dfe073b049e5175e85c53ac523884dd9a34f90bec05f548af0ddf073f01d2525e41219197c873d473f21bb01bbe0739038001d3024f28baf42e29e9f89498495825e030d85f741324206c100142cc086e498706880206a237c4016121210de20da08e004844dd9a1a79097a4dca132c17960bb2a4b41214a197515ee857c4305017f05efc7fd82ecc29bc131c90420bb28cbe43288327c17be86430cd913441b6f05d94329833fd0c1216ba0cbc8556055701f440fd007e142ba290150d8886c646c721a240d18068e0373036dc0dc88cd20d12068c03550345c0da891fe3f32134a096604b4025b01e854702850651968d56826524138507a35b91ade8689068b01a200da40d561233a1349132c04d3425f05e582cc046382fe017e432ec15a45ab41979199c97b146ab044c094305961dff0ad717bf0d6e46b7a1a241a2c068806ab2467860705ae8246a14e0289c1035097a134e090a865e4246a14980fa20fb607bfa914c2834190c229a33be0bb28651032e2303c28cc34580d9c168224e41766165c1df6097c04bd2055065002b805ad865f233f80cfc163a0c8606110cbb0c0e16ad050c4f2689ff827909ae8fdf063282b10836822682e3c250c15a457bc32f91bfc8702437601bc80e72074e05d7a17610b9c4baa0ce832de0a62285e15de842009a705d946eba1bc50dd806f2074781d003fec19720b34409a0b308caa0e9224224308065c82f2a325931461b4e254a2ebe0bb28e7e03a482f7d0cb885f8196f0ad6106d065e4338019b859fc14841e2c84ca026928008241414550a841452172e90360a3a14460b8433be47601762165c23b0175f0688468ba1a240d1806da06e7a3ff836221b190d12068c0373036dc3cb618c6165c23b04757069820b1065e431201888199c90370bcb04ca0bcb1e500e7305cc3b1105d9465f231b818de32de196e8ddf0e9305b5032905ad8243232f91bde86fa437601bc01bfc0e96039208d9824ac375c1bfc402e0bb28c0f133d0e9643a721bb00de40def039c81c08810c1215087c087e09e109760c39056002e08582839c85d8852b0a8e829b2373837c8776d1984197947820cce43732373d0d12068c037081b50462219560cbc8621033c8179547361956097a10360d5c04d546b7065e46b301b98199c8625053b04f082ec22ebd0b844bde1ceea3a94378011580df4118a172e0b66175f0739473ba1bb00de006fa02312118d115e76820e7a86ec0e830400422482258ed0c7c3432f44d24369412191d2c874c43a721bb01bbe06f206f7837780e0404625194900c8ab284858350a4fb91a3e0bfe037286558242a119408cc12060ad22bda175e85d842e6a080827c04d0865f23a580ea68d3645e885cd3197048d4faf840d83448345846e28d6f0296011b428341718677c186462fc12150d4406b810fc048d865f21c8c0e9823380aa9071a0390027f8517c19b10a801552090c9338024aa29f826588c1246042ebe46b01002094c0cf6463f065e46b301b991964118908c684553acd06e64bc406318319273cc4dfc118908c68400422b1d66867f866c86ff21c090dd806f2039c81d383b7032fa0cbca2ea426821aa91aac8689068b035980dcc06b111958333914bc87b20a6a19b20e981d9424f304a00aa90632432b219550cf24f62090c86f903801deb868b0d6f8667218948a4c225c231c1001165c04624231a1158089020da089a13960cbc8a8e517209de8242a1979186e0cce437321ba50d120d1f035801a94091a8445029709be83630aef85ff05e5836d236dd0dba868903460347c0d1006c6034d0103515dc842c08b90baf42aa21cf10de41c960d8886c6434481a300dcc0db7245d0485435108b9908a01236199c862509e10486465f2377931968ddf02e601c000e9812794eca04958777227dc79fc3ab913ee1d760d5c0d66318b0625052f8cce83baa27dc787c8280288c1950402a2137427c81979455285e302f2018d40c6c066503b901e700f6a0f9f428e88b310b20216b0fe322c70537826384192934843ab216b03f8a307c42f022af022ea1171088a22b3434481aa809a484c90206a87ad0d148478029c034580d72144e090a8688035107ec4206c34b90d308689034601a201aae809a452c0f1603e701e8c0ec007c803e501e9045301360452f06880369010353f9c089f09b624d2822e4164042d63e5a090a865e428e889ad0a4a0526052701d880f1807a507a701f441f6c228642c8085ac3eac89fc131c21d543448359843fa862313bd2274022ea1110415c20a00288a85ac08f207d54206a307d0f4434b90d308689034601b481aae1fce10bc082b82694121544982217420481028087a043e075b03b7844aa08b7469721a610d34868903460347c0da406e606ab81b743cb6894e0b20216b0ed11fce0269a7ec10c6284d245f3818002f2c1215102c08170232811980f0a07990201823fd0d3c8d3e469fa1a810d120d16034601a380da406e6035481a600d7c0db703560796c445a222b0fe70134d0c648be70983059010b58792832f2117542d607924fd9818c909bc0c370547214e4667439391c9e872843760377c0de0073d074b039d80e947fee43ec84b20259812d0096c07b010ff81215133e86aa46aba1a240d1806a2035c01b980d3006be10fc0796c08ba848d424c829bc5474164042d61eaa1acc06b806df82779435e144a08f005380a230a6f43bf0c1f0aeb05900fc306a2435221a240d1806aa036a07f38269c30dc4dfc10352264a0070d1117aa0d11041c11ff040042432375c1bfc0836424aa20dd08441979131c21ae10e5087550d120d6610e7218540c2c277a1a5c06aa022ea267d09a4841d02f8a1cd835c21b8835401aa80982267e0b2021c610e2a1ea50bcc1ec90d048280437086890355013490c5a1fce4369a1b511a2c068c06b38357881641ab81acc06b506df8135409fa09de42892188c0c4a325a42ea87a903d9086254140097704cfa1aa91aae8689034601a881a9e06b5433f216b1fbf06e6035f013f43cb60a8e4242a19790a5c0a5e0246a333908f004500289a19e84a7434b90d328689034701b981afc1e5b151d20ae41490688468ba34790d12068c068f81aa80db40dcf036b0134d3cb605e545f38632830a863090b587e184bb811103f3a134e0cbca15f430a0185442d60fdf460f8164009a493200c6104004243216e442cc2147106d05d94378a83190de40611030801d005efc1001090ca14f041b237791bbe070010a884958242a1349412486aa423c01a2506d417140b6a49e6090c8837105221558155c213a03f0a16e4404885c5024aa37f90e00870243760377c0de407390747839f80e9c7fee183e0590096c8575820021219423a05544dd481c850e448724437601bb80de00dd706ff01c640e0806fa024aa8484106c89ff023907668adac12191dde9efc424f0463827b21078274812f04dfc1215422086250b06a317d0a5c06da4246a1a2408f0820e0cbc8cce452f02a390d788689035a836fd032c1258899482f8147c04004243281f8420007a441c50485502d0835841c8878503d481ec80f6a0eef44fb81e8114de098e1052225dc133e86aa46aba1a240d1806a203730820d0d7c1e5b023c02a390a5c123608008486441b237791bbe070003a60836c24ac82cd064c16d506cc1a88246c32f931969ea224f304004243232f91e9c083646ef2377c0e00074c024aa16d43196a07f24f3065e431a818d82894375d1bbc98cb43760377c1d1e074c0edb9279820021041057c197914de098e1059218d40c6c07f142892307c2f541ae24080a0a4460f8fdf82daa0a2826481328081a8688468f21a241a3e06aa036b07f39020c818c3f9c80fa404885c53fe706b8435ca1a241a2c06aa036987f38269411e408f0040d48992802434441a210d124e2209a49671410704854f2b881f426d8a00b0f2d810350d1806a4035f02a390906852e2aa506b5035c013f4288c12550b98765240e6812a0cbc8688468ba1a240d1806bc036d0373c3cb67f9e11fc144e090a84090205010f810fc0ede03b901d813f9c86d3468b0263814de0d6709dd04fd064b05128369a1b550dac8d1603470347c0d7206b6068f20388242a12cc096804b5025b02038133e86aa4344829bc0d280d66035c013b92fca84a30a230485421f021f80ec0898e053781349202e94c50d551fe409a7098e0537813490d548689034401ad40d70040d427e811e4288c80b53f9c86d2436b21a241a3e069e068f20289005813490d54868903440120d08f21036081a84c909a50486493ca17611bbe0739439d21c680dd806ee04ff837f80e081d9a024aa11c8250c12193fd2049546ff21c090dd806f2039c83a3c0e9c800e0d3c93543fb7068902371d7a834481114fcc41114246c2178206c16d5000c7860356432f9175e85cc0336219140ca432de0bb285b902ec22ebd3b6e861003088bdf86470bdf82e21e4b820021765197c896e04b7812e4142e8a2f43229f0e82da9fa98376070385472317d14bc4e66097817960d101d87081b06a2435221a240d1806aa068b9fd5834f21a810d12068e034401ab009a484c80861017953afa10360ca22f7e186c17960c187d920cbc86d2436a21a240d1806da06e7840d43a1448ba12ee103611be055d3c35069e49aa1fb382e005a18577a2bb90c628be605ff85e588b20459c0c6098362163135f4fd301834182e1796113c12361a5c869a43448347c0dcc06dd3ebd064519df05933f1906c4434486a2836921b510dac868903460347c1a5c06a4068f10b186aba4d2822ec35591a2c1ac62a8a1aaa1a5c11760bb28cbe464f819440cd88bdf43a62377c73f42cdc5ab41c800ca428be3db8040042eca7c943ec6855502ac015640ecc0f1f03d401f480fd407ec03be213e43eec859003f12171415ec9ddc24f31f7043a521bc00e500af609b007e289afa32f9182c0c1f032e219750fc48c9f0322815e90cd89d581c9d060e0bcb1f4f464f81714faec303c28d423bc241c796c3194176524f285d846ef81ce51cfc07490376032dd0cb88753064702f7d0b984cee197c9f320f9f849e50bb09f2e46ef81ce50e748c8e03a481bb00ddc114d074b03a7cd8641765197c85c6033623a590e9886ec06ef838dc1d1e0e7e05efa3238f85c17650bcc05c53e5d0ddf0e990cbe493ca17611bbe0739493b21bb00c8a0e960cd90400465f27b343df005c5093ca17611bbe073946ef049d90dd80836432283a580cd884720224012850e0886ee039d017385d74327c336435980dcc404e0800848642eca32f90b8c093e0286a130c0bf40836465b23779193e0ddf03a6066c82002176512dc04b9142d040042eca32383dca86ec06eb87680106c84720261814350e38871e437701bc00e900de7032ea17e4214c12190bb28e37039c83a3c0bb0865d449f017e8286c1001090c85d944b7025bc097206520517a38f90e4086ec06ef838dc24f2893e142d040042eca32f90aaa055802ac8156817bc0766078f81ea00fa407d407e7a1fa81fac07ec03f681044179e05ea06878792509ec054902a6027dc0f728a3e0f4f01f890b720af647272393d0dd80ddf06ff03a581cec127945d7a7a850b8c4bde090c8cbe494a04958243215c4183e1e570f2d87a2516bc0b5f0ee281f91191e126343290170c196e84954747a11f00b9a06ec073705ae8f4201f91191e0b6f02e09263832f232f90b381e590f2f21288115e0b9e058ba1cb50e5c8e5f437601bb80de00def06fb01c281c6e0739074b81d5808c08475026202ebd175c84420286a16f40b880caf0336219e019fe8cce431002978f16c1219092a85b53b8b065e434090b6844b016d496441b991b9e8689034601aa826d8897709a706ec03968b178eac066c865ba14582864121925fe32fa3bec1e074f20a14f03c841d9342da9dda82da9dd18243232f93c2e049546ff237fd0e0486ec037701bc80e420739039701d180e9c1e1f4299819b10b9c05b5175f0485432f27798199c8c37062fa1b691b6e8689034601a881a7e048d42370484862b015510a7c062a05cb8b168577a4de024241a38350414c83bb68cbe46f7a1be10df486ec037701bc01d2c0e560392015510a7c066c42e31ddd82432315808c48def437d21bb00de00dfe039681d140e4804954299015510a78053e0315058c8243214f4115e046246f7a1bb01c1c072d074b076b109522c5e092a88ae08c50c56072b01d10ed1c12150dcc86e943448347c0d4c06a50246a11b849b422582c1c377c727c2258231c1c850e488725437601bc00de40dfe037d01cf0810c32f91bfc8702437601bc80e42073903a701551175e853302e6066c862b037f90e0486ec037901ce40e820e8f03a702ebd0bb086123b6f15f42b91133d175f0cbe432ea19710ce8067d0cd90689034601b981b6e0cce461b8632865f21189095886fa45cf81bc00cd8872402998554861f8582837907408ec708368200212191bae0dfe041b2112024ac10010dda071c041b22138084c285a0b8c19b2090c88ae029e012550a641552090c8dd746ef21bb01bbe0def201d05c40cd9065e46b301b480bca90b5030b0586c278419790c28061518bf097e09a7068c1aaf056a17bf069e090904004212820d91bae86ec037a04398b3a048382e29342830195a8834601af8547410011d2c874c43760377c1bde0dde0231a112441b41761236419b2175e85cd092b05ce175f0486465f214f40a7c0495433621c090de41d3a0dd83a5a3aa484040407017740bc0711a0cbc9d2b0e9a874fc3a4c8615030b02ed80bbc0c5f4e5121b691b6e86890346034fc0906848442361c778242a10f810fc0ede020101018325a1c46431184d4cacf412150cbc86140e93210f810fc04020203064b42b48711a0aac0405040781770177e6bde27e4048342422741908d8192d0e512188c2b24040d4216810b810ac169a4325074253a24868906b3074384efc19790dc206564337198a832f21ab80dcc04d5461b8cce862fa36dd0d184db20cbc9cbf4e70073c83606160d0667271c10c741afc420e020f838f806ae036901355216a04e1462fa40b4358c12152bf615e30aa6854742c0e048d4c668135508f0040d426c020fc316217b102f2a317d2f101b4a0cbc98290e6a219c4136c1406435721a240d7406e102982141432b412150cbc9b030e5c21a240d4406ae06b301b481bac048d426aa1795216a053a025181294186e04f146672180867bc726139641b030e5c21a2438ee861a3943065e435e01b84151c8656453b13d8832f219c439428689036f01b840cac850502f9019092f6208df0e51256482b3c8856081b1c65355f0485432f21a880dcc1c774246a33390bb404a329bf04854e41a578c091a88ef0251811e029941c89434481a2038ee840d42ed020fcc61419790dc21551032aa195919be629e0cbc9b030b068333938e0863a0e3ba1a240d7815510547214e8c13412150d440d66036901235216a053a2a4306564370a1b890dc68689068b01a300d4406ea035f056b454741979101c080f0e2a218500c2a0662062fa1b691b6e86890346036fc1a7e06e30241a598832ac179527e406d24369a120d0d120d160216811e410ac06e106b381b80202456ee37be8556055b870d4355e84b4025a83adc0f0c07a603d683d790f6007b103da06d9d36dc7082090a865e4204810f810fc0ede02440179527e414df036921b51090886890346034d80dc20dcf032b233390b3a6b82090a865e4d57a12cc096804b503c301eb41ebc87b003da06d9d121c1b83453b07019381606564337033392a8a662a0dc49787468b011b80d802afe2644865e458f06fd42f0e0484432b21a791a7c8689068b01b980d800cce463b0337837642afa090a88d70237012601eae9bee431c9be5832f219590dc286e24344834580dcc06ea06730cce82e08627116dc07aa42c805ea4a42c121535ee84b20259812d0096a075a075b81e180f4c07a803d683d790f6007b103da06d9d121c04960db706e0d14dc0a76053781e8d304e065e434e01b98199c9bbc032b21b951a3e06a12cc1065e431c819b818ec0c7707aba1e850a401bb10b42848482c815b28242a235c125c18aa062fa6ea82d0a120e11dc6e861c6e871c437601bb81bfc0e960391041a0adfc13b43736194003d522db80b2a65ea08008b1e0c5421a300d3006b2022d026fc1ddc8f3f4258027dc0a6205c10aeb2225c2b9098020935a1bb008480def041b21158230c2a390d7886be434481a300d280d66069f81b8c2fca8484432b265e12e4c08d70237018e4163c07aa47aba2db8cbd412150cbc854104978297c09089b400d3d04854dac819590dc286e543448347c0d440d660350812350906853a025184ee8242a19790c721b48024221a791a7e8689034601a881acc06e6035f012350a7409de4aec8a8e832f2235c35f81b0b452b015040a0a1b3c4344835980dcc139913bd0485432f234b80d3c06ba036d0120d0a609b2a0667237390dd28d16068f8359c0d4a04ee4251848d8242a1219197c867803128317d13bc8619026f0359d1a2c15ee0351841a0091a84a202518125508b405c507772225809428703438321bb00de40e9603a90401819de19b20cbc9b030667229d80c4a0a8e44ef2531435e412150dcc86e943448347c0d7806a534af065e463b0337c18ee1a5e08e30485432f2651c35be840a021f021f81dbc048802f2a4fc829be06d2436a212110d12068c069b01b841b9e06564667231d818ee11c6090a865e4d57a2ab8354e8576436221b150d8c8d8e46c7a1a241a2c068c03470347c0d440dbf06bb036f80d7c0db7035001b900d5a04834242219550cac9ab70246a14e808f00a8e4326a337c0a0a06250298268a062fc12150cbc846e0236824bc0c848a8e433715c7832f210350d1093a94344818500c2a06da18bf0485432f22abc1d9c079003e981f941f9c87e803f483f5c0fc299dc4d01a18e434da9a7e0cc521a240dcc0cce453b06a10151c892f0296014b809088d3e4350234580d1c06a9035601304269c1af50d7c8d160346036f81a7e66220cbc866e052f831d80fc68b6e0cbd9a76822d05918242234fd0d40868c034701af81b6e06ac0ae00a8e8242a197934aa8c76066f831dc34bc0471024221a791a7e8689034601a880d7c695e090a8d36469ba1a241a2c06a2035e812350a742a3a090a865e4d24033390dcc86e943448347c0d3c06e103528120d33701956090a8a760312868c80908869e469fa1a240d1806a20357035980d7c0d9606db81235151c8c5f4a03013c108a004520b231a27434481aa80d7406bc036d02a3918be8505029821370269c12150d4406ae06b301235342e160d462fa54491b6e84a30346013c11aae04d5426c04d38242a6834151c86be4346034fc1aae048342518438c27841215280c04f042518114008a40483469fa1a301b2c1646090a865e432b21b850dc486e34372a5e1d0d120d1603460347c0d3806a20357035980dcc0d37036701af81b6e06a10241a677c091a853a025182a3933c60cce43128501c62fc19790ce4052d02cf04718242a2438125e62760cbc99c9032b21b850dc686e4434481a300d1c06e6035f036dc0d5806324318a40d4199c867108840a8e8242a19790c7219850ccd066d90d12069e036d01b8409069035032aa33390dd28d1f03528123508f0629e090a865e4351035980dcc048d4667214e80c4a103546db236dd0db88d16034601a381aec0d3f06ab835f80906848445472128c0a0a04f04269a1360298412150cbc998a434481b98199c8a76081aa36dd0db8868c0347034fc1afc048444978a8e834f01b780908846e02368642832f231d80cdc07e3431922db81b6e868c069f8121111ae056002e0989c832f265a132e20632481a819b83164654e090a8db7436ea1a301a3e0d3f034d01211125c1176090a995f481aa1b690dba8689068f81a880d344292090a865e4ca9a1a240d4406e60246a33390a741059466f8582434cc19791a5c06bc036d0117108ba86324318a13b40cdc0a8e426f121c858f064c4328019424ca08fce88b3840d82ca87e1832f22bbd301286c44363236390c280689034601a380dcc0db70372040d427b0195a0814076d4b6f82cb875741768176c0bb702ee017740be0173609eb84ea4090684844c76864783066183832150485423c86335125e190f032b21b850dc486e34344834580d1806e6037501af89e8418e80be418830b068629c32ac1215081a98330c51210f810fc0488022c8537c31f4863d031e0533d08e286e643448d36832f219590dc286e3434481a300da406e606cb036dc217e8cce430d18c48242a19790be80be60b71a19590dc286e24371a1a241a2c068c0373034dc0da006ea034c01af81b2c0db709e80317d0c4c0625066726334081a843d021f011680b22855c2f6904060477982686eba37790dd80ddf039c81d308264135480bc317d0c4c1646090a865e49eb8120d0908846c041f06099094604780c58a17c80c341829032b2537caa3c5514667462850c741883032aa629d0c4a0c5f46dba1a301aae134e0cbc8cce4326a37391a2c1b82308c62620cac987d4372a20f8bc3456cc54742d392cf08734481590688c3501df50f060eef077b01df01dfc0eff43c081de827ae13a90241a1211081a88ee046f81df916dc056905cb98798370a1b8d0d12068c0373036dca6ec195917dc86e2468b0dae82eca15800b8211b502ea21ce51cec86ec06ef839b80e7a0e4f02d722f7d0c0c15ea090a865e4c2da14900a4a0a8e435e21af90d12068c0344034fc1aae040d4b2f84848242a4f5c275204834242210350838046c0c132128c08b48d2e434c21a690d12068c068f81b980dc606dd0a6e86568242a10f4087c087e024603ab908b48d2e434c21a240d1806e603718533c32b4164c0b243f7a26e01b760ed0859a0edb04854c02860bd09185f763048982c0c03840d841f0609c0d8259fe0be40c362bf106892ca704854a3a848d8242a6081091413d70909165e032f219590c7405f20c04a16400908869e469fa1a240d1806e606db8317d0c4a0cce4242a19790a480525052701224bfd42bbd264818ca0d1097d10d150b1f0a6224c90577c375d1bbc86ec06ef81c0c24de88e7029904a1834401a501acc06c106df810352fc20655432b217c80bea17e54bf1012091a7c8d16034801a480d62042144df888e8277227790c4c114e0a2019360dc686e4434601a38b2bc12152752147509eb85309087c087e020101018091014df0be684848344834580d8806c229cd17c84344834d80dc214dc0cad065e436081b98299e0cce432b218680dc486e34372234580d18068e069b81b400dd40db706c70531029ce047145bf814b4673419790c4a10b548eb0cce86b301b48216a13c20d125a520cbc976d425a012d40f4a07a603d683d790f6007b103da01010101c04b00bc205e1c0cac8484434f234f91a7e8689068b01a300d280d66037301b001b6e0abf4a62031d8273256a20d121b6a0dca8d1f035084848242a235c2d9c86890351035982ee286e24372a34581a3e06c0035082afd0906846e0246a14e8094642ce0cac863902ce85a587abc19792ed486662a771751441f85b390d12068806b301b48081a90b502f2a265c2eaa15824b97056040cac8c5f42ce836d9157e8d160d810485432f21494149c277a090a865e4b9c214900a4a0526052701224091406610331858652ca48689035501b100db406e10a62019552c468623031605a4c226c2bba2a0886232e5f0485440b0119408cc091703cc81e70ac4c4fb824241b850dc68689034601a882b020db70ab20c5f82c805ac90aac16e32e3d083f020f01211269a1176090a97110b83a10f810fc048c076f01dc8249896df434c2188c26ca567a0802089f09a724d451a5e8698468b01a300d8006e32d99065e4b77819550cac86350b79012110d3c8d3f434481a300da406e606db818c50c649035030a842d50cdc07a5199d04854232820fcb68412150dc686e543460347c0d3006a1022ea120d0908841e023316d082fa02f980cac93520c6504854204810f810fc048c076f0493129be0d2e434d21a241a3e06d2037301b7486a45b290d120d7f037082afd0b3a195a090a86880351010350f4a16bb032b21674157e86c0468b034bc20b2045d4497048d8242a1b890dc68d16034601b000d300abf482c93698242a4da115de843e0362a1b191b1c8d16034601a380d240698035f036dc0d40045d4318a18c90908892e020e0223d09bc04ed151d0655430221b850d1236be0b820b662cf106aa09a504012ce10400493ca377c1bbc083642248118d1bde86fa437601bc01d2c0e7724ef06a0434701ab0269c118908c688af299704d346aba1ab50d180d1f06db8363cb2ac49e5169c8ddf0e6d083f090906a0434701ab026941a24355417950da486d34344834580d3c0d7f037081b80157e8655432b21674090484790c9b06890d3d047a0907083e09a706e14371a1b910d12068c034701b041b6e0d8e02bb253102b441aa8269c58f90be8055c02fb015780cac86e1437121b950d120d16068f81a201acc0d3706b781a84081a8a0e0238962a8b0ca1a240d3c0d6e06bf81b780dc21551032b217950da686d6468b0347c1ace0d1e0b1381035157e859d024122158085a13ba107e042002ae81418321458680bca94da4369a34580d2a0d670229a215c4ef4180826941a501acc06d202f2a42d409e089de44cb8180808a6865549a914c4853b0189418be86dc4347035f8547419790d5c8d5f434481a380db406e8273509b6026aa18710d5c86890db1065e466f829780cac84d54370a1a24357422580b8a04a142c321c150de01cb2197c8dfe438121bb00de40e9e03a7040180cd885c419df15b5092b065e435121a950d120d1f036d01b840dd20c5f432b2189419be333a08f01236080084864ae421bb01bde0463423121124115e0456024aa20d90e008ddf1bbd15ba090d057643632363d0d180d1f06db81ab42210317e200c15521b1e8d1f035684d38326865586ff03838092a8b9e045784ac82e284a1825184538537847a8349035380d62093644df84468242a14e80a82048d424c0ce68242a277d13bc84a608a706230acf21b850d120d66026409df832f219550cac860203250277d1acc8d674344834582aa28dce27b1065e43442345d0d12068c0370855451b9e4f6e0d121a2227e4120a2b048bfe032aa1b951a3e06a1090713ee0907065e434401a880dcc0dd60ab204fb8090893db4242a19790dc486e34372234580d18068e036001af81b1c14050246a1290094a0a8e4338833390c9433de09482a3a090a8bff05ff019550dc486e44372a34580d1c0d1f0360036380d4205764242220fc280a040d4477848d836d01b8418be8bfe0cab065e4aa20317d17fc0621032aa33390dc286890dcd065e436d236dd0d12068c037301b8c199c864a0cab0485432f218500c2a0616076f01e64176c0c5f436d236d91b6e8689068b01a300d1006a206b301b001a7e06c60241a1211280a048d42520128c2784317d0c628be62777065e43442345d0d12068c036d01b841b9e0c5f432aa19e4667419792710868903730333909068d3f4350a1a301a3e0db703728317d0cf21956090a865e42f2a1b490da886d6434481a301a3e069e035e035fc0d8806de037081a901a3c06564241a1211280a048d4252023bc151c840d466f8141411be190a0ab805680aed0def437c21bb00ddc070e03889264853b01894a6d44e7032f418f00c7a11c609e08d6646b3a1a241a2c06da037081b4c18be865642f905e5832f217c80c7414ca199d0896092b0a7603128317d09e086da43448d66831302c7c318c1215090684844a5221a240d8206d2037301795295e86e24371a1b911a2c068c034701ba80d7c0d8e28a9065e432b217c80be8063a06672189418be8db7434601b189de412150cbc86ba035e01b100db406de037084f210cac890e029d023bc151c840d42828337c11be083f02982190915de8576461b02c7c0ad08c5f4361218941a2c0dce199d0783077b03bf81dfe8781075703bb80ef40ef703c001e080eea13f20a1a84ea4172e51aa0cbc86a2435221a950d12068c068f81b680dc206d40374939e8242a120d090888ee046b851310dc286e24371a1b910d120d16034601a380d4406c1036901b980dd406be06c70179527a0048d447781035107e0aef42bb22c7c2b4419550cac8649031c8510d0d1206d202f2a18f09fcc1b10279088ef0206a237c107e077e42bb2170416cc0ace05a7216b9249e1cd20bb4062309f202e5c09068484446b8509d0d108d17434481a300dc20dcf280104854a0e21a241afe06c40370850140caa848d4300823bc9f8412150d5c0d660373050010dc486e34372234580d18068e036001af81b6e0d8e062fa5014091a853a025182a3909e089b609ab046c023701035157e042e0aed065e432aa19590c9406390667231d80efc85c105b3046d4169c85d44860873589eba188c9f741035107e15da0cbc869e469fa1a850d12068c068f81b981b6e06e527b9065e435121a950d120d1f036d01b840dd20c5f432aa19590c94066e199d069e49aaa1a8527308d1f02f901b9432b412150cbc892f024c02a3914ec0cce431d12e7834f01af01afe06c40370819592772868c036181b500bca85f40577a15d9163e4dfa090a865e43520373c091a84844497811b008dc0a8e4206a29d8085c0cce42bb218e855fc19790d108d17468f21a240d180d1f036d01b841b9e06d6032b217950be4063a062fa1894667419790d3c8d3f4350a1a240d180d1f036901b981b6e06e502f2a317d0cac8625031d0cce834f0483834606d482eca45c5189c4d3e0d12068c036901b981b6e44de085c15a20bb28bf726ed05900241a2bbd0d40868e1b1d05fc19df062902c7216a867fc1a240d1010361a3e1a6a0c3c04c209c9056e16af0d1706ab84308206c11b8246c1640269c934b15df068c0dc7059026bf0cbe42e2019d82c34307c214610b00858a34b90d348689068f81b480dcc06dd226f05e5434486d2862fa4c7c371c4d39269a12120c1433fe0b201172269434fe0d1c1ab20d8c868c0d3106890dc306890d710cbe462b1183861f0cef83460355c26941be925cc86f002e2039dc2ec417610b884bde0bb2860603028cff865f237f90e0486ec037901c840e72074e02aa21761175e85c42565048644ab84ac50aa885c40392a17610de41cf21b6e868c0d8d04d343192355d0d1836de090c92d2098b224782590131746ef927682e292798243232f92546130f4527814a00fa84aa2090c92a446ef81d2424ec8cb743dca4b050a6a12e6096b01185175e88af039ca40ac24ac12551bfc8702437601bc80e72074e05d7a173833641219197c87000391839d80e981279424aa2ebd12ae0b9f02aa233b83364377c0e4615520c34339a090c8cbe46f7a1be90dd806f006ff03a581cee0495433622e7c5d7c2bb909a48d8f468f86ad8243232f90cfa12800cd904004243220bc0880075e44fb8343c08c2927646ef86f98200217650ab0055a02e281761243c160e090c8cbe495481761175e85c40958812551bfc8702437601bc80e42074e02aa233f833641219197c8b9f04ab819b10aa88e96437607218946048682aa249d91bbe1c8e1bbe39da2524121a090c8cbe44fb815480f7007b907bb849d91bbe0700073b01d3024f2849545d7a1710173e19b20df20700073b01185092a8956175f0739473ba1cf10dd806f00379037f80df40725024aa1185095415521d2c874e437601bc81bde070209380461873b01d30200c17620bb28e7e03a482f7d196e86060cbb0956092b0486437c81c00201811860a1a8e37438ea1bb01bbe070e0389026b8271410010bb285d8439ca1ce91cec86ec03770377c0e7a073503a481975196e860605efa1560156c168e16ac873943760e6e85cb817048dac1215087a043e116d045d422e210f00884044e044f8114416be12174259812d00f4c07ad07af21ec00f620f6702f003d5d2456121d434481b98245c8db743460355c268c1979206a10b60c65061902c981704243a86890360815a00aea8b97055b846d40b0c85d448608e56835504d1832f233390dcc8689036c061c8242a4578227c116408b3842c508c80465023301d640f0a078d078f81e581e5e879903cd0100c121e079448ef8478123fe11f40aeb0be6055fa223d1afe86c0461b81a241a2c06e606db040d481d415a10c06062308f4a1b690d120d6603730223d186e09b7229510350318a42e92290854306e7226dc1a2c0d6713bd0b9723a90691434921a241a2c06d20373035581b6c103521ab06d443460dcf82eca32f918ac059302e0846d40ba88739439d239d90dd806ee06ef81cb40e7a0745072b01d24236005754567015a10b1c85fe05efa18a90ac8067c02c322fbc17ec196a0aa6100642eaa3a590dd81ce60ba887394376037f80e5a073d08340469d0b6246660bb290350319218c10d040620081d216390dcc856e034482f7d1afe05f0157f05d9436d236d91b6e8689068b01a300da20dbf0373037580d800d3f02e502afd0bb405f0047fa2f7d0a3a056e0326118286738c3f82eca32f90b26102f439ca1bb00e5a073d074b02f7d22de11710336219b420748681053b0cf782e7031382c741979197c8620031281639199c85ce0336866c832f21a2122c242c20cbc86a24851a1a240c2806152035079c05db82ef822a4040d434421a290d120d1606bf81b08157e43ca083c10a642baa1a8d206015a20bb28bef05fb065d881d229d84ef440d40c6290ba42a1837390dd08d1603470359c1abe40b20d8286c24344834580db406d306e7040d485fc17950ad090300da7054009591005090b0485432f234b91a5e8698434d21a241a2c068c068f81a200d4406ae06b301b040d9006c9036881b480dcc0d4e035881b400db20d57036e840d421a810d542f2019900f380bb705df032fc21e0048d4883a15080a86063144eb84d2887881035088610fe42ae815d5172c056842be9032887ca43ed0a5c187216fc046c126d06324318215140c4c10f2441f82df849b415a02bac227c864c1215121c053a0228043a90802434a081a90e14313018c10c6284f042a30135509b2134e0ad00575420f0108009a684d142a3015100c648631430e213a0804c413885fc10240ee442fe090a865e4246a14e808a010b30206a42fd0cc810c303192263c09a284ee426c84d582a30263c26941bb839d4375c41b4197921748615085aa40dc667419790c608631430a01a08667419790c2a4252096804b509dd10a62077065e43442345d1a3c868903460347c0db40dcf036b10998242a416020b212360cbc86a2435221a950d12068c068f81b680da806e9081a833390d0410370318a188c2f2c1b110d8a86c646c7a1a241a2c068c068f81a200d4406d2037301b640d300db70356840d420ae840202018101020b01059082d8419520e006324318a2f9c839412150fb21236135c1396173c125609a284ec08b90546022ea1074269c2e5c5d7c2ebd0bb08b9e02e284958243212b812be1256090a848d432f23ed80cc205e54311818c108ba84440c3904854824865e8228045c8221845d88220413d102c079903ce040e90bca8682208b104a4259812d0268c40185d7c19185efc412081dc1994246c1215087a043e116f06230c630485432f22ed8176e05dd081b840e82076848c199d1033081b0485432f2245c66741a080c3418ca0d0206250c63089f08b9062602288b0f868b06c282e08164c2ec434586db413544ef41bb06ff41795081a86d6468f8d1e83a6040180df20700073b0118d08c4848645d7a176112ac093f092b06da0c61052d051b8a8e84f704ee832f227bc20200cce453b01894278c30dc14bc13860e00046244578495824aa115041b427bc4df412151f9c4016200232fa081a848d468ba1a3035241a141a1c19b2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16732 20827 == neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16732 20827 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.conC 11 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 5 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 23 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| neg 124)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b23 : f 23 = true) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b45 : f 45 = false) (b48 : f 48 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 47, 65, 76, 86, 90, 96, 99, 113, 152, 168, 193, 205, 207, 215, 249] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b23 b32 b38 b43 b45 b48 b49 b56 b76 b84 b96 b102 b103 b107 b124
