import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719709601923) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))))) (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 91819355463811) (leaf 117877573070759544562450567)) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 118480929112868742923075716))))) (.fork (.fork (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806)) (.fork (leaf 118482109776551452888604804) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015053) (leaf 88520417976457))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 84023517546408279781031942)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 48929945346069)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 26))) (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 12550643867) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517)))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454609)))))) (.fork (.fork (.fork (.fork (leaf 125736550106432867944038544) (leaf 1335331)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 125906229502117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (.fork (leaf 1368103) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (leaf 127550160255335989672951942))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 59927477723149))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 95119232770189) (leaf 130303739076749)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 62126769446957) (leaf 62126769446953))))) (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))))) (.fork (.fork (.fork (.fork (leaf 33538661720085) (leaf 64325524299813)) (.fork (leaf 64325524299797) (leaf 64324987297813))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 134702322573461))))) (.fork (.fork (.fork (leaf 134702591025301) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307680279) (leaf 30239992635415)) (.fork (leaf 34638307581975) (leaf 65425170161703))) (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730988573316399126)) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 132990990575935767857922200))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 8657575993)) (.fork (leaf 8657575985) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 55531042054213) (leaf 55530236715013)))))) (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125908377215173) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 98531217821735768226848834) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 1646665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147913)) (.fork (leaf 128106595131529) (.fork (leaf 128107668906121) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 61028197523471) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (leaf 122609439695047))) (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843385361)))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (leaf 114912724066449))) (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 1744981) (.fork (leaf 64327135043605) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 134704470319253) (leaf 119311307415701)) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804653068499) (leaf 122609976631447)))))) (.fork (.fork (.fork (.fork (leaf 135804116164759) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 103972048137830297584173128) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 123709622493385) (.fork (leaf 1794139) (leaf 67626341195803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003676356763)) (.fork (leaf 138003407790235) (leaf 105181121531399715726983244))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 1826911)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105784551419033653416149022) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 145080544100153216969933008)))))) (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (leaf 15369789635))) (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338361987240)) (.fork (leaf 147498100659037338227769512) (leaf 1925227))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (leaf 69826572574799))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))))) (.fork (.fork (.fork (leaf 1974385) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 138005152948451)) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 113039213249465437307715638) (leaf 140204310323415))) (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 122))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707)))))) (.fork (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8523833435) (leaf 8255332459))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816731)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084797)) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768245)) (.fork (leaf 141304224768237) (.fork (leaf 139105067245805) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)))))) (.fork (.fork (.fork (.fork (leaf 141304358985967) (leaf 141304358985951)) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (.fork (leaf 140204578889919) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358772929)) (.fork (leaf 141304224555201) (.fork (leaf 154751987681179281534091488) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4399639))) (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (leaf 4227373))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4342097) (leaf 4243797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (leaf 4325721))) (.fork (.fork (leaf 4391257) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4243813))) (.fork (.fork (leaf 4211047) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (leaf 4563499))) (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4456841)))))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (leaf 4407695))) (.fork (.fork (leaf 4456847) (leaf 4505999)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (leaf 4489629))) (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))))) (.fork (.fork (.fork (leaf 4424097) (leaf 4489633)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4506021) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4506023) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (leaf 4555191))) (.fork (.fork (leaf 4424121) (leaf 4473273)) (.fork (leaf 4522425) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4424137))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4538829) (leaf 4407759))) (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4522455) (.fork (leaf 4538839) (leaf 4424161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4473319) (leaf 4424169))) (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4506093)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4424181)) (.fork (leaf 4440565) (leaf 4473333))) (.fork (.fork (leaf 4407799) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 4424193)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522497) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))))) (.fork (.fork (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (leaf 136349106503696))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 745491) (leaf 1794067))) (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (leaf 942099))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11677319203)) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (leaf 1925155))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 95669054717996))) (.fork (.fork (leaf 11543273516) (leaf 109962706092076)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996)))))) (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 136350985551916)) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 11677687854) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 136351522422836)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 12214558774) (leaf 123157516910646))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 1794107) (leaf 1531995))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (leaf 1532019))) (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (leaf 1990851))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 942171)) (.fork (leaf 1990747) (leaf 1794163))) (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff23cc212c41d1c0776079701e810f460f4e8e2d048347ff91e3908c8048a03a201dd40f0c878803c647168241a18ad1ffe4763428c014680e9a0e9e077b81e600f8a07c603e501f311f3c07d223bd81f216e001f56157e09cf03eaa196017bc051523b901da5822909568ec88690434921a4d3d88865c065f81980165c0cb7067f819ac56988579680104e828c9472e4597109488eb4849203a901d70838e8bde0ec30fff23a3212400e860efe078721e240f1a474b455f83c7d0cb0051604e782f7a2e341e0517be46af5b4c013a03b1c3ffc8e664741460f11c583fc43ffc8e740fee07db8273c8d5e8bde0ff54720239b31c2d139f1b26139e46f0632f0ffe82f981f781fee09cf1a1446afa38e91ca90fbc0ff78e154252239323bf80f1b1c2a1ffe472203fc03ede38551c7d1d7d1c560fc31c5a8e2c8c1e8e2b0fff043b01d0c0e8c0758475b01d78139f1bc21ffe470a43a903bf81e6c07d907dba1f780fc209cf8d9909cf8d8309cf203491c088e0685f3075b81e26364d1c06357c1fc237ad1bfd17bc3c7e68500fff237b81d640ff486581b800145a2c942f780ec319e21ffe0eaf03c281fb50fe846e643ab01e0c0f3c07d907db03f7c0fe646af45efc59ba370a10340f4407a60ee8c6af8315b1b4516fc063303ae81e2c0fa607e2236b01fa96e001ffa157e059d206a1044484ab042e8d98840b03ad11abd17bc1d828d8c85bd078791b1c8cbc1ff26e001ff28d80c6c22360a2f7e3584103017bf1abe8d70840c2357a145026e48d4e432e019c1c27d1ad10a9207e5432c45cba358a4339328909468d5ec6990fc94659232d11aa108c8074303bb11a6478fd1a8d0ee807a31b81119783d4d1a7d1d6c0788234c87fd87ff91a600eb0078607ff81fe90a2b196e8d16875603c183ed80fe8076e634622cb883cc8abf03fb2196230ed19e607ec120d6e08467d4232811980efc078c078f219606eb8c67f02c133a69b8202cb9476d19908ce846775b80467882bf405c83eb40afa31e908bd8c543ffa0906b704043b810f00ebc2d8943a0a15e415ee0753445ba19a50cb806bd09820d0b03b042cb88cbaad8943a0a2bdc0ec086588b49463e455fc23b832c45e7845b4657824903a3a0f64dc108c6c8658029c84c110d7a865c033f03c7c8c8a87a9135da2cb88bd28f1e03b001f580fed02be1ffe07fa4cce01d800ffa463b231ea167a117506350fc708be1dec077e03c181e308b121e021ffe462d423201e0c0f0cc62e03c02161630dcdc022f95189d0e8607768c5305168bcf051422f38f1f831623ffc8c40863c07f7a14500b0318628c38c61d5b8007f6a2d207f6a30d0145230c415f80b07011e8c22460c43ba03cbc0f46370222d245ef820481d381d6c45ef5b8045a4a30421df81f1e45e78bdf0fff22fea2cb8846ea6bb22f43179d1dec078643c401e3212ac3ffc8be68ef603c321e200f180f1e5b80117a1832906028bce0f1e212901f581ffe07fa43b001f900f520b37815f0fff0ff5375c07ff917310a920efe07c701f641f6e87de03f091735116c095f22e722afc0b02059a1b8204eac6d12a3b7422411741259a864a0f6893ab43eb45891f5d42531dad37008b930eff07dfc5a4a2e321e140fe1169208008fff1b82116dd08d00469048f83c390f14078e03c0acafd12be0585059bc192a2da81fa62d2418ad6e0845ab110c8a0903a72a6ca134d086304d5e993a1ffe0b2e22d383fbe2d25090c845e8aff84a10fff028b116650eac079e07db01fb51fbe07f407e72167a07ec3ffc8b2485be03ad03e7c1fec38fe1fdd0fff22c423cbc0f3407a047a703cdd15fe059d8489058584ab0fff213101fe40eb007cd03ee03f3d1ffe370405ef0cb34844ead7720c5b0cf089a00ede5a2a810d83a8c86c34362a36390d9086ca436201b181b1e06c9036581b580dc206fd0382038381b6e06e60377037b80e02071c039e836f81cdc06fc072789190863e44ec03e1b14b81efcc4ce46a72353d0cb8065e0336819c00cfc0690035a81ae419be099f4809314e814ecc53d023f210b408f2893e024a211cc9254120d107c092e08e104834315a14d48726047e441f011c109082e5243168193083f8313e0906b70404ef013b48a008535228910af50cb80cb70332833780d0c0d1e035601af4324297a8067f233fd0d00865e065f819800d1206920339835de14a43ffc1a9c8d4f432e019780ce0067e035c8337c133e9012426210e4c0f70a1a1423f230f809e6313e1ffe44f146a7219700cfc0690035c8267d20248a764262013c40f70a1a1461f0c4fa15ea19700d0c05830bd442aa8241adc1013fc38290277113953dc306ba09068fff1b8203df9899c8d4e43552bf640cb806620338033d80cfc066122432267d202499ad0296014085aea25fa70988579809b04834315a18b11ffe3704021b021b83a8c86c34362a36390d9086ca436201b181b1e06c9036581b580dc206ea037e81c101c1c070b071781ce41b6e06e60377037b80e02071c039e836f81cdc06fc072789190863e34552234227f8540c38291c3a013b8890c852b0296014b48598048e463721ee108fc84950235831fc08d40494602a031f908aa0f5f42930152109f486500cdba137024a61186090685b5431623ffc6e080a76451f01ee188da05486166011f908d4092e0c8a827dd091c8c7e602501874127c065102e5211f0156e165a0c5885330299031f9596012520c588fff03e1b0e4087be43e1222a229dc14fc053002988125118fc8473030e013f92634849e4c8b81374260c16d50c56b70422180267d19fc8cff43402494c0cbc0cbf033001ad80d2406b206bb829d986ae8476221a817290b9605c1621b831b90c8206430627a2ed8305c18ad0c5aad960b6a8ab70312814350bc701560c5684c421fd21970196e0cde033e035bc883610126205829d90d2286924349a1978197e0660035b035d80d670caa0b6a8cfe467fa1a010cbc0cbf033001ad80d2406b206bb90d5d8648847602e587410286c120d0c58b704080930d4108ec042d0286a11e5081c898f431201284097c05dc063f231fcc7fc16d50c56b7040336819f80d2006b0035a81ae420248a7661922172c25880b9f02e701729189e860b4312819280a1a8c6e423b014909fac14ac0a6b0f3a0c5686bd435f219700cbc067e035801ad40d7206b804cfa4049864885b605cf85ee93106313e090685b54315adc10875a84c421d8a19700cda067e035801ad40d7206c0080930c910b9612c405cf817380b948c4f4312819300a1a8c6e423b019113a2c11fa196e0cde21c590e4c23f418ad133e867e467fa1a010cb80cbf0330032dc19bc0d1e035601a480d640d7721c58414808fc8a5e423ca10b80c9c064c05df8182d220a313e090684a0021684798339a19800d00099f61a4901287ff811a886e6099f48092bb7c098804b9041f01ee11ebe840e4293026380a9084fe42e0b012886d0850d432e023d80cda29840929067e432e016d51ffe07b861b40adc50bb405ca42a9018742c74120d0b6a862b5b82016d80b9605ca4264818940a1a88f6024a21254091c852e056f8fc6c6374120d6e080a7661a821a010cc00673869704835b820267d2024c349023f211aa170c18ad0ce086714339219d10cb8065e065f819881ade06b6035901af2195418ad0cec8cee4677a50d9337c065c032f032fc0cfc06b0035a81ae40d700cbe03540267d3242432442db02e7c0b9c0c4f4c41860b8315a17050bbc05dc1cce0c4f82a1815140a7837042178a35391a9e86a84354a1aa90cb8065e065f819800cc40670067b019f80d100690035c81ae019de0d0f03308267d2024c2f94f67012f0081c842d04c7011f909e004f3053b2600d5b1c3ffc1efc8a2e03e1abf64335a42cc15b3897e87ff90b141efc8a2e03e1b0164540c38291c3a10b3008fc846a0241adc1085ba0a76449701239127c124a092904834315a18b11ffe37040296814b018dc87b84247231fc092a0c7e424a22d7808aa0c0e324f04835b82011d811de048e424a9013824a42778145e89fe215ea19700d0c17a80929c2aa8338019f80d2006b90c90a267d2024865d425e819780b828cdf02ef02638189e84f30278811f920a411e60906b704065b8199419bc0676068f01ab00d7a1921467f233fd0d00865e065f819800d1206920339835dc84de8535214721288091c846c023f210a823cd09f40906862b5b82011f908dc046c0207212390a5c0c6e6087a30b8329204bd0627a741442fc18ad6e08047d0bd28663409ec84f4423ca29790b82a5c20ca4810b80c9c2efe09068fff1b82029d9147e052007afa1239127c0494444701185115c1ee217bc425d2113a2cb8848708be6e08074e03a881d780ea6ad8942bc81675978416745d4306026e08c9661e6d01a60b3b03b60b6a862c47ff817d817dc0bef07f7a1fa50ab40b4f0c022ca842bb4cfea0c0416d50c588fff0308818480c2607f956d78fd6a023b07995b148af7839907602118901a41e3e07fd03fb42278241adc1112ad031a07ec3ffc1f9e8faf03f483f380f020fd683b70fff1b8210728431a269a20f4107ec0ff207dc03fd23b79808eb70019668a090443226cf16bb81ee10f86c180452f875190d8a86ca436301b2c0e020e4f2103107ac566a8a2e1efd3704033b250d90cb826d3035a81ae40c5486294b2502e7c30d416d50c58c1f042e4018480c260ffe43b92dc001fac8b3783d341e6455f82cdc818d03b60eb9071e6e0824b23243218f830106aa480ba6caa0ed03ebc0fd207c907e701e700ea641db427401db112bebf96166f03b66d3041cf16c801d045b24076e02bf02cdc568c89cf1b82366c827402bdc5b123704153a2da39b82014505370e13208008fff04178106010ec043e043f012440e880e9e03aca3adc1d7c0ebf040f8104c8368c19802ce875484e7906990af2419803aa306b20aed034d39fcd1868354895f655941a703a12864a0ccc22d9381d06600ea885821b821065c833aa19203b0a79c03a14dc100ec29e7003a1306543a54dc003b0c257c80b41d0a09d471e20ec4c1115d43055a209427405200c97a40e39418420c340b387ff83fbc0ff207ed20b90fcf83f801fd207ec3ffc0f9a87d003ea412582daa18b11ffe417243090184c18ee0ebf03c701fe515fe337145478b5ecf6a43ffc0afa416c474f03bdc68901f320c568fff20aea2df816fe063303ae83af80f16078d03e981fe1139e2b6244afc10587ff905611d6e07891a240fee87ff8dc1082728658029c814e8260886bd432e019f88292874e074f81df0824a1f36827e8f1f20a2212c8096613360fc8414003b083c7a057c21d9a2443ffc0eb0075903c303c380f41047a139e04006098220b810ec0744074701d48823a1d861ffe4122209501e181e1c07a0823f34485a190f1f82ad05f31209874061dec0f2f07c740fd87ff81d0c68901d620f9a0fb782090400428b10461087c087f654d0fff1b82103f40f9ad97a1ffe07cc42c2876982c281d0a085c18ad6e080689035f2d6b83b203b580e82076203b883b7e07ed03503b8c3ffc820040fe432c07fa87ff814543fd4dc11b2f503b51f9cc0f9057fb44482c1102c91c7e86c40361875180edc85141c2622bd870de342c0fed40ea43e4add643eb502cc0afc3704206a8145081ba88b62070a4339b364415d1b1e06d00ed3370c83b62257c81ac90ce10dc902bd208edda2219ce0ae0a290326116d015e0906b7041c1489b393dc20cfe4340219780cc00689688537042057a2f799d2c10011ffe0f8f07db01f7108240416205b83b5d33b4095f135aa363c0e1a072d543308b602bf09dbd4ed702c20cb1024a0c5885a168410a8f3da90ffe03f281ff46e0840a344af81dcd09d040a407eba2bddb43c2afe02bd0279157e09cf174981452049c273c8124409a1c880773845b10259209422da701f10ce15a3214516b54e5d43b9cdc100cac0a6e029c014e426089428035ea35f90cb80cbf033f032f80d5007fd07ff01f9480f0407a44af84dc845b438244cd7ab6683b9a77495a6415e480e8895f20360773a03801dcd15ee40571faf22da0ccd29afc43ea3dde26e43704202b2da187ff83a3c0f4287a503d4101810f54b70002ce879c82bf01ea96e0034320f390abf057bb875828a384c8677a6760cdf41451cbb4d0adc37c1544567cdc10280893d0029a814b00a5a4f9e0b5c472e6e0808b61a15c044831621914193efafe1ffe0fcf5b8007fa831623ffc6e0807fa432c02f786852365c42ad015447d748a7e02a101514151c0a8f1fc2a12547f5889fe20052327c0c4a3ebf432301914804886c4036c838781c5e3cb9730d040042daa1b0c0df40700039201729801e843102190142909da84731e5ca1c611c6c86c6036581c301bfe1305159f0400441b273856c128d8f0dc7040042daa18ad0c58b7041fef0ffb90d8806c3038001c9048b208365b04a1b890dc686c606c781c3039c28acf430a0174c0c8a05ca5f5fa17680c92fca20800862c436c838781c5e3b994218891650e0686cb071f0d5e47d7e864603228f419cc3410010c56862c4316831fc7d7e865003288ff390d883b994218091650af0870246c787158200216d50c1006c3038001c4c1c6e245902bc21659106c844e023b020dc08443609437121b8d0dc886c606c781b240e18072c0e70a1c441cbe0acf42e982b790be090a742ed01355f8bc120d0c56862c47ff8dc100f86aa060cdf0e0a45fa2048e47bf2f46d11de052c0239816d827e08a7642628f8dc7f0e8c3e0310031b918fe05231f5fa3d7d0ca006510c7d21b850d880db60389838ddda4c18ad6e08f8f21ffe37041faf81f0d540c2fd116cf23df97a3685cb1fbca30f9f31410010b6a86081e962ee300d88070b03958ef98159e85f042f18f4d4092886de46df21b181b1e0db706f701c700e4c2e9816ecad5c80860f3da080085b54315a18b10c10370404ff0fc210d880d9e0385838781c5e072b073f82b3d7e203cf3122c821bd106e04220211816390c2805d303228ef980be08cb642ed0178c0c9206510286a11d811ec0494436f236fd0d8c06c9036a037b80e2806f202bc2113808b484e2456f2134d0bf204d51f93049d4332831ba0906bf174242014905ca405c15f8da19700cd206c0082788b79b82035781ade2d676d3537041cfd219701a9c0d5e1cfc0e8702e0c18b1187c0c9f03128fafd18fe06460322bf0587ff81b740dcaf99e08008608036881b640dfa070b070f038bc0e5639864567a2b790b1689de147a8f3d90be08440058f011350852043002e5813547dc686c6036f01251127c399b5cc981970189e86b50c3504834315adc100e2839a642bc212100c003ed54251014b8116e8c6e48d386698241adc107d960525053b250a00d2088b7432e0128cc7fcdc100d18868d4347219700cbc0cbf0353063fd0d6206ba06b72d72831621820196c8c7e49430e7f82daa18b11ffe06081d8c8f7e5187c3e4e1f31218900c4a3e8f453f829dc7d3e86c4036c81c2c1c3c0e2f039582b3d0be085d302e90f9b9149ee61a0800862c436e81b940dda06fa038001cd409288c7e42d7023d8149e04ab4276810c1abc410010b6a862c5f120f9ed0d8806c3036e81b940e480735024a2172918fc85ae0298023d8186c04ab4830058e82daa18b11ffe0608038581cac0e720acf42f82174c0ba406480946831f90e6c8738436301b2c0dcc06e0024a216b811ec04ab422c87b882daa3ffc0c10370403e1ad4805b3cbd1b42e58f9510d88070b0395879dc567c1b740e260734024a2b7540b5c52060c568fff1b82012547c0c3e2d03e1aa818337c352008192f46d11de052c02db04ec1098a3e370627a1854173e0c6e4ce69012835ca1ae91aec9745432e01978197e2208025f032ddcfe416d50c58862403128f8757c483cb9430e8187098f438bd0e3286c406c781c900e6a0e7669f105b547ff818201efc9df41f06a1b100db2070b070f038bc0e560acf42f82174c0ba4e61a0b6a862c439201cd40b948c7e461b3da08315a3ffc6e080a4e029403df91ebe9df41508812e818dc9012461710ad831623ffc6e083cb81eca83df93be82fd103e1aedd47bba8a7f1ef2214a8093a058e4717a1ee10d880735039e34759e798916479f2040046cf038bc739e21be080085b55ede8f3cc7b848d8f06df03738092885ae1a80223d81c6e871c438f212ad0d8806c60364810c008b2070b06fb03778159e84ed09c8050e820021b680e32058e421184758200218b11ffe04951ed00f6b418fc87b85a3a21cf10e7c86c406c78ee650e3a04316af30400439aa1cd91cdc86c403630363c7732870106fb810c4086404ed0a1d062b47ff8dc1018fe3503463721c45542206c907afa39dc852c277879b23d221e8e8f5a50a56053c1dba818ad0c588fff1b8201f0d540c19be16cf214cc0a640c7e463f831b90c403d731e96212510d880dbe437501bf40e720d8f147a8da6c098266ca6e0804951e5ca40c927e087194477813141b1e0e7668a93d0616cf2f55108e63cb94717a1c650e348e3643620363c0d9206cb037d01b8c0dd80dff02770d82431f404c109fb040042daa18b10c103d2c4362036780e160e2f039581ce477cc0acf42f82178c7a6a0494436f236fd0d8c06c906f701cf40de43474063f2da6c44fc04d30437a10c0f1f416b808b20578438a238b90d8c06cb037801be4863c16d51b6c06dd0389838dc0e48049442e5216b80c0ced261ffe05cb1e8d81f0d7a388a7779db3b757a0d37041503066f870522cf557ec81705098c062109df8267d0cfc8cfe432e019780d04068603420134813ae26bc6ed90a2e1e7e2f2e51c5e8e36436201b2c0d86070006ffb1179e798916479ec86c4036e838ddc99c36780dfa28f510df07014381a1b180d9606de071f393383162293c149c0c7e42d68f3680caa873d439f239f90d8c0d8f036481b780db8071d038b012516a00ed261ffef0aa0b6a8735439b239b90e7086c403630363c0d9606fd0385838bc1b6e0714038e036381bee06e00567af2e4092885ae1a800165909dc3b49423b0ef996bb005d5027e229fc27ec11cc2c74120d1ffe06081b820185078528543029e029fc791089de027c018740c383b41451701cd50e6c873843e1a1b100d8c06cb0cdf01b840e16072b1df3036dc0e28071c037002b3d0be0bb4942ed016b8092884951dcca63e8093c848e421483d7d0880052c1104141387ff8dc101efc9df41a7a0bf440f86bc7e436201cd5e2cc10010c5886081b82036780da2070b070f01cac78208acf5a8183238186c0ade42f8210880bb4086f4226a10a409aa19080c88840490cfc8cfe467fa19700cbc0cbf065b81a18199c066a0bd40e4bc4f7416d50c5886dd071b81c906a000494424a8f0bc0b94bc3812e6218ad0c588fff1b82031fc6a068c8e063721c410e22871255088363c0d9206cb07afa375c0dc806f502260d824c91416d50c58b70402f001814159e8c7e4386241bda81c18b11ffe0c361de1a31f9181c1ee20b6a862c47ff8dc10772c0f7e4efa0bf440f86bb751e062323c782086c4037681be80e000735039e0916475e08c7e42d68d1d0272258f60b6a870b03988648c567ceffd0e6a8736439c21b100d8c06cb038081c700dc024591a800ee6424a416d50c58bbe25df7a17080ba60c360567a31f90e168c0e036201bb40df407000276b45982daaef990d8806fa038001c900e783af042f285ca82daa18200e16072b76ef040042daa18b10c1037041de18eed0778a86c406cf01c2c0e5607310567a17c10c3c85e31a818323873be8ade46c7810881b7c0dce0437a12510862043048cf0e371a803bbb82daa18b10ba60c360567a31f90e1685ad3251062c5b8201b740e2604945dd42d40d2e5c16d51c3c8e1f438821b100d8c0d8f039201c3073be85ca42f18acf8200216d50b2c857842188ee650d8806d3037d01c000e48073c022d2ebc10992172a1b3c06e11b04886f831623ffc0c3a061c1db9a29dc76ea3b8c063f214cc3dc416d50c100735439b239b90e7086c403630363c0d9606e1037501bf40e16072b06db81c500e380df703700ed3d159e85e00be10fff052f87b88200216d50c103b41439aa1cd91cdc8e6f439c21b100d8c0d8f036481b2c0dc206ea037e81c2c0e560db706f701c040e28071c06c7037dc0de406e00567a17c10bc005e31da30ed3d48b235006cdd04ee1da4a16b8092884731b04b59482bc21659129eba621ffe054002930134c09c41ee2080085b54316231f90b5a3b2302e52e98d0c0a073c439ea1cf91cfc86c403630363c0d9206e1036281b780e3a06d5038b016590af0843104a78116909288a4e6cf70608039221c950d8806c6038581cac0e7a0acf485005f082daa18b10c10053e02a0815100a8c3add439221c950e4c8e4e4727a1b100d8c0d8f036481b2c0dd006fd0385838bc0e560739038081c500e38073d073701bf00d940acf5d752174c0be085e102f00178c75e0861c12be8c7e87ff8dc101efc84ed1a940142c3e1c16d50c5886081b138e765096085e104a7012980be0857842e90194893fc18b11ffe37041d2e2363c1b7c06e90378837bc0e2007150737039d80e7c3a871d530eb1c1efc9df41a9401f0d74ead41a0b6aba971d578d89c0960894e0252815e10b2c8e37438e238f90d8806c6036581bf40e1606c506fb01c0c622e0acf427701780cd5c38bd1c6c86c4036581b0c0df40700071b837fdce7418b11ffe37041a7c01f0d6a500f7e5d458ea5c0af085ad063f2da6c09a604e40f7104004218012980928893602c7238bd1c6c86c4036581b0c1bfec4560b6a862c432901790a5943ffc0c283a7e461f0d3e0189e87c3435cad7446bbc3ffc6e083a6307bf277d06a5007c35d36812c1094a3500438e238f90d8c06cb06fb01c0c93c416d50c58b704049b8d40c15bc8c7e42eb016b42164172a0b6a862c430e818700b948c7e42d690b28200216d50c56862c5b82036380db406dc06fb837f80e04070d038c81c74159eb9c11ceca18500ba605ca42ed0178c0bc039df430e0e7bd13fc050b5a80091640a1a89ef041b211d8106e04221d0d831f90c9205ad0b1ea42810d880e7e4374038780e5c06c9025822b790e2c04950853a15e109aa044e1cfd219701a9c0d5e035e8e7e00b828c6e4cc9b0d3839aa1cd90d8806c60374038780e5c071402582125432348ade458f8429d0af084d502270e7e90cb80cb70332834b873f0040e42ac0313d10be86ba46bb21978197e0cce03352f4b8333019a57624120d0c56b704033b019e81ade048e4311214b8a14c10011ffe04ee1cf0016556ae48588039b213e90d8c042406f7020d908602dd90f7104a55d310fff1b8203df92b661df417e887c3820023ffc6e0839ce07bf277d05fa207c3522c820d90846163a0800a8f5188b820d909dc043104fba1659126c05ae02582125120361ba2080085b547ff830f80bc205ca42e58174c0baa05d21cc783df909fca8f50cd9224d8106cb97c024a210a40860093e04a70e6990d8c0736039d34f88315a1c500af086001cc98313d7336865c035801ad43108182e6e080cb7066f035385510840e4335232fd7244dc100d728d76432e393187ff8dc1013bc352003e1ae6110e6a86c4070f0100172fc163a0800b4f8473ba1b240b1c871102118dbfc56f41b750dc086c4036581ce40e70d3e270fe384c42bc82bd85ac8393216ee8415d27d00d8f036801b700e1a0719038e81c981ffe370402c30426030621e885a1907b6072528f7f42a8879040b688b4f02ad0e4a80e40a9b85c3781b18166c86e2039d01a810d4286a24351a1a910cb8065e065f819800cc60cb70667819b80cd40680033a8e21009a0899f5c4481f114f5a37c5423f215005d76b4f8024a8d40024a42779c8cc32fc0cd4aa220906b7040236011b8690c123a0e1a76ce0aa21db242b282d3c5ac805b34f20838fd723e86c40e61040045a78ddc8106c84220211b7c89b820e3f83be813041c8783c7c72208abf02ceb8e49b8237139b820dc0017bc057e1c7f8dc1c0f02079c1c262d0a453708b2e05a78b59071d037645ab5059d684f062b5b82017d00bea0fbe05b7016e80ff886581b8002f780c1687e855b881ac10d648582197821970197e0b2e065ba6bd8814a1b750d880e3f6841370402c10d0c81eee87fc078f81ea80fca1df41a2424c105d581ed809f40415d1b1e06da038681c980e661db31c470e2ac3c8205b44f0f838fd0e4086c403630377c0e6a06e2039d076c90aca38bd453f81501bf8416d50c58b67b10ce031f9715e3897085284b7814ec84d302e522d3c0a5643060b6a85d302e521819503c16d514fc05420547040190cb40735439b21b100d8c06e1070f037b83b64992302002d9ec3b6492795c1536638315a18b16e080521051f831b90f62864908528c7e834821a490cb80cbf065b99dc8d54a19606e081aa945ef32f09a1601ff03b661ac80cd6ace98315a2df80c660b6f031701ff9328a06581bc8a15e5a08cdc1171a419c10ce6865c0330032dcfacc120d6e080a6e029c0182426089428035ea1af91afc865c032f032fc0ccc0670033f019a0197c06a804cfa1341709e27ad023f220f8081c842b04c7022dd0b82849604bbaf4b8241a119408cc11fa0906b7040a2d0117908ba9e0f0f0d84c107070937246a721aa10cb80cbf0333019c019de2e0c481381258ee14120d6e081e5215d58ad310cfc8cfe4340219700cbc06600667019cdb3fcb5995a34108db7fc1a410d24865c065f832dd36acdd156eae381b43e281f180faab70003e424b099624de700fc807a903b003c780fca07fc03ff0273c6fe407735bac015f820ae8d8f06c701c74214605b4471fa1c810d8806c6036e8377c0e260730037a0387c1cbc040050fa82d3c09a83772041b21088084837714230a8b28807422d83b54b704055f8df790a721304435ea35f90cb80cbf033f01aa00b041df409b903dfd540c099f5bd70f779bd6215e420ae9e410ccb016d11b1e0e3f439021c8d0e1a0514036201b180d960735037101ce80e141db315a32df147bbc16d524f2b27e64d3055a178801ec51ffe058602a882cd90d4086a14351a19700cbc0660065b81a081a9c06840340013485e0e19af04cfa3dfd0f8884c46d2b05141b82051680b04105746c78783c08ba870d0227079043b662bab1b3c018350c00a81e0cb03795420681e686e000f37457fb3fa9bc822df86e0037590fd537045b33378a42de83ef86e0007e8457fb2c49bad0dc1c6eb8375e1bba23eb90bdc377804e78dc106ef40ed642cd0da25089024280f6908b6057b9dab82bc816101dac84e83b57370008673768977f84008200216d508460425114092008241a18ad6e08368414ed09cf1bb22161043ea1eda6e08076c4ed3279c10da0857920bd040b1b80075382060dc003c042afc0b04d0ca0b0a65a60962074603ba81e601e6c07a407a781ea96e00079c44e782f786e90076542c2b4329b82079c10af2d0ca0b6ab73a479b017100b8c07aa5b8001e710c102962137890579b9aa10340f52b70015b10f3795b10dc1c6e38372543e281f740fc00ed643f223eb90cb005ee04e7816686e0826a86d13371d432c0dc000ea6076c44e781454219cdc0631b01dce6e0808b602740dc440fc80760078f01ff00faa0fd7457bb685832c014586e14370003a9843385ad4ad1a0fc019ce1b440fae82a483ebd6e001f960f04079d5f8937000f532d6a4e030abf6dfd049c08eb0fff032c017b86db284b2025983a380ee80776079703cbc0f3a079e03d021e880f4607a607a70dba112be0764457bb697828b01668139e36da49d00da593a4e9006439aa1b100dac1d2c42bc873143c8ccb1c3b243ffc6d7a8c1e03ae83af80f16078d03e981fcc1fee07f8428b0166832288b37035ca35d90d78ab46432e032fc0cc4095f065b819a80ce80771457bae9f8315adac10eb40f0f05b7016e818bc0631028b016686d38220642740edf828b016686d3836a7427402bdc5fb419890bb1ae3687ff81d041dbc876e03b501dc80e84077003b182cdc0afcbab6116cb9320c3842960c56862d61a708b648c5059a3a37309f0f210a5f084e816d11c7e8723436201b2c0e1405484293029384eb8867a613e1eb20b34754612be077342bf2e348296814b018dc848e4221996b970621210092c2e0d55110400422c81161b3741ac10d6286b2432e01978197e067c06a7033dc19fe74ea106cb60909290fff175603f3d6cca0ede535da16683fd43ffc5ad01fea0b6aadd902e52154c0ba42b7a1ffe07fa47ff8d4c06c4c8a8f029f015040a8c3532076f22f780ab40fff0ed6a1c2d0e188551036201b180d8606dd037d01c001c6e0724039a81cf01c3e0718039d0b6796c70362d03e1ad4a0337c34da1efd062c423b012946bb0049442c726469126e0590056f2d1d0a364d3e00a18b5000276a12516ae409360b1d0bde1ae6a2a380a7a05401afd815680aa205684385a1c310d8806c6036181b380dba06e50389838dc0e680735039e01b880800ad9e5b04020d96c122da40929047232310fff1ab50116009288435424a81310099007c34cdf0d4a02064852c27e1047602ad015440ad0870b438621b100d8c06c306db01b740df40713039a81cf00d9806e206eb01bf80e300732031623ffc6bb0359203e1a13b86a500f7e4c8a8d66d18fc85ae04a78866c3dc43ffc08d4353b023f21f0d0ce08673432e01980196e0d4e3eb3062c47ff8d4d81dbcab4702a8876b50ab4070b438621c350d8806c606c781b0c0d9c0db6036e81b940df407000389838dc0e480730039a81b300dc40dd6037f0387c0e30073203840d58c6b0eb59203e1a13b8540c2fd107bf2d66d0b5c094f02bc21ee1181c0c7e4527991582002125108f8858e4527020780c3a04fa4c7d04c18200216d511ee08f6041b212510894058e4214212790bb0b6620c588fff1ab983df93be82fd103e1ad5e418fcb50302c721251191e06453a5b05ad5fb705ae0298012ad0a1484590997058e42daa18b10c38061d063f217290b5a06230b2d05ae0457812ad0b2c90d40298014d0313410010c588fff03040d5441efc84740239820d9092885ae023d022bc0b2c90d402bc212ad0ca486ea1ffe09de0efa0bf4409da07c35a9d81ee1080085b543162297c0a18850a431281890099005ca463f220d90bfa042615bd0400447b823d8106c8472092934f24361a1b100dac7ca248c8ab4a0dbb054302a2015140a780a7f04e78d47d56941b0e0c56862c47ff877d06a4087b8461f01881a3bc77d15b0c3ffc17bc05511a7881f0d145c0f7e431623ffc3b5a9df40385a1c310ab406c4036301b741c6e0724039a81cf01c3e073a1a7c0d4000928b5031a560c7e8315a31fc69fc31ba11ec05ae0b2d0fff024a8a8441ebe8bfe02260ade82daa18b10c4a06244b9f06764c968cef8f43b4888200216d51ffe09fe0cdf0d22c145e89de1a6d03b7969108d8f06fb837f80e1a04ee02b5215a165ec85d302ea813f508e876b20906862c47ff8d0a8540c055a0ed6a1c2d0e1886c4036301b741bbe06f60389838dc0e480734039a81cf01c3e0718039d0d2e90a58348543dc2123969328652024a816b56e9c10010c58b4ab1a56831f90c38058e513f011cc106c849442d7011e82cb43ffc68e81ee20b6a862b43162d2650c92065202d68188c18dc857842e5211380b962cf54a022148c08841428116f040042daa18b118fc8626430e017900b16858e513f02c7808e6083655a40578838321b240e1c76b61b5e0dbe68c930d2081d04834315a18b11ffe052d029601ee168e60494424a812390cf0866206bf831b918fe0c7e42d6add88200216d50c5885ae022c816594bac8578423d030380c0c0836463f217290896866a080084624f3c991c8237011b0081c848e4262814b028ca89df14ed040042862142d0868132e1ffe9a220c568fff063f8293c18dc90a50296867341ebe93b04268213191044d114686407e4688934320f5334354249b4388339811f908f008ef02072123909780520053b2140027a41f590cb00bde67cf343017540d0c50cb0d0b20fec7a220cac0a8f1a1601fd95b142f79a13c2bd954e42bd96d6c196194d42f783fec18b1682285a102d103cfc1f6c341e02d822a3c5afc38fd0e408721436201b181b1e071303920387c0e1a055102ad0b998567cd0010a9205c0077f03cd80f8a0f8e03ec01f740fc034055750b4038f442257c139e0ed6428ab25999f3a12c40eec0f2f03cd0be855d422eac09f40415d1b1e06d0036d01b700e1a071903930154408009db245a78ca6064da84311956886f8241a18ad5fa633bf428c014640a34074d03bd03bdc0f3007c603e701f44090c048817d0aba840ed284e8028b029d90d208691434921a4d0cb8065e065f81980196e0cde06a70333819fe066b176f8267d5e9684015c91040042daace990a98054d077f83e3c0824041602e181714675e2dab53ab22a3c25f47b5267568a8f04af8cb4cf6a4182020aead8e46c781cb42f8414546740878d07a781f4c657cbe86080085b543162cbc1146e051c028e814780ef80799048f018e00c7433734547815100a8c095f02a8869bd169e055a071fa1c810e4286c403630363c0dec0713071b81cc00dfc0718039901b400e1a1dad4567acc8c10de842302120163909f4648e663e336c02a882d3c0ab405b04ee7856899b421c351b1e0721205d040042daacd01151c05430d37a15441c7e87204390a2d3c0ab406c403630363c159e8700038981bf81c3e0718039901b406690086f42110108c08480ade42c7213e80ba4187a080085b54218010c808620578428501780b22410010b6a855105a7815680b608acf471fa1c810d8806c6036181bd80e260e37039801bd01c3e0718072f0cc8c106c842202118109015bc858e426f01748853c1001086004320270ad84998d275190d8686c4071f902e998c22a390c2ccc590a8a86160b6a8551197eacbf00ad4856842e9017540ba63303436201b580db206fd07178647113ec058e4223047583618cbf928eaa38d02b985b08ed60400997b21c2d0e1a86c406c781b0c1b5e53de0b6a86080a35815a90b9497c00be109cf0200216d50c1032d1477701044082a05c402e30154465b832e145478cb7cf6a4182020ae8d8f038681cb56bcc182065a8895f135aa363c0e5a05f002ad2d8e9756270386c781b40437ccb185f42846403c4b2c182cc8a090443226ca10b80a0602074c9698d9ccb0d0f12cafa0aa2caf2657c8464195fa257d0be4c9a03b1c15445d580400482ba4fa01b1e06da036e01c340e3207260ed92ca60169e326d4218820d90844c9fa0800843e043f8207c0826329f02a8815b51c3e86c603861dad8389a1b1070f415440ada8e1f43630367c437c16644432ace208008423041b22ad80862043002a8876c90b6a862c45a784ae55ac81264487107904306205d2056f215e109380652023aac89118fc8a7748b705b5431626125208e12794c18816400b689dcd42e9838fd191c05ca4362031f90bc031ec2c7b05b54ed9249e50ab405d324c904004467811a008d2074303bb0c96d165c055105a7815680b1890ff0b2729b8556f054663850fff02a4815280a96075003a901df41dfc0f3607c701f641f6e87de03f081014081005b805bb8c8f1151e1029436ea1b101c7e323e42ce81608d37c3eb90b34c352644c0fae4ce7015850d308699434d234dd0cb8065e065f81988199e0676033e0333819ee0689033501a480d6406813ad731e74597321f82d8a38fd0d8806dd0372a9618200216d50c58860803da22bfc27d01e8842a88415d3db00b4f02ad0b5901b1e05b056c7260c43c82072d071fa1c810d8806c6039e01b481c3e073a18f9031f963f2860602f8217480ba60ade4c5e05fd97e9418b13afa857846470116408b01ce1092905b54304014cc181c10a00ec11d7d8316214c40a680654174c12b998d9a2a380b3a31c442bc82bd80f6884e903d62c7390d728d76435e2c4510cb80cbf0331019d81abc06bd0359019d0627014ef4296929f8314a18a9187c061418bd81544240087bc4235012e8941476ac0b047af661d22fe55884a74b1333885790340219800ce60d770240a18a508ec0c3e05a792b982002c6a1119e046903a181dd81dfc2ab75867815e442da1e06621c854902e001d401e6c040802dc02ddc61a8b14518be816746320b1140314a18a9187c0614061701ef162f614d80aa6266804cfc18ad18dc86bd435f235f91afe865c032f032fc0cc406b9033e81a2c1a1c06780314a18a92f50098f2a8b315242ceb1738200215e43d1093e8093ca2d3c25728474488f040058b1018a50c548c3e030a030b80f78858209f40415d3d108d8f038c82d3c2572a27e488f06b946bb235dd0d78865c065f819800cc40676034901a000ce83138053b212050a04267e0906862b463721af51afe865c0331019c00d72067803152120524fc47620c92059d189a218800a5a0629435ca1af1253e865c0331019d80ce80483491fa1205125c47620c5687c0588c8c4992c8c9793588a018a50c54864c0278813cc14ec90d60905062b43da2297c15fe19d7188a018a5187c064c05a7854e82572a0233287059d057f904782002916451ea20da0d728d77432e019800cf806804347310718852102860941d4e5fca8f37457b9d2c855f8167461d22b4642590585d619c0a7e080321e410e6a8736439c21b100d8c06cb037081b980dc0199c4340219800f2292824339811a80902aa08023b079c424a4120d08140877021e01018121e28240240a22dd0cd2866a432e032fc19bc067c067f835d8133e8629428284a804c7c6738ca1416d8a0ac120d0908089e5d890af754350fff0258812c80966074503ba01e680f3c07a043d18203c1e6eb0a5428b0585d0a841006439aa1ce10d8806cb037081b8009069d2c4cce22bd819fe86804941232fc0cc014ea4235019a80ce6093e0240a1251127e26a6116f076442c2814582c2e90064e0c07918315a3ffc157e303b43168c1dd096204b20259812d40f34079e03d021e8c60f40764583ca15e4202486804330035dc0f2288ae028b0585d2c3815d80314a15144884a19243caa30f8111e0446122fa196857b8145429b066721ffe305142a4815280a960f3603ec83edd0fbc306c457bad91820023b595b228579028b08edd0ac48d36496681ed10cc021f546bb829f80a8a100650c9218a51cdc888f0223030f80c400d8f03e02363848be20da1ffe304c03ac01e18607ab5e26080304656c4a15e415ee24600e833043135d81db97f2c120d15ee2feb60790eb603c40b64915ee2e3b5c010fff181921e200f4607de07f7ab6495fc88af75fc1062b5811215280a960b771814a2bdc60508bf723bf2fde30851d5142bd01589255206984ed7860b8315ac03418dc86bd432e019f80d60301942591012980aabfa515ee2fe00c1d0fff180889aec601e3b7a15ee18c95fc926bb03b72fe685fb8148c600ab00143c181e785fc826bb0edd0fff03c301e805fc8b5e25fda84b2025a01010101e05b902de0541909b2857a0341a1a110cb8065e0697035bc0d7405590c68218588e54120d5fd08465023328ed935d876297f209aec0e820b37568d0af716c4878f052d8183a0c568bf731af062b434c24bac34d418902cb4b6683a9c35390d54865c0331019f80cc26b220f04bf12084411360c56a6ce55b0a19f919fe8620031081970197e0c6e55b8a35780d6450560906862b47ff82cf80c6c0755075701e101e7c07cb03ec01f680fd887ee07ef01fc40fe4090e02448317c0c642e5003f32ba810af22ea742f40babd165c09cf03faa19600a2c059917d00baa55b1415980aca2ea103b6a2bd8169e2d6405afab6ed1c7e87204391a363c0d8806c60365836380da006dc038281c640e3a0726036e8377c0dec0713039a81b880e74070a08148bcd85e3e8543029e029fc0b6a8f6e57b5a27f8145e89de177304049133e84c40263013145ba0a20802f0864c1674c10010b6a87c2451701ef95e90867e467f233fd0d00af19032e01978197e0660065b83378199c066a03398bd34081c84440214822dd106c844e02118b7642a0e163a0802046e5c87040e4222010ac45bc4049133e84ba025e012f45e748d4e43552b9490cb80662029a819843bec5082324285c1576321778e9dc1ae50d748d7646bba1af10cb8065e065f819800cc40cb70667835380cdc066a0340019d031e09921080929eb40f7caebb08fd2f0247b72bc400f5caf190cd51012833f233f95dcc065c032f01ef90d04068402692f078316213a4599805484294814a018fc8494422ca19c851f812e843f2983e42202d8583e12bb6d5dfc3dba0860b61209d207ae5778840495ddc8976025d035393e7407be432e019b40d6abb0e5d98aee6051f87be88092267d5dbe8977176321705357a04d62e750cfe4340219780cc0066e035b019cd761c4049133e897704bb1947975983db914be0548451f0bb185d98099f4c90813100f7c852605278293809a69c560cfc8cff432e032fc1a3c069229f70cb74a7f865d822208b784ef0baec08fc847602cb24991187c05cb56c904004235011c10b1c8837030e821bd086249921edc8a5f1729228f82a44baad159c2b464547addd82ce8ad19151e1e873da9059d02a8815685ac80acf497d2dbb84af9969974f2e9d8274295085ef07f582ce8273c0a282e96432c07f58200210c423e4ba480eda895f02c2a16297308ad8924ac13e816b2015440b688e3f436201b740e260b4f02ad01fd55cb6865c065b8b9bc0f5c8f6e573aa1ac90d689999465f8198819fe066c0f2b045d8306a18390c0005f902bc2b748ee4c100127e626c6020721839085205f9041b21088ee4c16d50ad8857642e9017802e542a3c205286dd4362038fc24ac69be0cd2067e03580117508bc899f4306a79590bb87b321a9c94ff1a9f0abf172581db50fea85ee5afd04e8057b8b5cd721419c819fe04d04cd7820f808f211fa0a280bdf147e067b0545e05645716aa3586a721aa90cb806620330aa67832c017b957c4b8a90a280bdf0d3b0a3f04ece8564432e048ec196ea89a0906ae0b4537014e00a7213044f07073e1285006bd435f235f91afe845e432e01978197e06620333019c00cd006a8033c04cc055382e0c42420125808a2842a08fd2dd709072dba16fe2b6f00fec07d603fe8b7f5165c0b4f081f876a16d8c9d6c3c869e405b7310ce5b6b2df916fc2b6f03d54b6f03f2c145028b40bdf0f010b68d3ce0045d422f22cb8089c044003fe81f585bd08a8f03fb2d6696f30b7756b3416d50c5885a102d103dbd1ebc8b5f471fa906c390440a50dba86c4071f9a6f931885b586070655824727780222430380c0c189a2902125208b2044c092905b556e32174c0b94860602ae813950b2c8459022c047c82daa18b15b7e8c0e0303031f925bc172a09c4963d485284d382f72db28f6a105796d62a9b86bf235fd197e06623c0d198914b48a5bd4754166955bc1c843da816d23b9cad7d1c5f05143c6f2d9d2661040042daa15300a9a0fb607df8aa747d7c1165233ca87952d2a9d6195c0caf029caa4b87ff87b886a7219700cd2b63e17beb62653fc6452080085280527061480986884f0b1d24620ee10515328524620ed52d8c08bb058209880acf89930227cef4c91883b94120d091a075a03ae9cdb82fc9dc98200216d50c5886080218810ccfff41669352c1b101c6e79d21b1e071d3ce905f00ad526bb1dbd0fff02ce0fcf8247211ac23f416683fac18ad1ffe05a643168192c0c9a28bb189f14a618dd2d6648200780857b9e708311199395b50b589169e057e207f2c4f03f301fa00f900fd742cc8b5683ce0b1060af2105749f40363c1bee0dfe038281c980e54072d1628aad1c3c3e05b445a7860c4332c1e41071fa1c810e4686c4036301b2c0dca0ddf039e01b880e74070a03db2b4890d6086b2435a21970197e0662065b8333c1a9c0672067f819b0324219af02682267d0f7a87c153d68b42908fc8553030e811a89364b3610a780a7f168b2b22c09a0899f425d025d80f7a93d0051707c1820021eb55a04ad0a42a9817f83b92844b0226020d9092888f7290105b54304017c80b94855d0303018940992882e080085b543e0a28bd13bc2cf542e5817290aba060602bc2116008b250ae59d2867e467faadc50cb80cbf0263018840d0c068a03350275d63641341133e84c602e0a35391a9e86aa432e019780cc406690338033d80cd0066104bf29eb55b3c18b1594c2cc203d6ab3300a90852802948125118fc8459085e84ab8316229dc0a66150d4c7d231f9089810a545ff01628ee4c18ad0c5884d502698b2bd14ee0a5f0299854350f8284ee063f21254540c0c7f06372a8440f7a8473322b062c42a42b22c09a0899f425d013100f7aa716297f05b54316214f40a8004e903d6a134c591604d044cfa12e812ec04c403dea4f400f82ac910860878f90b948c0e26e90400422c01164106c84944225138c833f233f919fe8680432e01978197e0660033b01a080d0c068a06a701af40cf20684034481a940d6c066a0349035dc09a42c6603e0aa81013ae2c6a02e0a13180c42143a15b4aa8884bb85d7d288c844227a105b543040b1750b9605f202e5215740c4a0606436b062c42e0ab1580c1686000d37231fcc6ec18ad17ee0c6e461f860755b241db158861eda0b34059803fe01fd40faa2c46457b81dcd45b46362580e04d0561f899f8275060d081541db14d7c1eda0c56ac0e0f660b065583a05c146a72353d0d50865c032f032fc0ce00690034a01a600d60067d0697835f80c1cac1f02b0a2178583c840e42aca20f80c06047e4637214093ec410802a8421784c7c17380ba004be09c79d4f8ce981835316606b0432e019f01a9c098f42e0a21780ba015860bb80bbe04c7062e4316605614210040e833f233f919fe86804340a19700cbc0cbf0330019880cec067a0343034781a5c0d4e06af01af40cf20695033501a480d640673069b818390c1aabbb0f218a56857c8860115eb2aed8278caf2e0906862b55b8a18110b9a064e03268158514ec85594216010b808fc84a423b3062b42db02edc0c021a6e4e62215850c86083f053b2414852f418ad574cab8044ef016d8098c0bb704eb869b9398895b842b0a190c0c84083f020f049a8315a18c8576c076d4cf798d88859a1179575e85b605db81585083c154256e298ed02e68636c2b0c32dd31729403432e017709084120d0c5699be15030674d56ee867e467f233fd0d008681432e01978197e06600331034b81a9c0d5e033c81a540d2406b20339834dc309e060e55c0216d8176e1a6e4e62215850c860642041f8107820a44bb20c56ab714302217340c9c064a0ce6a158508f0156609a0899f426301314321018d81d9f067e467fa1970197e0d4e035904b1c2e0c69d83f54131408f0636a107c11fa32426aa6187e061a189f0622189f0aff3d11062b4f7087b390cfc8cff434021970197e066006a701a480d640d770627a30b80c300c6e4d37014b40c169db814ed099f54f604d0836201c2ced6c22bc24a42bd8f384aa790cac0a7e0547040190e6a8e6e43620363c0e16072b06c70ac9d0af2411e42e0040e543ba81c82daa9abc09029d394314a18a908ec067e461f019700a1a86bd0264864c12e1418ad56228c1f0308018cc0c68063503c583d3c0fc40b6f031701ff9189cab1203b8a9aec0fd49d4602c2860983dd413a14ff4120d5614846502330122809160f0f331904834315aaba1167e05a0079f01f680fdc0c5f031901fd555f6076d535d885f43f3413a055da07e654b4814583adaaadb1533a48dc0c1a860e432e074401a9c620a0a2c26af0315218500b04a49e0c56aad842fa017d40ff8860a435821ac90cb80cbf065b819c819feab6a0a2ca5820a2c09cf3a7309cf155d0aafc55a28ed7535d8676950ccab2d0ecaa6bb03ce2161442f01e4a5584aac74ea30ab003b9cab0d4d4a0773428a9cf695600fd79560066843b9c14594d1c1e600f8c0769535d885f43e44aa850faa851653530516110c8a09052b227674240a7c0052c0298302412197050cea95a0306a18391a9c0d5e035e85e953c841cb94aa59d21828a09a68529ca02a4e02a7a60b047912550a2a6c022ea227c08a01de91544219700d60060d4c27a18080d7c8d7f42e0a19780cc41cf10334019e153b432dc199e067654ed0caf0982264180d7a86be46bfa19700cbc06620334819a00cf0045d444f81140510c103a143ea9960a722a47098221af51afc865c065f832f9533c19a50cd8865c033101ad14ad419a40d30a93639e69cc21526a1a610d32869a469ba62cd0cb8065e065f819880cf80d4e067b81ac80d02060e5527216d80b9c099e4215898f8a2498f882b22a7d02b1c18ad28b40c6e4f079e1b8241a12180f9099ec15178a8d50cb80cb714f92a89919fe8681465f819880cd40d37022f210782b2419980cd2067e034c0117931de111227e62a26465ba19700cfc069802682158d12eea4e653e4840e467fa1a05197e06620335034dca3d4739128b41e0f0f0d9304832c18808200216d50c10054c02a68170c0b8a217e1f5f0483451f812e809a09436067fa1239197e052e253b044c5403055a3add06bd4cde0d7e8315a28fc0974a8020a50127a14ec942f288f06b9435d235d90cb8065e065f81ab80cd406b20eeb29ea822f2a33022ec1341133ea9ec4335232fc0d34679208bc9e5408bb05fc0c1d062b54c2a287853c48c1f030801e2d46b4273c536a8579082ba363c0da0070d0241aa6d853ae848a530d29cb03b481db4431a0773510c85e4d4d9426cf136981da1145c3b3e15ee29c714dc27b114a5c10010fcca6af03faa19600c52862a461f018503b5a92794211821bd169e04312573269a10c6a80b8787a8cf8315aa6b10be805f5078783b7d0c1886b048dc296094d421de80ed2a9595297298714d001db4431a0773510c85360504874e60906862b54cb8a658531a2767432e032dc52c0a02a5328865803faa96b94c789d9d0cb80cb714b0295a8241a18ad167e05a0062f818c80fea857e526504834245a25682bf2948824a84708241aa5d009048481423c023bc081c846b0247219d90cb806b90314a18a90c425cee0ce88662035e018a5519418aa0a241dc70ea29d008c69124c89822469d3b3c32dd0cc2865c033101a600d6006aa32010aff0f3904ab092906b2435a232fc0cc40672033629508f39860d834821a490d26865c065f81980196e067203358120551fe120a3d88294b10c69e378241a18ad0a3451920906862b53a88a42851e68b3f02d001e080fb407ee03f88317c0c64076d4274293682e0a7449177c49060fea8658028b0a4744d5e28fc0315218a50c28292703f326ee40ac8856342ee920f82c3049e508d41282424122e7c0ce29a05032f09dd513fc415d15ee0d8f03f3236380e1a071d1357818a90c528614061f010010ab40b4f0ed6a49e50b2c8423488f04834315a14640a34077a03b4a13a00faa8658028b07b1053b4117908ba841c25070698469b234dd0cb806600331032dd172c1001084696e651d68f0f03c581d8909d0051444ad0516141208ff828a28da8241a2bdc39e69cc20cc484d9908bc8484081381258457c08fe42150103908a2990b0cbb062b54692307c0c200771427409abc0c501ffa51968edf427409a68258e86580ff9041e39f309cf519306212ebb0400543d220dc51340ed703b9a196050480ece482ba363c1b1c0702145d083690d1061a8315a12090902846b023b0a28d0cec8cef433c21970197e0662035801ad40d7206a806bf818a90c52964a06372479d0c94868a0906848e447781da114be04c80286a30f83f4218a6511e9304435ea35fd0cb806620334819c00cf0048254400481943e219c9197e066a03590a02c08bc841c020e92828241a123908821027445ba2bd8228c120d0838046b094008b782412a024240ca0ed50ee218d50b50d4e435421aa942c8865c065f819880cd206700677819840902840e4241a23b84f2c123a0906862b433b03478091c892e13cb219a90cd68cbf0330035d80d2653b64d342853142201039196e865c1405a7678338219c50ce486734f9d019700cbc0cbf03300a02c196e067c067b819a80d0074ea090684824240a10a8085a1f4044cfa1258500033fe0ee68658110c81039504804834315a1209090288ee023c074e53e80867e467fa1a01125c065c065f819801a3c069206bb94ed8338219d12f46065c033101af00c54979e2e852818433a25e8c0cc48692090684824240a11b411dc048e433b219700d7212480314a1705176c43be15ec27844ffd0483441f0107008d604d04a1b0123919fe893f065f819a845bc120d0c56a7cb4338219c50ce48673432e01978197e0660065b8333c0cf80d4e06af0333819ee06ae033501a480d0019af02682267d4f5a27d74200810742588097604c7a22dd0bb804514305a12880bf8864314ed062b4f9d0103912fc898e021581738116e860b4222218110c9c50860904848153dba32dd0cba8cbe432e01978197e0cf6033f019f419de04d044cfa9ea1107c042d09dc07d610de474e50cfc8cff432e032fc0cec066a13d429e5811bc9c820906842d0207210743a4422de090684824240a9e490cb80cb70e9ca33f919fe865e065f819b80cd427960247211c1127e041c116f0483424b011ac250622de090686690336819f83a7284d044cfa1975107c042d032f011c10cd00484285d04834eef89ca44eea04824240a11b008dc1f400207240d9196e893f025001970a10419c10ce6865c0330032dc0d00648608008412020b0415d1b1e06d00386821bd3ab4120d0cd20670022f2117509048481424b010700854093f206d0459092906b0435a219700cc4066c3bad040042daa15300a9a05681f5f040042daa12d812dc096f025c01dd40f300f3e03d203d3c0eca84e8028a09cfd0a8007aa432c273c90c689ce80f549f0013840794853b89c7c0f289ddf082ba363c0e04272b03cb2142908ec048149d9019cd215c6486337c1ee1496704ba026824a09286c067e4237019703e740cb73a011f40081d062c4527816d13c3e0e3f436201cd418fc8792460704e2831624be0092885a902d9a38fd0d8806f6039a8138518fc894f0c1805968f86827d926128614023512bc8437a4178368410010b6a88b6135d89b8d12dc096f03ba81e601e7c07a407a781e710b0a051404e7a6ed86c781c340e5a05f031f3218d09f501ea9443226ca03c929b3c0f2c8a5f045721938200216d54d8a854c02a68170c0b8a19da07d7a182033c48d8f038681cb50bf4353819fe66be4c6a04bc025e8651c4cfc98f8cd7c267d09a084c50263190886a7219700ce0067e3a7319ee357b26c002c0886e40f6ca27631b1058542c71d153a8d04ea31b106723a730535141d062b455f89a95183e075d03c5a6b482c21057828a0273c0ffc8658031521ae51aee86bc432e019800cc40cb7435b0584022417c28220049e8315a9a610eb40f0f05b7016e818bc063104e781450440c1ff20d609ec20d650fff123103fbc0ff2075803ac81e181e1c07a103e601f340fb807ec03f68273c4d0e84ea0f71040047ff897100ff4865812f78998d0a7c0541123221b750dbc8dbe46dfa14580d8806c606c781b24443206d606f7036380de41f0007bf21ee115fc08ae023021118089008364269813850990991e0c588fff1328229dc0a2c07b8457f08eb43e5086d643620377c3e000f7e45278149818fc84d306071ecf9305229f9317c18a90c52a5c24b250173018dc864a0c170fff03e1a98f8202499ad025c88898336486140c55067e4340219700cc00d770315218a50c4206202e8506804b9721980185c51a20c0c05e309cb0fff028b07c940f708afe045705fa13e508d8f036b21b610e4c06c403648377c0e8005b54304093a04b94219e4269832d909881ecf463f8267d0bca0cfe434025cb80b94865e03300172c0d6c0d7723f3062b47ff814580f708afe0a798612130749f28463f8297c0dac8dae43e1a1b100d8c06dd037101251111e21b8024f23df908d416fd0f740859120e428780a880545029e029fc1ffe07b8457f022b82fd0a3ad0f942363c0dac8dae439301b100d8c06dd03728377c0dec06e2039d092bc0b6a862c42698867909c88c0e02f2831f90b948c3625bd163d42d68c7e87ff81ee1115c0c0e0f67a93a0269c3ffc4b701ee20c56867e467fa1970197e0d4e0359059282f821706084813fa0a28040042daa3ffc115c0afe12bd22a3c0a7c0541045f891910dba86de46df236fd0dc086c403630363c0d9206cb0379838780e720dee039e81c980de4073812be2134d4b0c09bf425c8109009a0928250cb219f908520432032e01395196e060602072172908dc097f1efd05b5431622ff80bfc0c7e42e52303809ca85e602d6865582daa923c3164930c080085b5431623ffc0c10218d127403d7d49f8250b03fd288644358a54012998952c08c286d646d7236bd0db086c403630363c0d920ddf039201cd4433c8728039681c2409a6043202a421391432c8650030301090084a0c7e42e5217c40c8c06450bb3040042110223c432c84944214824f8081c89760235850d8819410010dec86f8436201b240dac0dcf0230a1088111e2196424a210c5233c10010b6a862c528e011850dac8dae436201b181bbe0724039a886791c3e04d3021901391432c86060607010940b94a19918fd0400431623ffc0880042210cb210c809c284e542688134d181c21f9037923df90d920a4f435f0400436ea1b791b7e86c4036301b240dac0dee03790118509a604220270a10c90cb4120d1ffe052b052f81f0d337c24eb4477812390a440a76434821a490cb80cbf065b833fcd6444ec80902938e3591040043162112008c286d646d721b100d8c06dd037281cd40dc40dd6037a0387c0e7424ca453b829f80a640533024a231f917fc0648424f28668137e884e027c84c287ff81fe9495ea219029303df93dd08c821ffe0545029e029fc493c84480230a1b591b5c86c4036301b740dca06e203fd21961257c66bd0d00866003399d0087ff81fe9443221ac4235063e8092885ae0255a11d811ec11b703e1a4495234c19ad4856062a82daa18b148fc248a123321b591b5c86c403630377c0e480735070f81ce809a604e44303030380b94a19a18fd040042110223c432c84310219091c009c284944269a36fd0d921bca080086f646f721b100d8c06d6036f011850844088f10cb21251086204321235813850df086c906e7a4678269a1bc10d8c06e602d704ab845702bf8230c12b80958125212be0581028a24568200210c448b29b0125bb05b24c1912df8200210c4086414364880887603a181d180e9c075103ab03ad80ebc0b371223215080cb2065a1198a4428218883682da24e7c44f6a2530e930a8e11b9100682002909c483a891f024801e280f1c0410020a090c914fc0a8e032c8196908842cdc4852105746c781b400870077844570428c231413a83bc422b8e3c41001087c087e0248812480eb80ebf10c907cb909d41d2a139e904e305231ba0d8806c6038981c901c3e0aef42b721818c22c10010c58a3dc42d0816880c7c0f3f07db01fc018de063911f3016c91c7e8720439121b100d8c06c9036181c4c0e600e1f072f01b6047e6238d47b7a22b815dc84614219929382daa182009d409d611f5815b50adc8bae17ff0400430401118117c2155106d0a7e054708f88166e16c20e4486c9036c03dbd422088ae444f040051da214600f3007c607cf01f484772a3bd453f02a38200c8735439b239b90e7087b2436201b181b1e06cb045701b580dcc0d8e037001185088c088f041b2424c24a42cdc0b6887b24275225391dba13a83d9489ec46e4100640f922ea432b029f80a840a8e032c819691d341cd50e70929b436201b2c0dac06e03ff5062c518608e410eea0ef603bf01e200f180c7e439aa1ce10d8806cb036b01b840dc01f284777a22b84324a33c0fef234e91b608d6c46288e1e1c7e8722436201b240d8606d829ef05b5431628de10b920613063b03ff93e508dae436301c60166e20e150d6211a8c24c16d50c58a372080322fb80bf08c360e6a8738436201b2c0dac06e02407040042daa18b10a98054e07c783efc0fc605c3063f21cd50d880e1e0397018200adaa0290ad9062c51a901f581ffc07aa03fe8837d18fc8446211b2219118f88c88166e8cde0800862c463f21cd50e6c8738436201b180d9606e1037301b8046782196422a010c4432484ab2209040042230108c4324849e201d233551998f769198a1ee5169e22530b610400431627b6018fc903f439aa16ac0d88049443708223c4324849e422a0108d0cb410010822840a449018aa0f3207b350d7022b8081c8b4f059b810a4432c85b042231c7783d9a22b808c48b4f059b81b61255416c23d9e1ee61e7c07cb03ed03f780fe4100a439aa1cd91cdc8738436201b181b1e06cb036b01b981b1c06e0117a216ac09288f6e4447822b90c94100133428f6e445701185088c088f041b21251086212ae45be8f3e03e581f68166e8b8e0ce606813a7305b44cf78666944a63dba456807d6116302cdc45b284ea1eef07fd020028b250f500411020a8415d3db005b446c781c890da006c9036c010e0901c14a026f466690b68a2531eef040042daa15340a9c0fbf03f182cdc42fe8ae60af41cef10cc073c839b8158e3db01e41024a211580b562bba080085b5432c0886444720b371155215340a9c21590f6b040042daa8a6d12dc096f03c92787c09d417cc445701c8909c286c9029e01b6100ec89f109d409d6112b016d11c7e8720436201b180d860e1f038c039784494040042daa86b84358840e43dc811a80852083642230155024d88ade42eb10a7835b061a823a015502c7489d4ccd438fd0e4486c4036481b610da4894c2da416d11c7e8720439121b100d8c06c9036181b740dc40718039901b6044ac224a11292894c0f72040042daa8681085208364958088f9088c04614ee4a11580bac185209290483423281198cc0422b90e0c10014340a1ac4214811a8106c8446024f10538c2b211a90d6467800c300c2e0bf305f512e5c060b432e013410d5a603e4340a1ac4214811a8256049b208008ef603cc83e3c435c07b34207213a8115c17cc4214838fd0e4486c4036481b0c0db0083642230461835ca35dd4440065c03300826820741ae51aee865c0330035380d0021940b8322160330a47009b8c32dd0cc2865c033101ac00d7206aa0314a18a92c9405cc232305b5439201ca50cac25d812ee406a0cb012c7435821ac50d64865c032f032fc196e0d6f035b019c81aec4b06147e04ba026824c8c26c422b8438221ed436201b740b6485ab08821f2f820021b581c3c07390230a1118111e044810cb210c843b287364737a1ce10d8c06c90365837b80de406e03fef05b54316216c90b5405ab063f212510dbc8dbe46dfa1b181b1e06c906f701c980de404d30271a13850ae80606053b8172921a07eb20e449fdd4364811180db0118612fc85b6131f0532181f04ea0f6d088f0527011cc8f1c13245e7c118908c68446044786110200439bc63f420dd0af41a00f42c8590247e06294315286940b828bb6247905b6234d06bc2189098f133f05cc0c170a5f0a17040e441ba0a686ef81bd8f71416a8181c15e221a005fd15bd057a0e779f2a8957040085e785ca84c7099f8f0f84e18547040193a0611863a8c9e760d8b1304435ea35f90cb80cbf0338019f8197c74e60b688e3f4390a1b101b1e06c342bf088f20eb05f0159f1d46334304004467811a40f1c85b6080085b5439b270610d8c096e04b7837b8da2c2378247e216442d3059e02a88163123fc415e0c548c2f030b017052fcc48f22576353a0b3c105749f40363c3a8c7a1a157e2158498221af540f635fa115c80a2426c8a8e027521528577a2bb9157c303e0f660f7743da81ee40e94040049e1a3dd80f24077807b782cdc169e13e80fd0825d8202888364314a13411b1e055e061f01a010e3a05964330011d89d9c10010b6a862c5053229f80a8a0659032d084410a3a0e9f03be01e641f1e07d4059b82d3c0b608e3f439121b100d9206c3038001c4c1c6e0734036c020d908a8055e02bc21189086204320285016590bc8189a0800862c508288409087c087e024901d701d7e04614e818c7e87db03efc0fc683220800862c5078883850b4205a203c283cfc166e05b0471fa1b100d860713041b211500abc2bba080085b5431622e3c17dc0bef03c502cdc169e05b0471fa1b100d860713041b21150577c83290f1c83220800862c43d503ff83eda8c7e439aa1cd91cdc8738436201b181b1e06cb036b01b981b1c06e0041b21150086282a2418e87a8059b90478200216d50c58a0b943090184c166e0b4f02d8238fd2fa286c40361838dd000410010c588c7e4f8601cd50e6c87384cd0a20d90d8806c6036581150086206d6037301b8008c2888f25b705b5431628211171c0b8f02fb02fb817de063c031e81d700f14825e1a9c0680069b2076820022cdc0b689014471fa1c811b1e06c40363036380dba0713070f820d90adc888f024a211480b522bbe0800a070421f021f808c286d8436481c88166e16d20cb80cbf033f01a600d5012c402682267d0b82842005df05628200281610832041a0467811a008d2078e02daa3c7d3e00077945a785f31166e0e3f439021b100d8c0e37039201c6021741d020b1b04004316281150b4205a2079f83ed80b648e3f439121b100d9206c3038981b60106c84540231210cc577410010c58a031428e014780f320f8f0be6238fd0e4486c4036481b0c0dec06d8041b2115008c48432027087b38200216d5404c854d02a701ed5115c0b374051044817ff1e4105a78aee820028035082a806208ec04a80240a15210ce48a3e253d08ae0270a118514ee088f2a1b17cc459b840510e448d8f036481b400db007924457010e0231416d50c589ff443090184c3158840045a782cdc20288d8f06c701c74106c84310b29059642bc219480bc8303e08c48463422911048269812510a6413863f3e9fd207bba22b83fba05b242d587f7808c286d646d721b100d8c06dd039a81b88092892da4235011cc250484bc1eff088f3fb10400471fa7ead0d8804312069040042d5816a83f8e8494421911d7820027c30106c8431021987e840c528c3e059b82d3c249a415e0b6a862c42240223c092886dd436f236f91b7e86e0436201b181b1e06c90365838781bdc0726037901ce009a60c7e4271a15d00c0c05ca42a9817f42b6438fd0e4486c4036481b740db004614447812510a64473e247e883e2e8b19a1020025f443e5085b4436b236b90d8806c6036181b741bbe0724037101ce8106c84540fbf218b10b6485ab02d50125118fc84950447831fc315497ff42fc816d8234c0a9f24e105b5431623ddd0b6485ab02d50125118fc888f096d262a90b120bfe02fe8134c0b9484ca3ecf062c432c819680f540ffe0bd98c7e8447811850dac8dae436c21b100d8c06c9037b0387c0e4404e3497da15d02d941a00cd7c120d3e7404824240a11b427701f400cb321039206c865c0330a12800cfc069003580198814ec84d04355013580a4609770d37060b8241a10b411dc099f424724c9c33f419c10ce6865c0330032dc1a9c0680020721341133e8977328d08ae0230a1b610d92072223bb057a055705638231a118908a85efa09069f18031521ae50d78923f432e0198811bc046d065b819d80ce8588a09068616061785f98224a91c0091e243bc236e88de023691ad882f0dfe8361a363927d086c406c781b580dc20e1e071f836f81cdc10063de1062b4f740777c0c5496200617031b92fa88d7e46bfa1970197e06620338032f80cf074020b6485ab024a2223c08c292da42ba8162497dc1ae50d78865c0331032dc0ce8603a09a61386196e8661432e019880cfc06aa02682267d097a612a0dc0909d436581ce0803418b11b7c07210814a16845afc22b8a3c4267d098a642a196e8661432e019880cfc06b0035504fdc26841a410d24865c065f832dc0ce40cff3a7304834315a7a89167c0b3f02d001d540f0407d803f703f780fe20c5f03190415d1b1e070d03faa19600a2a0f6e427481eb933dc1a0502e0a1768c73c7a690fb207de082ba363c0e1a13ab445b1db08f4207a5d0fe67a223d281e9343c19e8883ad1cdb8f48a3f7cf4447a210fec8658028a83dbd09d404e903b7278087af4415d1b1e070d3b5b06743a7305f3075b01e201fee05140f3d01dc10f7284e90f0787b0827507b9844781118806c17842f841b180e380b4f32330d4e035e984f82d5947f832c0145428b4045e422ea78dc3cc686b0435921970197e0cb7067f9e568306a183936d614030f2b219f90d00865c0330035381abc0d770e5985c18809263c1083a042b081d06764677a19e10cb80cbf0331019f80d6006a806bf84c100c1a860e4a259436898805688307278fc315c4270389c7878f1e47878942c138d0a7a139a0c5686694996a197017ee54263c1e145a022f211753c360450044f877a426e41e2543010613d0b829403035921039197e0cff2589060d4c5c81ac9081c8cbf020e9276884e06f68306a18390c024dce0d7a86be46bf219700cbc0cbf067b019f80cfa0cbe035404dc8e9d47809260886bd46bf235fd0cb80cbf0331019a4197c0678022f277b022ec722408bc845d4efe04dc833dc69d60d5086aa465f8198819de06613bd9099f4215990a835ea35f90cb80cbf033f032f80d50137232430483422181108a2e4120d0d5086aa465f8198819de066102472409c207424fca16435390d5086aa432e032fc0cc40670067781984e804117908ba84430221145f8ee822f783d4c65109b944be8390c15442c5c2b793b928e1e4943100682da2410c56f4120909029cfe4215053e833b44dc939120d4e4355211750cb80662033801984250611fa147e04f102fe2134129601aba0bd0055102ad0acf8ed59dad832e0357830241544ba74157041b4768c0afc105746c781b400800843a440f043982c10415d1b1e0d8e038681cb43b3686580fc9194402daa18203b0286b44331019b008bc845d422001138169e055a02a884079159e8e3f439021b100d8c0713070f815e115bc85e002e905f08307218350bf2060005a7816cd1c7e8720436201b180e260e1f0200215680aa20578456f210c0084420da169e15e20a2c059a2467045e422ea18390a2a1d5b4241a18ad08a01d4d4247214900c800bf7024b074943aac267e090684d044d7011450908111214ec84d044c7a27fc09ec25fa0a2c05ee32850bdf092594388315a2f7c287086984c59a19700c06542632ce1002090686764677219700cbc06690338019a008ba9d22090304f1189f1d3709a1099f4e9884d0822f264bc3242199e420e816d84bf412050904842d041f040e829805488259012cc0f52966044e79d1782590585c3d4c287c0a22098f3a27093f08a30483435d248fd0cbc092e0346852583d4a1960139e099e428a94d88497847086c72363ccf1425f84cf432dc1a9c73ee0d30869a469b21970197e066006a701ac81aee05c148d4060d82ee85c1831285ca894306d6830e85ca85a785938240a12090906846c023711ad82e0a2abc207410b020744c1129f41af60cb01bb90dd818e88e61045d8e73a64190bf4630a0d30869a4c59a1970197e0d4e035e81ac8c27c15910ac68a9f25ff1bb90dd8067b02e0c10011b1c0719041b211c82c74155880d4120d1ffe040902050102c10ec043c021e812300e86074603a701d440eac0758475b01d780804040602428243c139e72ba089072ea0b828bb7360506694335219b1265a865c065f819881a9c4d06115c11860c5685160e5981705176c060136c1062b42db017300c08864a189f05140e55a19603b046eec0ea69c89082301d0512be12500e4c27285165c704a379a060e4359232fc19fe0d76026822e7c0c541d82273c1c8f0e4a253603b04267d0ec098e842ee01778a9f42cb8385085f90e402401938301d260cd2866a433621970197e066206a7033fc0d68513e24a0139e0e36a71d80e9087494457011200b6892fc08c30bf70e228267d09a084ba026b05d4138a484c63081062b4316270f80e908bf70e228267d09a084ba026b01d2d38a486b0432e035380d7a05c1463721d25098c06490e0c01d3118fc8a5f05278675ca86c18ad34f805c146a72353d0d50865c032f032fc0d20067d06bf051204c7c19f919fe865c065f835380d641a7c0b8304480e17016d10e4087224391a1b180d9206cb037a01b600e1409be4230a152109c01d2608008528029484175210a0d8f37d504004996841180e82895f092801d2509d41c180803016d11c7e98344362021b8086c40d208008e6e4c132363c10dc043623f904004cf701d21379a060e499681ac10d6286b24823019700cbc0cbf03a0a519c0d7a066e035281b040ce40cff06bb0257c24a0099f4268212e4097a0b9f03a5a149808901be60deea40190e6a8e6e43620363c0dac0d8e0230a118d0860654a0c56975043b02313d0c4005990282831b9248a11fa0b688e3f439021c890e4686c4036301b240d960ddf037a01b600e1404de4230a64042a4418ad0bf405cc02e7013410cfc8cff434021970197e0660035e81ac81aee0c6e4306a1928189e1d8237629b9d0dda01839249886b242e8127782e68173823a8159236bc6e9e375a8bb702ee107a8306a62cc0d648563465f82ef885246e4d3738060d4c5981ac9197e0cff04cfa2ef80ac6859a0ec10bb702ee0267d19fc8681432f019880d2a0d3735a305c146a721aa10d52865c065f819800ce00cf6033f01a200d2806980358035f81a1e099f4268218390c1a897e4315a6dbc0ac685644dbb831b90c0640e60c56864303200154111be04f6447f21404276416600aa00561456f90398315a17700c020bb604cfa19f90d00865c033001af41aee0c6e43200c4f826a86c9436768a7e0547040190e6c8e6f436301b241bdc06f2026986d110d6486b4465f8198819fe066c04cfa41180e9284c403a0a22b8270c183534f8060002e0a1d251a9c84e2432e01310908418ad362e9b3303072183534f80bf70326948587ff81ac10d64865c065f81a740d4c0d4e067f81705133e8bbe02ee015c85a742cb8363286b0435921970197e0d4e067f81a680b82899f45df05638d3e063a03b04697c0906862b4d78a12300eba04020d8021ac10d6286b2432e01978197e0d4e034a833fc0d3405c144cfa2ef8d68c15402b0c363c381418390c1a9a7c05fb817051a9c86a8432e032fc0cfc069006bf0134118dc84d634e1062b4d5386b1516ec06300d660267d09a089760d6e0183535c2040e465ba19700d726b2610bc1ad0432e01a500d306b460d6086b14359219700cbc0cbf065b81a540d34040e442f06aa82b1c1a700d3a0d5e02b599f18340219801aee19140ffd099f4268213149b7c6af40c1c860d4d5d867b00b82988242ee107983582683885b46ae134f8859a0fab05c146a721aa90cb80662033f01a500d30066104cfa134112ec040e442f0683c2b0c1f11145c3dfe0906862b4233023380914078b02018203835168d4e46a7a1aa10cb8065e065f819f80d60067d0345835f8133e860e4306a69f017ee098f4812a1928ccac170534f886b1435921978197e0695067f81a68133e8bbe02b1a15850aa08b2f1e3d062b43072183517ee05dc0300932182cd07fe82e0a68380c1c860d45fb9a6e83270a7685a78b5f8241a18ad0b82860102ee0267d0cfc8cff432e032fc0d7a06920637214640a3429da0906862b47ff82cf80b40063603aa83ab80f040784079f01f2c0fb407ec47ef01fc40fe40489062f818c8340a05c147b7268380c1c860d4300017700c040bb704cfa15f80cfc8cfe467fa1a050cb8065e065f81988199e0682034201a540d5c066a069b81348310485614d142257c0eda85980cf085508cb6040a91c7e8720436201b180d860ddf037b01cd40e7404d30d07a1001080208370c760107808a2083643df2117008b0076d427514b982cc0550835821ac90cb80cbf065b833fc133e84d044c7136f86a72353d0d54865c032f019880cfc06ad035801a781abe066104cfa13410c1c860d42ee067c4081c89760bf9042b042f16fe82750f6e85fb025dc848c35390d54865c0331019f80d30066104cfa158d31de4e3e0b02415e0884117a0d6086b2432e032fc1a9c0cff32430ed742c28faf886b9372884c015210c58852a252509cf0306a62e40d6499bf335314371dad067e467fa1a010cb80cbf033001a180d14069203398665514ec847e44ef89d7896199ad833b233bd0cb80cbf033f032f80d5066be1b7c0def024a214c808aa13921bee0dfe027709f684cfa6129133e92c432d5148313ed097628b706b0435921970197e0d4e067f81705098c267e0b025ece131e865c0cf9099f4a41098f8259012cc26741604c66c1ad10cc4066c08bd057e213b052d141f191b0d7b06b0435921970197e174206bb0c4f8cc584f484e7998a85cf84f6828a19808338219c90ce6865c065f819801a9c06b2069b19008cb9065bc1e3c84804338219cd0ce8865c0330019881a9c0680035e047942e0c65bc090097a31e3d1304435ea47a0bb1c417839342fdc4db413142074100127d0043632a50cb7033e01af4081c9304046f01209250486714339219cd0cbc0cbf0330034fc0d5c06b203400267d11bc654610dc20da080212c40210025d8131e85dc0305a63302fe412f0097a040e44c705c185ef07fe85ef07e4884e84948315a15280a9607c503ec01f741f5c85604c59a1a610d348d36432e032fc0cc006bd0359035dca66c172c2e54267d098a4fd20cb80cbf033f032f80d5064860d8858f60b6a84e5432aa17982664174c30f413084dfc6429133e898e0268212f42e0c160c231c42a0627c15442c6415682c94112824f44340186c163a0c3827de0c568c1f03080c4f834421a250cb8065e065b833f8c85419783344103909781342097a04bc2035062b465f262e5197e060331a704e009a9133f0c1d062b46a701af40d8411b00b83044c093d055a0ad3099f428881179133c845d420e8517d088625fa0a2a267e0ac8842009a1089f0c09041e0210017f1147e136231ac18ae0b6a855a05a7815a10ad285b342ea038fd0b9486c40e49163d43120c7e82b805598284a14d828442d3cc5dc6324637463510c5a6262311862561afc31ba291c841e08bd0c4e43152144031145f442da418ad0c800642161f06bd46bf21970197e0698035801aa099fc32dd197c865c065f81ac02854183a0a5219220b0217d10b670cb7465f21970197e06b006bf18ad834c21a690cb80cbf035e81ac8260818360b0217d12f990463436b236b90db086c4036301b240dba073503710387c0e440ade42d9216d10b560589096d049482e0a5f982a10353a0c568c6e4aa6219701a9c174202e0a18a9216840860d7a8d7e432e032fc0d6006b90354044183074190030d41928311415912678158e30bc987d432e1879834c01ac02a98101d307f062b46a7061a80ac8869a469b232fc0cc006b206bb818350c52862a432502ed8ba1448dc083c05c1422f219a90cd88cbf033101a680d68056345db860d8315a5250291c062a4307218350c8005cc2fcd05b54316218440c2616360c588c8f0527061e8315a180c0c040c6e481085c1826305c182aa058c83162609820ec60ea0bfc172a0d8606dd201b054a02a58560885b06b08bf3060d8241a26dd09b2887709a514f302a424db50e128453036497cd871fa404cc05440d439d4427039ac18b10a6606520329813890b66903b0ded162045eb817a42e0c1cd51cdc873843620363c0d9606d606c701b80a55c120d1ffe0a3f053b214b43006852e027601864091c85a3023601269135c13d2097417f2247e84814a82211b8980c38fd0e4486c4036481b740db052ae0aa215b2090685350296814b8bebc5f982fea865c035801ae40c16862a42fc818500a5419220906862b433b035380d7a06c202472170518dc852e061f832790b4a16ca1b5e12f92983062b4bee031b90d7a8d7e432e032fc0d7206a80a4a86298315a18040c9405c14bdd862982760123908d813da0c568d4e035e96a0839125f290d920454036c046285a782cdc2d9c38fd0e4486c4036481b6008c48463422b12e488518463861f8c6e839221b10395c1001088c088f25cb10a81a9d06bd46bf21970197e06b0035404db8305c1cd51cdc873843620363c0d9606d606c701b8008c494a3201d04834315a28d8276446b8241c1b1839b419d121f2866205db01af0314c18ad0ce08672433a21970197e066206a701ac80d78164d0c5317394bb421f7408100b770315a5de42c8c89cf0bbba30b82ef4177c4bc0831b90d7c865e033e898f8315a1930131e86294854067c853b25cf4349413c89414273c2eec17450c55062b4bb485d140c528503028285db418dc93b10d7b062b4320829d925441a4a0c405d1a2ebc062a46bba19800d005d8209068465023308ff84e7901285fb04da84e797578338219d10cb806620ba121af0ae9c5d342ea21753421692818ba5019f04c7c177885841d31145c1d2e0ab415a2098c173f0ba4a1970ba3c5d090c4042c20cfc404a0c528d77433001a00809418ad1a9c06bd2c6512c74359232fc19fe404a0c4058e60bb8182e09069712420601198119c0f0f0b8da273c2e4c17174b30218ad0cfc8680432e019801a9c06bd06bb96a08a5e0597d099c867e467fa1970197e068a06a701ac82c9414220c548d77433001a00b304597d099c961c033f2469c812c18ad2dcc840b03ad05bd5139e04ce433f233fd0d00865c065f819801a9c06bd0359035dc0c5486294b2514c382b88604835ea35f90cb80cbf035c81aa00c5496190c53062b4b2fa273c099c867e4340219700cc0068606a701af41aee04ec0b10052f063745b89139e04ce484792c78241a18ad2cf096830b60216e0139e04ce433f233f919fe8680432e01978197e0660033b01a180d7a06ae034901ac81aee04ec0314a52742978048e4637214b80c940a764305a28fc2fe4120d2d5c062a435ca1ae90d78865c032f01988196e0676034301a240ce804ec027aa52bd0a40588e0c568c2e030c05a7d09d8868646872343d0cb80cbf033001ae41afc06a90b100c6e8241a18ad2d100629435ca1af10cb80662033b035380d7a06c2033a0170518dc86010b18a14d40a4004f2064f21239094223fe2d088c3f02e0a59886a745a08315c5a04b304598c637418ad0cfc8680432e019800d7a0d770315258e8314c18ad2cbe89cf0267219f919fe8680432e032fc0cc006bd0349019cc1aee062a4314a188018dc8641053b21410240c1af50cb8067e04e784ce8315a5918139e04ce433f233fd0d00865c065f819801a9c06bd0359035dc0c5486294b25031b90c940c3f0882860b8315a19000c2a14950c1707c0451707bc859b816c51c7e86c4071b81cd00c4c165a0c588735039e14de861714c38315a33bd0cf08cbf033101aa01afe10d90b8304834314a1ae50d7486bc432e019780cc40cb7033b01a240ce804f44236011b8091c930d081d062a4314a1860187e17060a5a0620080b14c7830c018842e0c12cc096804b503a281dd00f44040402dc816f02b6884950afda273c099c867e4340219700cc015b80339835dc0f2a862a451701e4d297815ae427904828241a18ad0c5895d104e7813390cfc8cff434021970197e0660033b01af42ba406920359035dc091c8c6e4315218a50c92052e03250185014ec860b451f017e40a908e0e4707a1b100d8c4c2e2ba48a5f032e01e550d7206200c5315100f23062b4a5e0573514de556e090689cf0267219f919fc8cff4340219700cbc0cbf0330019d80cdc06920339835dc091c8a764315212800c2c440e090686760345050e82474273cad8437dc0e0404ed0a17155d459b95a58a64018ad18dc95a843260470c314c29d90d248cbf29f1157e0a6ca18ad0af21589429a853250c5691d0432e0531c0f2a8a2e03c9a1339147e0cfe467fa1a010cbc0cbf033001ab80d640d770314a19280bf8182e0c5694c80637247410cb806760a9001e4d145c0795429694c78315a18b429780793451701e55099c867e467fa1a0129b0865c065f819800af20d5e034901ac80ce60d770315218a50c2806410320029d90c1685040302223fd0af4046a093c8f3783c8a2cdcaad41904a6145521297807934a8d0553c2a1a8a3e029301e4109b294be0d090bf703c821498a86c5374315c18ad0c860641246b1540451f05468aa0c120d24fc048e4a1d127588e8953c8a9a05468a86c18a5216818362a200548470721c290d8806cb036e81c8c948418ad0c58951a0a8d847410cb806bd0637219242a4007934527831f90e6a8738436201b2c1c7e06e0081685b38241a16d11c7e86c4036e951988e8867682bc94d9824a224f8091c846c027a21a250cbc0691035d149d82958297c298e1e56213a0494429904268a3941af463744900306c174c2e54183925081366090686b9491fa197008d84fa60cb8065e03480347c14bc29da0cb8066908bb0cff099d04624231a100108a84a4e0a64045502a4251b8231418ad0c084c0a14ec862943260a5e8241a13390cfc8cff432e032fc199e0676033501144091c8443116f065518fd06b0035c818390c8018aa099c862b433f233fd0d00865c065f819800d7a06b206bb818350c1c862a4314a1928871c31b923a21af60c56868a035e828390c4031ba238618aa1b5e0dbe25fd0a4f18fd065e067f04ce861705299295a18aa0b6a862c42722138d14ee05330265031f925be172a0cbc33fa0c5489ee435d21978344c100108c48463422981154970c144c185c052109eb040042c08118908c68454022288368315a144c0a40062a4314a29d9185c064c18dd0bb60b8306b946bb235dd0cb80cbf0330147e835821ac90d68865c065f81988196e069a0336147b8637241082e0c17542e5410ac22ec11642bc422bc255c1164255c32dc0cd40d3602072158d0858117608c484e4482a06d68223015b923b8118e0b6685484391a1b2c38541c250d921b62191c31fa0b6a856842f1056a86bb862a83a0a27583a444efc2834120d0c56851903eaa196053b4120d196e06760997040e89e8099f8334a19a90cd8865c065f819881a9c06bd067f81ad026081372026824cb50c1a899f42e7017702e0c29d90a5a31ba0906867e467f219700cbc0676034501a102874048e422181488805c23bc0a58141a17be158615ee3eba0cec8cef432e032fc0cfc06a809b904d085fb84d982288125845bc107023f44c4c24a435f89824192c252419a50cd6865c033001af40d26130414ed1419090704834333019a40d2008b7453b2126022241260092c0a76486b047e8302017e8305c13410cfc8cfe432e019780d040d4e03420134809b4900b45fb014880b8284c627e113d027830cb7465f219850cb80cbf0331019f80d600d7e035501341260805c142e7060e8238047e8816040e84bb01108264a13420906899f49d8219f911de065c27d304ea0f250676091d105e1b1d099f4241a18ad0cfc8cfe4340219700cbc0660065b819d80d0406bd0342019cc081c848e4269031b908f00bf7023f212584db41314098c040e465ba19850cb80662033f01aa826e44e762786076642748ece8275027583d5c4ea426e44e720d14868b432e019780cfc0d4f09b9099f823c023bc081c903649c98cb783398481865ba197086c4267d23f0068603450275c28343b5909d41ed21a9e86a94355219780cc0066203458343c0cc24e5a09d41e460e8284ea0e93138d09a1099f433f21970196e068603450103913ae04780a0d065c023692ba82f284cb82f184cb842f040e8980068084bb85c182daa11c4093c86e1437121b8d0dc886c403630363c0d920ddf037b01c900e4006cd06ff01c441cbe04d3096b04b500b948606261d12df18fd0bf60b830bd6261f0662035505c184bb040e82e705c182a4238390e1286c4036484b900db0118e0906934e432e019a40cda0670034c01ac02166845e42b22158d0858041e081b224fc08a008fe4240a11c10a720a9e0306a2edc81cc120d196e067606a701af4091c9304099d219a90cd8932d465f819880d3406b402b22158d0c1a85cd05db85c18241a42cd08bc889e049f81039083c041c02b22432447f417b00bd41706113c123a0cd2866c432e019880d7a06b42619065c0ced045008bb0cff4854845e867f219783424267d18dc91a70cfd0c7e42e5239b91b1e1c9a0c5886c346c721b101b1e07390737127f841b211c40892127a25f4415e0bda17060992139a11dc12062608183a0e6a073a24ff040042daa12d8097013ea0baa13fa0c568cae206712850c1708ee081d06600ce70aae081d0494422a8462895506d88447856d86c7870d84478463831621b750dc086c40365838381c7e073802a4216cd149e05a818fd049a091d065c065f81af40d640c6e45fb860e89660836820021b0c0dba083642228494861b817f4324436f81b9c10920929062c424f216c90a54421a098005550851040042d9215d40ada856e44278429c27f422b83da41b0d1b1c86c406c781b58808418ad0be805f50c1704be09a10cbf19ff0aff0f910629431521205090491e92539123f0c55065c0338048282ce815680b2c8e37438e21b100d8c0e3f039b1026820021094106c86c343620367821c41b2439143ffc0d6486b4465f819880d340d3e251d0cbf033904818310847986bb232fc0d2429da23ce103a08008735473721b101b1e06d606c70118d088c20da0b68903c18fd05b342d4849482b1057c8316214c00a620494463f21b810d961ce20d881cd617ee31ba20381a120854103a240c120a240c1206127e123a0c9031fa0ce006b50241211b408d8186a0aa249b209da1432197e0cff09a1062b4637218890d7c865e0d71062a493421af1107c48fa0b1c92004717a406c814c18a90ba286ba432f06ab82daa1544207e0b5f471fa1c850d880d8f071b81c900e1a059642e521784567c3ffc0fd88aff0fcd0fff02c0816007e7c3ffc0ea685850eb111fd0b2d0564484a860e84478293824f419b40d7211080c550fff0238216900a4219120cb848420cb81ac20d788662033a0482887c8482841f81078090490b108bd0b9e02e6818a92168183a0906862b4866242e50ac8893f021e01a610d32869a469b219700cbc0cbf033003478199c066a034901ac80ce60d77022f218350c1c84824314a12580c94041c0222226bc14ec851a02820a5e833f099f82e0a35390d54865c0331019c00cc211fb420091f78339a19800d00134208c48463422b1104882ba16391b1e1c661b1e1c761b1c20da081c883f0905061a0c55065c0cfd05c146a72353d0cb8065e033801a500d7206b802a8218a50c548b0e0240211e0311419703384237808dc186a0c548b9f09a10463424f236b90d8c1b8a18dc91db0d7b0b4f0b65106f1b5d065c034c05628497048e8477848e841b236f91b1e363a1a6e8662034084d0832e019f826741b740dca049442d581158255c1a110d0a865e065f81a640d2c05500ac50d77433001a00267418ad196e8cbe432e032fc0d7211ab46bf10e6832e0cb788d8a2ed80c5286bc4331019d0240c43e4240c31b9187e327a094029da081c88ee091d06b0035c8182d176c18a60cb81af60c56861502e602e78173e061808c884615230c040e4217015890d30869a469b21970197e0660035e81ac81aee46260c568cb7465f21970197e06b0035c835f80c16862943250c6e820091778315a43610cb806bd0637212050ce48674465f819880d6406bc0305a1928314c18ad22a8116108b5219700d3006b0035c815910ac4860b4314a15e88a0c120d0cec0d2e02472128014ec8692465f81a68881418ad08d604824338219c90cb80cbf035e81a480d640c6e453b21938305c120d2298892e024c0120908428671432f06648315a44cc0c16860e42bd044f10cb80698035c815890c52864a02aca31b91a5e865e0d7d062b4697035780c08864a02ac818a50ac490c81aef06b04358a1ac90cb8065e065f81a080d08068d0339013480a4a8482420e04da8241a18ad0b828d4e435421aa90cb80cbf0331019c00d200694034c01ad40d720cef0330818a909028482487f01239094008ee053b210390c8204f2046f061a861781860238418a90b981706111e125208e023fe0ac8856242bd055988258e2f8235811b4081c8550021705628315a19c10ce48674432e032fc0cc406bd035901af0873c18ad0cec8678432e019880d6006b906bf8182d0c52862a461f81900637438791c3e86c4036301b740e6a07200814840182d941854637419c0240c32fc354419c9197e1a4a0b6a8abe021aa17942bc416d5175c430a17be0bde1faf0af70240a15910ce686601a6d04e54273213a4269c1705185e18aa175e19220b6a860602bc22f38273430380af085910cab055d0b270af70859a42a82b2417050cb8353a211c35da15ee11760c0a1956215219ca0c5290ac09a106600d010c4f4340219806bbc1a69197e19aa0cb81ae60c58860820750bfe0c910cff133f06d8436481c882da416d50bc205e00cab06dd4362038fc2da412a80a90870a42da21b2c391c1ac9197e1a6a086205ab095704d04307233fd197e1aca20dc0735439c21b100d9606d60370105382d50c7e831621b590db086c4036481b740e6a0722024a231f90b5816ce0ac6899f469ba1988340c14cc63f410010b6a854c02a7016d1208615b60d8c387e08008542080321f940e6a8e6e43620363c0dac06e106c70118d08c2849e42180108c41b4363c82bc36bc1b7c07210230a1251095216ce0e420e6e080305b4836206f6880704618241a29d9094011fa09068498024c8644871fa1b1071bc1dcd0fec058105a7903f8241a21dc08781172206a387e0d508cbf1afd059a1e3d0a8f0803216c10e6a86c41c7f0c8e17ff05c142aca407c6a7c4014241c1b1839041b0c41b432bc6374120d1ffe07cc03f6048e85a785b082d58494822f2107426842d3c2d9c12b412bc12520882117a200c16ce0906862b42450122c637432bc0bf4183a0cbc34be0afc16d2153e15920cbc1ac60d881b760b82840e435521988330c19700d7218a60e4216d20d881b0e0a2a0bde09a10dbe02312115824a4125108a420da139c1362167c07cb07ef01fc8200218b2081c848e465f232fc677c19640cb431fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 14242 18337 == neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 110 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 110 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 14242 18337 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.conC 5 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 11 0 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 5 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 63 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 110 ||| pos 124)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b23 : f 23 = false) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b76 : f 76 = false) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b110 : f 110 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 46, 65, 76, 86, 99, 113, 152, 155, 168, 193, 205, 207, 213, 215, 220, 248] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 110 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b23 b32 b38 b43 b49 b56 b76 b77 b84 b96 b102 b103 b106 b107 b110 b124
