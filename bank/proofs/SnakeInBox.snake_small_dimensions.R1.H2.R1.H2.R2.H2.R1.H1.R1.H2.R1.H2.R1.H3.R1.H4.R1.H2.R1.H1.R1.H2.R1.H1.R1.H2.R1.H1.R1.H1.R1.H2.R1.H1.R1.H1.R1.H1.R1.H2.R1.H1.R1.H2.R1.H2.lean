import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 81923079708803)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42334217707533)))))) (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25839664226311)))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 113809185431687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113810124955783)) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 79724190736521) (.fork (leaf 97316511015053) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 30238650343447))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)))) (.fork (.fork (leaf 119307280507029) (leaf 119309428007061)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422878472489566344))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 12550627475) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 105014032031887) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 29139809902597)) (.fork (leaf 29140078338053) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 22542605918217) (leaf 57727112241189)) (.fork (leaf 57727112241161) (.fork (leaf 31338833158153) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)))) (.fork (.fork (leaf 128105521160357) (leaf 128152926073696271925018760)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898317)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 34637770743847)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64324987412517) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 103915996995733) (leaf 134702322573477)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802102669463) (.fork (leaf 105015642841239) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (.fork (leaf 132990990575935767857922200) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 35738221912093) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 42336097181701) (leaf 97926681115941660810297348)))))) (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56630687883271)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 127007083520135))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 57730333745221) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 128107668971721) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 59929625468997)))) (.fork (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 112713566560397)) (.fork (leaf 121509793849485) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197556295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029271330891) (leaf 61029271330887)) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 122609573945543) (.fork (leaf 122609439695047) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 1712209) (leaf 62128917192783)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))))) (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 134704738771093) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 65426780905495)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 119311441748119) (leaf 122610110881943)) (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (leaf 119311441764553)) (.fork (leaf 119311441764505) (.fork (leaf 119311441666201) (leaf 119311307448473)))))) (.fork (.fork (.fork (.fork (leaf 142662397308512430458470552) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582734)))) (.fork (.fork (leaf 144476007398866557538582686) (leaf 1843297)) (.fork (leaf 53332690051105) (.fork (leaf 53332690018385) (leaf 53332689952801))))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332555800609)) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 130307766132963) (leaf 134705812644067))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338361987240)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 138004616012003) (leaf 138004750229731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))))) (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129722695761)))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005018599635))) (.fork (leaf 2007157) (.fork (leaf 112434676543674628493180980) (leaf 139104664330421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 140204310323383)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 66527500640313)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599003) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816747) (leaf 17114816699)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 141304224768237)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 141304358985975) (leaf 140204578889951)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 154751987681179281534091488) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4505989) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4440469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555175)))))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473273)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4538823)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489681)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4424153)) (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))) (.fork (.fork (leaf 4506089) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4440565) (leaf 4407799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4407803)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4424193) (leaf 4489729))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))))) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 13825064979) (.fork (leaf 745491) (leaf 1794067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536)))))) (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 98967589650476)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))))) (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339))))) (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235)))) (.fork (.fork (leaf 37716295688) (leaf 37850546188)) (.fork (leaf 38387613732) (.fork (leaf 39193231434) (leaf 40133034092)))))) (.fork (.fork (.fork (.fork (leaf 40267268206) (leaf 4964915)) (.fork (leaf 41478251061) (.fork (leaf 5145195) (leaf 5227125)))) (.fork (.fork (leaf 5309055) (leaf 44297167421)) (.fork (leaf 5489301) (.fork (leaf 5571231) (leaf 5653161))))) (.fork (.fork (.fork (leaf 5735091) (leaf 5817021)) (.fork (leaf 48458424905) (.fork (leaf 5997267) (leaf 6079197)))) (.fork (.fork (leaf 6161127) (.fork (leaf 6243057) (leaf 6324987))) (.fork (leaf 6406917) (.fork (leaf 53290852951) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3dc904424d0662e261792920cc30042d92174704638331c2f360a5b06ad8576c1476173b04ad89ba247d30c010b64821ec14f6167b0bcd8296c3cb60b9b069d82f6c127626e98f208232419920dc1146448ba6180217bd0fde85e6441521623068f8caa440d20bd914b482ff411b21e411c60831b42e3e356919044b5a6174a0c249ab4c7dac17660c4b17b84a5a6100217bd0681835f4165e176b0fb5826cc17660b730bc587dcc18961df904428d5c418a20a0106e8481a6100217bd0fde8c6a417fa0d0306be85dac13660b730bc5877e418a20a0106a08d3c263530c010fde8236418061e410bbc82e6c5553179b043d4caa618021747066385e6c1ab60a3b04ad833242f821e409054c2fe411c62f298fc58dca617661fea9394c30042f7a1fbd12f0896c45d922c2906ac82d6412b21e4105fe821bc17360d030bcd828ec19921e710b328c3224453174b04d98352a5853080106bc82f64113a25c90bb587dac13660bb3049587dcc18960b2f04428d5c47b930dd10b9082884161925c9990485ef27393174b14e4c26cc123531c9857c87cec3cb60b7a9764c30042d92174704638331c2f360a5b06ad8576c1476173b04ad8f38251931f7114704c32641c20d4b1fa4c26cc5e93176b06be4dd2618020c2105c08a3c46a9225b116a44f5262f060bfc96a4cc4444b113549860085b243f7a15db0eed82f6c2f36085b052d834ec1b761e3b0464833242fe209a10f84834243ce20d790bbc823bc13520c030478821bc3bb20ba5107085c4c1a9616251ac4c26cc2e9525898bde87ef42d621f3106c88a02474120d790bbc85e641806370904e7877e43f160bb30ff587d8c6a820d1f06be831b42d46171e9b84c256410de36090ff582ecc169617bd0fde835f449e20d030f3882ff4199217471704c5e6c147536098bde898266f221f629d04c5ef417b232098597888261afa3c098f5187d8c190a17eb04d98212a501308010bb587dac15d609b305d9829cc1a9617eb0fb98312c18e61f6306c08e3c42e3e0dd106368347c6a8209cf1d7882f6460213af18400835e412b2086f127882d0469e3089d1f68493c62cca20e09c78c2e8c165d28f1843d8f90441e3179b069d4fdc617b22f719ab882cba6ee308c913b8c342413513b719c0885ef256e316510f288273c1a3e0b851aa04d5c61b0a0ba306424e5c6180215db05ed8d2042f360a5b05cd85d1c3c760a7b1de882324199217790be0826843c8138718600826b42f5a22111c608787c2bb6179b0ba38ef4467633e2115e0879027b631f1d10088bac44b630d8505974e6c663a217bc94d8c788c1ac531b18bcd85d1c77a13eb18689835f25d6308011a98825041b021eb30639826cc14e60b730bc5824ac2fd60aeb179887d8c6ea23fe09798c2eb42f5a221106288787c6902179906ac877e4139d3531860087ef46aa215db05ed85e6c14b60b9b0ba3829ec3e0e1e4113e8826b41b5a17ad0b8f8787c17ea34811de887a342ef209031be8c7ce417f927d191e88ff8277a31fbd0b6182b0c17f923d18bde8fb445ea21f63040d87ecc53a30b2b18e8c2c3415ea0d7c9f68c20042ed60aeb04d9829cc2f16092b0f7585fac18e6170d047183604138217b505608fd463bf21e2297a8ced446ea317bd148882c3276a30d2b0b9582ecc10e61e1b0b8d8e1426aa322110fce8787c7722170d0495834ac1656172b04d982ecc3f6608730bb58786c1036171b1228c7d8c70a317bd06be8320c40a3179304c9859942fc53791859789e463d460d7c9dc8c20044e220d8104e085ed415820d1f1e4885b447d22171f10c8c31b463013e91847a87774161a092b04d987cac3d56178d0f164f2463e6216b105a8831b4139e171f0efc823d43f160b0d05d9834aa4e2317bd0f59831cc13660a73049585fac15d60b0d0fb18a44615060d7c9888c7f4464220b2f0b8f8d84610960ba304d98a8462fd61f629908c5b445fc1221184d6836b4175a171f18c08347a70231f630b51835f2602308850597480463e863fe18fce8787a5fc31fd1059785c7c77c30ba30b424af86165e0d85044248f862bb63de18bcd82e6a5bc317bd06a1835f24bc30c010b64821ec14f6167b0bcd8296c3cb60b9b069d82f6c12763e411e70c232419921e410fb88594451c309a904f487cc241c3179904ac8231410dd376185648214c14ba165d04de4cd8619e209a891b0c20042c221e11188085e1446422ba106c087acc2f660c7304d987ecc14e6170b064585fac14160aeb1d908fc842f5a0cc30fb185ef41afa1683063c829e418ca1e5895d0c20042f7a16110f088c40446420d810f5985ecc18e609b30fd9829cc1056092b0bf58282c15d63b210bd68330c3ec635411f90835f41506087518a04fc86159208530f298254c2e513b21856485b7c3c3e17289190c20042f7a1f35045a8207c173e340118a0826cc12553e2186008908419921e3b049d8296c3cb60bdb044387ac417820b8c9210c30041b821fc11810c7ac455820b8c9fe0c5b243d6216b106a885f4413512bc186008fb0411921e3b049d8296c3cb60bdb044385ac43d420d8c9f60c300415420da11360c5ac41b1a2ac185ed8cb0614b61f069160c30042bb60a3b0b5882a84119138c185cd8316c2f360a5b0aed828ec2e762741846483324568316c90f5885ac42cd209e904d44d506175a162304714e5062cda0a7505c64c5062f5a0cc306864f906180216c9053d859ec14b61e5b05ed824ec11920cc90550834243e62166904d44c1063e120b390464835e412761e5b0b3d4ee0619922b818fde828ec2c76179b042d85d1c2eb60bfd0bba8208263030c010b6485ac43d621fd104188ea063ca20d511940c7904450309a9062d8296c2e7534818fde8576c17b6179b052d85d1c14f61f7906bc8310c2d860bfc9580c200415920a9f05af85cfc4c013501860085b24152216910f984c40610020ac905278793c3e9e260186c085ca42f6632018fd98282a44030ac904e7828bc2e513401840082b243d66080b06c08597c2e51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb905dd85eec2f36085b051d87e6c19923e0d8b78879025c1b0c010fde82684174208c9051d824ec2f361e5b0ba38221c17fa2af504c283114148a0b2f04e78293c6bea0943040185a3412ca09ad195a4d7d672820d8d1cfac347c135a0a6d0b1185c7c6ae20ba304258f8d42ec52af59c2a8293c2f0a096504618fdd269eb16c904648332416121f7104d4483d6147608c89fbac30043f7a2fd504db8d4d42bb60bdb0bcd8296c17360d3b05dd8781c3c761f07103a826b4175a0d1f143a8310c3c8623b50f4687c742cea1e411d9a822e411dd28758fce8ded4180120758fde8ced418862bb49bdac23246aaa09a1055c4aed6656a0cb899dac7e74476b0c010b6487ef411920cc904d0879047c421fc10fb8829b4131a09a90f218aad62e120c0c995ac20042f7a0c2105978f0241afa176b0575826cc14e60c8b06398dcd614f230d5043c4ecd62e262b3585128e7242f2523358bde8d5047e9217ea9a9ac884457ca0a6d0b8f82cbc6c2235709f1ac26cc2fd52e358ba587d2c13660bb30bf587dac76e12235864485e7411912c35868f8d0d67aaa09ce921ac26cc3f66176b040d89822406b166d1feac2d443d612fd58400828642daa09cb05e5826cc3f661eb30b45829e44bab0a6105b08360253ab2ad5043c8322c2d1609b30fd985dac10363b70956ac200441aa3b710bb582bac13660a730645831cc66a930d58ba08360241ab08010bf58206c13661fb30f5985a2c66ab0d810ba0829e27aab162318a28d5026aab16c90464833241612336098aac95143f32086f0578833241042163b042d85d6a64ab1fbd043182ff4138617470bcd82b1a70ab2ca51d4a879e477a234810663888441ab6095b1cca896c46f4a0a8d11f28b694483209b69ccac23541aca08651bd2826dc11de0a8d059c89062752b25b1110a8599410de38950fbc880941aca09b69c4ac5e645e2a179b0aed8884451c92f158fde82e6c2e8e3d1505fe85ce410ca08ee9e8ac300411b21f590f20821bc16720ba50477484561366166a9f0ac26cc10e6176b060d8edc2742b16d506128c8566b1209ca910aca1942f32316504db8b59444222ee511f28d214139e20a90b118347c2cda2be59bd287e74718123e58bde8c444165e16b11e04829b41afa171f182287daa7dcb0bb306254bb96100217bd068185ce41afa0b2f047787dac17661f73062587d2c494928e58fde825643eb209cf10548588c1a3e29690b3682ff47e0a37a49eb2c356c12b52d658fce8e5c26acb1f590bac8e59617fa1f390f204c5962f7a0a1904ce85b5413960bcb04d987ecc1096176b058d85e4c1afa0c83064282cba50cb34810fbc88844404a2da504db4de96180216b10f5885a843c8223a58b2889514139d2da58bde82864133a16d504e582f2c2f9609b30fd9821cc2ed60b1b060d8ca961afa1793064187d8a594b25b1105282cba494b35710442830941a420dd09052cff141366178b16f087dac17661f73062587d2c6ae208850b8f85b4414da16b10aed8d2042f3617990ba38da624c4b177911128c092544b1e410528826a2444b0a191fa28272c684b09b30bb58b782704b1e410b2882012604b09b71012c7e7447313fc58bde8212c2ed60d7d05818220c190933c58bde8787c2f5a2b4504db828644b620b2f1d6282d0c1afa176b04d98272c7e893ac59fa28ab162f7a09cb0be5826cc10e6176b060d89e443ec528c58b3085d841b0120c5842a826a27e8b0d650b6a4bd16183616d5043985f2a768b179b0aed4ad163f123c590f8e8dc1417b21f431122495161b221e511d828adc2628b2f290bfc485162f7a3a4506be8312c17661f6a9d22c5ef4781235711fc2489164b620b2f1e0485ef41afa1f6b17c28c11617660c4b1fb84fe161afa2f85840085dac3ed609b305d9824ac3ee60c4b160c4b6162ffa0bfc9ac2c296c3eb525858b648576c3bb6179b042d834ec3ef609a90f8a82012750b17bd0ba585dac144a3c858589835f2590b17e30fc94d21618021fbd06ac82d64610b1e411042c2ff47e0b095b06ad8331a6e0b1f4312d889412760b0d1f0ff58588c17661f8b0bfc4b4162bb6179b0ba349416165e3b7904a08f7e4139e2ff904d982dcc2f1617eb1b2c87d8c6a822b7106bc82e8c1a3e0a7b0b8f8296c18da3ff985ed87ac25ff308010bde87acc2ed60d8106be878e478113df98b64859441ab20d79043d831ec14f6179b042d8296c1a76097b0fbd82f6c15f20a050f9882014144616d10f8a8238c135217eb0418826cc2e3e084b1df04ede610023e390bcc8cae4139e0b5904ac821bc40f23db11a6c82d043e823279153c826cc1a9624f0953ccbd242f7932798bde8f0243d460d830fb18783410361fb305954c1e61366176a903cc2004180217bd0fde8308414021e4104ad8356c198e0bfd0681859941afa176b04d985bcc1a960b7110704dae63f260cc5068d82ecc169532b98400830042f7a1fbd10548588c42721df91c9c8308414021e4118d48314412b60b7306ad826cc198e176b05fe894e61a060d7c9c9cc20047b620d411a6c484e65db217bc9f1cc2004180217bd06bc821ec18f60a7b0bcd8216c14b60b9b066d834ec2d76097b0ba38309c3ef60bdb0fc38790415f20c2118888f6c43e6216b106c888364139e34d90ba0877e45db3178b0fc5826cc1766176b0ff5835f43ec616831e044d36610020d8105708a3663d6609b30b39483662d921fbd06298218c1a7a095105a8826a43cda0d090bd082034165a0bfd0bf4829543daa09d30691830126cb3179906ac8273c54b31df905fc8588c18a13c598bde89c6412860b4306be85dac3ed609b305d985e2c3ee60c4b0fa58f6646733177911ccca3c447d13d9985ec8a66418423f7106e88af82533323e9120c87de42f320b2f1b4cc20043f7a0d851ab882214190a0dd106318348417f209cf05ac8256417fa086f0b9c8b5a411dd271984008dd244e5209cf05c288ba447d20d7905ec85a744b92176b0fb5826cc1766092b0bf587dcc18961f63059782e8c5833) (ReplayFast.packedGroup 6 0x16849429c214c3fb20a610f3b8f64c10f20c8b04d98202c1096089b13b14f64e180217990fcc85dbc11e22a930bcd82e6c3c82167504e6820846b0a0d869549c28ec3f3a0cc89149c30042d9208b10f28885f43c820b6905cd87e6c2f36085b051d85e1c2d5a1de91e89829844cc53d1384008214c1b022b010f5985ecc122a09b30fd98272c153639e29309c2004159216c90429830843fa20bf506c082ab43d6617b305c3826cc3f66179b04e58282c153615db04588354413520b690b948245473c716d514f1c2e5416a531e384008300410a6326306c0830843fb239c3053c8322c3d1609b304398202c1096089b0bf98ad8c3c821e51045889d8e56463b6386d182d4a56c716c905cd87e6c2f36085b051d87a1c2f0e2a630b56822c442fa1de913918998e3cee3a638fce8232254c717311f514c98e4f4617bc9131c7e843c2209110f3b8333c14321e6506d7820042f7a25a306c089e8e3d660c7304d9829cc19160aeb053c8d68e10720d7c92d1c7f6414f21e8b043985fcc4e453ea3863a827325d47080119618c48c3f421e110488879dc199e0a190f328c60c2ed60aeb04d9829cc2be60c7306c089c8e14120a9d05244ac8e159216c90b68820c43d0a09a906ca836a42e5129239a1185b22624716c91c1187f4417ea0aad05c385e1c2f36085b0aed82cec63023423848c82c6413513823860085b2473863181048c82c6442fa09a9069d85cec2f360a5b0f438316c139a16750f204e70e180215db0eed85e6c10b60b9b04c387904758716750f288273265870a451161c230c199d3cc386008e3047c421e409261c78143faa0a049461c35643ef130c38f3085bd416193f4384d9836bc2fd627438fb18ed0e2f7a08530f518368c7a870d7d16a1c2d4c11d625438fd982a6a72870ac9040c830642e51214384058282c3c1609b30fd9829cc2fd608eb0f4d8f10e2f7a08530fb18910e1afa0aa305a94a10e2c2a1f990b6a8272c179609b30fd985dac2d163183043c48e0e6506081a9ec1c26cc13952d83983c8272a6b0709b30f9587aac2f1a092c98c1c5ef42e860d7c9f41c84542ed52e838b358f8541ad526838b8a835a27507096b0bc98ca0e3f660b1a9141c35b415d93c83860d8b20e10e60d6a9a41c2c6c49071fb304b54e20e2fba17289441c21e43c4216789041c3114148a1ed89781c7c542c093703852287de24e0709b3042587a1256070b8d0bcd82c1a46070c010b6485dbc5c9a17ee9281c2b2410a609e50af28779417ca176704738355c2eae1df70bfb8207c183e0a9f0b4f87a7c17920c2914268b77412863a3d052785e144cfa096519fec30043f7a35fd1fbe823226bfb0c010bf88c3f4199216f10f208316c14b6173b1aaa823bc165e17d915268309279fb1eb30639826cc14e617eb05758edc261fb0c010fde8fdf61476163b0bcd8216c173617470bad8790417fa23a506018200c5cfa082094bec5ff410060bcc90bec3004750216c8973ec300417363e0c933ec308412ca387d06d685c7c3fa20bf5105e8aaf4165d387d988882004597a0c4505978273c557a08c9105e878ec17ea0c8d052d85c7c17b60ba3045887d8c1b2217eb109c877e4136608591d5ec7acc1b012abd8bf887c2411de17d913ce4b2f6667a0a6d064685c7c5c6a273d105ec23242f420a3b0bcd8336a4e7b17f10f848c6b411dd333d860087ef4458216b10bcd82f6c2e8e0a5b05fe878ec3e0e08030464836842d193a3d8b648291472e238711de885d1c118e24190bcd8296c147622c10b9d896c41192166d1888834241a3e1f31152e826a25bbb3b1d06108c774149e0a4519cc4c7762d921fbd0bc28a17411de1f090464828ec3c76093b0bcd8296c3cb60cdb069d85aec17f60b470ba382f6c110e0bfd1ca08347c175a08c3188885e8417ea17f5112e826a454ba1f31062282cbc139e23351d2ec20e478112a5d86c8825446869225d8629834f410aa17e90f52832cc3c79285d8bd289674119217f104618f2744f3b0801061285d2c3e9609b305d98322c1b66373492cec7ef41476093b0bcd8796c2e8e088705fe8e5041a3e0bad0461879d459393c9d8bec82cba593b17bd05c6829b42e3e3c1d0b8983274144a1793051c8fd2412353b1d860087ef4755a2399120c85de417fa0a4f0bc28259458da1e4104a08f8841aea09ad0b36829b41a3e301d0b8f4f0762f7a1f4b171a82ecc2e861f6b06be4c07611862e3511d2895b411de376d051d858ec3c76093b0bcd8216c14b61e5b0f6d833ec17f61e070bad82f6c110e1f3104c683034191238ed04e78588c4152179918aa4e3b615b208210578828c4128a085504524ddb669ea2235069d82cec2f36085b05838241c181a098c92b6c200474da0c251d42826cc2ce60c8b053c858842dc13a6d840085ef414720c3916e64f1b614e60c729636c2e6c3f360c5b1c6085e6c10b60a5b04d6829b42bb60a3b04ed85cec2e3e08c9066485fc4435a08ef04618b8d4635b17130b12486b62d920b0904d4859a414621f309d56c2614188a0a4505978273c149e29cd041c87f64585a0801060085ef47f8a0db906be826cc3ed60aeb0bc582ecc14e61df905fc8312c18e60d910b118318c1b020d1f0b42825042cda16d10f2088f8411612c2d860087ef4479a09410f2082e6c12b6179b06ad82c1c198e0bfd1ca088cd41a3d23cd840085ef45b9b0d810639829cc15d60d7c94e6c30043f7a38cd051d824ec2f361e5b05cd85d1c110e1e4105fe835d4728239f505c64e336180216c90464833242fe2254d15268309411de0b090678826a42e760a5b062d8f8324a9b0c010b6485e9418ca08ef04378b936161208f105788ca02749b20f104d44a9362f7a1f4b046582ecc3f661f6b052589e441909284d860085b243f7a0bd917068fc3455ea098506228291419720b2f04e782eec2f761fbb0bcd8216c1ab60a3b058387e6c16761f4706838232419921e4105fe835d43ee235f505c6826a414da2ab49f86c250c661a3855052785e1412ca3f749986c3004148a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2de104ce85dac422a0bbc9323ca30c3c813a478f208236417f9324784888275a448f29230f984f11e122216110fdb4d11e10a6166b1c23c26cc710d284785648214c11ba249a9fc3c5ca4570e0a0a9bc3c7ed41699278784ef859b4510d2b878fd9823ac5bc1238784d98921a7b0f17030f994b61e3bba09bc9ac3c7cac3d56176b0bc68fa1a630f0c6106c04861e176609aa9f43cda1c2f792e878b84823226d0f092d0f81835f2750f08f30f184aa1e10a632878fb188a1e13460b529e43c2b24177a34878fd485922490f08531c43c226c16a528879cd58fc6c1b222d7b06d2828d42c6a09d51efd879dc143234070f288c48c7d3639c30b58824fc2da20daf05d1831d4500e168d05c687dd412861f631ac185faa680f0c0105c08ffec500f1f1d18918c66c127d3ffb86a88fa6c68760c010f508af6c768a16b091fdc2a7443353dfb860082b943eca0ce5066785fbc2ede08c31ebd831d43f3a2b7b0bcd82e6c51f60b811a7d8fa6c2d1934fb860087a841aa22bda947dc30043c8208d10f17836bc2c2a1695156285b5256f70863058382b1c5dd53d7b90a18e50a5af72f5b0f3b8c9ec72f7394304058282c3c1609b30fd9829cc2fd608eb0f4d8f5aa64f71f9d15ad830042d9217190f2883544487635bb1c60879044582179b069d826a47f820d0905ed8232414b61e3a9addc5754148a17310667836bc6d760943175dc31d4171936bb93a185fac3fd6081b060d826cc17661fb304398592c2e961f8b0b4585f2c5876179b051d83324119217f1149d87e642c2a0c65043c877e41a0a16d4949dc59144c7623030b4a85f642f4a0c24931dc30843e1217ef0b4a85f642f4a279c961dcaf6c68770c750b46490ee180216c905838221c2f361e5b05cd834ec127637710f204af6e180216c9069e82e6c1a7616bb05a38790413520da10bfa82fd43c7a17e89b6dc7acc2f660c7304d987ecc14e617eb054d82bac788524db8bee82f74493528db85c683324110e3f5b8f2d824ea5eb70a19182d8ed6a4eb7271b06de4ed6e66b62b5b85a8878ba66b7245b16ad8d66c199d2d5b8bde8214c3cca382b04d98322c139617eb0b3c829e411c61f630b41857e41afa16d5047582ccc6dd5245b9acd88b0a70b70b07142dcf7843c81305b9acd8333c41361eb30bd9831cc13661fb3053985fac15360aeb17654d66e148a3123049f8267463372f6b10cdc77741b793e9b860082c1c3e0e179b052d82e6c1a760bdb1fe0879025937083d0fee8926e2e520b530f05829cc3d35209b92ea820027e372ceb10f58a46a6e3717dd06de49c6e1592085304058226c455617289e8dc200410c2096106c04946e4ee21e409c8dc83c45245291b863a827343d0e09870bcd8216c17360d3b0eed858ec2e0e3beb0f3b8a48c3d62080105228333c11860b610530836047e861eb29df5c5b243f3a168d1af58f7ae3c320d1904d44d7ae180208c90664836847c1931eb859985b5243d70a350b1a8abaa5dd709c305c64dbae3f660a9b05a94ebae1a660b529575c7ac43bb6085b04c38fa8a59d7366b1f514d3ae10b6163a9275c5e4c71d7163305a94a3ae2cd609b30bb58c60c53552f6b8b35835ac136608730bb58226c18363d6b96f08f10a5ad70a7b0bbc4d5ae57823cc292b5c59ac1ad609b3043985dac11360c1b1e214d9ae3d0e09870bcd8216c1a761ddb149187ac4188a0a4506d7878bc7f560cce9035c23c419913fab846189d0c2fd609b304b28e0aa57570a490fb4836f247570c010fbc85de42eb20b390f204e6ae3f423caa94d5c5ef412d60d6b0fd9821cc6d57168b060d8eaae14f21f630b41835f245570c3d05a94f2ae18020ac904298784412220be10608879dc199e1e41050c879941736179b04dd85dec3d0e36cb0f178fa8c42fa0b6912158c60c2ed608eb04d987ecc13960a0b054d85ca4122a16d514f1836ba48573f431c15c20042f7a1eb30bb58226c7886081b0fd985a2c2cf20a79042c836045b97163906be4d72e2cd60d6b04d9821cc2ed6089b060d8bb2e63063c429b65c2d44188a0a050b0282c542bb122cb860085b24135a0dad05d685eb4127e083f04ef8d0cc52462e4b0f1782d44188a312305f08304473861e41055882e6c1062179b04d485dec5e052e4b860085be44e161fa10f088244417c20c110f3b8333c3c820a190f3282e6c3f36179b042d87a1c2f0e3e8b0f318ba8c630608590bb5823ac13661fb30bc58282c5d663ea29f45c5b2444c608590b3c85a2c3f66096b1c45820c4166209a90b6e83732711716ad055685774111a16cd054e87d743d79270b8bde8c48c146a0a4506d78333c64160cd51ca18202c141609b30fd98322c11d631831ee9821646b4608789905c3004159216c91e598e70c12ca2ef314698250410b21e4105cd87e6c2f36085b051d87a1c2f0e2a63045885ab442fa0b690ef48e98c526521f38b94825c42c912ef3860082b242d920a630f318ba8c6306087f0fdf8250410b2176b0fb5823ac3ffe1e4104d982ecc3f6617ff05cd85e2c13960c4b0505822ac17fe179b0fc6877fc137617bf0aff8276413fe0bbf0f7f85bfc15fe0cff047f87dfc2efe0b7f06bf825fc3cfe167f1759822c42da208311591826a417720da904df85ca418fe0d95053f85b542d0a1ef906df4bace15920d9110be87fe416d209150b9448ace5c120cc89e59c5b243fa20bf5055682e1c2f3615db051d82c1c11620d5104d482da412ca2d3304a18f4ce18ea1e8c9699c2b244c26085916198a4ce3cee0b610b3c8322c3d1609b304398202c2fe6172904b882a742c912c3386848e98a68670c01069d82cec2e76179b042d8296c3d0e1787062d8eb0c57a71e410fe882fd415593dd3840085ef410320c1906aa8335472862b0104058302c14161fd904d982ecc3f660c8b0625823ac14f20a2113c887a1251a708010b648214c12ca31e313098e70c452616d10b98820c413520da914298360456021eb306d985ecc1b2a09b305d987ecc139617eb062582a6c2daa0b5306d182d8c13f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80105648214c725e0b290f728779417ca176704738355c2eae17f7060f8227c136e332f04718b8d479fa17eb0ff58206c13660bb30fd985dac169616ab0b4582cac16362c6f057287d9419ca0a4f0477821bc7f5e2a6f92b6831642cf20b4104624b1be48de1f9d1037491be3c3e3faf052785844655d206f94578a6ba7f5f08010bde8a95c475e0d810f308b72c14f123af840087d842f6a0cc10b86832f4119929af8bde8babc141a3eaf929c8940a5d5f1e1f0b4e85e4c455e0a4f1957c2914678922af8bde835f43d06098305868798453a928af840087e843c221e1f0b4e82c342e1a0cf51597c5ed41b01332f96f085dac136617eb1c7885d8a4a5f179b18274e4be193a312e9497c58343f69312f9d1782b2410a60a5d0b2e8e8dc2d793a2f99478c0bc645f0ac90b948202c3c1609b3053985fac3d363b469817c20043c0225cf059e8c43c5bc208e31eab85fac134609b304cd8d73e3c261f3292e7cf33c3e862de10bb58bf5c746e09b30b5e820ac2fd6176304168a51a459f3e970bde4f33e5d0624ce9667c7f842bc21e409267c77742d7938cf924182fca519f1ee10b244c33e10221de10f204fd3e2c120c4897a7c35c41189374f86008304417c21e4095a7c7e94729d334f842987aac11360b5304d187f741a59394f840082b242f7a0c990b4c877dc2e1e17290f4a87fc41849324f84b883602449f0d3b04d44f13e3d2a1ff10b124d13e10b61e5b0bfd85bec7f1d304f867d82fec7f1f094506524be3e18020a110bf087902771f0ac904ce835941726091b058d826cc3f66080b04b5836f4177a083d046e85ca26d1f0ac904298bbdc14ba228e9947cc43c7e1d228f98478f03c1ad60873060d8e23e2ec60ba305d74c23e541e380f1e074fc3e10020ac9064087c4419222de11a074cc3e17360c5b0bcd8296c1476173b111a8a43e7bd616c89887c214c2ed608eb04d987ecc2fd60a9b15a34a83e3bee081f1d1b8f03e3bba0c9d06de4d03e7bee08e29207c2e441a61380f9bbb8214a501f1ddd044e823d463ee081d1bfbc59ac4fef09b30bd54efde10b20c59068a4cfde174a16150b6a4f7de2fd63d5704d98268c3fba1eab06964c7de113a219a90fbc26a410b60b3a977bcd3dc2d3a1f4305de8f20c11c532f78b0882b3a45ef0c390fec87e5259ef2e83186b4d3de10a627770f5382a5c3bee170f0f478c35c6eef24370b3549dde6bae3bb711bb4adde15ca337784618793a46ef17bd0429899dc15c616e318bb4e5de4f6e0cc894bbc7e647f2d317796c3825ac3f660b1b064e82e4a4cef2637040f8597c43ae0aab0b55826cc17661e6b1b4b826f250ef34eb04fd4c1de14b60bda903bc225c1a220d9697dbc321c1ab61e7a93dbca16c14753bb78400892dc2c021e010680898dc2f7a08530b7187b8c3ca609530f4982ef46e4e166b0f3585d8c13660bb30bd585aac5c6e22d6925bc5ef410a63fd705d9830ac2d5634d710eb898dc2dc61ee30f298254c3c6e1fb506a68fd1c136617ab0f498dc9c2ec62e37841687f341039263796c38e8de2f7a166b06b5826cc10e6176b060d8f75a486f09b306b58226c10e60c1b15a34ff5e3cd62d8697ebc5ef4155616ab04d982ecc2ed61feb1eebc35f42d4617629aebc238c1836087306b58b61a63af1e371f904875e100217bd0f9a832d41a9926d785648214c13ca15e50b6a48b5e10020d4d056087d3269af0801056485c4419221f4c986bc3274572d20d7863d8216c13f52f5784298202c3c1609b3053985fac3d3632869eabc214c62ae0b531db88f8d41135295784d98266a62af08530bb5823ac13661fb30bf582a6c650d2a578400859e410f21e21162bc7d841b01345786788332248af0c010b64821c418e21f49064b4fe5e2c2a0bf897cbc2a741b79379785598274a4f2f09110b074ee5e11860b4e95cbc36f43fba23c691cbc9a5c40693d97860087ef472820b8d06c682ff42cea1ff50f204fa5e16860d7c974bc216c130d36978fee8921a4d2f0bdb118b8eb1c14b61f3916b54f25e3f7a0d3b0b9d8be9c2f360a5b043d8231c3ef2177905ac8df424e2f1fbd05918300c1409331785a88891a462f1fbd0aed82f6c2f360a5b0ba3829ec5fce0bfc908bc2b7418653e178fae857741379361786de87f74594d3a1795438226c3d3609b30539859ac3c16394310cd4e05e69060dbc940bca19c54ce3ce7064e8b79a5fcf0b590fbc4df9e3fd60c1b05d9821cc18d60d6b066e826f25bcf26e706de87f7475ce2ca712438b78413661eeb1cb38a6c24dcf39671db34eb9e5a8608529573c35a42c7622e7842d82aea79cf0ad51ca18d39e10160a0b0f05826cc3f660a730bf5823ac3d362de115434ed9e2cd60d6b04d9821cc18360caf06c28d61c3ec5396785d1832ba52cf0da305ca85a1242cf26670b644f99e2d920b5104a88999e3fbe0b1f04d44a99e3c7e1f1f05ef82b7c58cf2923101a4d19e2cda1eb09233c2b2449b608529433c337c3dbe091f1fd3ca48c43212fa78600834ec2e76179b052d821ec18b626469ed3c287c3cbe0c5f10c887e7a734f0bbd06de82f74454d21a7840c830641432340104d9859cc12560ae1048648a9e508e08191b8d4b29e10a638470bf54929e72860dbc9c53c5e8c16a60beb1053c2ecc19353f2786a0821425e4f1e4504624dc9e2fd60c1b04d9821cc10160d6b1ca182ef25a4f3f490b354d49e2d920c53053687ac4106a0805060a82be25c4f0ad51ca18af1c3ec53a2786de82ef4644f0bdd14234889e135a0bad065885ac416a20b1f14914a09e136615f29813c2b2410a609e50ef282f9417922ca51d4a4af1e7c6a080a99e3c84541b7923c79a23836f4177a083d14234971e2f7a3943050587ecc11d60d7c9f63c254413512ec78624859242c420d809d63c30042bb60bdb0bcd8296c17360a7b13234931e3f7a348505fe87de4555217469fa3c59ac2fd609bd041685d8a768f085315a3c8a1c2ec5334784298262c1096089b047c82d4c1b460c8494a3c7ed41a993147848885e7a428f) (ReplayFast.packedGroup 6 0x49e18fde8218c2d1a0b8d042187ff413855ee186298309c1a4e3796bb70c83c4521d56e18f0899b863f7a0863062285c6416a2166d101a8576c3bb60bdb0bcd8216c14b60b9b069d87dec3c761f070f638efac2d1a0b8d0bea8210cab8209c2a070c57d4fec3086d0b4657d863f7a0c530be187f0c10460c230bbe82bf44f0d5b6185648306c6fce08730be5835accac216d4beb0c2b2417960a6b04b585b547b7e09bcb2b0c31a413794561860085b2417360d3b0b5d879047e7e09a8b0b0c59bc3de20cc8bf30c28ec3c76179b052d834ec17b61f310b688a05af4c317bd064585fac14f216830fb1549863e2a09a8b130c7ef43fd20c4505a8878442cda20350aed8776c17b6179b042d8296c17360d3b0ba387dec3c761f0705c685a34417e08430bea9570417f947a185648214cc7420a5d0b2e91e042d7953a1842185a32c743080122e09a28415ae0c0f040f8340411020b9f33c087fa410320c190b0c8d00413660c4505a8878442cda20350b398322c2fd615db0eed82f6c2dc208e30bcd8216c14b61679051182e6c1a761f7b0f1d87c1c2f3220bf0bea82412f1430bb304f58788ad143085335109ac8418322e271ca18202c3c1609b30539821ac2cd61e9b2390c337416a60d330b5e5ac86c7026d20a590c31142e320b510b36880d4fa430bcd174b8776ada430ac9042985dac11360b533310933041b7a1e6b06b582dac176608730539831ac18361fcb066e87d8c18d231eab310c5ef46e4e1f630551835f2d4430ac90429827942bca17570bfb82a7c17921e1f063a940842daa0dcb0fe582ecc14e60c6b05b59c08619ba0bbca810c7ef43fd20c4505a8878442cda20350aed8776c17b6179b042d8296c17360d3b0fbd878ec3e0e3beb05c685a342faa0843192a9570616460c03048251706c1826381040087acc2ed652c13d608206c3f66168b05958a95c14f276c18b8682c34194209c106c05eb0611c61f63316087ecc2bd61e22a960cbf7c100162c18bde85a2c14560b2b2a205b30611364cc185648214c16a6271b069985ccc18d22f450fb152306c70270c186de97604490d60c1840085ef43e6a08b50f06834ac16560bb30fd9827ac103620deada0c20042f7a1f1d0fce8230ce2821f35045a8207c2cbe0b9f0f06824ac165609b30fd98202c12d6394322c05c506159208532b20829742cba16df0b5e9390651d61f613cc05590610027781040c83064d082438104d987acc2ed66c411861836043ec239b0b620c2cac76a21fb3175f551061afa168305418af7c10ea1e0cb420c214c3c3e3b2117138202c3c1609b305398246c3d3624eabbc0d6e043c3e6781a2c091e063cd624df06b556e06cb0253810fb08a3ac8b015381bcc091602c70309b321c0c7bac2fd620deaec0c214c1a661e330fb188e0c2f256581966f89b5a8b03718106de5e6061002166b1475826ccb901718185ee9d202a3030c010fde8576c3bb6179b042d82e6c12f617470fbd8790415f20bfd046882b64164624c2a940c7ef418a615e30ef187bb2b9031e611d5e5b20619ba09b304355d206594e24870471826cc3dd61e22ac40cf5943c816881863682d441561708191c3824aaa10309b30f598f46a8103086d05c65fc06100217bd042996c0411321e8f0b3c82d4c5b7e0c8aad80c5ef410a67501053c8322c3d1609b304398226c2e362b7f05a95d40610020ac90bde8214c2d061f053200859e419160a8b04d982ecc10161f0b04c587cac3d561deb044d87e2c13d617a305a99b0047e421e950574823a41a720ca1127f5b006159208dd0434896fc3c456401840082b242f7a08531fbf82b8c2dc621ff1cff897fc2e5208dd116f826cc3d660d81042c8788c13d60bb3068d8364a4bff20ff04054e7fe3d2a0d39107f87c2a43ff0801056483284164228ff057488b7c13661f2b0f55877ac2f4624ff8f16859342f1928ff917b85b2c41ff09b3116f4fdfe2f7a3d4304294ddfe3f6608ea93bfc2924719e0dbc95bfc2b8c2dc60d9291bfc59b43c222d7f866487ac44aff30770f1d4e5fe10020ac906d882ec410920896973fc3004718216b10aed82f6c2f360a5b069d878ec68ff08c91a7a87c243c81287f8f0887b5a60ff08010bde85fac103609b30fd985dac2d160d7d044c859e27b7f0c69066e4b6fe1366089a9adfc7844173d25bf8b3c877e42d160cf90fd985c145d7f081b0fb14dafe3d2a1624935fc30042d920cc9046485bc419e2170904448ca02497f0cc9046485bc419e2251a905fc31d477d53f3f8684830c42fd1373f8400858743c4a0ca104fa4ccfe2d9215db05ed85e6c14b60d3b0f1d881ac1351313f8fb1830b416193e3f8f3887bc4158a1f6e931fc20041a62240f0498825341b021ed10bd185d8a487f1fd906c04e0fe2f4616d50fec8cb7a407f163d0bf44ff7e13661eb297efc798458ad37df95af85c324fbf08010ba08596257bf0801053c85d0410f13ddf8400836043cb22d5e92efc33941b261f6f048d82c6c13661fb3040582f2c7e422adf8f0a85b5265bf3bf706c048b7e12360d929e6fca314790d2cdf86e585f2c49bf0bb30439827ac183620df8f118238a7ebf099d1c0b82e4a6ebf092b0b358783456bf1e4d05de4cd7e3e420d8091afc5a243c813d5f8bd0879025abf288304004d57e6d1e1fe9040c830641432161906aa87d5419aa259f047185fac1366080b1a2f8345c63ad345f84008817c19020a810f0b8f7ba40bf279f054b877dc2e1e394293cfc20045b3e08d7040f834041102340096cfcefbc153e3dee92cfc867c3bee081f0b4f8ccba433f08010bde8e47c13020899054c87a9c152e170f0f47824047286080b04d982dcc2f16082b0555859ac2fd60bf90bb182144134628470fa682334105a292f0b5e4e47e1002241f05738235c2cbe175f068082204680209b3055585fac43ae176304d18a11a483f301f0f0b8345c7bdd301f9df7878dc7e42080b04d985fac711d3bef9ef7828dc2e7e322e91f7c26cc10153def94f782c5c126e1e9f065f8c8ba53df)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d830b6a5d32610a6166b04b5835ac13661fb3043985dac16360c1b16f085e4c2c661f62afa4c59b45d756f4985838321c2f360d5b05cd85d1c3cf64d48ada4c7b84790d6b4984d987ecc12d670c0a9a4c59b418ea0b5105c68c08472360b06a6a4c30043f7a0a451b81915262ef21739059c8e91ad293089b054d826cc3f660d4b0f258bc9afc93085305a98226c153609b30fd9823ac63067a611fbf569263cb61dfab524c248c422d4a498b64834ec2d7617e904d45092610a63aeb06de5712618d231eb124353126649e1648ba24c225c3cca397eb224c2004149216490690948c2d09317dd17cb521263c2270499e23822daa0931fad049858126159208bd1a435fe264c7e0cdcafc4c7d0c141d6f898b2495e2414917789866e87af2af1308011391820241b0209711d905ae2610a622cf04759c2243f660a9b3ab85f6262c2209b6aec4c597c2dbe37611f4188b3aab1332f704bb5962616ee16110b9b5e626619e0c00acc4c21cc3d15698985248f21c3ed21728a8c4c5c4c2c1241898bc9829243e360a730ff953a26153a16093b1855a26599e0c00b344c30042d9208c9066482bc411e2251ab944c30042d921fbd0b5a87ad413ce16d70bcf8217c129e098d0522859b460420b0706a88e932e113176b0475826cc3f66166b05058929ade1317bd05818f61aee13081d050e8228413e94709afb0820faf6130801056485ef4e1e20d4324048206418320a190b0c87d54c412172904058302c141609b305d987ecc16e6178b04f987eac11d65a0906be822d4156a0881123383074bf621713048456826100217bd044c82a6412022a58b104c2004159208530b4087a0417621fb116f087dac17661fab39789cec41439480984299e7c49ae150098b9a87b9c15ae0c0f050f8797c3ebe0b9f0f278317c3f3e0ae50fce831d4b8620b070b8385e6c10b60d3b04238791c521e0d6d0576997c62de20cf1121d5e7c610a6166b04d985eacfde2757104299cec4bf617ef1bd7894ec419ed6ef18bf182e4a9de3178b0fc5826cc17661e6b32585ebc610a62f6b26b85abc6103a4af18f098921ae5e37571042954bc6122a17910efc50bc610020ac90bde85a043d020db105d8835f4189278f1941385daab1e3091105cf5a3c6788e1e1106a75c3c610a65b712bd882d4c17ba1e1306de879ac12d60bb30fd98786c16362050adb8c2004159208530b4087a0417621fb117b59c9c419aa4d7186de9d5c617ba0b52aab8c5b2416920b092f3885e6c17360d3b11d5826a418f617151173835a2bce316c9065d821ec4d06228111d5599c61476093b0bcd8796c1736167b11d55c9c610a60b533138c2f743c2617932e38c2874d8e327f7048d531c62f7a089b064d82a6c13660bb30fd985fac3f5608eb0fb1835f480e30c83054185872bf6308010bde822d4156a081cabd8c214c19aa3943040596ec61366091b0bc99cec63c260b52a9d8c214c2cd609b3044d8266c16a60bdd0f098368c172a1f32a2d8cf25c4d2e292318c05a6c63f3a08b6a4d8c7e742d4d71b1a758946c62fd60c1b1b93826cc10e608dd311853ac610a61f63281882a8c8d630b53044d96ac6153609b30fd98586c123608eb1c2850ac61b0278b10b94572c62fd60c1b04d9821cc1ad664b186de82f74490d78b18400878242dd217210f0e5c2c696620dbd0b35825ac1ad609b30fd9821cc2ed60b2b060d8dd443ec57b31b518834c2b6630a83064182072966317bd05ee9c204594e0b0d0fb182a0ca0616d3185a885c6446fd75318bde9c304136617eb048d87d8c2f260c8328185c4c63c360b1b3098c306c48a141318bf685e4afc630853044d8a78c668d4e3184ac82712ec630a4913bf857cc17ba2386bd18c2bb418ea1dd6b518c2b2410d2094d066e548c611820d80b118c35ac4eb542318fac85ce417f95c31863a90202d8631fb33eb0530c61ac23186ba18c5ef410a608e30fb1940c415460a8305a98b6fc6ebd50318bde8214c1afa3f7f0bb5834cc678d4fd1857c82012efa31fbd06888915c1476163b049d85e6c10b61e5b0ba38791c2cf608870f7687de42ef2098d0f018790c17f945d18f5c90042f3a309650b3282e5c2cae0d1104ac8915c50ee09c4bf68c2fd43fa226c0b768c30043f7a1e9906cc8265c2fee0c0f04878223c2d1e0cfd0b8c91344198631830b07823ac3f3a1fb320488282c728544d18bde8214cdea2394317138282c3c161fb30539823ac3d362442b7a8d42442f9a6b510f8e87e742c1e4e411cd356d4611ba2466b5a8d85442c1e4891040085ef42fd6081b04d987ecc3d66176b0b4582caca5820a7906be858e41b060d810bda8c502c2a30a0d224883644159217bd06228784414da09512ac89a14411c617eb0ff5826cc1766080b04c58212c3e56176b0b55823e43f1a1f4d046e85ca4e5220d7cb428c5ef4e322089b064d82a6c2d3609b305d987ecc10e60c8b041582aac2fd60c4b047582e2c19561f6306be823e43f1a168305519ca4457be28471bc3556462d92177b0fbd85e6c10b60d3b0eed9c042e323085306298288c180a0b530bea82254146609d306138589c2f360d5b0aed828ec11762740b948c5b2416d209a9069d85e6c2bb616b10b6882bdc3d460d950b425124610c60c450f08829b4f22148918fb18ed0c15ed509185878ba0cc021409184318250c1986174318c18583c2ed608eb04d987ecc13960aab0b358282c11561719062287844c02217cd053687e34d8220bb53f089e4463d621ddb042d87dec1b8e08051261822543e457e11856485b241b2209510ba682d34144608dd1fbf85ca416d2179504d485b541a760a150bcd85dec18096c118b6482e3460420b070f83825442f360a5b069d82f6ce02309a92808c20c42d616011986b82c3a80230a4d2da08230c193a47a0a7f0c332411920cf113b859f8614aa09d2a3f0c7c54f7c30cf12cf056f8610a60b530f118226c13661eeab1f0c238c2fd60c1b04d9821cc2f962ca704ca85b54b6c21e15138d567862dba0d68b4f0c84543d55) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7229069d82cec2e761f3b0b46836342f36085b052d8796c3cea0975056385e1c18b6168704e18790415fa17830fe88213415595ef9a5bc9ebe42d1a1f0739148296c12a23ff8bd7cc30042d921fbd0431879d412ea5f7904d4825443d6215db05ed85e6c14b60b9b054382e1c3e0e1e4106c687f4413861783055682bf410995f798600834ec2e76179b052d8576c18b616b12dbcc7f443c816b79868182ff296f316c9056387b1c2f360a5b069d82f6c135209510f585d5e63da67ec8aabcc59e414f20c591d365e5e6133a0876acbcc2dd4104169798fc491744dda1717986228254410096179864585a2cfcf309b30fd985dac1136081b1e21559e63f7a0c530ba38309c17fa0c9304e9529e62ef61f7b0bcd8216c1a761ddb30e4571e618ea56e0b63cc2b24b8920852ba3cc20042f7a7079044c832643bee170f3edc831e2e0f37fb937dc825949f714079866891f82ff73376104b28a3aadf7309652cdc53ee62f7a26d704e582f2c2f9609b30fd9821cc2ed636aab9dcc5a8c3ec553b99233836f2c773163b042d8791afb730c8b0b45826cc3f66089b04b58206c8b7342490fb15e6e6b9621f62acdcc214c51d60bbd06de9b304fc9241b984d9834cc54215eb98bde8214c2cfa1e7d067182b8c2dc609e30f298254c2e2e1e37069b8363c133e08df055f87afc10fa0a53206c87ae4be7270b904b28364c193a47d8b85cc2b243d920c9d04b2928e41b255f398fd083274ae7209652b6c55ce612ca7b39346c825daf67375d931ec82b241b26091b068d82c6c13660bb30fd987acc10160b4b04b594b042e520bbd0aef87d7418d208dd0b8c830fc7c7e0c750b36833242c76093b042d8796c3c8e088704e3927842bd94a39840082b2412360d1b058d85c6c13660bb30fd9821cc3d661deb056582f2c12d6081b0f45836f43ec61679053c82ba4107a383eb7ecc5a2c165677d98b3c829e4ed820800a3ecc2b2412360b1b04d987ecc10165cd90b9458f661b26091b04d987acca5821f9d0aef5d76610020ce50fb28977c1b261f6f0ff785954123636b904d9826e42e821eb30ba5836042c421e24ab6cd32641b2566d9840082fcc2d165ad98b24829242cf20a790b608cd7ac5b30ac90af9859ac57555cd9856482f2c12d6081b05de87d8c11c60c693f8085b52d1b3209b0f59826cc12360992b06cc57742fd140d9856794ba412ee0ae52ac483274c5325b9934ac824d4521e0d3b0b9d8f25c2f360a5b0497821ec18b608c70fbc85de42f3249590fb785854b2b316651b5c5a566a2b20992a4acc30046aca1fbca8acc2004159216c9048d8346c1636171b04d982ecc3f6608730f598202c1856096b040d85cac177a0dbd0fb185774194617dd0b94836a411ba0c3f210c9be643f3a15df0f068c7dc3eea16f5069f82914ec316f998522980a4b83215df069f91e66185a1e0cbdccc29b46ad55b998b8c9b26413260ac9048d8346c1636171b04d982ecc3f660873040585d2c3bd61f8b0615827ac12d6081b0b958fc84177a0dbd0fb18238c1b5208dd0434831a42bba0c3f0f1182914cbd215df0fce980a2c5336c99324c50a6642fa7c9990c8831b4fa416c9984c99326616361fb304b58dc6ac9330801056485b241326091b068d82c6c2e3609b305d987ecc10e61eb3040585d2c3bd61f8b0615827ac12d6081b0b958fc84177a0dbd0fb18238c1b5208dd0434831a42bba0ca30f11830fcdbd27fe90aef829142e3242190f0687dd4185a0921069f9d8661b0221910636825042bb6179b069d82e1c8ac209a905f487ab2843308010fa0821d2b83316c910c8831b42bb60bdb1c6085e6c14b60d3b05c3878ec135208c91af5827a43d597fe9860085b2477a21f9d0ba38231c198e179b052d8356c1476173b04ad8a43cc7d309a90464833241a123e0cb6f4c29142e3265e927948577acbd308010b6482c342e1a313f043a834fc2f46094104e08864417da1df90aed82c142e0a179b0692834ec8ac220c50ff752ba668fe0c00b974d30c4100152e986b2963a2c5d31fbd2854933a46e0642310bbc533a610f60a7b0bcd8296c1a760bdb1fd3563a6fcd250e8b474c34c4c8925048b874c248413e950e9840082b24133a0d931faf8246c16361f1b04d987ecc14e61eb304058262c10961deb05e58206c3fe63f210fb18238c15d2083d0fb4833a42f4616d505248312416820d810f108221413f208f8bf34c2914bb5215df054e82444b8d216351491834ec2e76179b052d821ec18b608c71de893f24bd515c69856487e4c7ebe091b068d82c6c3bba09b305d987ecc1a7e1deb05a582f2c12d6081b053682ef43ec61fa90634823742f460ac50b6a830fc2d2a1f6f285499ca43fde0b652554576a63d3a45a90fc9536a610020a490b8682284565d45a984008246c16361f1b04d987ecc14e61eb304b587fcc79bd5ea98bbc93524125e0baf05ec87fbc122a16090f1285a54e1514aa998c0916c42bb60bdb05d7824bc2f360a5b048a82e6c14f64d490bbc87fbc17b216090b4a8e852e15332150b6a542a62e8e08c72054c5e6c14b615db0b9d8fe9a9e53166d33945dca615ba15ecab94c58cc2f25672986008291412223bd10ba38231c198e179b052d8356c2bb6173b04ad8a48cea531eb11fe09e8a2ca5315db1ce185e6c150e0c4cb494c3004188a1eb10b58859442fa21e40bf14c59b42d1a0b070f8385e6c14b60d3b05ed8b19af4531e510f20568a616a22035041a82012e4534bc90b64548a6100217bd044c85a6412021f0105bb823942dee0d710f0a8231416960bb30f39877cc3cd65b48b014d7d2418ea166d1f4d8794460414fc9860087ef46e06177923e4c2d641ab23964ade4c230c10f16bc98f2888d7a97930b070f8385e6c14b60d3b05ed826a452465010a6e4d7d242cda0b070f8385e6c14b60d3b05ed8a48c3d621e511f4d5872652466880a0e4c26ccf4c17ec9846987ef413fa15fd048b858dc8e1166c9860085b2410e216713d185ab26159208533a64836f4177a75310b99831a45bc2) (ReplayFast.packedGroup 6 0x8d9231ac5ae416f17a35983b88642b46b0d711fa75a8d671060ac8a51ac5ef42cbe2d271bb0588d61266081ca11ac26cc11367570ae1ac5ef410a60d7d047587ecc15366ac905a95e0d63e860b9eac1ac2ddc12225f88a41ac7a74d71170358564823747efe0c3d0b945ff56159208530594827942bca1de505f285d9c11ce0d570efb8207c2d3e0bc90614821bc2cca75553cea87d0c11861e1f0527824449a4979d592d898d5480aa09b723aa85c64bdaa1e1f0f0894352bdab17bd0b4e95354a5826fd90fd98206c3ec64cd504d985dac1afa0c83054185e4c161a171b043985caa99ab0c8b04959df62a9ab17bd0f59831cc13660a730bf58246c15d632a4a86ac2cbc2f7a3a5d06be85dac136617eb0fb182e8ca6aa171ea3aac36b42f5a171f0f0f878442e3253558fce9ee62c6ab0a4f2692935542f5a09110f0f53556c24a7d88baaac7ef4128644553eca82f64188625b133f298494136e4255052782cbca4aa3bd10ba38231c198e179b052d8356c1476173b04ad8a43ca0895255b1c287fa4f5294255843187ae42e323f7506e182b1c2f360bbb15da511562f5a48a50f0f8293c2f0a405504db87844f7294055850c826744dae09cb05e59de5613661fb30f5991e56413666d8bdcac5c64442215db05ed85e6c14b60b9b069d9cc52fb2b17bd38f287b543baa0c55042a82cbc1b0a67e53092826dcb52a1e1f0b4e9ea54f12a3a5d06be8851415d61fd905398fb4418e652c0bd4ad4a94149d5a95850699254149e3bd10ba38231c198e179b052d8356c1476173b04ad94112c92b78950fc49c252f12b1619136b91214a10209cab84ad8254193a6a14b04ad74542f361edb069d833ec17f61fc704a294c542d4a1f093b0a82f6c14b673158f1d94112a62b1fbd0fc18940c2f3a0a92ae8ac7ef42bb60a3b2822888d41676173b042d8296c13b617fb041382bec128a761506108aaf42d4a1f8305495d85618021e4111d287cc43d620a6d05185a8562d920c5305cd8316c2cb6330f0bcd8296c3cb6177b0b2385cec1af60a270523826a415f209d306b693f94b2b20be30fce833c43dba16eca7f2c5e643f32717904e759f963f4253e520d28293c890a0a190f08826daa7cb612504db9f624ebc97de584d987ecc2ed60b2b1cd85d7963f7a08632b4482e6c2f360ac706e182df4178571e58fde8218caf4a0a4f0bc294b943f424485050c826dc3c225689243282e6c16fa179b05638370aa5cb1fbd3cb282834a1ca26d722428272c13661eb3104d826dc2e3267650fce87e0c4cfa33fca872c7ef43fd20a190b0c826dcceca1f8326b287c744a056765982785e6c14765d65282282cec2e76085b052d85fec15f63f8eaeb2c7e6c689e165aa6b2c5ef414261793048d890d416357965860085b243f7a08630f0f98494136e5fa50ff49219416fa0c0304018370c158e16c704e385e6c10b61e5b05cd834ec19f60bfb0bad824ec128a3555045282c243e12094904d48790414a20820a432c7ef410c60bc3192a82b1c3f06252eafd2c9b5c890a09cb1fef94b02af4b1eb929d2896c4fe4a5ea50ff48a43cec8a09b6a9d2c7e84834a1e1f0b4e9f624143279890fcd8596c10b61e5b0bfd85bec128a0ca504528284c2fe24188a0d2cef447e0a2f8eaf52c96c4fe4a52a51de885d1c198e179b06ad828ec12b650453d22826daa54b1e1f19e285a742c3226d704e58372c179617cb3252c26cc17661fb3043985dace26148a584d682eb42f5a0d1f33948787afe4b1fbd0431834ec1676173b0bcd8216c14b6087b056385fec15f608c706bc8251477a20c03065287e0c3d854d25a7c2985143c3e17ad3fe282f6416720b2f06c290494a24b09b73092c2864ec89412594878cf142c32762531c2821baec4b0c010b64999c4830a087b063d85e6c10b60b9b055d827ec3c826d8504d9859ac2d3a1f433b2282ef4136e1f5d257482bc41692557105849fb1412d209a8bfe2c5de410f60c7b0b3d85e6c10b61e5b05cd82fec184e0abb04fd824ec524633c50b0c87e14b18a16c90fa19d914136e4ae93162987142e2a09a90584822942d8a0b48b0e2dfb143de20b48bf62c30042d920949058487c2413521e410bac87f1416da0d6906c885d443ea22c34b162c5b2418a61ed5062a8215413a609a9047882d242e4a1fe305e25631610de5d4504db92ba43e3a16650fa189b5c13960dcb0be587f2c13660bb30439829cc3d660c6b06798306c16d672e904719ecc417795d458f4e8238414ca26d704e582f2c2f9609b30fd9821cc3d660bf306799a3a2c28b5a4504db8286452464a4512d89d916f48a564586b28b7845b0626d6bd22c35945b495a4594879b114948b0dad05d687eb42e3e0d1f267497116a70a1778b622c96c4b08a0b9b0bcd821ec2ef241853fc256116c08a167b0f2d824eca08b1f9d2574581162ef223ab3fc2c21bcab0a161929c253e1618021fbd069d85cec2f360a5b043d8316c118e45490fbc54e1617b23026b1c2db614136609cb0b3289b5adb0b17bd0bb58ff14441155858bde859944dae09cb0be5826cc10e6176b060d8b7844c1141858fde87de42ef223ab0fac85ce4410956858bb58fb44136616f5049582c32d50b0ac90bd483452e50b0d650bc954a161aca1f92b142d6cc42f794285ae5887d8c4ad60dbd042982f748d61548597b59d4c2c90b6989056451216193a7478bc42c796c148d58859ef0832ead10b3b6304295221618021fbd0b5a87ad4be0a17cebf82c57c44d055f05a5828217ade0b0c6d20028864471820bdb199f8296c3f5e1e3b257452c16188a1e113f1454c1613461f62b182c2b641041430586008ca042d915d05860087ef4eff20bf50efa92814163229233914834ec2e761f3b0bcd8296c3cb615db0bbd8316c16f61e410b28825d4171a2b7b0bbe8300c6a4d4a05860085b2410c64b792002826a412a21eb10aed8776c2f36085b05cd85d6c3c82097504f89b04410420ad904e1500161a765f790bcd859442bb61eb0bbfcc30043f7a08632f7c82c645246))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x377f18c15c4769b920be7061f87e7c3c1e0b4f068f8575c2fbe1785220e98874135a0dad200e9b8b4163272292f5658876b83a08c33e0ec2594c0395c1d8ff482864728608773dcc8d39c17bd441d86d2858d4803a501d1ca18ee5c4285501d9dcb98076193a5484a00ec3004135a0dad371693fb6bd5a7ed1058387c1ce452179b052d957d2d7db17b30475978b2e7db0c010b648314c136208710638859c4114e1e970bab82b5c106e0d3705cb8775c2f0a0c752fa482c1c2e0e08870bcd8216c3cb60c270f23824eccd921eed056e82f8c13a60a332276836942c6a1749064b953b499db08c304ce87e4aa9db08533276ce11c123544ed84008915c14321e650461826743f26091b0b8d87c6c13660873053987acc3d161ff3104d96b62f6db1eb905229b5b4d2da0c010fde87a641332090f271682de2dadb0c010b6482a442d2217e70b3697d2455820cb0b4b6c30042d92512d3ed68290410e2167104208775c18ea5f49058385c1c110e0c870bcd8216c3cb60d5b05dd85d1c3c8e17c7049d879eccd921eed056e82f8cd0da245704ce9feb2d0db1fbd0bb28239418260b7d0f01918d2ff5b1fbd0fbc85de448ae1e0305ec8359417fa1739062b8255c2e2616950b0493f3473920924bed6c3004e15a0be7061f87e7c3c1e085f068f8575c2fbe4aad05ef829b4bd5a0b070f83977d4e4515ead860087ef4171a0d8d04ba879d43bea0bf5184256ab615ca17193dcc52ab61b5a62ad06c282abac55b34e71ca183274e95a0ba30557532b61aca5484ba56de2b4a95b1f633256c306c59063616bc56cb7841a8670890fee8fdfae15b166d26e497d24a69217350b738335c101e0c1f04af8237c2f9e0b070f8382e142f360a5b069d82f6c524616b13944820c414be08af06d682e8c3bba0c9d17b59c224781e2de11713544b63f7a1dfd059b93724147d5e2d98c1910b2dc5b4dc905ef538b65f6e5f48bb16c2674ac5b0d433316c36f417ba3f7ebd16c5ef42cd609b30bb59f8c411060d7cb116c314c2da67578be16c5b2418a617e5040a8373c9c620c6eb216c7f446909442d904d91212f05b502d066e836f418d60bb30f35540b6d902271ab016dd5e418a5402d851083742ff9b0bfd04e987e8cbdc14fcd86b282e4aef9b085304058782c13660a730bf587a6cdb994bcd8429859ac1ad609b304398226c18366dcdae6682d4a9b9b788506b65d73618020b9b066d8f57a8b9b080104c0824043e0248cd3b6698b32a39b0da50bb28239413ee16f715a7878545e9d76cd842982d4c1aca16310fa18283c3dc2538d06d1833daa59b0b95064258b3610a60b53067b973361b0a0da30fb1533362ef61f7b0bcd8216c17361747063d9e6249f9148cd84298250c16a60d652066c784c2f257f4d8f7585fac53616f4d842987acc2f6609b30fd9859ac15364d70ada6c2ef4b6a20dbca5a6c20042f7a1f35045a87832869b0d65395a9c7d4cfea710d32a682e7ca819654daca687c64181e4e0caca6d053412861f6306c2833dc3e5e4e0ca0a6c20042f7a738d0b9a87cd4116a0cb50f7382b5c143e1e5f05af87d7cd71a1e4f052282444ba1a0c5f2e06859ac3cd6096b04d982ecc3f66080b0b5582fcc2c920a493fc693a2415dd7f8d856485d94101217290fd4835c417520a6f05a698ba43f3d6b8d8bc28230c3ec5738dae0694e361002166b0f35825ac13660bb30fd98202c3e561eab061585aac3c360bf30b24829249c1a0da70f4b82fdc101e1f0f05478263c1202650d052282444b11a0d0f0fc682b249d12080904fb85ca42eca0d710fd482ea43f6a16f705a6955d43c1d588d856493a2410121ddd04fb85ca42eca4f8506b88a48c2dee4185053d8296c17b6630d0bc68783c1a5a166d0b6885ac2c61b23c70bf18784c771d5d0d8eee88fecd3c2162cba86c2e542da9550d8af98f21aca1b08010bde8226419320b770bc287ee2e21b0c8b0b4587a2c13661fb304398202ca7694e0dbb188202414125c0d040082b242cd6096b04d987ecc3d66080b05f9887cc1b015c0db258826cc2be63c8729dc55036141e400d3b18510361afa161305a956036198e50a906ad8256cf311500db4fa9efd4e111400d8bde93fd4e1126ff59f58967d29feb0bdd0bf68eb9cb3e967f5848d88fbc87697bf58bc29a7d451d6176b0475826cc3f6615f3050599212bbeb0b190bcd8296cfda255f585cd82f6c3c820a510f58567d65bc21792b4fac5e1463064484b8fac2004f1ea080b0505826cc3f6615f30415824ac2cd662d90bd98592414925e7505de836f499ea6b890b8682c343d8208a106c0533d6100209013fba82434644e0874bc7ac2004b76a5e7538ba82404c6ea6a352fba9fdd617da7630afbac214c121a67753242908d42cd567758ef982fcc17661fb30615825ac177a08dd043a58dd61b7a277f0b35826cc1136099b0fa1995d2aaeb0a453174595d6161a1f6304aa8214c3fda1f3305a95c5d6acea6b8906de85c34f8ea0b0caf3ac20042f7a1f35045a82432aceb6b890b8682c343ec60d6305c29f1d4177a64850f269e2843be57c758400859ac3cd6096b04d982ecc3f661eb3061582fcc2c924da90f60821d2a0eb085305869bed41a660c2d3bda5bed64efe1fed0bc95ded62f461deb04d9857cc2cd66484addac2cac2e561fb3043994ed612d617f32a5a50ed616361f1b0fd9829cc12d61ff32a5a556d618ea5534b2dac5cec792e0a5b04638ef42d36b52c1355a526d6cce2418527c2821ec7bc26688bf5ac591418495eb5b44082d4410620af921828bc0c3e2a7179059185762d56b17ad066191212e56b17eb040d8306c13661fb304398202c17e60d6b2a5ad92141b7964b5866194b04dfb178b58fde831d43f3a1ef10664828ec2c76093b0bcd8216c3cb60b9b0ba3827ec110e09c71ecb85a3493c20843192a8300c3f89633585a085dc2866b4f290472974d62ef249590fbc534d6173640a9062d554d618021fbd0b1a85d94432215db05ed85e6c14b60b9b05dd87c1c3d1a0bf50efa8790417fa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b232391c59b4b6457b23b5be8775ab6470c752fa487bb477a249e0a991c5b2418a6682306ae82d743dbe171935be87f7c9c460c75389e87bc416de0c9d3c2e5c48e2d9a17fd04515848e188a203505a88776c5d2e1ecca711c369415ca0ce50fb28233c16de0bef31f08288ca7fa0c752590858ba84470c013f688e16c1b196c2386008e5c477a216b1066387f44b10178239f108af0470b568238ef697f0cc04570238f8482c2486096023864e972c44e860caeafe1c30042d921fbd2e6185ad43d6a09b50b0f85e04b80617190b4682c1c2e0e1f07044385e6c10b60a5b0f2d834ec170e16db05ed824ec135252030b648232419922b410584827a43bd20a45062285bbc11620cad04a7822bc15a20a5f0bd289d0c2d2a0a4d0eee96d82b9871719250198c0c149a622d29019690cf48648c33e0187c7a91870c010b6487ef418ea469d2fa485a34ffd20843192a895ac180617fd33219050c1476163b0f1d85e6c10b60a5b05cd834ec2d760a8704c382f6c3c8209a91fe0831343d420da10aea85b347c2e17e8a0a1c3004119235eb06d087e6c181a085b04835990e3ca216f11dc05e90ef8060b3ead21c314cbf060ad322215c90e18020c75234e85a3417ea35eb0f20858ec2de2085b0f2387bb288870c9d2e4e972c44ad616cf0fb1836f4148a0ca30aee97062bf075783064e972c44e86172eabc1d3c0cad3a21430fde831d48d3a5c310b46877d417ea32553c8187ff41a6a15d50fea9160c3ca27702a2c1c3004159216c9062987904860a0b9b0fcd8316c2cb60b69041885e6c10b60a5b0f2d85ca42bb60a3b0b238789c104e0b2705138291c122a08b1046483324d4920d6d06c8877a416121e7104e9833b42d261f5d0559829a419460d0b1b9487d8a9e074f2925be5dc0e3f7a469d0b78970c42d1a0cc93ff4877d457020c03192a58c0ed6fa0c9d2e5889d0c155d6d03860082e6c170e2bd2aa81c5bc412ea49e10f765e40e18021fbd120c8e3043c8216f104ba833242d1a0a3b0b1d877d42f36085b05fe8211c3c8e1ffd06b687bb29407166d05369880aa4070da5300e5880ed6fa0bdf3e01d6a74781d5c038b36829b410be2cf7052f5500e3ca265290f585100e160e1f070bcd8296c17360d3b05ed94df2c007166d0b3a87944bffb429d0f585bff62d920b07044385e6c3cb60d3b049d8ba1c13516bfd84008360451b216e0a9fec5ef4d5fa0a391fbf835f4c3fa09953618823aaabfb080104a085bc43ca20b7506c0820842f322d5ea8fed1bf4db3961fd8bde8214c1afa3f7f20dc85daa9dfb085b0b635dbf63f7a0c030401820828dfb1fa122429a3c2b5fb165131825abf6c2f21f99043c5cbf618020a6d27f658bf614da5eaca17ec7f4411617cfd9b81821ec14f6167b0bcd8296c3cb60d3b05ed824ec4e8168fd869d85cec792e179b052d826ec10f60b07062d8231c3ef2177904c6925643cea09750eec5adf6193a71b0a5bec2914b559737d854e932b2a6fb16c90f589a4a47d8d7d7d8ba3879ec18021fbd0bbc91f243ef1657da3c0835949181797d8b648314c3daa1f15044a826a413a6163d05595f9f64afe0b48af3ec7e743bbd6e7d860087db416ea7c5d05a4599f6180216c92ede95af415221e9104c885f9c18ce585d3a3e87e84890a4c7d8b0887e9ae8fb5bbd042295214f0ba086504b382d9c162a1ef104ac820143ef608fb042d8296c2c760c7b0afd87d241af21f2504e256ef63f4e715d0ef3831d42e320c450b36934f2fb7b17191a80576f6180216c90438831c414e21f972c2e9baf43e92163b042d827ec837a5c9d05cb506f6f0ba1657058a938c2dd7b1fa1224285844172d56bda25e9dcf42c5e1fdf2c2e98af43f4244850b088233ac57b1719062282d44f0ba48dd05b7878fc3de20c6d16bf512f6be7a585d245e972742c9d48bd8b8c9e17418de1ef106648a1dcf8595f3d8fd0912142c22164ebb9ec30043f7a5e3d0b5a826d410be17cf309e821142c22171905a8934f418da5c5d052f534f63d621ddb042d8261c139a1ecd051187d746e4e08e2b89ec3324c7720aecb09ec253ce2ba48850bcf578f618021fbd39ee87a6413320d9905c78243c11ee5bdd2c2e85b242e320c4505a89bf741af2087b063d829ec2cf6179b042d8296c3cb60d3b0fbd82f6c1276331704028232413d25260b7eec5ddce2ba45d10b078319446fe1ef10f7b56f763f4244850b0885ddae7bb785d2eee87e84890a6c9d347857776faba0ae5052285c64a3ba082f0f6787bc4199248dd0f1d9e8d4185d51dd860097374107e1e6f0f7882c5412b20cc92a42821941476163b04f785e6c10b6304105cd825ec3ef60af91c125737616a270dd0f789521410ca1faf246e825bc18da515d378252376c95a3a16b86ec30042d920cc9051d858ec3c76179b042d8296c17360d3b0bad82aec17b640790f98826a42fa21e4106ac965e2fabb5c9d2c2e85e3c169e615d22ae96a7463ed455d8b8c8311416a2569d3f3098582e2bb6f4d34da5457610622e7eb0aec30042d92178f05a785d3c18da171906228c604800a38c10eed82f6c10b60a5b055d878ec80f263e8be2ec34243c815c5d842996a74c95a0dbd047187d8c1a665be0bc2ec5994a909585d86d295212d0bb08f3067982bcc1366087305398226c1ad60a1b22dc53e762ee61f7304d982ecc2cd617eb064d916e2d73b08010f18834c414420bd0b1cec5fac183609b30439988c2db3b1fa122429c122eb3b0d330fb1556762f7a1f6315439a21480e217a2b4cec5ef448860852b8cec30042d921eb11c608576c3c82179b0fb88893aed3b68850fb155a76f83a5c790bc751a76110e3f5b264e56a762cd60d6b04d9821cc11360c1b154350a7617b632c10b465727612ca5484b64ec2274e1614c9db2f883322e93b0c010fde9b5b4a25a73ed388e85cd42d6a1eb50b738335c101e0c1f04af8237c129e085f04c685e142cda0b070f8385e6c14b60d3b05ed8a48c3d620d5139148297c1b5a08af1ae582e8c781e394317138282c923b) (ReplayFast.packedGroup 6 0x6c0b8bde8f21411dd740b9f5885ef2a81765b514915902e2ed60aeb04d9829cc18e64cd4a405c20042e820d410efc5802e2f7a0b1b0b8d87ecc10e6081b0f458eaaaafe71eb93ec482b94148a33c535f9c7e74747a23992e2254fce9e522396b1f9c33c42dba713cbef9c364414d15df3aa7987e24fae665f3143f947f2cbe76b7d040082b241362169705ab8335c3fae0a37049b85c043f921ed70b8c9f3cc2f2e58f30622829b4800a601d06d28259471820d971cb89018af9e735410bf5826cc113674f3864e9ec22a9e7737d3ab9593ce3f4209113a248365ab1e717bd05eb8c55c6d1e3b710bf5835f486e63d5704d985a8c137a177304c58212c3d56164d047c858b41a5a0d8329668274286e71fdd1eab5f5ce2d920ca70454947f4f74575738fdb85a9c112e0c970f9b85edca3fa5662a4b9c26c4194e169705ab8335c3fae15d70f6b8225cb8f21796ab39c7f8cee516673b9398230c5bc217a70fa78365cd0a57273ae3990a12a4e7085305a9878ccf8e717e304c9571ce6ec2166b0f35825acc94a0d6ab239dc3a41001447385648214c3bca0be506ab9d6cae0e709cb0fe5826cc14e60b6b386057ece2f7a0b2f1d2e835f2ef670cd51ca182e4c8f6729c904055eece18020cc9146d828ec127616750bcd8796c173608870f2082fd41b1975b385e4830a49a4a0a4ea2d9c2594b79179b38fce91a74199228db06c6828ec2f360b9b0ba3830043f7a09750f3a879043fea0bfca359c2ef4e06a0dbcad59dc2cc72856ab3840082b2410a616d5048a8919c16a61e130bc98246c13661eb3040582c2c2f5642b0ac59c2e142f0a178ea459c344c7efd70b385058782c3f660a73047587a6cd5a56f3385d69c6c29e671fbd062187e0c3d4967338fe29692411b57b338b3a8eb0c115a1e8ca599c30042d9267291de882f7c2e8e08c7066385e6c14b60d5b0aed85cec12b616b10f5887f4410622a24a899c7e748d3a0cc92f568c6c414756e33bc5a82d3a9c670b530bde82f741b461f330f89835f2b4670ac9042985a542fb25cd32fe9826cc3d66084b0b2585d2c113667530b229ed4c2d161fb305e585b54122a172905a985da41b461e84afe9c322c139617eb3e69821e2afa7166b0f3598d4c12d57bd3862987c54166a0c55057c8274c2e462f02a1e9c5eb4113a715caee9c5ef43f7a59d3043c85e64120a0d7d05919ade2b3a717bd051c835f293a709bb0bbd97ad2a3a7097b06bd85e6c14b615db062d8dd3c630176d385fa8a16aada71e9519fb59b4e3ed26592a369c25444b0a1eb0ad69c31b47fa96ad385d69a6745c4d72d3b6699094aa5a70dad2fd190b4e5eae3942be69d134c2da95cd38bec9234ad9a716c90bbd929e42f36083111275134e2bf23b4305b15634e14f2606304425234e10160c0b0505826cc17661fb3064587d2c2f661e4b0b229ed4acea7164b0ba59fad2f6a70801053c8af7c184a52c10b109aff2c6a709b305d987ecc3d66098b0b2587e2c1696168b3f295154e2d920c53069d8309ccfc209a8b8a9c5b241a760bfb39d1826a2fca708010fcc821e45abe167906c082d041a825b630efc879142fb20cf8b929c7e843c226ab50b075094e16a20804be29c368c172a16d50f998a55c1395545384b885ca2c8a716950bec8a10af0a70a9d28295614e148a7cfcb429c23ac3f660a9b37c95414e63061e65280682bac78da209ab7c9c214ceae27088bbc9c598c86995793b4248e89acf27209b37c451e4e2bbe17ad2f5c56e4e180216c90b6e826a4106208b1252487944159a1e4106d0832b2eb27600321115564ec8c66712b2c9ddc4cef2a4692bcc9c7ef418a609fd0afe85f0c3f86082306118785c122e1637054782a7c2efa22cb301651a4e14d6096b3bc456a4e11864c9316f052a4e2f7a0853057185b8c3dc64fcd0bee82024b8e14c93840085dac3ed60ceb04d982ecc10e616730af987eac17560a490624825b416820c1d049087b82ee27086b0b359de22ce2709a906a885b7411620d690fe8827c43c815313b5f182864ec260da52d0982b2411861e4f0bb282bbc2e2616090b0e85eac3f5609b305d9857cc2cd60c0b062482ef43f521728bb09c230c1aca1e4f3ff19284cb42768491bfb96f8a942770130eee82f7418be24871423826cc3f3e16730b1887b84148a4d35285493a2499d24d4905775c04e1b7a166b04d985eacd5e17fe385de859ac136617ab044d8214ceae2085339d882072b7c717dd3fb15af8e176e2b7731f18291466ed63e3a37187fa410320c190b0c82b54728634010605826cc17660b730555826ac3f3a7b993db18317c3f3e355f0b118318c10a2162d059e82d328dc708c30b8c877b43f3a60e3367187d749012089b04d9859acb1c56ce385de859ac13661eab044d9ee64bec60c5eac71c36f4781e0bdd0bee8a11ca01160e386c287cba81c70a0d3c1a5fd8e10120c1cafb1c214c701e0b53063187f742c5967638b0c8869a8ec7099505a95ed8e2cda356aadb1c7e6411896b63ba948300296c708530b4e992b43ec609a305a98226c1366082b0495859ac10ea479906de5e58e18025f490b369e08a92c7169519fb5c58e180216c906a88794413521e41042a85f442fd17663ae589d0c2acc716c905069298cc4c60aa922d1859da94c716c906549168c1b6d6263afd1835dc3cee6b7d043b859b4a0c67c1d045b5918e180216c90f94820c4147a4a4935e4822c2a0c767293db65818e805a0800a031c3114a6f97fa386a88d19abf476b7d31d15be8e1aa24fa3867885b7446fe0cc90fea8ab9af74745a325d19adf4121d4ba3852698e8ae7470b09045254e8e17a608a2b1d1c3274ccfa5cb112b59ec243ec65ab132585568e2bea6ffd0b465168e180216c93e518310415221691048b87c5c3bce17192951859b4116215db05ed85e6c14b617470f8397d2477a27c1d0fd354a8ed6fa17e6b151c2ab410063d48be51c30042d9253230520821c418e216710b1b82cdc13ae17190ba4828ec2c76093b0bcd8216c3cb617470f238221c138e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x563b8f4a85ca2cc771665043287ebaf4771eb104188f99ad47708010564836c4176217b10aeb82f5c9e520a450488934d499d245b12c0687de42ef24d492e9a85e5c2f320bd90f2b8215c14ae16150b4a82e94118a2229061251f6eb636559b2fad83274fbb655dab9edcb7841a8608eb190091acafbb72de106a185dac1366166b33165576e4ad6214305de836f411ba4cad30ed9bccc3f3a0896b0edc200415925df32c6d836c43c02170128ad8225cacb654852758821942cca081b050d8795c14ae1fb30539926d412e60af30422827842f2e1f9106985636e1592172931ce89c6c19d208e304d982534750d5f5b840082b24ecb60db10aeb9456c8ab64d5b064e932b4112e54850b3282194acb60a570f2b8291493694d5b864e9e16c112e0d6538ad5156e3e3a1f9d044b83594a90a715b86a190bc2a2b71fa1103b83594133a16492a428d0942be5765ba42d9e46aacb70c010fde824d4521e0d3b059d93e14d1fa179b042d821ec2f76177905d08790c2d71745bafd19d5caa8b75c31322dc2c1cedc2469cbc2dc29142e327b62b42dca48cd6c5485b848897e6ae0b72de1047587ecc15360c9d37c957e6ef6da1f1d27cdda14c5bc1779b96f08350c428e70892e1a940b2b7370a9d2e585ae6e10ee5c31063b5ce6e160e0c870bcd8356c17367d7caecdc35a42be216b6a6cdc2b2459360852aacdc2b243fd20819060c828642c320d550faa833541222689b2b4d8fe1abd37085312e382d4c3fba6f08ab4dc200415920db10bd88225c148a529b338d8575aa5372de10bb5826cc1a961f9d2d5688e6417ae2d9f0fbc8588c2f32608b0bcb5a26e10020ac9238d82ec43f620897052283274c4e21f9d2d568f55c17ad671b8fce9ed8a8e370ac910a185ca2b63709431de8906942e8e08c70bcd8296c1476173b36759e46c143208972d5993ca410ed791b864e90a12b2373dbf05645a46e8f663942a48dc33c4ffd1711b85648214c3dca09e50af28779417ca08e706ab877dc2fee081f054f85a7c3d3e0bc906148594c8435621b8b4e9dbaa843749eb05229cfac135a0dad05d685eb4914a171f068f8787cb01a09112674934d4866a086f064e85994ab6a4a45223985de43fd21719047782f64136e56451d9a5cfae8dd675eb04a19849483d609b72d1585c64d7e575ebb092907ac136e5a2b0b8c94e144c4a57f2a4f5c58643f5a46eb2b75907aec24a0c9d04db834443c3e76eb8fa1995aaadd76f6b3d758787a8dd70ae528925ebaea9d63bd10ba38231cc24a179b052d826dc1476173b3675ca43c3f3a34573ff4553ae193a0a452239823bc10ca17130b6a9c3ae13960bcb04d9903ae3f66176b058d967d2ded70a0d044e995ac459e0b430bb587dac15d609b305d9829cc11e6086b0b3585fac17d60c7305de8c7dce5d27f88b2b5c20041592674b046a833543caa0b553835824a41a52160106e485994f8d674310ff58206cab960bb30fd98786c16367c72b935c214c19ba0b5316df821aaf8d7486b0bde85fac3fd6081b04d982ecc3f66176b061582caca995486bbbd587d8ae0d7080105649d6ac17621fb10b14878a4139257aabbd5d832cb19557abbb3198eac4ad60bbd06de8337417ba086b04d99b32ac7571feb060d82ecc10e60c6b06b59c082eb570ac904299baac2cba1e5d1bb0928d42cd60d6b04d9821cc2f560c1b314287d8add570ac90bde8214cd45642850f728779417ca08e70bab85fdc183e089f054f87a7c17920c293b22826dcde5669b5067087acc18e6712b04d9829cc2fd60aeb0471835f415ea375eb795c5ef4149e5a2b397487acc18e609b3053985fac15d608e306be82bd46ebe09b738959cba41ac21eb30639826cc14e6082b049585fac15d65ccab895d68ac149e69b50fb085ee43d6609b305b985e2c3dd617eb06288fd4411c55a2b8b8c9762ad457428505648214c17ca0bc929e58238c3ec6702b2215826cc1256166b1bef510ae2f7a176b06be82a0c76a20b0cb815c5ef49f9609b3049582c341506568506be53f2e2f7a176b06be82a0c161a0d2b21e582ecc177a0c6b066e54f2e2fd67de5040d50f2e2f7a166b04b5826cc3f66176b14e85572e10a617eb060d826cc10e6089b06b59422ae39717bd3e258214ac3970cf138115072e2f7a08530bb58226c13364acabb65c5ef4669e315704d9835f42fd673b8b565c29143f1d4acb86be82d4c15460bdd06de835543e655ccbac4587d8ad99717ab0ef58226cab3954cb86be821d415ea1e0cbc65c2f743e6558cb9e218226c1366082b04959622ac19708530bb5823ac13661fb30435859ac15364720b3a5c2b24b916654b0494834a486961793048d9f9e41635434b84299d52c2fd609b3044d9cec2ea9717bd21258214aca97418b0bc99b62c82965485136b8272c1b96698b0be55052e10020ac90bde8214c3fd20819060c828642c320d550faa9512c17621fb10b149b12c84971f633e25c58cc19063f7eb625c5fac1366089b39385512e159208531ebd87b943bca0be5047385d5c2fee0c1f044f82a7c3d3e09b72ec58293c971617eb040d826cc3f661eb3325a52e2e2f7a1f630641835f4a9aa52c132055762e148a628ab6c5c2b2410a60a5d0b2e85af42cd61e6b06b59a62e13660bb3043985dac3c366130a0c5c2b2410a6091b058d826cc3f66176b044d825ac10361f632945829742cba16bca945cd824d339628b8f5c9f62415ca33c4ae45c361415aa08d533855d22e13660a730af9859ac3c1654b4ac45c5ef41afa0875054187832a117760b06de5822e12b208c5052b5fc2e12d65f0ba705836f2de1717bd22068214aee170b131fbf55c2ed8161792b385c214cea16176b0475826cc3f66166b048d82a6c6ec20dbd0bc9878cc165e0b52ba85c7abca416091b058d826cc3f66096b0597992c2e21716c9062985d743c7e1fdf0536831d4c2454e0b84299d82e3c660b52ab05c214c1a6629b0a305c200415920db105d883124112d720b93ef85922a417740b0bc95882e10a617e305a98b6fc2c35) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e470b6f8579c3c3e09df0eef85e7c3dae1fb739be826741aca09ad06d682eb43f5a0adf066f829149a6a4ce92a8b9345e11ca17652e735545e180258e705c08250416ea1e512b7395f9c8c2e1dd5048c8a48c1a760b3b0bcd8216c16b60c3b26735185e2d921fbd0431886442bb61ddb05ed85e6c10b60a5b041d834ec170e175b055d8791c2f8e1ec73b7e820843d861759042185e0cbf8e16c90f949331cef8e091d06c455f9e3f7a086338f3886442bb61ddb05ed85e6c10b60a5b067d82fec2eb61ec73b7e820843d861e790bac87e0c2cde09450b529b39ae3cf1dd51491834ec1676179b042d82d6c158e17fb257355b9e10021e712f5394dec2c424d7b0b2452b9e10c676fd041087b0c2eb24f332e73c59bcd9cf5b870f775339e2fe209892f53820843cf217593f925639e18021fbd0431879043fa24267041a8a48c1a760b3b0b9d85e6c10b60a5b0aed87bec2c8e0d47056382b6c2f0e0afb0623832c416a21fcf333387b0c10861783395387ab4155a17f1065783334159a5e670f38991ec18915e67bb3383474163a0aecbb33c34f410ba2282b333c7ef418061ffd06bc82ce41a8a1eef06e296e1c2cdd42678b6487ef410c621912fbc8576c3bb60bdb0bcd8216c14b60cdb04bd82e1c15760dbb0fbd8261c3d8e55a73ed3826a4ed4e0caf0f618300c1af20b390f7785a54b20d53a786298274c8aa6203ebed3c7ef42dba0d513f828a5f4cd8d55a78b648218c16a24ea70f619ca9ced4e17f104d485b743e2a0d692f53d35ec3ce20c48a753c2be44e2d76a78b6487ef41086178327e39ca9ab54f1fbd0ffe8200c3dd972a78fde8310cf28d62a78fdb9c29cf94f0cd51ca19b29e10160a0b0f05826cc3f660a73048d823ac3d360c9d34bd5c29e180216c906299b31c3e3a0b9d37998337c850a09ad06d682b7c788e0a450b8c933a49a6a21910aed8776c17b6179b042d8296c1a7616bb05c38211c184e175b055d836ec3c8e17c70f1d87b1c1ada5c270f209f09c16a2407904d483424dcfa0b490bb69f2642e4609d322a9858f47e7d7c27a5e387f3ab84f0c010b6487ef410c60b810b7882dd43ca20b4904109dbf42eb21ec3042185e0cef8e5fc784d4827a49f8f1de90f565df1e2d920c530f9485b7413da429905e98304a978f0c010b6487ef43c8259c705a4826841a120d7904d48300c2dba0d51134187762b38f1fbd0f78859bc2cca0caf33638300c1af20b390f7785a542e2670eb19fb59b1e3f7a08630f618776418860d78a563c59cc1ae652c784d9821cc2ed6089b0b8d9a5ead98f67473a2d5331e18a61f510b6e89a0cedfa0d690af687f4c182548c78b64832242e121eef04d4836a43ea216dd1d9089a0cae8f56d30b3759d1e180216c904d6836b4175a0adf066f8f11c148a17191c60886442bb60bdb0bcd8296c1a761e3b125f5e51e108617a0aca3c2e6c18b6179b052d828ec2e76290f135f5f91e2f5a621aaf23c28348fb609ad06d682eb43f5a6a3b24239691e19aa3943055e9c91e10160a0b0f05826cc3f660a73048d823ac3d36697aaa23d2ccccf75644784008368c52ce52cd059083742908f59871de890694118e0a5b0b9d9161abf0f24673b895be1e100216093a9d8fd3c6d7e1e250f109eceab70f4b8704899dc2a970f0853387585e4c12360b1b04d987ecc11360b5304ca85b543c2a707aa2c3c291452464b32acc3c2914122267bb38fd9b81cfc0e16af38839b41c2ef20bd9224385854850e15ef37a485ce416727c7b05c693fecc50f1f9d063b50a1e10a6169519fb8272c1366089b05a98224c8cf5448785648214c12de793b0af785a54d5f6091305a98226c19360a9b0f4d826cc17661fb305398272c3e961e4b0f0585b542c8a0915061285ca43ed27712b683c21ec14f6179b052d82e6c1a760bdb342d5641e8ef61713287d983eae20f166504b79e4ec10ca15eebf03c300487761fbcb703c2f7ce40e66070b32879bacc0f7a070432827baf40f0c0127c29061452465406b903c3004a7f609ef27c28a48c155e40070f3790614a80f087b053d90aec2f360a5b05cd82f6c3d6216b105e096de2800f16153db687e7410ee4ffbb33d9e9eaeff70801044d82a6cd29209b30fd9829642be617b3176354fee10a67b6d0fce821dc2c121713299d8fd3c92f669fb04d98226c8ec646fab4fdc586c12366ef0b8fdc7c749b920bdf25be9e5e2fdf71f9d2a2d57bee3f7a1df505fa82ff4f8f62b030ba351bee2c96174b0b2285892d5f774fb04d98246cb3ea1f6b067582ecc10e61f4b04a5993eae9f7164b0ba5993ee2c8a0a24a27dc350c2f26091b04d98592c2c8a3a84a87dc350c2f2560fb8b4a91decb3ea17930fb58298c17663f7f06cd9e32a8ef70853048d826cc2ed6089b04cd938caa6f7080106c087acc136616730af98a33a9af715f30ff9826cc14e6176b044d965ee3e36697b96f0959ea92f70d7138bdc919cb526469326499dc4c3f6609b3058d8226cacf76f0b0bc9599ee3c26467b85ee9f14af4f74a7b0429569ee2d921ee906c4529ee16a63f7f044d8350c1a26747abe3dc30043f7a1675053a8c212e8f709b3048d9ca12c8f715f305f9941ec13661fb3048a9c1ee4e364692a83dc214c2be60bf304d987ecc11360bcb1cf15deee4e4608093f9d59eee18021fbd04889ceecbc7643bb04175ceee185e26971e4b8a99a8777580d269a933a4cb7617790b3a829d472c965bb860087ef4b01a4d35267487de4fd761e8d0efa82fd4748d7ebb8f839c8a414b60b1905ed9fe8aad770b07064385e6c1ab60b9b0ba3879ecba6972bb847582c6c5bc25284a15dc29ec89760a5b05ed87ac42d620a5104188859a89770c01043d879ec2f360d5b05cd8321c3c820bf50f465fcee10020ac9047582bac3f660a730505831cce6757b3b840082b243d66080b399dd514c1b01533b8bde857cc3fe609b3053985dac3e366ff4ba9dd46242c122de13c7882922f2774f8520c28a48c10f60a7b0bcd8296c17360bdb35b1578ee4d2e3c9711139502cf475) (ReplayFast.packedGroup 6 0xb62a637c214ca0de0b53044d82a6c13661fb3048d823ac2e2659f4a837c2b2410a66eaf06a18b7847efe176b0fb5823ac19d609b305d987ecc10e615f30f1587eac14160bab04b6906bc2e5279af0b99878cc2daa1e1534fd5e6be159208530f5e831a4c09216d53239988d2835f0ac90f64830f4ee256eaf8564944bc2daa58af0f6492abc187a46933ce79dc4a955f0ac9042982d4ce4d6089b054d87af413661fb30fb4857cce5760c490fa29882ab15f0ac92057878542e52080b04d997e1a815f0ac904299f4bc16a6089b0f4d826cc14e615f304359a7ec3c16591b0b9487af42f5217ed06245f4be10a6452f04d9821acd3f6591b0f1987af28a5f0ac9040585ca418d251cea497c272cf39e0bcaa897c2004159208530b2a9773c805e17330599824cc172a1ebd39428246c1a360b1b0f8d826cc17661fb305398262c3f1609eb040d91a4c3fe60cf905b1981243f520c490b1087b8490161e22a017c2b2410a60b53044d82a6c3d3609b30fd9829cc2be6170b395d8782c2e52620b06b89dfece4166948aee7c2b243d92179505749c9ac3d7965cf8b35825acf39f09b30fd985dac11360b1b34bd5473e17ba1ebcb0e7dca1412361f1b04d9829cc2c96174b0ff985914df0d46cfada79053af59f1e232df0827ac2c260bb3068d85e4ac59f0cd51ca18202c14161e0b04d987ecc14e6091b047587a6c889d58cf840085ef4fc8e1f35045a8340411024b4d33b1824ac165609b30fd9825ace1821665375b56d3e2f7a08530b3e879f419c60ae30b718278c3ca60953068b878dc11be1ebf043e8294c2bbe17ad0fa185a7481b2691b04c95053ee3ee69f732fb967dc193a4e0f04299613c19aa394304058282c3c1609b30fd9829cc2fd6091b047587a6c2f26444f0bd68e3ac3ec5444f850782e7cd2f5584fa8c78283c13be1ddf0bcf82e7cde660cdf2142826b41b5a0adf05229603499d24d3525c7836949a2d4b8f84299163cab1e4d4927fb87bbc139670eb04d98244c710d558fa45b87e24c54d458f86b2821942cca62a70f779e4ec2cdd518f8bd69f23cfc8e4b4d0495834ac1656172b04d982ecc3f660873044d8786c12d6171b3860836f42cca5272be47c20042f7a0981044c8326415321699040782a3c131e0901053e92c3c1b4a08e50bb29c1cc2dee09f7351b9a43ccf024b6319fb85a54594e7cf70fb152c3ec61e48b70fc4987dac61f490f05649a43ccf024b63287b93bc4122a1df9043482ef4979a0cf6b487d33dca5ed490f84328599413ee16f72e7b8783c96c6557506875383e128678352fc48b7842ed61f6b0475826cc17661fb304e58366c14160a9b1ca19f91c13be1ddf0bcf9be4c135a0dad05d68298c15be0cdf05229603499d24d3527fb83694d7ed4ff7a2d893524ba6a0caf0fe787bbc92c6166eb5fbc214c11ca17650b3787bbc16a6091304ca87ccc2daa0c3d0f0a8ec82cbef170f0b2f9f91c2dbd59f7860f9c46ad3ef08010b4094edae3ef0801064092edac3ef08010bde9eedc13020899054c87a9c152e080f05478263c12020a0f0bd6973dcc9ed52f7b67b9f3dca3621f62be7bd58dc10a55cf7867b9b3de979a5b4ca67bc5f34c95a52570fb1593de3c1e67810b7c92d8c1a1e0a453ebb5c3de2f224776a87bc214cc73a782d0fb182ef412d64bcd0fd9968dc16365728a3bbc2b243d92685d27ce94bc4d73a178b25e6826cce1817d778b8c831b4b01a4d352674886442bb61ddb05ed85e6c10b60a5b066d834ec170e08470bad82aec1b7609870f2385f1c3c761ec7353b941dcc4ed6a778b789709c19920b9d06b6589de180216c90fde9f69c3c8209a90fe883424ed4e08c905a482ff42eda1f6d0bfe9f262a0ef0ac90b64836441aa209a905b4833dcef9a1729048a93bc43bf17bb7840094edcfb6e4bb785409f91c2bcd53b7840087a04876f7e470f6b5f6decb6e17ad04ef8777c2f3e0b9f3853596ded36e548505cf9dcdc969969b78f2a82d542cca6eb738358277c3bbe179f38535bade173e4b4d0495834ac1656172b04d982ecc3f660873044d8786c12d6171b2939836f2b96f4b4d049582cac13661fb3044d825ac10360b533ace836f2916f6737040f8597c173e0bb70b4e85eb4969a0d653b9bc24acd6920b2ab39bc20042f7a0853284b8226419320a990b4c87a9c152e1df7040785c3c151e098f0480829f42e6e0a0f04ce835942f5a79b9383982914194648d7391b9495c2f9a7c572b1bd68dc1a6616331d41836f2b46f38a704295a8de132a0913159a5c8de18021e0f33c092d8c1a1e0c6d2c06934d499d21e410fe892f5c43225f790aed8776c17b6179b042d8296c19b60b87055d836ec130e1ec7366b94b5c19ee08e50bb290d5a97af1fbd041a858d452460d3b059d85cec2f36085b052d87bec158e1787057d833dcbdae0c0305fe8210c3d5a15dd25e6836f2bdaf1fbd0431835e418860b390f61827dc1a8a1ffd0b4a8371467ee16f6a96bc35e4167209f7067b85a5476696cd78b6487ef412f20c0332be82ff42df276a73ed3826a291af0c0105c09395caaae1dd50b1a8a48c1a76179b05ad9c95c149a0b7532be833dcbaae08210f3c85d64fe4a43578b7b9258c13ed5d578f38877c42dee161528ab5555edcae1e710ef885bdce4ae0a4d28ab85854cf015157842985b54118a0b331c238352adcaf4397252b5395e1b2216510f2887ddc3c1e3d551aa082454c7394a57ae2b9c95e84ae1e0ea92bc343c134623c6a12bc33dcf8af4bcd2bc95715e3f7a0a4d05ba995f496c60d0f10c89603418da15db0eed9185c2f36085b067d82fec2eb676fd041082ff43cf217590fc185bdc128a16a50b0a827dc2daa1695067b50e5e2faa08e50bb2825e42dee09f720cb8293416ea1e51041085d6c10b61ddb10c892d8c1a1d41978f079625c852e179b04bd98a5c3e620cf7057c8776c2d2a085b19fb87dec100a1f76b14bdb25c10a5429784298576c3e626c978b68833dc2d2a0da3044282d4c414e0c4aac4bc36442ca21f770b0a8f552a12f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa181840082b24190217110648858041b925c8b04b18b7842ed609b3041582aac10d6166b0fda82ef42e9a0cdcfd40c2cbc19eeda81a7cd9722b350371f734fb997dd91020ae50bb2ba2053e02d8810657820042f7a08533f2387d0c11320c990b4c85cdc13ee6a3705a98226c19361e9b04d982ecc14e60d4b0fa58782ca399d8818b4e826743f6de88185cf85a758101c881864eb0205d2020a9f0f4fb5405be01e08185479f91c13bdc081840f82e7cf06ae10125a677c075e029f018efb9f91c3c3daf01fb8085cdcfc8e1fb6fb80c20042f7aa3010480829f4141e1f432fcf9be7c1b7a64b104d9820ac12561eeb0bf59fd3410ea560b0f06830b4b46da301bf2387f3cb916094316f08f25c4d2e176b04d9859ace7b678ad14339ceebaa031f89748082b2410a61de505f2877dc103e0bc90614968abd20308010bdeab8043e6a08b505cf9e0d43c1ae101849582cac2e5609b30fd9821cc1136171b3f8585e4b5c030caf067b9f91b1c0317bd042991b3c141a49ff0b3e879f419c60ae30b718278c3ca60953068b878dc11be1ebf043e8294ccbfe9801057283274ef665eb904a1829142e321f9d3cbf9a5b447320d3f1aaf87de4781e162304b5824bc3f660959058d87dbc2cca0b92cc00c25dc1432099d06b294ba417260943048d82c6c3e3609b30fd9829cc1016174b04b587fcc177a0a4521ff96ffc781e0d3eadffc2b2414da7e07061f8237495261728a1ffc2b2411ca17650fb787fbcb46a3c4f0b94597fe135a0dad05d6834fca9de0c3ea4ffc2004a4fe4a7f2e7f90bfcb5fe0a81058b933fc135a0dad05d687f9ca9de0be6ad7fc2004b3ee43bf0f40824dcacfe5e46a17fc7a9c152e43beae7fc5b9c19ae43bea67fc200415925e7f0f888324412520b1706e4820a492fe0ae5064e9f5fc3fd20d55052287e74f2fe1fe70eee90dfc17ce3a2f3b658b78418c61f6b10c3834b286ff166d2a6f5f5fe148a17190fce9e5fc3fce3c0f0b358d094b539797fb97e829b492365132a4bfc2a9c1432099d06b2932b4cb9e562caf3fd67dc877e093723ed959fe1b4a0ae5044b82864133a4d7b2305529fe3c2e0a3721df549fe15920853052e859742e1e165f04af85cfc197e587f223fc5f7c175a687eac3fd6efcd0ff0c9d243fc5af42cd61e6b04b5835ac13660bb30fd9821cc2ed61e1b058d8306c5bc22450addfc26b41b5a54ef0b1f5cefeda0e67292c0697fba877f59f73e1f87fa410320c19050c858641aaa1f55066a8e50c10160c0b05058782c13660bb30fd9829cc16e6178b0bf587dcc18960d9b047587a6cd97e09ad06d682eb4157a509f3cc9994fce48d6cbfb09f9ccfc897e7993329f8d39a897f08010bde85cd43e6a08b5065a82ad412fa0b5f0faf8340411020bb70fcf82b94148a166d33949ed8c3e3a531317ab5ccfeea7e173505af87d7c18be0bb70fcf829b495dd753fbcc99b29cca7f080f04c785cdcb4121f770f0782b94148a53f2b09fc20042f7a6a3f3d1f8f5ac19320a990f8083744110a0cf6bd1fc317c14da509eb51fc214c6abe2f57063182d4c9b3635cebe1fc20042f7a441f31ef93f7c19320a9937ef9a0fc14da0d0eb41fc214c61ae166b04d98212c11360b5304d194d7adfbf166d0f0753f7e8fbe67df3c4f55f7ee0b64284b3efc29b418bd47dfa6ef859b43f3e0c9d25efd92b4b63e530511e358f7e8abe17cd2faf9d77c2e6a4ddf864e9fd7aebbf0801042983274c95a7f5f05af87d7c1a0208812e8f87d8c11c609a311e387e7ca9be0bb706b28bd5c16a6089b04d9859cc11e615f30435859ac177a0dbd32429a8c4145a1e310f705537e15ca1f9d063a9916c171a3bd13ff49246c2e8e0d1911595037e14760cc8bfafde2b485095f5f840085ef419320a99064e98d7c61ae23c7292b859ac1366084b29afd4b3419ed635f9e07859ac3cd6380f04d982ecc113609eb3a798788a8abf08010bde95a7c11320a99040782a3c131e0a7d068783274fb3e094339cf92e7c2e6e5f9f0f07831d4c4be1631291482914cb75625fbc1698e749f3e0bbcae2fdce6c3d1a1df505fa8d214498e1f790591831ec8976085b046885d6c130e0bcd0bb682082bf3f579337cfd6e6c9f3f166b04b5826cc3f66089b04b985a2c163645cca5cfc2b94873d739f86d2835942e6e439f8fce9767afb3f5cf736cf5767ec8b65eacb6cfc783c18ea459f064e9067ccf01459f86d2835942cca17370b7b9fbec3de27b1f3ff45067ea1ee70f73377948a4148a672932dd55a7e159217bd2c4f9e27c18fa509f04ce83594ba3e50f72e0f82ef41b7a70c10fd4826cc2be6091b209883122f13f705b3c8d5627ee63e509f064e96c7ce361509f8b9a82d7c3ebe0c5f05db82b943f3a645b2f569ffa492367b1f868c944cab63f5d1f358fcb7847d0673dab98fc26741aca711f2e8f9973cec595d1f840085ef42e6a1f35045a832d4156a0b5f0faf834041102641eb88fc2b242f7a6f333839831f4b83e0bbd06de9c304bb0209b31423857cc2c36091b057487da43f2616d5062487d142fc55c1f86b592f3410e67cf72a0fc306c3ec5641f84a194c4a883f09ad06d682eb43f5a6fef0b9a82d7c3ebe1f9f2a778317abfdf55b53f035bfbef32662ef33778291487de79ef0572831dc10ee0d772c069b41cce5255b4a1f7c30043f7a16b50f5a85edc10be0a5f0fce9faec2d1979ef8fde8314c908e15e30ef1835dc147e0b3f2f3e85c649a6a7242a777c200417ba1e133b8459bbe101e098f0b9b8783c1a1e4aefb39482b94148a7e06b177c26741aca68ef04078263c3c1e0d0f2a77d9ca4148a7e073c77db41cb01a55b4b477c2b24958e65cf24979c91c9ade1ec929b792dbadedf0801068d87c6c17660a730f7987fcc18926335052452dbebb9e4aaf0b6a54dbe187a41af283791a4c136609132075535be159208530b94931bca0de0995048985b543c2a0c69048a9a7ecd5f61ebd04d9834cc2ee61f0b04c58212c2ed646fb047c8b784b3ea0c09322382c6c12721fb3040d9b1bef59e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd6d31f9730463f7a0c530aed8776c17b6179b042d8296c1a7608470bad82aec3c8e17c70f1d82084199217490672a00441ada1eed05768780c2fa60c12c008c5b242e1248c704d491f843f9defe1dbb0a3b84167e0c750600acf84170216f17df0b6f842d1af76130017ef86e93a0a353cd976f863f7a0843192a8300c2ffa6643051a9500b67c31ded2b70830bd07c2168d7bb08fa6b07c30c0160f085e6c173608470ba3879041ada0da10f50b67842e92163b049d8216c3cb61e4704438271cb645d9e18f3887bc419e2096f0fcc858542daa0a9515ed85abc14668bc15c50707863f7a0a3b058397d24108641430fb2857bd178216aec770c3004159216c90fde877b418ea56e147b085a34b8621df505faaa3843c820b9b062d8596c9a6a179b052d8796c146a15db051d8591c56f6173b0523833243efa1ffd06b6879c43de20cf10676826a43eba0b69041885ca411620d910534824543c2a1eced470c7ef43ca216f15fb08c954180676fd332185d6c146a085b0eed8c6037ec31fbd043187df4a50209c3277e8791b1ec37ebb7bb0c28d4c8b5b76186bb831dc180216c9063aa62857b82bea10aea87f54188a0ab7065ba2f043d6ee0617130879c592c2179b05cd834ec2d7608470613879041ada0bf50fe89fd842e0e1f07042d8296c3fb61e4705ed822c41aa20bf104d482a24a74e0add0ff1833b392c30c01056485b243f7a15db05838591cd736168d0efa82fd456f61e410ffe8316c2cb60a5b0f2d85cec148e0d6d067687d742dba1ebd04d485f7410621729045882454fbe5aa6184858342d14c309b305d985dac11360d1b34bd789861802b4610bcd82c1c2c8e6b9b0b46877d417ea2b7b0f2096a9c9b9a165ada30c300417360d3b05c38211c3c820d6d05fa9fd842e0e1f07042d8296c3c8e0bdb057696e4c3eba15dd0f5e7818618021fbd05c0879454742179b05dd833ec17f608470ba3bd6841adab3a104a2877c597420bfd0efa9fd842e0e085b0bad8791c10421ec50f7672e862db2081333998208367431fbd045282a942c860cb8d1d0c7ef42bb60b070f43822c4d736168d0456877d475868da18bfe8c953eb430ac9041d8211c2e8e0d8906b682da4106217290458824543bb60bdb0b6a8216c14b60b950f2387c1c3d8e5b2350d0c79c43be216b77f50c7e657141bea1860082b242d921fbd3f5d942a49a6a31813a4e85a342bb61ddb0efa82fd42f36085b05fe8790410760d3b0bad8300c2ffa1e5104109f26470461e710f34877c43eba0add045685cb4135216b70f5e9154c94920b6905ee85e242e5208250f0aae2843f325181065b6e28610a6694905a966286180216c90fde8314c146a1e3504ea85f54fd7650a9269a8c604e93a168d0aed8776c17b61df505fa85e6c10b60a5b05fe87904184e0d270bad8249c3ff60c030bfe87ff4d4921e5104109f264704609d30f34877c4115a1f2d0b9682acc2dca0b2525246f4865cfe08310fe8885f4e33a237ee690c30043f7abe210f2082fd43fa2e1210bcd8336c2e8e8921051a9d64cfd7672a70b468200c17f989218464824ec3cb60887611083633c24315db051d8c604146a08c8ff10c34e457bdbe2185cd934d42f360a35107a6b88618021fbd0ba4828ec2c761e3b049d85e6c10b60a5b0f2d82e6c2e8e175b05ed8221c63023d97051ab08843bea0bf505fe879043ca276fce110c30043f7a168d0401859d417fa1e41062187f4441798c21860085b24148208710638859c4166e0c9704eb8775c2e321749051d858ec1276179b042d8796c2e8e1e4704438271c8e45a021862296b4b80430bad0bc28230c890a36db12b58f46cbbe5afc18b64857543faa0a352ca389afc1476163b0f1d85e6c10b60a5b069d82aec17b6646304d4b2f061aa27be0c5e0d914cb465f3c1992a8790418066642c9e0c79041736179b051d83324c39608c8dee0c30042d9240e1058385c1c3e0e7ebb0bcd8216c14b609350aea87f5417360d3b055d82f6cab25d9c1860085b243d72c0410520826c410e20c710538859c4114e1e970bab82b5c106e1637069b82cdd9d827e4704eb73b06141acd410fcb82e14193af0414660836941aca08650b328325c12ae16574c2087e743bae2457063a828ec2c76179b042d82fec2e8e1e471de887bb4ace677d1040985754acf20aa4c660d973c925e724771a0bfd04192e98410fce8775c48ae0c75051d858ec1276179b042d8796c2e8e1e4704438ef44cd920b8d0fae826b41779ff418b18a6105b682af40cfa0c25b5de834eef05a96bd078e82091520578919c96de080926498784cdede59f4e3a0c5b5418aefb4185ca9e9eb7683171330e776d062c2a4ffb062b7ad07da820ac8d5a0c2ecc10e61e2b0fd582eac12da4eef1fbf78d0615920ae5047285d94192e165704ab935edda8356d32d1a85ca39a83084574a08369415ca08e50bb28325c2cae0957050c826749af698410b18a8e03d283d141064ebc10530821dd7063abf903a2830d650b328325c2cae1f9d058a9e743fc83aa4104a18b7841a861f6b0475833ac17661fb30439878ac3f560a9b05d5825b5b4820c970fce9df43b4836f9306d6ba9069dde7a7ad520f61043f5aac411de885d1c2f3615db0f7d880d4106a171927188325c18ae165706c2b91035883d04134b68595c18ae1f9d06c28325dc883724727fdb110615921e150b9482024e2f5d841ae4590a1330830bad358f9722ce361c841b8d89973ce7b5f041866a9c91c7285d04184ac82c54138a20d70fbc701071c02098506c282e143f0a0ad504aa85d5411aacd8104d6836b4175a17ad0457a1e034f035c5f39cd970c30f03ab810fe7878bc1a5e082f39df830bb57030caf41c085ebc155e16af6cc09511c966678eed1c0c582492f63f4ec1c0c7ef418a617c30fe18208c107e3123049f73606175e85810b9a85b9c19ae080f060f8257d8b030c9d6d406160735020a0d064ea6603b30316352a05666063e5e91810b878dd842cd609b30bb58b784b9159181d0c08215df501) (ReplayFast.packedGroup 6 0x179b042d8296c2bb617bb0bfd82bec6302a02159d0832dc128a09150ef885b54172a9fd0fc78c2b242e5217dd0f5e91a4c3f66726b058d90333e1e30c01051a878d413aa17d50fce85edc1aee08773f5d942a49a6a31810aed8776c17b6179b042d8296c19b6083b069d85aec19f60bfb05c382d1c184e175b04fd8261c124e1ffb6138879043fa20bf56cb8afac42f421f9305f1b55c41aa21fbd063a85b743d1a0bcd39538b613aae316c90fde826a4a74e6a49063a82ff418861e8cecb8c5b2522e20b5106a8832dc13520a89055ba2f043d6d9171856485b241a7a0d9d063a87a354ce20a8904d4836a42dba1729693885f743d5a1ebd049e828cce4d5a6718b6487ef42dca0d4505c4877a4ed4e1ead05feb49c418061ffd0bb685f13a4e31fbd0f4682f342f062d84e138c300417021e510b3aa6ec5b762082505b282c942d6ea071041085b243f7a0d9d06c4820c43bd2a87105feb61c63bea1e8d0bc187ab350e31fbd06018580c3c066a490f46827343e5a5ee0d038c2b242d921e7106ce85db41b120bcd05b4877a42e521e150b6ab1ec4196e1f995c5082e54156dc7b18fde8314c2e460b233fe676ec61b3a1788cdd8f36c597621df10b7272ec616ca09450b6487ef411da176d04f887b341352083129d385fa4d492172d05feb46c43d19cdb18b6487ef41042e1b105b28251513621e8d0efa82ff42c061e033e4c9ecccd49216dd29d3826a313631fbd3b7e8c955a3630c430fc182693c3631eb70b7283364196e8bc1055b6fac618021e41061087f4417eac53105ec9d733ed6316c970409f91c3f6e0cdf06a785e7c3bbe17190bc28230c12ca667332e7924bce48e09ad06d682b7d6862e8b1051a85f543eca0ce506a48c604bef21eef0b378776c10b60abb4c58826a416d23b210b89878542f2616d5048d82654470d98b186a896783d1630c01056485b2552624d3518c097de43c8215db0eed82f6c2fb61fd10bcd8216c14b61e5b0b5d8309c15761e3b0b03a2cc416921f09068487bbc13520da906a885b7480f27f050b9495d1c3f9d8b318b64825243eda1ef10bb6833c42cde09a905b494e9c76421e150b6a82a552a627c99065782d442d2a92310fe7654c618a6083306e982cd38a630801048d85c6c136608730f5987a2c6e69a9318aea87f54188a8ed1065787f3c3dde0ac90b64a48c534620d51381182d241476179b069d91584135215dd05b487af476420c695318c5b54172a248704d98246c91661792cd18c300578620b49381187c242dba1e412c42835a324631e710f78859bc2c2a1f993a86ae28378630c01051d878ec2f360a5b05cd82f6c85fa1e40da18c30042d920b8104a087945ada20b9d05ba85bc56ba215d50622a3b44195e1fcf0f77a77441b5209150b6a82e553fa209a9041882c24fcfa08b0cfe8c7ef41a760b3b0b9d85e6c10b60a5b05ad826ec2f7617fb057d8231c1042179969e885b6417fa0d0311e68b57de7a30c8b296387a2ba7a31fbd04298820c128a0b7d065c832941426ddd1b27685e4b3ba30ac90b9485f741b2a771316df9aacb6ba316c90fde8314c10c61eb10aed8776c17b6179b042d8296c1a7608470bad82aec3c8e0dc70f1d835b575a2082105a487bbc161209a9203c85b74853209ed0b0194e8b1da30c450657a2f043f9dd6d1851a87d943d621eef0eed8216c2eb6bad18b8985e4c1236171b04d9821cc3d661e8b2afe6cb47d9a2667304c285e14b1660b9705a79722c12861f4329a48353bd9a30c010fde826b41b5a17ad0fd6b9544129e0ccf0b6782e5c1a9e08b705a785d3c2e32875105c0859d43ca2c751051a82754c00650a918c08c0843bea0bfd0aed8776c180617fd0bcd8216c7046175b045685cb410421e490fb8929238ea34fa33b8161d461802cd2169a88369410ca166506278213ce0461f0904788e5dba6a30c01063aa3d84cdc27f612c5985e3c17ea492f0f20934d43faa0a353565be844dc660c4f24b18213bcaa30c010b6487ef42f0a08c304b29973c925e72473cc9a308554c29a510b5a87ad41b6a08fd0b7e8297c10be179f0bdb922142d1a2b7b0b8c8221cfd76179b0f2d828d41a76093b31f9822bc135208c945e082c242ddd9a518600a9a4417be0cdf051f821dc2e32f79105c085bc412eafbe16428a1144146a645b066485a341476163b0afa877d42f36085b192a8211c3c8e0d6d2d53611463d62af910528827bce4521f652ad19e40b90a315db0eed82f6c2f36085b052d8211c3c8e1e3b0f8387b1caa0617490b4685c741ad9af918f5882abc2ca28b90fbc8c3005b32272fd46c887d9413def3910f2082e6c2f3615db0b58820c4155e5d0545c8e2f04105df3918fde82fd43fa216b10aed82f6c2f360a5b054387c1c109a168d3681879d42f063254c6c8c30043f7a38c10f2087f444582333d0bcd85e0c150e084d368176646180215d5051a83114c8b60aaf041798bf5178209ef60c882fd52781c191860087ef42d1a1e75192a8310c3f0696910f2082e6cbaca179b0f789037b2d231fd10f84882f34d231fbd6448824d42e320b19048c8a48c3f6e0d77063b9c8a41a760b3b2854934d42f36085b1ecb8576c3d0e178772489fd8414ea167505fe90c142f061fd10556833341961e491860087ef43bea0bf5192a8790442fa17fd1d61822b41961c89184008300410a6efe10eef87edc15beaa115588828d43eca4d350f7787904184217130bc98246c2e3609b3043987acc2c560dab0bd58226c3d160d8104b68af7c1472ef40d588c30042d92831118c0934d4bef20bdb0f208296c3c764fe0c188c3004159216c9042987f54188a0caf0fe7a2f043ddefa110f2087f443e12e121046485e6c3c760d3b0b5d8296c17b608b106a89c58c135215dd05b487af42e520c690b6a82e5416a62487054d85a6c13661fb304398322c2f160d4b048d85ecc3c960b8b3f299882c3f25fa1185cdaf8842f367023065db2f03542316c90f2885bc416eacc11045887ac410620a3557e0833241476179b069d8211c1352)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e3f0bf8ab883df5308010bdeba8a42e6a097d05738235c15ae0b5f0faf8340411020c7d0f2785e14118609655ed482e7c2f5a169d25a6824ac165609b30fd98202c12d6394338606f6a6141a0c9d4cd487e7c175ad9a9297b8214c10320c191ca18b89c680277cd04d9968dc12365728ecd4d0b4c97bd99a98526abaa410320c19050c8e50c68020bb704d9859b4123617936f548317c1b5a2f56ef54c31d5fc52171305776baa618ead6a9062f821b42c62b4a8eb54c2b2410a60dad3256b18a43ec608e305a982e8cb7c2089b0b4d826cc10e6178b06a5821ac2cd6091b05c5836f4177a1f93067c9366cb2361fa904349882c3bf217452db16d2a610a617cd7d14a12a415de17136ee8612a6104afe2905dbb64a41592085305a98226c19360a9b0b4d826cc17661fb30439857cc1a9609cb0435859ac123677130fb98312c3d961e4b05c587af41b7a17930fc987b241b520dd10f229646c3f52604905099882c2daa08c504dc96d8c3f2a179905e7823e4188a0b51366982a14194685291ed39474c800a15db057c85e6c100a0c270693830d4f2f98529841a8a48c63920804ec94c214c16a62467044d826cc2be6091b0bc987e4c2fda620b06b8a4d23825354ed0fc9604a6a9da1792ff14c30043f7a17190fb287e74a8b6645b0b46af48410860bf50feaaa385f4221e40e314c36b4134654acfd14c784c17ba5fb1363885e4bd45308010bdebb0a411320c9905bb85e141186096522d98322c3d1609b3043985c6c193ad448f614c20041592cec90b8882244114e16e70f0b82c5c2c020b0106e485e9ce3ee1785046182594141a8fc9064e92b1ccce60a190b0c85b8561921f635fe491ac410a5bfc98429858cc2f26091b04d985dacc0158fc984d6836b4175a1fe705f3b37243fd20a190faa82af4154ee489060087ef418ea1f9d47b095b84b8627f6104338210c17ea1df9547087e643c821e67269a833955b931fd53c5a7372618021fbd064e831d5bd927a7b055385c643f3a8f612b70970c4fec20867042182fd551c21e41269a87f54146afa113c5a8299c1ace64530f337fb263d460839054277b263c260bdd0bc98ca0c8d25cec9840082b25c69209b106d882ec43f620cd7051b824dc3c02170106cb94edc2f0a08c304b282834193a65cf2563935ed269208975fa4858642dc2b0c95c64989c5d19215d70fce859b418ea49734c64836b43e7a0bd7060ea3d843eea7f60dc64c5ead62921faacc64d31c4e9e5e8c985d687d8ce3963f7f20e49072b619317bd040d87ecc2d160b1b053c85e4c1306307edfa4d99cc135a0dad05d682f5c2bae17190600831d43f3a497347b098bf42d1a0bf50efaaa3843c824d350fea828d5f42278b5042b8795cc8a60a56c9a4c28641891e349be53b1e24133a0d650b18a95253a91dd49fc24be3c33a937e4706a78230c2f0a9f893923935ec3f660a9b782499e4b4a930a0d73c4999cccb9e492f25639c91dc9120dad05d6935edef12c148d8a4c26cc1766091b0fb58326cd2f5c149fc7882b243d92f8497b248226c1366091b0bc98784cf4f5f6498429a512558925bb104298262c2d96162b06d585eac12dab24965249d5c43d79ca4992439b1e4d8de4eeed924c20055f120915067c85b5490161ee1050482484c4e2161d0b8987e53589317eb040d826cc3f660b1b6a24d2bc42f2594498400859244e4609714224fc1241b01f8498400a7e243f660a9b6024bc125df12209b26247c1263d660c7304d9829cc12360aeb34bd701262be61ff304d9829cc2ed6597acfc4c5ecc8f29ef89853089c8b5f13f8f1048abed042da9f78996f08350c3ed6ab41067579e261b0a17850fc771e26193a98415968858c5e7120b97064b85e1487a61f9d04eb7ce27ed620a0d71c482594d361e3898564a4a257912e28933399e64ccb9e492f392387754106a1635049a85c64163209191491826b41b5a08b70bdb835dc18ee08773914834ec1676173b2854934d42f36085b052d8576c187617bb0bfd82bec1b3a0c757c7887b25bbe2c68905a8885f4196e0c21048ab22242da9c689860087ef419621fd10f20969ed674209450ef8b2e8417fa1df5279987a33251308c334d878a277912667304d6836b5b9126286de44c5e14d361dc89bcc99973c925e724734d8bc3c43f3a17b706bbb122410ede4898bc5a29843f15c489e5f8b2025ee120b51065bbe3c4122ae0890b6a72226156e0b951fbf820e41a26c5310bc978226156e0b951fbf820e43d460d130bc98246d8a6209b30f7a85bac1705f7098b64bac2410621fd106ce83625f1e20c3b06d4887db761308390f5189c0cbfa5eb0984588576c3bb60bdb0bed85e6c10b60a5b0f2d82e6c10760d3b05dd833ec17f60b87042385d1c184e175b06dd8201c130e1e470f838581da2121eb70bde836742f121713061085e4c1236c53104d9828e45e91d109860082b242d921fbd0412aa02413520b690ef487a241512172906b68790418ea9a0905febe824196e5afd059185db41799fa098b7c82455d41216d4cd04f61c43f79ea098fde82df544121fd5055b82e554342082165d0b4f4344130c537a04879c42eda1df105e685add2a621f9904e9828cd7141f4098fde8314c10421e030b6c827b4128a0add04e98325419720b3504598329350130da97c78720262d920c53054a87b542baa0bd50af485b54a3a631810aed8776c2fb6179b042d8796c10760d3b061382aec3ef6160704d48354557e20c553de98274c196e09dd0b0a9766b57e31ded05c472fc7c7e20b51065b82addf1e20915531878fc615920c757c7887b241b52d9f16ef8c7adc2e261793048d85c6c136608730bb98262c10961e8b055ba2f042d2a17d9047c9634bb3e316c948f882a542baa08550b6a826a4122a4005065b647c743e21fd14578687c62d921fbd04588576c3bb60bdb0bcd8216c14b60d3b0b5d82fec2e8e0c2725248261c3e0e09a929d382b743d9a0bcd0b968248c3d1a4f3305fe62bc62d920831055b826a4860a0d3b059d85cec1282) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a90f5e820c410aa60d8fc9cc25941186c638ec9cc5d9c1aae081f0b4f8293c2f0adc39136b6c4e62e8631830bb587dac19d60aeb04d982ecc10e60a730af9878ac3f560bab0639bbe2413ea096d104d96f8cfe761648e31cdf6e410f18639bc299cdf3f4730a0b248e8850bb4730853691c87dac11d60bb30fd98312c1536bfd8e91cc214c6306943905ca82d4c7efe0c9b1f72bfb23b87309cb05e5826cc3f66176b18c1a7e23e8730b8d06c6829d4bdf594398bdeaec241af9a43984298e78c159208530f0a82d4c2e520c3d23496a0e610a616150fcc8a5dc2daa1df905a99a8c42e661ebce01cfa2643d7a3e8318c16ff6652ce0b52efecc588c6abd9fd98b648314d4d320c5d06ae82d742eba0a170feb830dc3e1e089f0f2f8357c3e7e0abf0b5f85d4d05b28ad90467b4b64193af041776c82b9543b2d4d904328599417de0b6f5ceca61043de21fdf2142831d412862de1389e9c224126a1ddd2b5d970c43c7db9d984d6836b4175a1e3f0fef829142e3239717e6c87ac4830a1e51361168766130a0b850b1785c6472e220354c2087f7bddb3167706b2b5364170a162f4c2087f7c16a2166d063a87b343d0e09870bcd8216c173617470b838ef447b2d8ad98bc28230c12caf058e96cc7e742cee0d656a6c83614135d82d9bf2387b7bf9b30c01043d829ec2f360a5b05cd82f6c2d621eb10fe89e8a3a9b3cb5904a18230c5bc20d430fa18233c3ed608eb067587b7c17661fb30439878ac3f560a9b05d5afd643e3a6f9306d6a7d0410a5bf598fde8218c193a6f9304d6836b4175a1e3f0fef8291418ea5ead58ac85c1c10b609870f238371c2d9a0ced05018228b96b3f0590467b7964193af04137999973c958e72477244935ec925ec4592a4287f7c135a0dad0bd687eb43c7e1edf0522831d562b2162f64ac859dc15ca17193cb19b08c2de2713ce4acc2b25f1e21ec940ac6c56616a2710b0f66858d43d0e31b153c060566122aaf89412c85b53bcb30ac90f8ebc104de6665cf25639c91dc9124d7b2497952143fbe09ad06d685eb43f5a1e3f0f6f82915ef320c757c7887b25f0b2162f048aabe242daac459412cf71643f2aeb415da07716610a60bdd049987af42f266049048d826cc13160dab0bd5825b56491c4598b65ac5243d95f85985a89c42c3d9a16350f438c6c4b8bdc8598665a29841595f0598f5c83275e0826f3332e79c91c9af6492f21e9999cc3fbe1edf04d6836b56f32dd497bccc7e742cedb7998fdeb76653f121fb3054dbc12441361649063a879c415da16470f238251c2f36085b052d82e6c2e8e170706c385a347b2e16cd0421a3683bb331fbd0431859dc2e32710b063ab46643d7a0bdd609482f8c19da16470f238251c2f36085b052d82e6c2e8e170706c382f1ce2463d96e8ccc2b2418ea710b0b17be3c418d21fa90b6aaba642e26099540946ba6617de1f65389e87bc416de1f995c5082e54135da69985648214db382cfe9052e8597412ba0d53060b85f5c106e170f0b2f8257c2e7e08bf065f85f2414521f4f32fb85e14118609650506a2264135a0bad0bef83275d1320a77404c835543d7a166b04d985dad22329d18f44cc28653f1224830f5e6226761329099053b6c2661432099d3339642663f12809906aa83274cce580998b1885c6546320a350672835bc193a1f9d6b8c85f7c175a487eeb8cc30043f7a0a4d0b369c47418ea66e1051785854afa616bd06d6858fcfd764d353fb08210c17eaa8e10f2068c6702321f9d223f859b4193ac5194e8cc77bc2f7a0c757f14858fc1b5a16bd06b5835f410e616a32a0f71467223217bd063a98984145e0d7d0589828e489f617930fcc85c6cb3120878c88cc7af412d61fb3058d8d0630233176b0fb5823ac19d60aeb04d982ecc3f660873053982dcc1916178b06a5820ac1556166b048d87d2c14160d8b04a5831cd64321f55064e87af36433d8190f2285914aaf27e53110083115e832ec190befabfa56831ec19840082eb4169a1f410fda7d0667e4e0800da0cc59b4406a44031c608576c17b6179b052d834eda2d1d819a23f859b53fd21def0fceb0064fca622010622af4842c7e0dad2008700661adedfe906d6832742d79dfe9c8b4858fb3fd37b530bec87abb5fd31f1d1a0c73fa610020ac90429a85a413ca15e50ef282f942ece0d570bab877dc103e0c1f054f85a7c3d3e0c290b298293d3e021785046182594141a405504dba83a42e32d0e9068f82eb43f3adae90b8f8d57c5c6a3cfd0b118273c188a8ee90bb587dad99d209b305d98940c2e160c8b0bf58586c1236088b068187d8c1746aee904779ff54168a3ddf0500bf8835dd3e369064e8b2131dd317bd06be8edc41a06081b128187ecc3eca168b0477828e4f6a5dae98be6829b5b1d2176b0fb582bac13660bb305398322c2fd61f73062582fac18e635410fb18273c188ad4e96674c7d9419ca08ef71b4821bba9d3080112818d5ac1a068d910bd182504487e58d2ec74c5ef47d5e17bd0fb28339411de086f7cb489823a1d3d5690b36b03a42e3da0e98fd69e25381d3171976b4828d42faa1f650672942a4630208ef04378776c10b61f7b71b4a2da412360d1b0b8d826cc176608730ba587e2c3d16f3692abc62da6193a570af9b4c95b4901609cf05a89774bc6d308010bb587dac13660bb306458352c3e962a6ef6b4c7ef43f3a545b322d831d4a7422502eab4c36b4bf66176b04d985fac71e21f62fcb4c20042fd61feb040d826cc17661fb30ba582d2c2d162a6ee8b4c78ec417d9169d6e4af483c2d350532656685a6159217bd0429bbea42cfa1e7d067182b8c2dc61ee304f18345c3c6e0d37046f87afc10fa0acf0bc28230c12ca0d93048d8346c16361f1b04d982ecc3f660a730f598202c2e96162b0bd582d2c3fe6394323c997ae4141a09ad06d682eb41a7e0c3f423487b242fba0c9d2349611a610023f214c3483274ee1198698b9ea21a412ee0c756834621a64136ef893d9d85923a0d317190fce95b85fc52092f0ff7824546e7e) (ReplayFast.packedGroup 6 0x15f7042a9c54bc68b737d05d6bbe13868b0ac90fd09c94c890a1f3705d682674e48e4d7b0524be124cda61728eaa2fb9158042090f0b3682d45728aef850f9b6e5162d921f890b8c94b4c406a0af705878576c4b0a8f85064e85e6c3e520a150f6a924bce2a616d50b4a857dbdc8b1f1d3799bbe143f3a1f36fb22c3694146a16350beab16143f5a09ad06d682eb4161e090f702287e84e4a61f374a22823dc15ee72d306d482b241186099d3923b21649af6492f4fc485ca42c921fb306ca82a6c2daaa4393542651161186099d3923b9224cb9e492f4fc487ecc1b160a6b054dabe2419f2a8390f7b82d95768215f6f022e3e1411ee08c377c287cdc3eca15f745e082bdbdf0b099d39239973dba918f858b649cb4c3e5246d2ebc2c7ae50b0a0a0d69c28369415ca08e50bb2bbde43e6e1ef70afbbe9e42c624d7b05d6a8e03a70b16c913cb829141af2087b053d85e6c14b60d3b05ed8a48d8b0a09ad06d682eb42d620b0f0487820c4ff4609a8e2c2c3275f4f18585d0dc8583bf30b0d850bc28235415ee166764c26a616fc8e1de6e4c2e7f643f4297f8f8c2c5b74fe09b1858bcf85eb552f19185bf238247bc30b0c010b8c8cec3830b1ea70efba5ae3fd0b16c90f5cbba142d529fd8f742c5b2418a69fd90f7285f943fca0c150fb382d5c17ee0a1f064f87d4c19a6eb0504d6836b4175a17ad0fd687c7c163e091f0522b0a15450b0d850b9770a1610c60d3d697cbe2151cf21f072b5d9bd25fcf20a5b331d924bc140e1f2704ce85acc1b6e1719059a7e21610c60d3d697c8250c77a21747066385e6c1ab615db0bbd8301c160e172704ad85acc166a171906db826741aca72472563b92249af6c45924979973c18020c750b4682fd592b21e4106e783564b451eb05864eaac178b0257dee582c2005fa0a0a8105888579d460a1785618268c17060ac305cf9c85e9b060b1eb933397f4172a0a1eb90bc2aa5e4cce6ad05e97c87b9c11ae0ad70f2f87d7df7719505fc8287b9c11ae1e5f74dc8793bf20ba90562c08329c1b2e9f390f6b6a41752f2f60558828329cafbdb105840082b25a5f28e057b3c826c41b620bb10feb824dc112e47db06d2935ed26918e0586cbb9ee3ec0b1de70f6ba81e3ac0b0a0d4d026581614320ad5055385edc2e6e09b7053b87cddb6f19a05e40282275f80ac2056802822dc3c9e0b7706cb85e9c149ec078e102c7c64181ea1b8fe02c5e15e80a1f1904d385a5c2fee0c0f70b487cdbe80bd405040fad6e3a80b08010bdeb1ee411320c990f538369c152e1e970efb8203d500b1f0f47bc720162e1e165f2ec4a7de414edd005844ea8014103e9f00d002c20057ff20c810540a86e37ff3d2f94b5ca86e42e6a1ee7046b82b5c3cbe1f5f6f5cbdde32ff3f2f9050685eb517f2c3f90f8c8269c2d2e17f706078223c1b1ec580c5fcc7b943ece0b5705fb8287c193e099f62c070fe78df2161174fca77e4157ee1f8cefcf97e42e6a16e7066b8203c183e095f0bdb87a7500f1e5f9f0fc83174142e1fd70f878227c3cbe91f90b3b7a7e616220ca706d38239c3dce16170b8bb160323f31e9d5fdc787e62f7a08536c40a9be5edf20ae30b718254c1a2e1e3704bba3be6cfea0b92fb7cdc7dcd3eec0814f80a5ae5d371a6f9845f997db8df31e4f05bb8365c2f4e1f4f0fd382b3c119e0a4f044eb56e3e5f31f8f0488832bba5f31fbd0629827f42bfa17c30fe18208c184616d30f698785c122e0a370b1b82a3c153e0b5f0b9f87afc2efa90f904d6836b4175a17ad1165824fc107e09df04c285e14624609110667643e78b02db7950dc8277d3fb257df04ce878443ced9f798f4eb5ee3def30ae504ce87cdb9ef31fb335f663de614faa2b8fbbce9de52ef2db797ddc65de62f5a9f3905cf69de70ef2099d05db61de73fb2169d068882e7bb6f30801040c83064143283790f738235c143e0d01044082edd3fb21fa111b060de7eaf2dd7905aba75e3baf3ed794ebcfe8e47285ed7986538225d3fb21e1129db7d5e672f609b1065382d5c3fae0a37049b8365c112e0ae52f2390edb32f316a73824a7f6352f3173504f38335c2c3e789f050c8e50c2f6efa3904a7858453fb1fe79b7a49ce6cad76172f06778373d9cf349630637639e610daf438fb3ce7f65ccf209d70bcfbdee3ccf30d11433cb46e52f718679e8dc85a9bf4f30c010fde87a6413320ba704cb87fdc191ea8793339a86e42c1e0a4568dc87cdc15ca171906bc821ec14f6167b0bcd8296c3cb60d3b05ed824ed48f21f9d13a0691e62cda0a6d048794244161e30d76fec9e8b415eda8798fd0b81e42eeee169355a87cdc3c22160ef03ce86e44f2da07984ebbdee380f348356bdc601e6129e95b918a36fee7cf7297b921a68598daf7232470488bdee613be1ddf53dc75ee6141a656acbdcc59ddd371e7b98467b56e34f731edf7ddc71ee6141a0cc332b57eee6100217bd74dcb56e41a020881063e8793c2f0ab5b905cf825941186bda90fd0af6e43c220bb6dedcc214c869a67f50bc9858cc16a6089b3a4587a6b6b73beb90429756e74b7295b985069ae24cad5a5b9b33985e141a9eec296c2087e84ef264848f4dcc7ae5bd72a69960dca86e4788ed1b986b29cdf59082779ad0dcc2834fc8dc1b9ac788283481c658cedf5cd038cb96ddeb9846aa9a643f428eb97b5cb61031d73091174407dae63e86166321a68f11b2d7308010bde87c6411320c9906d382a5c3d2e0bf7040787c3c14faa2b90bc282ddc193a9fd90fd0ad2e345730c9d779ca7f643f4265892c1a83594d21e625f37cf8f21c504e70c0da5cc214c1b0a08d532c499fd412225835394290d34141e1633485c836f4be16089b2d1b826ccaa1a4d9ac85cc59ac12d609b30fd98202c16565074df9cc5eb4141e9f398488a7f63de731eb90bc2be4e41b5a17ad06878283d3fb21fa10f088dd3c2e6e1f9b062d8799410b60a5b328687aec2e760c8b0b4587a2c524609b30fd9821cc1016096b0bf9829242fe20ac90b6485824101209f70b94836a4c092))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fa7050cb62563ccadac4cc4ac779c2f5adb79355a931f53409f095c84aaa614141aa094c84ac2864b48e8378d04af94543f120d6504ceb2c15014a09ad06d682eb4102e17e7768aa5c5411869514cb8ac7ef5a5f21fa70522832c42bb61ddb05ed85e6c10b60a5b05dd85d1c130e0a7b0f83831d43d1a09cd0efa82ff42c061f7905bc85d942d71ed15e97c8250d2a2a1fa705228ef445a0a0cb0ca8ac826d4589e515e97c85a9c2e32a61504a1be054135a0dad05d6822c4102e17e70aed8776c17b6179b042d8296c170e174704c387c1c77a2ae150fcebd8535c2b1fbd697c87c34c545f6158fdeb4be42d1a09cd0efaa36834c2bd2f9460a87e9c148a0ae53ede8576c3bb60bdb1a4085e6c10b60a5b05c385d1c130e0a7b0bbc9e27c3f7ad2f904d6836b4175a0817740a85f9b182b08c304b2b60542cda08b105ed8296c3e0e49b12fa47e056afbe1f1d3eb9760562fce0bad300e7a057e02a0bfd0efa8290c1559f0158fde829d42c0609ccc80ae87142f7a085378f2859f43cfa0ae30b7187b8c3ca60953068b878dc1a6e0abf74f2858c587ca0a19066a8e50c12ee080b0505826cc3f6617b34fec87e85abca55890f088577c2f5a089d266a70f978bca0d3f6632830fc175a5eb94fec87e85abca1f895fd2aba951df1d5e584bb956243c220cc30aef717961b5a5eb914078577d3e7208c305677a7961b0a1785056a823559309f1e5f9b2ab19521ca0dad05d685eb43f5a94e56372a23959dca8ee50febb5b942cedcee58baba93931dcb96e504d88325dadcb0a196d7265b97f1cadae5050cb63938dcb08a7050b87f9d18ca0be6ed72e7f643f4292e5061b8797c2cee8ce506b2b6b14119d92e5de7282b5c176e1f9f062f835956f49bce5f7d2ab395b58a0c976c726b397e9ca32474672c2445d1c9f4e58ba782d3c172e8c64ca72c7a5c3e1efe64d272c227c2e3e8c65068f7e3962baecc6505eb7639618ee8c65043b7a3963dbe0cdf463282b7b11cb0c5d041b858fd18ca17dec872e5815bf8a87657bb28305c2fae165f0b6f8dd8414ee9f3904b5b3de43e9df76585648214d8eca09e50af28207ca249c765864eb2c130ecb08010bde8226419321ea7054b87a5c3bee170f54027cd963f12b56504d88229c3d2e1757056b820dd58caed650bd6b8b1413aded65edbca7f65560a1e110b4e8275b6acb9fd90fd0be5941b0a1785056a823552ff1f965840085ef55cca0899064c87a9c152e1df70b8787c3c14fafe65515c8206418320cd57ae27f9961b5a0bad0fd68343d98ca1e0ed732e699415ce081f0b2f8797df4ca0dad05d687eb418becc650fcf7e997b6f2ad050b4e8d6fb34cb163175e2878442c229f0138fb9a7dcfc8e82d906a7bbe941186ec6506d682eb415beb7a5066f7b197b6f251fcd632c2b55f309cc658be6a3196149ab7a5066ab11942e1e165f045fbbe9388cbd8650efb8207c2d3eefa4ec32c5ef5a5f2e06504be82b9c11ae175f0fafbdde412ca1e4ef032efe95df4ac1855f9c8259416edbfa5cfec825941aca5588f7d2c25941aca9fd950dc9a3c532f1b7a5c3e2a7f643f42f3250506824443c220c111ba782f8417360c5b0bcd8296c2bb60cbb04dd85dec2e760d7b1491afa953b4a0a77055382edddd499da585648214c133a85a5052e85974182e17d70b878597c117ec0390fa7616961002f7256752832041a2e08010564b4be59d4a1f11044885e9d004a08c379e8859e42f328ca57fe26fa963bee09b704ceb64e3dd4b0c9d67526ba96133a0976e752c20042f7a08534952879f415c616e30f1b82b3c12ee0b9304618246c2e361f1b04d9821cc14e61eb30f4587fccb5b192a5e97ca9295f14a173738248230de7a21679053c85e65a94a0c454652c2d45904a0b1527e875296196e0859501282adb494b08010b40935ecc9e5f8a5ef9282dddcf724d7b2497b9224e48e4ac7622c9973c2c920a495f92bab1592b2178ec052c5ecc4a86f048df92ddeec5bc1df25840085ef51e4a0899064cbbce31e4bb13951627dc96103e175f0f2782edc1186099d756282f3df452248704d98322c12361679267687e64c415f325d37ca0c94103e175f05cf85eb42d3ab5b8c192ee8943d7279890b0887784b69e0b9b0fcd8316db10269f738fba9f153e02dfc574dc85e6c10b60a5b3923935eccb9e492f1e238576c19761ebb0b9d85924149229230f3885fc51c4a0ac905b4820c42e52efc53024b5f131c4b0ac90b64826a442fa0da90b6e85ca41ad29fc5050a85b53744bca25068b8577c159e0cc323c972896d3ee71f753e2a7c05c44a7e4706a77889611866ab5516287edc2e321fe10af095a2417360c5b0bcd8296c2bb60cbb04dd85dec2e760d7b064ebcf442cf20a79756287f3c10b2a025065772097a5f20c111ba782f841736179b0aed9274b404b1fd9041c88f33004b0c457fe2c219db4720a66efe2c5eb5ac099fc586ca832bbdf8b16c906d48245413521fcf0418a6b13af8b16d50f5e82a54c1b1a7c5850785eb5830987c5840c830641432abc5053bbaf17c58aa6f8d5e2f4f14103e169f04dbb8b153e01d3c5fae285ef410a60ae30b718345c3c6e3f210405826cc12369fd906c98230cab11f5c58564a7f643f42f1c50f0885844e3ee69f70b948202c13660c8b3286b6de42f5a0abd31677c7172c0a173705538225c176e5a46d0e2c5cd42dce0cd704078307c12be08df5b628286415aa17b77162ac6136d8bf98558c2a9b15c58a17b6d362c35953fb21fa104888253db58b08c3516266b16188a6880f562c5b25a5f20c4505a89a204bd6a083178c2826a3c58b1e114fec68b161002099d4fc4935ede7a21fb30b248292414f21679054d85b043e428448ea62c5c4c2fb21695156f9abeb898b0c010fde87c643d32099906cc82e64134e0ba70b4b8265c2fee0c0f0647833f43dfad7850bbbbd9150b0a0a0d0461825942c62c34571a287cdc2e3287450fceb0084121e166d5da261d1611ee0c456aa26ed162d920c7515bd85e6c1a766fa304d482bdd1782) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1f6705ab82fdc143e0c9f04cfb04d41b6e1e115c9abe4d63e3aab04dc9af6e543dca1f67067382d5c3eae0bf70ffb8287c2c3e0c9f04cf8230cacc5c135edca87b943ece0b5705fb8287c193e099f431c738d7b72a1ee50fb382d5c17ee0a1f064f8267c135a0dad05d687c7c163eccd50b27ac8d43f421e116c4a836db646badd504a182595f5aadb9506db85c64193a1f9d0600b6e543dca1f67067382d5c3eae0bf70ffb8287c2c3e0c9f04cf831d4925e65cf3923be3c5c06a0dcf062282d44da62e0552ffe85bc4eda5e035edca87b943ece0b5705fb8287c193e099f048a85b5577aa0b9b0bcd828ec1992172f0f3887bc517820b957f50831bb77ab0c010fdeb4be5b72a0ce70fab87fdc2c3e0d9f61ea9fd8417ea1df579e070f57b72a08870f2d824ec11920cc940ea85cbb5babdb95636a824d4188a0dcf0b97a1b541b6e09650fceb4be5b72a0ce70fab87fdc2c3e0d9f7a1c9eecc160e08870bcd8796c1736093b0464a07561802db95067387d5c17ee1ff7050f8587c133e1ef10b78831bc3c8264530f84833bb8dab92d5436ac7995f5ab0a9d6dca87b943ece0b5705fb8287c193e099f0461a02952a2992d5edca8339c3eae1ff70b0f836dc2e32e0550bcd82e6c3f3ae184e66af4be5b72a0ce70fab82fdc3fee0a1f0b0f8267c1b3e1eb9052282445fd0a1f1d5daa8250dfeaa0db70b8c88e5c5bc20dcf0b9785dac7b069454ffaaf6e543dca0b5705fb8287c193e099f16f08350c3ed60ceb05d9821cc3c561fab05d5825b5d481bb55e97cb6e543dca1f6705ab82fdc3fee0a1f0b0f8327c133e0d9f682aa055477a20ac30ba38231c2f360a5b06b2924bdc9124ac7622c935eccb9e72470aed85dec2e76d95564ac8373bb2ab16c90629b4be5b72a1ea9060a8339c3eae1ff70b0f8367cb452642d1113605562d920c53697cb6e542fca0c15067387d5c3fee161f06cfaa9541b9e269705a89ce6c999a0805065887f44690a1df51e996a957b72a1ee505fb8287c193e099f06b29c91c925ee4892563b11649af665cf6dca87b943ece0b5705fb8287c193e099f64ac65157a5f2db95067387d5c3fee161f06cfbf365c0aa179b05cd85d1c9a925d35673c833bba0abdb950fce836dbc0ab16c906298218c1a7adb950bf287f943ea60cd3060385c9c2d660b34fbcaf6e543dca1f6705ab82fdc3fee0a1f0b0f8327c133e9094edcac30043f7ab2950b2087c643d3209a705d385a5c132e17f706078223c191e0d8f05c7ab195898a1fe9050c835543eaa0cd51ca187cdc10160c0b05058582c3c1609b305d987ecc10e60a73064585e2c1a9617eb06cd85ecc3c9608eb05c587a6df52ade950f08a1613bd2b5a477d1c85ddc4286094311678583d0d2a5853053682bdc161e5e9b3b4e61a563e3af040fd4ac2b9419ca2de10bbb87bdde0827e53055e9a5e411edb295860085b25202a0c41058882a442d22099106538369c11ce1ee70b0b85c5c3e2e1f815632bc2543f4298950f08824442d4e) (ReplayFast.packedGroup 3 0xdb955142b6e543dca1f6705ab82fdc3fee0a1f0b0f8327c133e973506d2a4255b72a1ee50fb382d5c17ee0a1f064f8267d230a0a0d525a8593c15ca17650472836dc19de0c6f04ce935ec925e72475582858c4175a0ac96dca87b943ece0b5705fb8287c193e099f62208fd3c2daa0d712b1d692d61186fad56dca836dc3eca0cef0fceb6e543dca1f6705ab82fdc143e0c9f04cfb0084193a492f32e79c91db72a1ee50fb382d5c17ee0a1f064f8267df1e2d4c50b9765cd7b72a0bf7050f8267def2a91850506858c5b72a1ee50fb38339c16ae0bf70ffb8287c2c3e0c9f04cf8367d9c6aed350b2782445f26afe84f69af6e543dca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 18 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 19 (by decide)), (sz.scInitC)⟩, ⟨(sz.scIncC 1 1 (by decide)), ⟨(sz.scPropC 2 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩, ⟨(sz.scPropC 6 2 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩, ⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b50 : f 50 = false) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 100, 106, 113, 121, 124, 128, 145, 174, 193, 213, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 100 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h100 : (2 ^ 100 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h87, h97, h100, h106, h113, h121, h124, h128, h145, h174, h193, h213, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 100/2=50 by decide, show 100%2=0 by decide] at ek; simp [b50] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, true, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b50 b53 b56 b60 b62 b64 b72 b87 b96 b106 b124
