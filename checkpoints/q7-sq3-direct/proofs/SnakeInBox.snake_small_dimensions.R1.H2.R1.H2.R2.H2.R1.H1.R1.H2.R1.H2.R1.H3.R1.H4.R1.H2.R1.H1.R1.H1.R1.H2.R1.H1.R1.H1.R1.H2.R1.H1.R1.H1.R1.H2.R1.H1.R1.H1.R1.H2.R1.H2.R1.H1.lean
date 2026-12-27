import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087367299) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 90718904295555)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 112709673787525)) (.fork (leaf 112710479126669) (.fork (leaf 112710479093893) (leaf 119690002524450360552145028)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 25840603750407)) (.fork (leaf 43433863667727) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 120294539230241169366663302) (leaf 1187857)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 79724190736521) (.fork (leaf 88520417992845) (leaf 97316511015053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97316511015049) (leaf 97316510998665)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 99516339626117)))))) (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 100615985488007) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 13745439023113))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31337759301653) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 154)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 88521223397525) (leaf 88521223397517)))) (.fork (.fork (leaf 121506840682651) (.fork (leaf 121506572230805) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 105014032031895))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910161) (leaf 106113677893777)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 29140078338053) (leaf 55528894341157)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 126943852662114104741478532) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628003266567) (leaf 88859811120682653817520134))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 22542605918217) (leaf 57727112241161)) (.fork (leaf 57727112224777) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 97318121824421) (.fork (leaf 128104447402149) (leaf 97318121824393)))))) (.fork (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 33538124898317))))) (.fork (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 1433647) (leaf 25841409253391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34637770743823) (leaf 61027123585067)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))))) (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 134702322573477) (leaf 134702322573461)) (.fork (leaf 134702859460773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 65424767508503) (leaf 34638307680279)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)) (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 135801968418983))))) (.fork (.fork (.fork (leaf 135801968418967) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 68723839311917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042021381))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))) (.fork (.fork (leaf 136617030286625992909299906) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 56630687899719) (leaf 47833655336967)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 57729259986953) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 119310502125765) (.fork (leaf 110514274869385) (leaf 119310502125705))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119310502109321) (leaf 119311039013001)) (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 50033081294923) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 59929625468997) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827939109294114947084) (leaf 121509793849541)))))) (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130305886871693) (.fork (leaf 130305886822541) (leaf 130306960629901)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))) (.fork (.fork (.fork (leaf 61029271330891) (leaf 61028197556239)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62128917192783)))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 140244250521373594172850320) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995624981))) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 51132995510293)))))) (.fork (.fork (.fork (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007239381) (leaf 121510599237781))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 1761367) (leaf 52232641470535))))) (.fork (.fork (.fork (leaf 52232641470487) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 122610110881943))) (.fork (leaf 135804250415255) (.fork (leaf 142057860602720521998090390) (leaf 119311441764553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397308512430458568856) (leaf 142662397308512430324252824)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 140202699579599) (leaf 140202699514015))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051153))))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))))) (.fork (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590605))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230478))))) (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856913489)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975031351))) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393857718) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777))) (.fork (leaf 141303956300009) (.fork (leaf 136905775456473) (leaf 152334099125940578825339064)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747)))))) (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224768221) (.fork (leaf 139105067245757) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 154147487882384119948886206))) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4260103) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4342047)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 4358447)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4358455) (leaf 4260159)) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4309327)) (.fork (leaf 4342095) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4342103) (leaf 4227425)))))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4260199))))) (.fork (.fork (.fork (leaf 4276583) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4325759) (.fork (leaf 4358527) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4505991)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4456847) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4522397) (leaf 4538781)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4522421)) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4522423) (leaf 4555191))) (.fork (leaf 4424125) (.fork (leaf 4456895) (leaf 4424129)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4489681) (leaf 4407763))) (.fork (leaf 4440531) (.fork (leaf 4522451) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4506085))) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4506087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1925131) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 9664421904))))) (.fork (.fork (.fork (leaf 14698020880) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979))) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 14698266670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206)))))) (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 1925179) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 1925187) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512)))))) (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326)))) (.fork (.fork (leaf 1925211) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 1925235)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 37716295688) (.fork (leaf 37850546188) (leaf 37984780302))) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38656098346))))) (.fork (.fork (.fork (leaf 39193231434) (leaf 40133034092)) (.fork (leaf 40267268206) (.fork (leaf 4964915) (leaf 5046879)))) (.fork (.fork (leaf 41478251061) (.fork (leaf 5128809) (leaf 42149421623))) (.fork (leaf 5145195) (.fork (leaf 5210739) (leaf 5227125)))))) (.fork (.fork (.fork (.fork (leaf 5292669) (leaf 5309055)) (.fork (leaf 5374599) (.fork (leaf 5390985) (leaf 44297167421)))) (.fork (.fork (leaf 44834103871) (.fork (leaf 44968337983) (leaf 5489301))) (.fork (leaf 45639508545) (.fork (leaf 5571231) (leaf 5653161))))) (.fork (.fork (.fork (leaf 5735091) (leaf 5817021)) (.fork (leaf 48458424905) (.fork (leaf 5997267) (leaf 6079197)))) (.fork (.fork (leaf 6161127) (.fork (leaf 6243057) (leaf 6324987))) (.fork (leaf 6406917) (.fork (leaf 53290852951) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x9d72e0422868094259c6451701cf01d96077e077f83da81eee07be2e0981e490a2c0a2703e023d6980af44f6b38c8a2e039e03b2c0efc0f6a07bb81ef8b7c28b0702c35bc6ace3228b80e780ecb03bf03da81eee07be0250947510ab05bee42c314041b7ee07924da79de0ace3228b80e780ecb03bf03bfc1ed40f7703df5be3ace3228b80e780ecb03bf03bfc1ed40f7703df03a9db7af3e76a27a86389edb59c6451701cf01d96077e07b503ddc0f7c1de042f7510cace322c18160e058403dd21ee1b76a0792428896719145c073c076581df81ed40f7703df1103c58ee14bc2147a335c19d60cfe034101a70b38c8a2e039e03b2c0efc0f6a07bb81efa8dfd67191cf60eff07b581ef81efc098f04ef021f8a376dab142f401830182e59c66dd0a28980f8085a102d05a77ace322c68b57207c042d016d58b38cda04079bb6d94b7248dbb43680367c0e316d16090a8c864643a2db8a0c259c64248828b80e780e7b076583b381dfe0f6b07bb81ef81efc048e032716d8d0da006ee0384038acb60a94a544d3a2d780cfc8cff44ab16b8d0cd4066e052d81478147e0d9a036483d2936420c9652968331918b63d6a1a369cdcb59304854643a2db8b38c8491048f019441b3e0e17071701c600e4405b6b65f50612ce3228b80e780e7b076583b380efc0eff07b503dac1eee0f7e27b5a86c0b0bad8031eb550612ce3228b81cf60ece077f83dac1eee07be07bf036f920468da704ab0377c4f6021a607a523d690a3c34a91b6f3cd28200a321d0c1250612ce3239ec1d9c0eff07b581944b63e5a1c04132269d86c689860c11048545bda321d16dc50612ce3212441cf60ece077f83dac1efc048e032701124152c08c742b22155015f60b9a6277a12d016bc84d44c3d87168242a321d16dc50612ce321244145c073c073d83b2c1d9c0eff07b583ddc1efc048e0327036ec0ddc0e060384038ac294a89a745af02558b5c6851e051f83d291234a52d023b168387ad56719145c073c076581df81ed40f77026f21118118e84562d69213081eb48524029a3600ec2ed4184b38c8e7b076703bfc1ed60f7e1c258bc1a8e6d6719145c073c076581df81ed40f77068da1a390cd0066a066781a000ce00cf62c0d99a4ace3228b80e780ecb03bf03da81eee07be841f50612ce3228b80efc0eff07b503dac1eee07be07bf16a1d218685f405f501c610f8086d005130fb300dc00def072381215190ed9c64517028d80a38073c076583b380efc0f6a07bb81ef81efc048e032702c6880ae409c0625d141ace3228b80efc0f6a07bb81ef8b3a207c042d081680b4080f3765a7169dcb4a6cb49991704854643a2db8a0c259c64248839ec1d9c0eff07b583df8091c064e02870287c1eb48f4a50d8094b50ddc8dde46efa1b400da40da706cf8385c1c5c0709038b036f816bc5a1c422482a588fa2231eb38c8a2e039e03b2c1eee091a4200a1215190ed0612ce3228b8146c0a37028e039ec1d9c077e077f83da81ed60f7703df03df8123c05b2023b014980b74aed645ab814781e94da0e07ad294b50ddc8dde46efa1b400da40da706cf81b881bec0e17071701be01b7c5a1c42070259811f609f7463d8a168200a1215b38c8491073d83b381dfe0f6b048f0d7f15e2e882642b881158463d6719145c073c076581df81eee07be1b61b600cb04b5f9a080284854643a2db8a0c259c64248828dc14740e7b076703bfc1ed60f7e02470193867161e61022c0231d089259df436801bb81c5609a745af0130012fe08265c2581b450ac886d22277a37a815f413a2080284854643b6719146e0a3a073d83b381dfe0f6b06cf81bd0104c897f432959c6451701cf01d96077e07b503ddc0f7c0a261f6b0d926118567050f10078c04eb81286931c1005090ad9514209021fc110e04440222839981cd40e7a073f81d180e940e9604eb9669c0e6284a202c3166aca15c1d060ab04f64431c165fa285c22dcb33a842e2cd0221f81cdc84a1af45074142c281286857566040e98c2142913a1560144c51015f661583c160c599142f75982873722778118e8dbb46df21b401b4e071806ef9418484224057039ca39d980b2bb76329949c60c70597d0250d10c84c7cf7ba83082c18160e058402c281d111d0c87414250965b5209487184368036ec118c853c118f596a073721446ca942deda0c209de028b0231d1b7686de46df2408d0da006d206d38385c0e30070906ef8269db2aa0b9a42aa02f2c2c042ded0a940baf15d751c81cdd5945473f01da80f0007b407c703e3c1f2c09d727c4a1618a5c43aaa16f48c86683096471170e05c40308018440c240c260324019240e900ee7077501f7813ae592d425101618a020842e222d218e281e41d690942592403ed35cb81f5685842c91b4898e7ec2c1ec9041e610a224b1c0f311c1603e834898963e1e6213ae5795458302c1c0b08058502c316300b20e590d2c87964311dbf64260ecc57b11d4d57991d5f590a42335909ac8401286c8155ea874d41cc81d1607304743b5cb03a15634088b4842e2c7596345b1c88a1a2c7b21da40ea88f866b9607c4ac79a6ae8a5863afeb1da52c3215116355144e0a2a42bf58d62961d8d583b881f180eb087e06c6b02898a5863cbab1a2d8dd43b481d511f0c87c44513566c851314b0cb1aa9aba2c6b03ad8b1843aae10fd5e7e1d3e8f2b479523afeb9643bbab9bc18e0b17c0754075b03a6c0eb00eab6c6296309131e0511a5430a1a028b14a990ead41847c363a7e1d760f0fae7b04014242a2ded190ed0612bdea119808d408d6046b812400ecc07690775810401dae8eda43b735ef9131e1aba04ef02fa80a2c51bb6c45a1438143e076447632de90af8409a7426102e690e308719438d21b400da40da706f7837dc1cae119c2c46877b1194e8c7b39fd0521061f84fcac2d96174b0fe8d8e436421b250cd00cd70337019e819ac0cff3349587503b0b08c40ec8847827210db0d16ae0a3f02fe347c85bda3219190ed0612c2603b19af84585f03b22de90134e84c205cd21c610e32871a436801b481b4e0def06fb8395ec19414903770db0e1a6ca2290d395816611881d85b09e8d36434e219a019ae0cfb0340019c419ef606eb08a0ec66c12832190a3c0534452701498192cb54266f30b7b46432321da0c257c21bd20269d09840b9a438c21c650e3486d003690369c1bde0df7072b96094b0560534452382938142c8c964318af9386432321da0c20a3b051f87e2827e436391b1e86c94334019a80cdc0cdf033d01a0419fe581913e942b7848d216c80a4d017608008764423c1600cafee8d8e46c7a1b210d92866803350335c0cdc067a1e2ba34bc1a4e0cff1e693cba869b21a710cd00cd7067d81a000ce20cf70e5ca24690b640a4a80bb4e42076335f81a0c209e62bf301d8508b0060602600269d36828dde4290830fc0da406f809f90c864292014d1147e0c96462dbc6585bda321da0c24e42076335f0817348718438ca1c690da006d206d3836ec0ddc0def06ed837a81bcc0e5704d3a26ac131cab34422c029b80a7204e8427e23038fc14188412ce04d44dd309faa8e48ebfabcfb5ec4af68d7b66b9621f181f7d5eca1f6c07c4af6507d607c31489abd743dd80f72d72c1edf57a1421715e90af50876c6b970edbabd315e8879555cb8af443cae1dbe0f2e4288d29ba93f23b7ebce43e781f34d72c1f375226293f34724797416900ee00faf6b960fa7825094454aedc57626bc323a281dbc077007c583eec0f9c9060691301ac59f501e5aaf088916a2030c866bbd15df5a2028a2f028c03d9d3a243e5c1efe0776a27b06382ba095dd51d9e0f67a2195101476503dec0f6cd22603c8b3ef15634100116f4d061040d02528129604a6073381d701d760efb0787507aabac34041085c445a6bab218e00e7c0ecf07b383e2e88643abc1d4d440688b486382ba095d3cae908eaf688cd010a83081d240e608740680833bb010de1cdaae8a8f7b28de0ea6aba1349f50ee95cc61d35443208cc073203b301dc288642c1c0b08058603c2a3c1dae5c1d3a160e058402c303edd1f5cd72e1d6f04a227e2a10ba8de42bbc161e056a2b362286814cc052e029815c7d1f740fbb288a81f390a2252260f2d571847bd03deca22a07b64288948983c8c2de9a0c2570e45c501cf81d9e07c903e513e580a223c9aae0e874803a4944540e80851129130736a83095c00ad8a8f1728df33b600a223bbe0c2056c66830814440a1c0a1f03cc21ec91eac89de291309fa83810229055f32a444085c1fa6443b021e855ac8d9f4368a36990da886d003690369c1b5406e006e70375c0ddc0def06ff8389c1c560726072d037181bfc0712071f0397c1b940e57070f0563c233856cb4311089550895476e16dc5061058b816897d5b507a144c3f1aa0c20a26028881438143e5115297235af01f8f3e9e16f68c876b5a34d290c280c2a03cca2fa8d8042de9a0c254f72912b3e6c085c087b0e5ba21dc1d7c219f43c82367d0da28da646d5a8c89a21486d003690369c0dac05a102b101580157e06e006eb837bc1bfe0708071581c700e400726072d037a80e180e3e072f837281bcc0e57071b846701356544646afa1ac10d62866803350335c1ab40d67067381a140d1c0d96067b959b9969c860c060b92d6967d20b5705c5ad1840bbcd3f21e3cb06daa5504a12acf11169085c55a92afaa21f8396e887706cfa1b451b4c86d003690369c1b760dea06e5037982b1e56302b19a3219ac988b4a05a583a281dbc0f0e07c583ee88d221e5a0800d6472b17a10280e91591a0e7d581e0800d62f4220011040884073669a8017b88594427504cd225b8a0c209ab252c039bd08b027c2697184e687df83e5c1d2f58be1df73a6208008b7a4643358690b880611030903b9c1f8c8798463b217b81b0e8d8b4363219a019b4066e06678345c19f48b76ac2a8400440b81dd98544be46ac1a079a477790a887dac19a4466b253ae14cc100116f4d061294da252812973b2e08008b7a42a00150817140ecf07b381f24080a040807cba3c990bdc55f861b40cfb848d2ae5908ecaffe08008b7a68309418cabc48a7f02a0015040a840b8a039f03b3c1ece07c90202810200b8407c142c2cf3685b7156dd131e1fa6443b0fc901b3e8da65f710fb80a5cc41e8288a81b401b4e3eef5f6b10a88817040bf06dd837381c4e0dca02422241d2b1e046c0af2156fc168e091a556b0da0909310276090a84924a4f82d6c1234892b6974828ec29a556c90e9007d043cc22f795f34fb887dc052e620f4156ac0f34bec20f291d562938c416830801d240ee80f1707bd81f281f760fc760f4a21f8a5861e6616f68c87431c14d150ab053a22ac4a29dca6948610030a030a80ee80f1707bd81f281f761b0042f402fa88e601e6616f48c866abe22e1c0b8806100309030980c90064907739489896521e6208008b7a6830954290a80054205c503b3c1ece0f8b03e50101408104f960793349f9a0c2042e043d872dd10ee0d9f4368a36991b5686d003690369c0dac06e006eb837bc1bfe0708071581c700e400726072d0376c1bd4070c072f837281bcc0e57071b846702094551913e19546c1eb6ceda42b002afc1356553d427701e717d3e0f4b55cc54118242a2ded190ed0612a9501e717d3e0f4b6a0f231ec0c420c3f05cd2329d0c0a0a560665a14f916d6d1f616f68c876830811600a5228984274214f909880c0e05cd2329d17f60521065b5434823c13a14483d418414ec0a6b0515814501e968f5b44d58255c84f8079c4292025bc3820c69e132d040045bd34184a9fa894a04a581d701df60f0e078b946f99db04ecb1ddf53f62a7b948981d7c079103cb54a485bda321d0c280c2a061582e3c0b94064c064f01e650a2c09de05f5021f85ca227ae0853af5b89f0236550bda82cb81b7686de426a2269d18fe86d00369029bc0a7406e206ed01bd01bec0e17071701c880dc206ec037c01c240e2c07210200a12150c120b6e2830826ac0bfc54bb0413352b1107c0449050b22bb911f6891b16bd04014242a182416dc506102070115810b4097f025b2182009f8858244732246c2db41005104c958044c7220f85e1004e8457d0564a83094898a9208a760535828ac0a282e51078fb49f9085c1cb7443b81b45135606d206ed837a884f83e9f1e3d50612912a10b810f61cb7443b8367d0da28da646d5a1b400da40da7036b01b801bae0def06ff81c201c56071c039001c981cb40dea0386038f81cbe0dca06f30395c1c6e119c082509f0c6d20222b2a3108c889db41345478fa1e41189e04781a243cf685bd341840ac00abf04d595118a8aa879042fe02fd86d868b8b43173cf6a830826aca88c0790423c0241d0cf48cf743340335c1b1c069c27210db0d16aed60e16f68c876830950cc1e3cb06d022c014a40a7ca898427421310181c0b9a4653a2fec0c3c052104b50bb685bda321da0c209be1f4f83c7da822541e463d81884187e0b9a44b58329d0c0a0bcf452b09b4d1996852005b5a35c85bda321da0c20c7f431883198194e8b9a429082fec0a7c8cba4a3c232e85bda321da0c2046002309500818fe863106330329d1734afa845fd82d7c2dbe2bba16f68c874304941840c420c3f05cd217f8194e860505773099c2c14263ca7b08a76027713a60a7b2040069f122338119e07740407012180ec0d22557c8a19e90cd00d670a5e4761a8e710a3d19ae069c035f14f68a44a842ea76d51d00f4553d6190d0c8669e9a2d2816960ede8d2353a6274c14f3d0ee94722a44a842e0e5bb4ed10800d061294da2338119e080e02430bf710cf4867c4334033681ace0d170a5e026698ec2096e03b0211600a52a262881e2c77a55151c84763abf710cf4867c4334033681ace0d170a5e0266d1334895a04bb1eea8515814509d304e64a60b040042050205808800441022102458122e074803a4948980e6cd34a29a80b9449e3850612912a10b8396e887706cfa1b451b4c8dab436801b481b4e06d606dd837fc0e380ddb06f50395c1c6e119c08251439da6b25372119113b680e70873a42370147812aeb9260ac00b7b4643b418413564a580737a11604f84949f452b8b8f90a7ca8984274228ec12dc04c40607051ed17348ca744ab02fec196c2eda2978860c06b3a19a00cf40d1b0483b4d3808f01cea09dc4a581cdf4a5804dda39bd14769f3214ee094704a31489510f6b92aa6268a77029e0563d1b8e8dca43680369c0ddc0da6038d14cdd0e9051150e810b7a464334184a63a8585288aa8be1170e061003090309c1dce05e815f727e984a7627b018380269d0f648f5643d0a25b80a48050249e91c1083e701f400f6c0782076b01f040fa24f9869112263e981d4c04a22a07ce03a001ed80f040ed62886216140f8207d127cc2263ca608d1ce5ccd522242170aff694d42de9190c8b6e283082e1c0c200612061381d201dce07d055f32afb90bd0051604ef08b25085c1fa650a9a367d0da00e27058d26e1824b01498293eaf8a0f048585a37d07d19f170a57293f040145bda29f8150c0a87073f01da00f0007b407c703e58094209d727c2b4759160c0b0702c203e291f0ed2c94288828981e4ed2c10f9952c2222d21f31085c087e0793a17ba938d4af510fc0bea04ef0d9542b243c9da39c428f466b8b1dc4edc27ac13d4033ac0d04069c036414aa40b748b5721f3824690a6884761644471d82d931ed84cd34a544cdd49e0a4f8d2892950a161a7b8541841d540eb6074d92c6d085c51ce2147a335c19fc06b1163bd28d85bd3246412b4497305c5a14d10bc004d91837091a423b016c88752b6ce14560514293e83aa81d6c0e9b03a921d45a4fc842e28e72e78a830cf1e82c3510c875bb11690b0c042e9f8b0638219da17b8085c233645838161a137c1001851ec2a22165109d419ae04844483a2669133686c8020c81098852c206e08028b7b42520253c09500734073583ae80ebc0efe03c081e24a49a07786927a17b80a245241445b909ecef041e39a41cb87a131e522942ac1490114340516051501e391deecf50610b0fb32108d48fc74f548f90b0d3d42090a8e9e4db70277809a086ee46efa1b401b4e0dc706df0563c9ea08b060583816101194878643c2222bc5670124a1e0c85859e213ec20e835061a165506102ac13bb2720413b0a43ed1d11edd51da458302c1c0b08058502c30bb551f368f9a43a081f441f3c0740076b01f0888b4d20c4a5e21446207d47b80a22520742771474079d54184214e8dbb46dfa1b401b54072a03808467058ee428f648c925cc19ae0f3a4675833f80d04069c0364014d114764715029f214a43d75418414dc053c02888b1dc851e8cd70675833f80d04069c03640b52492e61b02079d214d1926247150f5d0b5b46d5509b03a081d001dad3d860f8485859f130f6e42c28fb0a8814161679f414449232c40f297950610463a2ba908ace12e0a222c772207852f0851e8cd70675833f80d04069c16a4c9ce873383bee775d41868d5c1005090a898f28b7a1198123e0490039903aec0ecc0770040f0104088b4863828d5510ca81e4fc585bdb4184160c0b0702c2016140b0c076e476d23b5d1d36a1e904ef146411c0c8705438321b401b5406d6038c01ca80e5006f108ce08b31184c2ded190ed0610565241140aa80b9a438c21c650e3486d003690369c1bae06ee03930376c1bd40de6072b8269d09a889ab08ce012d90c848641461f8329d0cc806310663853ec4c741215190ed11d4517028d80a38073c076581df81ed40f77024701938a27807c0689ea2c1c0b08058502c301ee90f708f6e4753a277813ae506128a713d956ca021b027b5ad0fa05fd41840be810c3438c21b400dc00def0723828987d980b1a0625908441e9489f7427e225984734275e7b2418e0a204d061058302c1c0b08058502c301ee90f708f6e4753a2fa813bc439e50d80ce2c6ca0215c07ad2275c1e6e8f4a67b5a34d90d388668066b833dc397288da97055061222d218e09dd9445a1d140f0e07c5d01fa88a21616857d41841f3c4ed903a001f380f6c07c104ebbec1a8849441ca2054412a15e8f6aa2050a7e03c083daa860d440513af3d4213af3dca0800d061286ca205810fe04400399039f81d1607490403010180e80d0ef4276027680e6cd0b20e615061287381cd9a1d2445a60cdceec8217021fa86e4263c0a2250e317b70e97a830818e09e3c842e0c3c02ddda1b616f2a0201cc216ae05b143270400685e2263c09d84f8928609430d119e046902888bf710cf48cf743340335c1ab40d6706bb836380d6206be0a5e2c0ba7afa18e27bdd41841cfe0ecf03b481f1a7cf54184a1668a7e073f83b3c0ed207c603e513c587934275da0fc21f888b486389dd90558283c14288a14a5079079303bbc1d7c073603c8cf34825203bf80f033c4209d8509b425201cd01d740efe03c0c392820022de9a0c25087453f029fc0a80054102a102e280e7c0e7f076781da41ece07c603e501014081005c29e6d040045bd341849e7c894a04a5812981cce0e6a03ae03aec1df607800787cedd84c7d076878703e2e831541c11cee076603da03dd813aeccce0800d06c42050205a788541849dd64f10453f039fc1d9e076903e301f2a7cb43ee9f73c7ef67a242ded190e8b9702e602fac0bec0bee05f781948194c0e8e074781dc81dcc078a03de01f200fb807e105c701724a07a8b060583816100b0a05860b7ea1f651f548f9f43aca13a809d8158e443f0f2f84ebcf868437810e0a0685030477503e580fa0ceec0f31046603b403b599dd83afaa05c87b49f0b502543b306425199e8cd643340335c1abe0cfe327f502347bb4fbfa7a1a14588d1c0f9e9f330ede03b803e380fb80fbb0487841811abe86680667833ec455e192b082ab1a383cb432199fe28b4a05a5816980c940e8a076f03c381f160fba0647041811abe86b04358a1ac90cd0066a066b83368199e0d5a06b381b081aae0cf7033c13fc90c71196282dc3efe9fdc891603a4308f85bd232199fa28b8702e201844184c0649077382df80b8222f867f02144511fd3f741f8c8a264fb9063827e902f7d0d7286ba46bb219a019ae0cda0667833ed5424ac790484100116f4cfc5440d012901294094b0253039a80eb80ebb077dcee1a7dca3b280ecc0f6707bb13ef87dc61e464fb48d674334034d80a226eee0800cfa6420601198119c0e66075d03b2c0ed00edf03b901dd06720077667d493e6875f52a950b04335d56ad3e643cd511dd14fc0e7f03b481e041ed407c603e401f2a79e53d910c713dca7c373e620a2c3e1b7d830794428b4f8ba7ca0128679e42c18160e058402c2816180f888f8643e0b3b3c3aa43e7c7d821e5214fc076807b5812849ec8863827bda263e788c1c991c9e86d006d38367c1b8ed3023bc0cb1a2788039b80f320f27079783afc1e5d3c8a9eda2f250f252b154a5e26d3cba04263c9e21142e671621b01b2803cdd1eb4ab3a1e950b0e94474f6260f887c0a7ac4f5f876b81f0a7a34bdb80e980fc7077701f880fc007cc9e6b4f5120f883f1c1ddc07e203f001f3278b507c43a653d21131e4f10223b877819e9286387c7341f10f1d0778658d1de087cf81f4679fc15618f441e641e5e0ebf07974f3587cf4f3c82ac02f798f44100116f4cf16279aa15000a847cda9df6321a9e66855883cb4f244276014c80f28b3be03cd33c79085c28a44ee7064183348a22b067fa6534edbd3c890c70bdba9e2ecf1a278f0bc943ca5390114340a2b028a4ea382171142d96348cda87241e6a131e09d72785911459e1e341f42ac3e2185bd22dfc0b841ee21f2f0638028b13c1d0ab1173a08008b7a46432fb0514fe054002a081508080a040802e101f059dda28a843512351d0cd00cd706c701ac40d7c0b7742de2307d183c8660350905e8572305588d1d040045bd220680948094a04a5812981cd4075c075d81df80f000f0f03c503c5c9d9646201ddf1ba7268b468e0f050b060583816100b0a058603c2a3c1d0f04874e443f087ec88b4851681e1098f027613ac50b0a0782675e210b80a2228014344a345d0cd00cda067d819f1409511690c704b36450d028ac0a280ef643be2f3490cf4866883e72be8028881e09960485ee078db3aa1085c27fb50034b364515814501decc20d0ef90c86674c13a4516940b4b074503b781f160fba03cb213b2348c39dc1d940f6707bd01e4509d84a293777040045bd33a110a800542039f03b3c080a040807a5a3d6d79a4ab970cf54e7344ed016189cf24e7c477381e6110de9f7253588ebe6552afdc839b2bd110e74886f0677a11e0c3a5393909d80b7a4643339a90c240c2603a403b9e594d39909ca08738439d2f34908f1392208008c8644670233c08d0046903b12bf711d8e867a467b219a00cd40d5a06c7034ac376e0c9642d88316c59bd103c2978b94e0f300f1f43c8211e013ae3cd2433d233dd0cd00cd706c701a70190cb4485693469d259b03c981dde0736075f01e440f3004a1270506418621e44770f2a8686d1abe86b04334019a80ce80cfb034001a901a9e0d5a06bb836380d980d96270ea29780a6431ea42d9011da5a4410013bc0b40f0567111e56730891a42d8078dc16ae04760dbc31189363e88db02980296c1036c1fb3a6b0b060583816100b0c0f2b479523a7d080084854643a275c99fa27ae1b2a8880420944dcf078f2116094b4852c02948295c148e0a6a053701e41205e850e023c036ed0dbc86d003690371c0e540dcf02492329d0894065402d706c841256846c0e5ca19e919ee8668066b833ec0d000d2e06c701ac4931e891a449ba212974f53489092c05b20293011d89b768b5702fe028fc0b74cb8b035821ac5851c866a066b8339c0d0a068e067bcbfb8643336510c180c1725bd336809b48866806c701b30192c8cc6465d8313c18b64da7669a83c7d433e051e7a55102f65f8a7e046ddc33980cf40684068dcbfb85bd211b811b64b8243340337c19cc067a03420346c9986088f998f0c864643b2d38991c85ba42d5135b111b60590058d92e0999620668064b235581af40cbb06030306d0bf04d75246b1231c214e9e584653a14e41b8e8c3f065d21b4072d412151b7686de436801b481b8e0dcf038488c582494321999384d32465d9356517ec0c1b46bd235ed0d7c866803350335c9704868e067b81209856e853097e90b7a66aa219a01ace06cc88c704014242a2ded19be067a068d835e80904c2b76617810e90a60050e04138bedd0f2088264555015910a940b9a4633134d4205ea35a06dda12490da005200395046726384321d2b1eb0233601040145bda3219192c8d8e6658a19a0104e0d7a04132306d15540bf602b2274dd0a948d46190ccd1d268f22938ca8534723a5c2d5e5dfc305c9a328b6f977f4d1745abae9f8200a2ded190cb1ea433f233fd0cd4066e06750343c1a3e0d9a0364832593eb00cc64dbc2316c17360b9a42aa01591152c082642100229a5fe41001190c853c053d014e060dacbbf42d502d5c16de4ca842370236c16360f1f65c1219a019be0ce6033d01a101a360d5f06bd0223c99a831ea480a2bad80cfccc8b4477832590cd40c1705270347c1ab60b3644258213c4e5c2de9190c84960293011d898f4104a265883259180c4cc243061330c120e8530026f21741a30d30bc21d42de999164c5f060da2fd898e00b8b425901ad11ad689b74335019b80a600681066d90174cd2410011b1e86c843350335c0d020cd6049ba114440dc321998304b4e264582469092c0526023b1323998f4104a264c2301898528c964e89867aa649a19a00d004bd442260937866f819e81a360d7a1758cc86878fa867c0a3cbb5a190c8cff63a0219b8149c64c2092c0526023b01209856e853010cfb30bc0874afb76638241290e30871a471ba1b401b4e06d606dd837381b940dab8e950b7a66243317c171686b4433501a04126e844c2630236ed0dbc86d0036901ca81cb6bab2989c1216090a8b7a45db83168198c8d9b46cf2335c0cdc06ae035c0341c5050893742f101130917a08c66463811285d58849248680e5a8242a2ded190c8c964e9ba363d176e066a0340835bc126e844c04df922f4118c949f422502aa809248dc746e521b401b4e0e06038d2e61820021144108c093744e5a7d80683432190c020c06064b323501b1e891a4335011d80d420d5b06c301209856eaf47028703179414432190bd0060c060b92fc50cd00ce6033d01a101a364bfb423b011e011de31ea433f233fd0cd4066e06750343c1a3e0d9a036482298192c8a4e1411025ec4e5c2de90904c2b742980287c97e8088f67a5040044158105026f42de9190c8cfb03400359c1b1c06cc25c1313941234c3e7064b22e2d092c0476066321740126e8c5b022612f610a60051e25a412f5078fd2f2097a80f1f50cfbd2a8242b2f38118cc8c7022506ffe5ad436ed1b7c86d006d381ca81c9f2d6a080086b04358a19a819ae068e067b813790828120a08008c8665a821830182e4b7a4322028fc97164ba44334033ec0d400d5a036112e091234840202d90149808ec43b1029a278e80a1c0c5e0553282885bd233980cf40684068d81a781aac0d5f0365016e967d205b20dbc2c7a90bbc067e4335033a81a3e4b8c04e5a14b8856ecb3f967d34f2114d046e046d92e090cd00ce603420346c0d9433e968c304004667833ec0d00081b448d223bc08a2b13a16f49b2102dd2357d0d6086680335033ec1ace44e525b22339c0d1c091a45c5a236c111e0526023b12d210ba0053009bd0b7a46432359c1b1c44e5064b22e2d0b62334e4e2105ba86432321d1b1c06cc064b232ec0b620cc64653a313d3f5d2d300b7486b249ca449482d90c7a936428a3f88530d5f4358a88ad0cd00cd70340019c419ee405d856f05985d3f0a3f02fe0cde4618c0b571a308121180be164a16f48c86427612c6d170e05c40309030980c9207480773812840a2227a8082c216c8386e8d5a46ada19a00cd4067a0334a767828889ea0440a41624f58450e953d2c663f8452f208008b7a6564a20681294094b02530399c0eb80efb040782e187e76051118878cce89604cb05445b821bd41041d3995e81ecc9603232c132f0674067d81a001a3c19b3435821ac50cd40cd7067381a381a2c4ae1132d0c8645fd0450d5726060e46afa1ac10cd0066a067d81a801ab40d8e034702469154c28b7064b21979414410051e0e85890fa5b07cc4f6a8a5b03be217e00c143de424f0a1de508982b184277014a415de49310465236ed43ce86d00207103882888128495828e77076503d9c377694c3558d040045bd32ae90a800542039f03b3cf9b410012e0c180325528bf70872484400220811085e884a580398265d422860e6f4743a1d0909dc058811008412a543c19e919ee8668066b8359c1b1c06be2dff0400458302c1c0b080586251a21024081408160220011040884091603a121cc11d0eca8748252880509dc0e6f42888128652c41215190c8c8742508144494b00e6f42770116044023655252d2291c14d40a6e0296014a414ae2b39439d236ed0dbc8478036801b481b8e072a06e781249194e844a032a016b81256846c0e5ca19e919ee8668066b836380d380c964e080316de2d42ded92b4321e190cca4d46b3a1ad11ad4866803350335c1a360d1f0364462c8643252f0947e8a5b0527129050bf80bf6064b274dd1b1e93c0864109bb4873473185bd309fc1716c2ed468da1a390cd0066a06c7034dc1af71d42190cc7b92510228bc0a300eca077d83d9c09420511029a234d90d388668066b8359c29790a3e15968aca42a53cd8820023219924004a10288927fd102e040c04670233c08d2080717ee219e919ec8668033501a301ab40d8e067381a381a7c0d5704d50223c85da1eea42a40164916de0b5718940b37820022de916f68c8764b6b27491294094b02530203c1e0e878543bca116009dc22011b2a927b1148f256a93bc280144cba18308f768668033a033ec0d0008a70994228fc12349b2136510c864344a1a291a2c866803350335c1b1c068e145b832590b63263e93a00f8692d749cd03e2496ba4b9c95e820022de916f68c8764c5229fc0a80054202028102016fe05c203ce213b808b022011b2a92154936e8a4724a012560d8e432190a688a3b028f028fc1e969b2115cb219a00d120d560360030ec164e846c24c7a335c0d1006ae15ca02cd95d6c0478047f83259097c0f5b465d826590a52493104ab06c71874c8dbb436f218180da006d211a323718675833f80d0408a70d94091aa4c01103c29782c7713cf10a3d19ae0ceb067f01a0a4af4296c92e6860c0a5e2359d1ad48668066b833981a360d1a04d51248826e49eb0851e8cd7067f01a680d911c720e9c0754163b89eb0881e14bc2147a335c19d60cfe034101a680d3806c8238e014d1147e091a4d90c71ea4a00acd1874cae9946dda1b791b7e8c0e030301b400da40daa05cd21ca82070870903808152823380ca74224815910a7cc278057d019702bb42ded2b1e894606e3a1b911b9686d00369036a81b760dea06f38231d13562e64293f158f44a30371d0dc88dcb436801b481b540dbb06f50379c118e89ab0a4fa261d0ca426ed0958223e8f9c48ac248c03a680ea849194298c8d98288ad49820022de9190c84a102889238114fe054002a103b3c080a040805bf83e190f88c8fa452d81498149c2eb6064b217f029be8cfb4334033981a360d7a060da223caf1d23e090aa14d2190c8a3b028f028fc1e96c8e3048d240110cfc8cff4334019a80cdc0d7a06750347c0d920c9646030f84909b0306e190cc81c4603480596a4a12180800ad4944670233c101d1d8614be14e96214c740853d029ec853c2de9190c8cfb467f233fd0cd00cd7033701b281ad406c905c5acfa464b41ca91cae872c43680369c0dac0dce06d301b982b1f1d2a16f68dbb46df21b401b4e0718039501c101c9e0b9a48ce015280c420c7f42b22313c15342f1a0c180c1705eb02f6816f484a1028892285913c1eea03aa47cf85bd23e180ed91f3e08008b7a4f7511f4114fe054002a101014081007c4642a121540a6885240293029381eb68c864643a401112348668067f233fd19cc067a068d834a80d940cd703370223c1a4e06c9026f2ae78192c8956026503d2d0ca80b57032c212110c2c046c2432a1b401b8e072a2431a4670194e8dbe43188369c1c9e31fe1bde21705e170c874ac7879615e168a7a029c01b4013f6872a037c2329d0da4063107270c7f95cb8d3686432321d14760a5b028f028fc1e96c81c048d240110cfc8cff4334019a80cdc067a06ab01b0019d40d1f06cd01b24187608a6064b21645164e89cb465d82dbc08d8096e0264825bc198c890747ada313c08e8482221a7a29e80a6c050c46fb237dd0da006d20393039593f6436ed0da00dc710be2563c08950eea090a84962403a36ed0dbc86d003690371c1b9e158f024926c8408ec2b964225019a00cf40d5f215ba16e908d89e72190cc801064b2363d0cd40d5b57290c87465d816d08fda8dc7437321b400dac0726039604670194e8c3f063fa11d8166c8c4f03572331919ae366e080284854ac781249089408c6422b0ae590cd00d5606af81b000b748c3b02d502c9d08d8092b63ec23739152c65f612568dcf437421b481b540e07070b0f2242b242de9881e2e2e08008b7a44a50252c094c080f23c90144443f4a80143060305c8f768668033a03478138e84e4429308a686730346d3dac100116f485e802f8041290e308719438d238d90da006d206d3836a81b760dce06f7838181cb40ddb06fb81c301c8c0e5f06e50395c1bdc119c23c422528129604a6077d83c1d0e9c87855100a13b80ef2a1fa464321a250d1486680335034781b1c068e0f339049064b432198e1a476e4517814600a340eca07b7a3a990f72a20142508144409dc1bbb4a3223cd91a6c869c425c819a019ae11d146678345809586e560800c73344670233c101c0486076da3a6936542b340250814440ec0c2b7433d233d919ee866803350335c0ce80d6706c7036580d3806be045311d4114b62ec56dbd0b7a4643214d184fe0a3f5d694740123504014242a12580b64049242dd211280b5408c6638b2f0e8643233ed0cfc8cfe467fa19a00cd40cd70337035e81b340d6a0364aec68250814463984bb1060dc3219851e8cd70675833f80d04069a034e01ac40d902c7716a491c700a688a3f064b224690b6804762387093799c20321987ce05ba4331024d8294411591b843219147e0c96448d216d011d62e3b558c2db3820022de914fe054002a103b3c1ece0405020402dfc0b840f8643aa21f112b1e1b1c559a012840a220536029c01e718d7e0f4b6374213f80a48096f023c0b1110cd0067a0344872e543f4846c04ab100c87adb1b84572c8668069b035e88d9a14d2147e2b970242a32191aac0d7a0360030ec0b228b2742d5011b05d582f0e464b211280d928492433701258d1dc32190a4c0a4e048d219f919fe866a03370356c1b0c06c90eb52325916beba9a080289e6028f0255c09e246a207adb1acd18fc0a1642852215c4c5c32190c12046e1a548866c6dbc0c96615ba32ec08e806082132a2aa808ac162b4ebca15c44634149012de053450fd2534434e4321916940b4b074503b781e1c0f8b07dd01e5909d8051102509110d0b7494b429790c8644c78145817d4451d22d9b191116940b4b02d302d380c940e8a076f03c381f160fba0647119e813af19d6160c0b0702c303ebd81e03abe0b728d5f435821ac50d64866803350335c19b40ccf06ad01b081aae0cf7033c035f80942464a232c03abd0b123d641b3b83ebd1e7c8c070307230793bfc6a6e0800990910a2a22ed42b4850e11c3acea00b348b37442581200103684180b25040044ef0276c1d5e8f3e4c84a2768200232198b88461942750277813b6462a4220011040884091603a401cc11cde84a217a2219d919dc86680335034781b1c068e0d938acf064b4cccc8b8e84a2230e0100116f4c5b544a5012980eb81e230fa20686d516f050616f485c40773aab285bd317ad116e05891eb70f5906cee09a744b7118008c0404a104eb9181d16fc05c1117c316bc3ed516f18b9c997543ae0788e0af4fb8d13ac3cda0800840a040b011040884088603a4116f91cde89d70603813911a3c8d1f4348a19a00cd4066e06bd01ad00d546cb68bca891603a401cc1094409da611d0b7a44eb8cccc8b8e84a222ec23b9c16fc05c1117c22f7d0d72a2b30d750b7a62e721d700b800b860f108ae6817be1a1b4f1ac141820022de9683e85400767810148a58686e0eb4074e03aa341f858302c1c0b0c45b722df0275e2de41cc181e03a1e666645b96078455d83c281f11f0dc1d6981e01f6a683e8ecf56d745ad4246039dc13aefb8e17be9ce40d750c8662cba2d2816960b4e078703ee81f4e8584025082dd90d6086b24335033681a9c0d7e04eb82fe8208ea16e1a09275b85bd232198b168612061301d201dce0fab42c20128416ac2205296704a1020022de98ac888b704eb9159908140816022002218100c040603a12161016ac2aed48a1a6bdd0bb80bba06afa1ac10d628bbb0d5ba19a00cd40cd702d8835680d980d4e0338833dc0b34c55b3eb1040062b00b7a84eb8100116f4c52422a99155d0a80f86e0ea8074e7c37056e421d014b80b1c12120800c5531f0da101629842de90eb805c005c303c1d0b081b184f10907903e882b7106afa1ac50d648668066b833680ce80cfb068f034b80d4006a406a7835681b1c06cc0338833dc1a8e06ba033c0a67517be1e2836433e1b47c32161022869c12020022de97c3685420767810205728a03e08008440022081d090e60858417a0845c8242a321d0b480b4f02d4016a41d160edf078783dd80f8c07de064d81940895684a104eb914203c421de0623bbe38858302c1c0b08058603ec21f510eb089de0200a2ded89c80f3f6257113bc0ac8c4c542a502a58896e8bcb04d3a1bb90da00d9f070bab2b82af015508962c4e74224812d015d4af9e09a90b7b626c44d09a0c0c8685bda7984671604580463a112489968606226b2157889a0c4b15afe02ebc26a42ded0ac88aff42a501c313a9e2e6a0802855e0555015d142de209a0802c4c542c0a2aa80e18a36d104d0564457f21528152c0e17438621b400da40dd7037701b440e3204d453d804b685bdae12d17348456038ca1b497d442ded0c122b331735365010d8112683d4c128489168b060583816100b0c07d843ea21d6113bc09d721cf2d940671621b003d4a3cfd0f60a15c028f011e079a4b4486dbd0c8646afb0a390cd00a5b051f8359c1b1c06cc5d8d44760f11911dc34369e5506afa1ac10cd0066a033a033ec0d000d5a06bb836380d980d9604eb877816696246a13b4ccd65f3ec46b6238a29780a65082e39689ba3430501ac919b40d7e4fe309d70cab2788c0d60b3c8433502d5c1b2cab2a3b0c2e2e0b6033960d0da357d0cd00d5a19a7078e8dbc511450b480e8b076f83c3c1eec07c603ef108ec3f043219848a444045a502d2c1d140ede078703e2c0f2c8fbf4276017b80a2404a12147a52a42dd510d91cee0eca077d83d9c0f228f7f4276017b80a249d3287220f1b07cb83f180eec0e9703e601f881ddc079a4276012844351108a19f68cfe43340335c1ad40d7a03652ec5a1d4110781f5c85848739441a075ba16183aa42dde116e441207dba2c1e20a41f493aacb0da3ebe1b5f3bc10aef220326d7d1ace8d6a46b5a19a019ae066e033d033f819b69d9e851e8cd7067f01a700d6206c802dd30fa114dc053c0ac7a1b911b9686d206d5037a81bce09ab21f3814d158ee2d4907a32116009d0a19445ff025b84ecc84d9132f43e657920c86a1ed90f8c5a923d1a090a84ee159ca36ed0da00dc702492125a1d0410050894279e16a489eb00a688f466147a16e90a3c04ee159ca335c0b540f5753d7036ed0dbc8ceb067f01a080da006d2048d2373c295a88df041321080114e2e3b07b3214a481c4321d1b7686de436801b480e540dcf0653a16b8a56c32191a6c8d3b4334019b81b1c0d66064b22d5c2dd416c8873f0e8209dc0458159cab9441b7689ab46df1508851f150936bf0aca4822bcd89576a6d7d17ac0bda06b3a35a90cd00cd706af833f9797cb044ef042de9190cc37345c3818440c240c2603a403b9c0b8207984276017b80a24063a46c3a19a019f606a006ad053a457cca2f842ac02c1c20b085b2059ba166908f22a9a08008b7a61a5a29fc0a800542039f03b3c1e4c85ee02894362867fa19a00cdc0d870364c1f7822b2366a1aea30bc16ae063c55778591864330d4c192c8d8f4364a19a80cdc0d5b067f8ae5048d418a40b621e764f440c778817a796114dc23390dc9040045bd30ced1294094b0777a13b00bdc0512179821a251a2e8668066d036381b1707de0800c2d642200110408840732073f03a380e9207365f70213b00bdc051217e5a2c18160e058402c303a1d0e8487304250902e0850242a2058d431e8300812e427242de9190cc31246bd21af90cd00cd706b3836381b14364655a19eaa864330b385e5642eb20fba361d0cd00d1e06b3835b80d9842d74d93818a40b620e6f42dd213b84402365505bd22ded85da0b8b45db88da117fe0b9a452d81528136e9d79454d01669178c8b1b0264048484ad02fd84dd4321916dc0b2e179582d1983ee8e27438a2361d0da00da703340371c1b7c0d6703660563c56680e6f5ee00f6d864b41001856c88ce0467811a41d7c85ee028942bf86ad2356d0cd0066a855d0b7a435f2335c1a2c0d8a04cda26690c788c7742ea01784e96c32193d182f2b064b307dd16ae0c2f0e8086c482508906a10a0289813ae2f6e605c0fb588544420f85570d87035a0363df06c32191234af2b023b016c8120c85ba458d82d5d577419e919ee8cfa43340335c0cdc0d6706c701afa1484333d0cd00d7a0667a336d0cd0066e06c3835adf06c1b19f06c33593a2c32191abe86b04359219a00cd40cda06b3836380d980d9606bf0f701f09c346d84da1a3a097206010a522eb0822c2e3ea05c0fb58160f0986190e8cb7032c853e8344a345d0cd00cda06b383639f61d02e07dad09860cd0066a06b3836381af606c47c1b05aa05af85ba85bda1425142c85e6131704005795907dd1b0e8d8b433403368199e06740340034381ab40d7703660345c848c85b1031482469149e0cc651b407844180c081b5ed0012f8e7bd08dc6434263c841c8466039903aec0ecc076903b803ba81ddc89d7210a028987dad08da7b78325a842c41f145838d92480dd08c20a53086a190cb82217958ef3c18ee8c9646c3a36290b620668066b8333c0ce8068006b381b30296086be0cd22f700815404765cab1ba544bf01bb93658142613b4058653590a6605338fb58a74d015c8138b64980dd09d783bb046e0ee71cb98dd12357d0d628668066b8333c19f60680067b89f91080085b020fd8206d11b627d2120d0400421101084126e246a190c8c77431e218a57ca433ec1a5c72625f9690674d62a35a93ebe8cd7067f01b20fe04fb083e8c3bec1efebec20f6d1fc563d10d8746c5219a019ae06b102de2a26c5bbc2de9190cbffe42ac1072d0c2206120324019240e900ee707e32289818ec8d874334033ec5758246a0800c03e60bf10600834841a620d622058122c074904030101883448b060583816100b0c0e8743a121cc143f209de1eb229fd01434073842508e51c7d98043a0237048482002fb8c82c2840c03ba10615f0dc399c0eb905861cfc076882c3040060c321100122c074904030101809420a2617d0b02e07d9805e905eb8419d4ec40d6a4398210e819ae09de19c821b205680046e0d7ba3a1d4fe81ce27dc6d07e14340a2a03b121284728ebf721d1c077282c30c8645a502d2c1e1c0f8b07c701f701f76417307d3a16120b9505b40b728d5f43340359c20cebf2e160e058607d7a3abd13bc27f403d4212840b7486b1466b830d9b234fb8c094241237e690d5f435821ac50d648d664334019a819ae0cda0337019d019f60d1e069701a800d480d4f06ad036380d98068e0338833dc1a8e06ba06c5019e01a7605b0533b0d5f435821ac50d648d664334019a819ae0cda0337019d019f60d1e069701a800d480d4f06ad036380d98192f0347019c419ee0d47035d036280cf00d3b533b0c0652a704004200a2de916f68b060583816100b0c40f1453f029fc0a8407c803e501d511f0c87c450fc827786caa27f413f509eb87adc3d6447a5a6d7514340a770853a36ed1b7c86d006d381b680e2827c9455381591152c054a061b011b8104c8b9a4593a1158130c085b60618d5795de40ef84ef3d6482002100516f48b7b4513103011294094e03c003c5c0e9c8f0743c2a87e413bc3d645b2a89fd07adc27ea13d7029dc1dec9b5d4853a36ed1b7c86d006d381c504f928aa702b222a580a940c36023702099173489eb422b026181a56aa2d4335011d019ec241a7d9902f21a6c869c605a8d3a9b24901b88118c0aa815d0d5f4358a1ac90cd00cd7066d0359c1b1c0d8a06bf3e0d86432f6fd29608cbf6dcf0c864527824d8125e0c9646c721b210cd00cd7033d0357c6c8c890642c805ba8200230d8728e046e0fd0a18f1120c8d874362210880cd0066a021d21a481a56082b4eaf0c865edf22de9810014b043340361c0c788c77430c818a02a122e2e16f485b42037a19a00d000d67036608da017168619031e2da090d8cc05d0337033e808ec241a1b0efdae182e05e905eb8419d3a6e86b446b5219a819ae0d9a067f02469149e05b41c110cc68200210582a44100111b608ff1591843a85150289c7a3d01346c923c431eda87aa91b0e86680349034b813bef6ee190c85e90833a359d1ad48668066b8357c1b0e0cfe03640f6f0192cbc430525bc4f8200a2ded1e360f9707bf81dd81f7e0e9703e601f881f8e3e1b450d029d814ee0a2a051383d5d1ecc84a102371002d160c0b0702c2016181f6e8fae475ba89b04fd427ae1b2a840bd43f61b5d436f236f90da40da7037601c504f928aa702b222a580a94082645cd22618096c134a6674400045ab828f80c3805bc4e60a14d10d6089ff03351d07959b8ad4048d4fc907dc03ee21f738fb8c7fee0f1b7ddf0b7a5ff0217a04ea80bdb02f482f5c0f040f9f03e881f087e940b8b46b3a1ad11ad4866803350335c1a6c0d9a067f01b21f864fcf80f040f9f03e881f080f823f4a172a03e695f968b060583816185daa8f9b44ef089b04fd427ae051302de9190cbfc246bd21af90cd00cd706b3836381b14ad16190cbfbc432202d5c185e2ad30c793fb745150289c0f4cbdb50f5d040045bd22ded7ee23f4e5fab0fe551b0e86c446c5219a00cd40cd703460359c19ce068e035b01a701716beff45cd82fd80c320b9a460da1790180c04d044d50255813748bab420c088f85bda32190c788c775f87230d80c32312a0315032fc1ace86b443d32306d0f5c8668033505e711a6c0d0f068f814d109b02f4b079d225f80a5204d044b3825981734903845e381b403d520dbb6c7b0b7a45bda2edc0b7c0b9a5fb50e08863bc2ded190c8d8746c5219a019ae0cfb06c701b300d380c965f7fa2ffc0c500bae1ef12fbb409a08a4b10990f3a85bd236390d908668066b8361c1ad42fa00c790c86464b274dd5f72363a14cc14e9467da33f919fe8668066b819b81af40d8706b501b25f87416147e66bf344251014c429d28cfb4334033981a367d2e537e7d46190cbec25454212840d448d4743340335c1b1c06b1035f016f116ee8c1f432b2f9d85bd23219170e05c40308018440c240c260324019240e900ee707cb01f840b82064607e321f410b0a0bdb1166accd031cc1e080f82f83658188b0702c20bb55182e0f9b47cd227784fd4226c13d70fbfd1434fbe6389221a613d803ce90f5cab3a0f4d0c8645150289c0f4c87ae5f7883259147cd1260c540a4b7dd307d242c2bed786432325929e40a4e0663216d082ac3c381f1607ce5f610fbf83da333382002205df6dc10010814081603a02fb0874bc100108180ed65f61077687cbbe23867da33f919fe8668066b819b81af40d8706b501b25f06c337d0ce2867243340335c19b40d6706c701af81b16f8360b0ac95e7cdc842e1f1101f491dac04a11f3ca2c1c0b082ed544ef0f8803f4c8d9f46d321b401b4e0e27072b84671f464121516f68c7b03108fa611734ab2205b501814179e8b3e4665a1308127623ea143e051e0237012116dbc85fc05abb5968242a321d194e861e065b030fc6d0e2b22029f229691276049e167d0b2e05b702c680b441f8809a2a1e99189e1ba7050f81eb944563cd25e7b219e916ae066810a3033ec82ac2db83bc085e8109e22c68666a0eab4fd32367d0da00e274dc33e694251016187c420ed6666b04a11f1221001190cbe3c4583816100b0a2ed547cda3e6913bc27ae1838089b044023e20079d2269d09a8a1a613d8025b812ac07ae50ae01e990a48046e028f0704169520d365b6f019a009088906433a034781b1c0422047583259114c0c0636df3e21076b077813c46340d0d0da79543f0c0d5f4358219a00cd40674067d81a001ab40d7706c701b301b2c091a59a5acde1147ead1e7c441f4a7c421f4a0b0a3e1c7c3b07d247cd2aafc7cdc16158f44c7b8e6cc1560683e8b060583816100b0c343b0250bdfc97628c96820023018364ea953442508a685bd232194fb69067031e2f808192c8628032f02e2d0ba2306e16f48c864617032a817168bbe18373d8b42f402fa80be410c353a181c610e32871a436801b481b4e06ee06f5037dc1c960dca06f30f6341d6e8a261edc81d457b7af7760a6884d8138f0c7746c3a19a00d98192f198d0b2e0200af6fd19760629031b031dd1b0e8d8a43340335c0d240d2e06b381b300d7c09df1edd81d4913563dc003a82d0680a52097e02682143109cc842a5de30a4e5d790c8657958c969edb8c8685abaede823c07438a58432197b68864402fe35bb82373cfd86432f67d0c580c7746c3a19a00ce80cfb0340035681aee0d8e0366032590b620a4b11b403319180c091a423d334385bd23219186c2f2b1c11018f1192c8d874362216c40cd0066a067d81a481ace06cc0695813c1c14c27782b1ebc166d083d0544ef021f87ac4b6771eb201e7969a03d72428f0f5e8190c846e1e9c032597a54e49e190c85240e08234d90cd00d8e064b2316dc93c3d3d69900f5f42923d6783772377d0da00da706cf8371c1b7ccdd2190c84781e89b6c38200ad9b85bdc3e997ab0bd5e050f8f4e9eae014387af410054a76252d4ac7bd4e8200af46c1ebca53b0ac78a0441e76bd4407a7294b50ddc8ddf5b1e21b401b4e0d9f06df0232d1194883b46a5051e06432f4dc724e0c9646c721b250cd0066e069b033fc29be14d27a64100208008c8642370f4a8192c8d8e43642866d0cd00cd704af019e819ac6b9e16f48c86465f831680a688d36469ba19a00cd4069206b3834ac09e00b8b461d09ea9e7b832191e9cb6c3423c0d99c1e7685241e32a316c192c8d8e46c7a1b210cd0066a066b819e878ae8d2f06938277d7f041d591d5cb7161bf00ef280ea4bcd11e7b8751861b0e51c6c8c8906466b823aca83cf37808008b7a4643211e079a4867a467ba19a019ae0cfb0340034b80d400d5a06c701a70192c8a4b02d88b9f166f48b3a4425017885534321918b60c9646c7219a00cf4f34a16f68554055502e69709614a20e31046e3973040046432279878a28b1a0597011e06d86bcb7462d832591b1c8d8f436421b250cd0066a066b819b878ae8d2f0693833fc108c09df19c205019e380100516f68b6e023c0db0d78ca07505e442155015542ef113530e12c09a8904108ce0d7f10ddc8dde4fc701b400da406f2037a01bd80e300e4a037c01c240e2c09ab027902e690c420c7f44fba27e918de8a6a02908148008380c0e027422d7815f62baa08028b7b5e38a1bb90de286d0036b0367c0dc406f4038c01c180ac88a9602a5020991734897f022d01818545a84e9452b847e9e3684d49a0d211e078cadb0e08f036c35e3281d4168343c5304d3a25fd778c10010a483c5a43340f15d557a8847034c26c840cdc0d5e1675069206970277c5034337c0cf4043a446d9cb983a82d068dbdc3add165cf0ee18eea7db45eb8305c0d688d6a4e9ba19a819ae0d9a067f09d40663432190c540c57064b274dd0d908619066bb64685bda18b016343bcf1e080f07c785289671778a2e690e3086d003770269d12fe075042920f071df24100516f684d4437721b400e300b9a42a50d7f1081cf06a6834bc024292017a477b431de16dc0dda0a5d21bc10de28daa036b038a80e0c0b4615970b7b45db817180aa83bf21e01013510ddc86f1436801b5878028706054b05649df2341a8200a367c0dec0826427902618134c8dde436901be00e483bd004fb227e90a42312e190e89661df201d416834060602600269d0ddc86d0072507a8d5616866418dd05241ded09f6d18ee86b445eb8305c0cd41d3746cd2fe886432361d1b148668066b8359c1b1c06cc035f0419d763411b0e5cc33e96b92866e05eb81b1863bc2ded16dc04fe1cf7aeb347668896e04bf013040ea0b84b17788ed841d6ebbaa437721bc10de2b5fc4368036a80dac0718071501c18173485644565a2a9c168c8472062535f38200a2ded4a5a853c053d014d80a703b9402b2238190da00d9f038c020991734882705cd853c8704439265dc2816c5c0e4100516f68a9a05538edf10da00d9f038c020991734882705cd853c8704437eb5c93216c4149c0cc643662d90d0cd0059006af85ba8200a2ded1bde0e060713839681596ba155db602e696c468e37431201b5813f68dab430104014643a2e6c189439265b1a285fc197604720653aaca441341005090a8c87430482db86f48252d458d014f014f40536029c0dca06f088826438c21c650e3486d003690369c1b5c0def070301c201c5607201bc32ddd41bac0e5f06e50395c0ac88acb463d830fc194eb55b02ff0bbcc107e8896024922d79affcec516f481ba504d3a26991634053c053d014d80a702ef15b940de1115540b2e038c21c650e3486d003690369c1b9c0e060393039681b6c0df70717837281594b7a6463db78585bda321d16dc3aee44b38bbc575b60b9a455501c610e32871a436801b481b4e0dce0377038181c4e0e5a06db037dc1b940e5704d3a15911594853c053d014d80a700549028621425168c8c6a027c0de2c653c2ded16dc09a6437721bc10de286d006d501b580e300e2a038302e690a9405644565a2a9c168c8c4a6c610b7b45b70259c5de28b9a4555011f00e3086d007030389c0ac88aca42a48b468200a121516f68b6e02e30155009843a011d46815911c0c8e07438321b400da406d606cf81b681b8e0df6070b838b80e3c362a46e781bc46b80052104d3a26990a780a7a029b02598104cba9d423e010a811ec05b602492160915fe85ae05e5014296f0a09ef751d048545bda2db810b6850c4284a116418d60bca027c027bc092485b6057f216b86fc6a8aa0802848542a482a58746886d006cf81b681b8e0df6070b8386c0e220e2e038c01c786c548826458b8d7000a423a5d042da1164092485ae1d36a14d84f60ba4a46358e808ddac2ded16dc050c5d0a01425179405b6057f215c00ae23a4a04d3a26990a780a7a027c3a398200a121516f68b6e023e010a811ec05b602492160915fe85ae05e5015c00ae23a4a04d3a14d87486142a16dc06f04378a36a80dac0e2a0383382f829e029e874768dde43690373c5f5484f9295b09a65bc2827bc1974892b439721b58374c10051b9c06ee07030389c374a09a744d322b290a780536029c0e85518d63a14423e023dc1676082651ae21b450da40dba06fb81c30116c050a457fa27bc15be057112570b6e168d04014635814311bee8dfa46fda1b481b5406d6036881c381b6e0e3f071302099162e085b45e7a15f859f4de90134e8b1a029e029e80a6c05381b940de110e308719438d21b400da40da70393038f81caedc5e16f687515cd103add08dc39ad423a023bc73bc88271cf02171809840c6613a7b7f185bdae5d9cec4100110368ccf43340337c0cf472f26bf81ba503a82e5b808028b7b4643a20991b3e86d146d321b511b5686d003690369c1b5406d6070301c700e4c0df7072b837b81c6e0acb48ce013c41734b9b6026a214d8142c8c7b6d4d0b7b4643225580bb20c7f428f0313c43363927192d0c864483219e919ee8668066b833ec1b1c069c064b2ae4848d42ded0c7038c31ca38e5f50b8c055402610e520080284855cbf0dfc50da00d9f06e381bd81bec071e1516ad8a9104c84f1050bad70008b2050946358124914d405360537816b8134eb80e42a4b5fc9cbd04018200ae52072f0840e054b393d85bdae5c10a94384b45cd213040e3086d06fe335fc1cb2a2aa80982056444d3a38190a6c06d0037b037d9bf74100516f6882646cfa1b451b4c86d446d5a1b400da40da706d501b581c0c0df707258395c1bdc0e3702b2213c417348aa705cd8e32c142c8a6a029b029bdc34411d13b1c19e919f4866803370359c1b1c06c6083388dd15fc831de16f68b6e1c83a1b401b9c06ee07030389c374a0acb42b221d41154e055405a32e458724a0b9a45cd81478724c862902d8ac359c280c86864321c651c6c86d206d5037dc1c960dee02788285971968636430d032ec3124d91a080284854643a29a80a6c0a560295094ec09a8a6a60653a1249083c083a05ad092b837b037d80e300e4a0395013c471ca38fc42610269d0a6c142616f68c8745cd22e6c096804d4429b028590a3c0c4f1c65a2a9c18d405644653a381d17f606d2071d02ed90c2c2a8f423737ed85bda321d16dc0dde437821bc50da40daa036b0396c1c5407060565a1591154e055405a322e69173638cb050b229a814de0a560653a31190bfc3219189e0636465d832593a6e8d8e42f4b6e785bda321914f60a6e029c814f07092896e0261025f8098226a603a82e12c70d0b88f436801b880dec0df6038c0392809e20b9a45cd812d029e404d446ef21bc50da406d6071d01c180ac88a9a05538e1a8142c8c4f031b2dfad19760616064b274dd176c8d8e42f4817e00cd00d7a1837040145bda3219190e86090377038180e100720026a215910968083a055382e690e328e364369036a81b8c0df70725837b809e2386a050b218d919760c97064b217f81b1c8aee4334016a81abe1b210b750485424e08fb8200a2ded190c8c8745b70d7f0104c84d446cfa1b401bae0e06071383968096c8acb42b222e6c0bb20aa705a3285fc194e8cbb064b274dd1b1c85e9062b36e78200adf885bdc1005090a8b6e04d3a1bb90de086f14368036a80dac0d9f037101bd81bec1c36471501c1809e20509424e0e0b90a920a96041322aa808f80b46159504015afe22b2d081c059e11f7381c448d22378149e09eb51b4012c45c5c32190c520c56064b274dd17aebcae08008c86463b2361d0cd00ccf067d81a001ab40d8e040da2469192c8a4f3c23040145bda321d16dc0d9f037b0385c1c5c0e4a03950209909e205b60653a2aa8098209a7450ba37796bf8863643690152817940724072d8189815fc857019750dd70377012d84d3413c4284c361d43901b1216f48c7646c3a19a01ace0d6e083382f185c5c15c8495c2a580a94450a0802848546432321d57468a1f028701d450ea48b1a05970de90374a252d429e029e80a6c05381b940de110e308719438d21b400da40da706d7037381c0c0708071581c981cb40db606fb838bc1c7c0e5f06e50395c6e2e37a6461f8329d19760631064b2de150d9284ce0260819b8104c8cff054b0d56c107e88962bcb040145b7379885bda1bb91bbc86f05a77a1b400da40daa066701c600e3c072a6ed70c7f5aa7218c46f0c09a65778a2aa80ac8b78b0284a10a811ec05b65f51048544f78142010b684596e8d04ce6a011e9b134d0b7b5bba21ca91cac86d0036901c981bee377505cd2130818cc09a64285213e063fc1885aa1c2ded6ed28e064703a1c150da006d206d501c781c7407286e35040145bda321d6e840b9a42aa0130818cc056444d322a58104cb755461f813e0194e850a5ae0237e91b5438fe090a8c7f4393239390da006d206e3837d86c548dcf072d814290a1889ef047b012490b5c092b45730cba8643a15280c42096704d32d4010da00dc7072f0dcb86d548bb6472722fec0da40ca75a9521c240e2c06316ab70e3a471da1b481b540e4e037cb4fe85bda367d0da28da646d5a1b400da40da7036b01c700e4c0e3e072b838dc6e2e0b9a42a536aa9b560c8785bda321d085c1c33421e0367d0da28da6436a236ad0da006d206d3836a80dac06ee038e01c981bd40df7071f037981cae0dee071b8dbdd143e050e051301d456d641d4a16f68c875b6b229e80a6c341a44cf8db9513cc36901b5183add3f10b6c302b00dab83a9419a01b0e7aaa0ea284f11b70a1479b6f4241d08e8050942bf0c86433d233dd0cd00cd706c701a70501a325a190cb6901b6301d450a3c046e0242219e919ee8668066b833ec1b1c069c064b27d6429a427986d6e07524643211e0120e867a433401a481a5c0d8e04ef8325914960c5b140d0b7b4643aca300ea0b6a3075ba46703f1085601b5502e696b800c664fd90c8743108259c18fe8bb6431882fec653c2de916f68c864643a419c6d048616030c853c817168bb705cd2bbc40a940bb642fc02fec1836b41c194f0d6746b5235ad0cd00cd70337019e819fc0cdb33490b7b45cd212d904ec19500bf8d9e246e8b64646c3a1b1919ae06680337033f8199e0cfa334936496b751e664ac7a371d1b9486d006d381bb81b4c071a389327ea13d7089b06cbe89a7454b015289cfc798408b014664ac7a371d5fb286d004b39b6b8200a2ded4fd427ae1136013516caa056442aa02aa8d5e41c1143b08da704a3836f959c438190e0c86d0036b0367c0e3006f14f610b5706178d4701ad40d8a0833a37482002d724090889064211011d882ec2778f2c4377d6bf88da706df0232d1194844804579b2584fdad7cd0df099286b7906f15afe21b5808e407061ade35f385bda321d0e30071e039502e696b80329e0802848545bda321d0c120dae06f7838180e1007200ed9215910bfc0554055502e695de20719438d238dd0da40da7036b037581b940e5706d58329d104c8472041fa27ed5de608960595012490ae88b6b057d893e8200a1bb90de286d0036b0367c0e0c0826455505648200ad77d0ddc8dde4378a1b400da406d606cf8386c1b5e0e1f071d01c180b18059645db2159115ce0aaa3e5b04015296a26990a7004c104fda37bd0df286fa4368036a80dac0d9f070d81b641c760710041321630107e8bb64573859685bd219e919f4866803370359c0d8c0b8b462b27db82aa0181409840634179f0b3f42cb0a3f68890b7b4643ad631085c1c33443f0367d0da28da646d5a3ab91d6e86d003690369c0dac0726071f0395c1c6e0ca748ce02d5c6b2c0751519122afc6b348631063fa188469c42e6a0ea4850e1ac8088ac2dd428f808dc0a1f030e01211688a196208f005b20483a52c433d42c6816ae34d503ab23ab91d6eb58203a921438147ed1f2147e357e03a8a287da5fc2ded190e89e61a70ad3bc14f40536029c0d0696a8285261aa10ab2d0c2c354e43680367c1b8e07180395039786a548ca74318831fd1c9c87284369036a80e12071603828d56d152c054a6a3d04014242a2db80ac88aaa04132237c0838049245af02dac15d48afa19970b7b4643a1c9818fe8c6603188329d1cae8da7038d02e6912ced46629621b2a190eaee418630ab2d0c2c3534438c21c690da00da703930395c293031fe16f6b51d42360d4a90da00def0393027ed18fe89673a150b7b4643a1ca8194e8631063fa39390da406f804fda259c12cc341d17353518466b833f80d62bb7a6a00269a08028b7a45bda33dc0d0c06ae06b502e2d176e060105cd2259c134c896e02608d3f10cd00ce6068d8d4010da00d9f04132209cfa3437bc0e4c09f745078c7f833a034781396b4f20453216c8125c1e3a02dd252ac60dc100111de042109050b7b4643a1bb90da00718038f01ca8194e863110bba1884173485540302aeef85bda321d4a5a86ee436801c600e540ca74318885dd0c422e675ddb09de1a5a83e99147e34cc42870287c1ebeb4c81e9f34bf07a7ad1f01ebea53b1296a563c0ddc8ddf43680369c1b3e0dbe567b046e030e0cde569528d9744af0257c19ae0d3f0356337b851f8d291440227ae113609ec809a8a1a604ab085706952347c1e8f046e030e0cde509eca76f1b2f0fae5a4e21438143e0f5e47a7294ec2b1ed23668f80f5e529d8563c691a0f4e42370187066f286ca46cba19a019ae0692034b21698242a321d4a5a86ee46efa1b401b4e072a06df01c00194e919c0465229580a7c88af0290049285bd211e06890344f18630ab2d68c0866a067381a140d1c0d26035a0277c1716862e1a30824190cf48cf743340335c1a5c06be0503a17800bbc306e11b67d1a08008b7a4338033d81a6e0d5b04832241d0a6888db058f010e90a4808471730016710c5c2e2e0d948d964334019a819f60d3719c2053482370cde5120c9ce21b2d0c2f05ab8d0f155a606ca4de1863c8288028787a3c30bca79c1001119c08cf023401db11d348edb50fd8277810fc27ae113609fa809a889a750d3071244f60095604b703b1d0ec08762428f01490143609e74871050182508d0519e841815585c35e9197675ae13bc09db0ea10d8e036603259149ca08a55dab3e8681f0b7a42e702e7c56dc2d58358a0b7a4f1182d582286990606afa1ac10cd0066a067d835681ace0d8e06ab8365867f488db19a70a0acdbc41001190c881b59f6832590b620b7a4477878e8171685ce05cf8707d89ec2de917ee216e05c5a28fd8634100116f488ce0467811a467820b5608a1ace58398286b0435922c99143e066a066d02e780d820d7e0dbc230ed17ee85ba09bc85d00965040059c622338119e046904038beb16782cf0e190c8d5f59c1a19a016cc6c3a56028b5767790a2605eb817a4f754bf2d3caa419e16f4b39819d302ddd3d0e85b106c72363d0cd0066a033d01a841ab60d8617ee212090a1c33a802ce22eed7a3c2de91774317a190c8d5f4358a19a019ae06a006ad0363819ee0c964241216c4166c9e3a5e8f197542d8338386ab2355d0cd0066a06c701ac0f43c28980908af8e4de1867a99b99de0870321c190da006d606cf81c600de271261494246a16f48d5f4e0fa19a00c1405ce035202b38d4dc15202ca4286c28242d5d83243219192c86020527a1818ac7ab3d820022de93c461906199a8ccf434369e5506afa1ac10cd0066a033a033ec0d000d5a06bb836380d980d5706cb024690b64047619a5a78e836f085ce0e0fa2d5c363eb34e42980296c11b6222b4a5b893785bd22e7c173c165216f485b2023b078e836f085ce13e2a7968190c8604433081978126e9e11114f1ac545ab865d1561c34d91a768668033703598cd9cac78d0dcbcd0a74c3219145c0a2f028c014640a340e7a076503bec1dfc0f6703de03de81ef6090e03228323c165c32c307532277866028b0702c2016144e8207b947b7a1ed94fd4087e113609eb84f6407a4598583dfd0a2004a112cfa526828b0950d5e7009a7449f81eb142b8096e023c04f4ce084c95065f685e81927a2fa863d01eda64a684a105b70cb550ab031e84e6ca359d0cd00d36029a2c7cd085c1fa6509e21438143e0d9f46d321eb10f4886d006d3837bc1bfe0e270393037281cae05a24ac7846700c442255463fa11c40a40232e0a7d07b6443f0bce00f58850e029a234d90d388668066b834b80ce20cf71204a11e05fc00906446d843a82510161864a83256421709d101efeb27242ac09d0c3866843c06cfa1b451b4c8dab436801b481b4e06d6037701c701bd4070c071f037981cae0e37128fa977147fc119c028701e910f589f7f42b082afc653289db190e0c8a079b4ca400f72997546afa1ac90cd00cda0667819e0e834ca301e6cb27d4334328684bf014a409a2aef144d5818184e7419d81abe0d7a12ca822e916ee860e422602d7d10142de916f68d0e068f04a790b7c0b9b17a5a2e6917fc0c665ddf040043db2c7a10bd81a6b4e6ca359d1ad686680337019d80cf40d360351035581abe06c0066d822ed0a6885bc45bba287c40f80c3b18f5ac7e10b342f6d8f44c82864a41eda0a2c27441eff324e42f402fa85f963dfe64720f7f59200bce00f588a1e0316014d11a6c869c43340335c1ace0d8a4fb709db079b2c8540a68850e02880bd857e5c18e04bb8850e03d62bce113b60f36590e0c8a04a3e99094667a336d0cd0066e06bd035ad7a342de93eac1b78494f217700bbc066804e3a19d81a3e866a0334b216868da1a390cd0066a0667833b8321291361a6c8d37469d219a00cd40cda06b381a381afc2f464fab129e82ac0c7a10bd00bdb0e6ca3dfd1ace8d6b428b019a00cdc0676069b0336c0a68a2af12268bce1217c10010a8c082e02ae22cbc593cbce0583087ac449f8143829a41284f2ac39f80ed0246a0870120a0e6c0ebe12353154450d014c814cc052e02980c6b110fe0916048b81cc80e68073c073f03a2c1d1c074918ea8bf2c74bc32195834074258dea10b86392319b189a0307d183c85bc432b319985bd23219460c0b7742d88bb64183e85d202fc82aed192c9d130d4531bb0288873684c78c67063360b7a460f279545e820b8b57a2018040c0007305836839bd60e03a1e0800b1964467811a40912048a18ce0c66c183c8b7a4f2a82e2d177c305843340357d7d2cc0091af4af3f1afd0b7a517fac04082cc321962d4318845a58169820c0a75b46afa1ac90cd00cda06ad035f846e6307a190cb16c421707781145c0519028d039e80ecc0efe03da03dd80f780f7b04870323c4ca4051102870b025086c1ae407bfa1eb1183e8c1e57d809ce979c4321962c6787262b223060830016f116ee8c864efc228b80a340e7a03b303bf80f680f7603de03dec191e947e17ec0c1f46bd219a0199e880e190cafcb17e483219627c8a2f028c039dc1d9409d70250814d11a6c869c43340335c199e0cf706a38880c0908afe5120f09d762591a1b45ab0357d0d608668033501a901a9c0acf15b70b7a46afa1ac50cd00cd706b38351c20602e2e622884a1624f0b7a57f38c86862d0c9685bd23219623c0c1f460f21978177c05fc05fb1d378643235e91afc8668066d036380d6405bc45bba32f8d42cc18c61728a8b18868c0091af4b0673c470400443f8110008820442039901cd00e780e7e074583a3861ec842e0ee082aed0d448d4743340335c1b1c06be060f21284edbc2cb83056308f03982c3a113bc04ee039b239bd17ec150144ad035ed22b026ea190cb00246bd235ed0d7c866803350335c1a3c0d8e0366036581a8e1e87455ba24fc0a620a9a054d83a1d618c0c9642d8816e516ac07424853a2c3c1b7686d0037901bd01c2e0e2e618b0b573c710b6e065d816c4364e30224737a2ff808b0058242db2295c135613a208008b7a58330c04060d630a745ab0aba436068a8a1796a16e5088008861594215b9177e2b2f1a9d04005835221fc08820442044301cd00e780e7e074583a380e920e9743a12c1d81d0e982b184781cc1611a842e055d22a7809428bfe09442f415e890c865841a13b81cde950146bd219a01a3c0d8e0d938c9682508c1ed57be8668028b0c1c01af415011cdf0b7a46432359c1b1c06cc604f0b7a4e3626e7c0cd00b8b46bd232093f5089b04f5cabaa13bc04ee1e3d07320c15853a029d2686e39b853a616ae04a13c25061c55970400464322338119e046902440201c600a3032432202d5d82a42de91ab40d67085e859c85bd217f030562340051f8307d0b788d7a46bda6fdd094406680335018700d180d5a06b3835b819ce068503470355c171685924e6c0bfac111e09bb426f226a9096484b905e3215684cd42de9190cb02046bd235f90cd00cda06b3836380d9806b205c5a325917fe05b160450c3f39710b77452f8cc686432307960301d37464b2363d0cd40d5b5fd70b7a46432198017fe0b8b435a219a81ab62cde16f48c8643512351d0cd00cd706b3836380d7c0b8b51b48c9685458bfc460020bf6183f0c8646bd235ed1afc86680335033681ab40d8e03660355c0d640c9642c92abe05fd47a1e16ae0c3702fc82c99183e90e51aaf1e7716f50a5f02dc0cc682d88cc6832f02ef8e9bc9f5c20042de9190c8618030d27ee8200223b8120e88460a03040044670233c48342ded0dc88dca46e5a1b481b4e0daa038601c681c1e0b9a42b4015500c0c1602190cafba45a502d2c0b4c05b946afa1ac10d6486680335033681ab40d6706ab835f813ae8dde0942bed60cd006193aa904004415ac5186432be89145e051804eba65284ef091a55e8caf921d4d182b176c2fa58643a3959512418240e180e4642fd0d7a060f27a18edbc275c144cbe3a0c322e2e13ae778236a0377a190c8c96465f01980183c8532063ba361d0cd064be185e325a0ca8329e29228abe085c087e10b00ebe85bd232195eee05bc45bba756c5efa866806bd0361c183e8c1e463ba18f119540bbe02e8a2ff86432359c1b1c0c96465585314f1a432191abe86b250df019a019b40d6706c7035f90d4cbda90bdc1b5f43cb1e5597b2079545e768512039b03af8ef0441810f2c85125e45040045eb817a420ce929e435a235ad0cd0066a0337019d80d080d1b06878347c19b6244d57a5a1828137684dc420a04b282002271d1394884a12f7220808010c1f52160c1e820021100088211720cec86784334033681b1c06b23d0f106717910bcacf43c32190a32051a07652f33886e8cfb84870323c4d9a1e460a24874e0b78a75216ef2aed579014e986c721b210cd00cd706c3835a886445c18d0dc2d5c3eb2325a1abea5230d630cfb467f233fd0cd00cd70337035e81ad406c95b0504014643a2db8104cab2e422b02aa815fe8cca0b6d04854463252b50ecc36ec1bde2195214f0a960ab422bec2b241005090aa1f90861a3e990e30871a471ba1b401b4e06d606dd837281b5608ca4465a1158115e4c064a5a85385ddd040148a90b7b82610bcf958b09a685bda2e69218604c202aa094b5179e86ee4368071e8365236590cd0066a067d81ac0295016ea16f689de0811a430d136c35e90cd00d8e3d0f2ed30a69058502c30eab8643234d91a6e8d3a4334019a819b40d6706c701b301b2c0d7e17628baf064b4b2505bd42de90c0204e2027082e2d12b404dc4a3c899785bd216c4180c0cc6460da316884741b250cdc68ee192c8b8b460302fd860dc1a241a6c0d7a16c009978643a32ec180c0ca7460da30fd1a5c321d0ca805fc0653a306d0c620bfe199714b20b750c86423d016c80a089f520b75040145bda23291b768dbe43680369c1bb406f2037a01c601c94072a03820393c135604e642742412823382e3e44c502168181c280c05cd231bc0ac885d818ff0534451f02469325e24de469e86894345234590cd0066a066b81a301b1c068e034e0321912ae2c1c0e08226a81496a42a0c0a2e6a145605145ca704e84555018183a1215920d688d6a43350335c19fc091a4525011e80b640cea03408ac6049bc1611576c7781160eb8e60de48de643680369c1b760da60e5b902f843ba35c84cda1a291a2c8d1743350335c19b40d2b034e019f0430e279e432884e8430304c68525023ac49bcb88932988ccf4334a33590cd8866803350335c19b4067a0695034d819d40681067f01a501234ad4915cf0ac601e8e88eb5bff2c7704cd2266d12ae8d2a08028b7b44a7812a0095204aa075d03bf80f020788078b01e301e34081f020881720172c2d8f56cc812843bc08511058302c1c0b08058603c321e111d3cadfd453b2d3182d90292849bc12843bc0851115f402c18160e0584078321e190f0885a113d609ea058ee2d7416e3228ec14d42dd216e9a10b81334899b56a48255c12b404ac03bd23bdd292e2c50561823be90da00deb4370037bc1b4e08e6037e027e918f6142a5954b52a190c8520048d29e781dee85b2029a2b0b412ae05ba45278b134d42cb6950894091a423b016c80b7485aa05ab8b6cd085c194c4465a333d0dbc86680369019e81b9e2365120d040046432266913368907433d219a0199e068006c703259149e093742561cff96a481de95954ac50421701b40133686e006f78255c11cc09f61def093f0537014e414ee2c41074f2144457d02d1242d08f0696960b615127e0a6e029c829dc58820e9e428882c69689414445afc2c421d3d0584160c9afb829a228fd638412843bc0abe8058302c1c0b080f0643c321e115ae684ee5a950c87569889db858ee2d59422509e785a92077a53e1236ed1b7c86d006d381bd00e540e4f1618246700c848a470296014d1194e851e061f8ef796a48b3a85aa8877a43682c50837f037fc0e4c2d47029f246711cac86d206f50b0c00ef4a76e163bacab8643a28ec0a740642465b0b0bc4edc2c7716572b29c085c077a44cd2266d586084ac04ad037a9292e06d2077d23959609429ac14560514077bab0b477d42c685a328a1a053b029dc14d60a2b028a03bdd1df484a10ef022c18160e058402c301e190f08ac2d1d3d2cfc449f829b80a722c41074f21444128c158f44a38371d0dc89de0436801b48160e06e006f7837181bd40df703c32239858da2c3004fb03be90ef4ac1c1def051102508778157d0276e058302c1c0b080586078321e190f088e9e563b8b34d148e0a6a16718b2b10a522caa477d210b81334a34913370c87422509e780a68851e164403bdd0ef4a7c24296036ed0dbc86d0036901ca80df09b3e595c842e04cd2266d59702ccc1653877a961821bd11bd686d006d3812b012ae095a06dd81b801bde06fc077ba525c4f848efa42250142911cc0c7a13f50a3b164401de909dc2c400d99814280958095a0a4b8efa96478b2a80ef4ac88594f04ee162824600a33410015946194c11709b9585bd23219199e8cd6466da19a019ae066e069b01b280d900d6b029a22938192c8b5702fe0306d0cb086013781044a1635a9e7809dc077a56440af1029a42de9190c8a3f16380265d372a84b9066b2336d19ae066e0364035ac192c8b8b460302fd93b341a251a2e8668066d0333c19f6067c4ecf095a026c853c860dcaef411f61426190e88cb46dda1b791b7c8dbf436801b481b4e0daa037a01ca80e480e4f03808b0c02338053e43bd228ec0a44052015f08329d189c23381df50414136f048546e3919e82932ade8200236390d90a19b43340335c11bc0689066b1d878349034b93e2412880b0cac56190e8609031f014f91bfe86d0037a01c885860148f139d058555bb0c060527014d1198c9ba01a6d045843290622061f0a46828f0af840ef4845810ca21bd10da00dbb159ca1191085c044604ab81478133686894a60868a8292025bca684af286434abb060fc3219145e0518028c81468121c4a2a57c8329e2978851113f3235ad2920653229507d7e16ee85b155eb0532028883c980f220798077781e580f28858515f71de08334019e8483cafb80fa0078203ca252f11ace8d6a46b5a19a019ae066e033d033f819b6194c4031058505ef01e440f300eef03cb1fc582c2810e53e9c1f410b0a8be20ccc06310c8327c21e75096f0292146482002321908140916048b81d200e80873642c2810e430f00b7742de216c443268656060fa1af919ae0cf706a3a20695748767116ee85bc46bd216c4d88429380a4c091a467f28b4919ae0cd632990c670a150b7b4643a2e5c0b980beb02fb02fb817de0e8e074783b980f1407bc05c7017242dfaaace16f48c86430881848184c0fc65547a16c808ec7a2614340511050f828980a1caaee08dc051e15a0a5e4448341ae53b981aea1abe866806ad040110b64adca17f47376149e703e0ab00bde05ed89d511e4c851602508275c56be07c455b88ae05085c27d0435128acc6a3cadb113bc2b7d15b50f8685fd06c611abe86b04334019a81ab40d4e056daa26c20088476166d0d36469da19a00cdc0d6632812a600ea909de550527ea113609eb8294a89a74e2488698456a079c47adaace87a5c321909421a1b4e0f216c0382c8d5f46b321910147e06680337035680d840d3b56390c86467da33fd0cd0066e069b01b2438208a4b192d05fc05ab9bdb863ba18f10c320c2f4fdd095713cf05bc45bba2d5ce18487ac200c17f0147e26ee0a487042161e519608946c8a1eae8f66428f1c0082771466838c21b400e100720558f10e5183d040146cf8385cb16c209908ac2bfe466e369a16f48c8645c5a74dd45f4359e084224de08028b7b455782ab88a14357d39b8a81e166c9d6a062f227f829a410010842229e141c27da466c992b4667a33590cd00cd706af835e80d901db7183d040145bda367c0e30071e041322e692186055604c30bcf85bd216f10d60866a069f0355c0b248b2645d385488643219800cbc2cde16f48c1f460f268d846d81e780c0911811aaf1e8c192d2ae922870b7a4ec48c868e041c4985bd232191abe86b24334033681ace0d8e06bf0307d3b12307a0b6424de4f8c8ccf466b2a2d10cd00cd706af9e3982f42153866b035a9562432191b0e86c44334019a81b1c0d96064b228fcf97c28fc0bf81b1f37fd05fe0ae90ccf06b3852f155f417a417ae0b7742d89d3793f51c088ca623368287012f028241e380f3487cc075ba3eb91ecc8f5753e88fb791a80c8785bd2321955048b87030881848184c0b7e02e081d6945f0aa9b467da33f90cd00cd706af81ae41b0e0cd615478642441202f7e540e2a8e4334019d80cf406b906c38aa3c17be843813ab0403d4134289863b4333c321227dc45130824017be86ba46bb2335c19b40cef033e2826952f0a9f40ea087540f109501953a876c529d019095507a333d0bf8066822b30c8643ce2a9ac54d28cfb467fa19a00cdc0d7a0364aa6182fe0788460fc64fd190c8d5f4359219a019b40d8e06bf0a43c64b41f050870a24a08008b7a55112101408100b7f02e101d510f38aa53421c20bb86432a8d51abe86b14359235990cd00cd7066d019b819f60d8e035d019e01afc0d3b05efa289854700c964603029380c1c853444db01171113c246a147e0534429310048c9fa33ed19fe8668033701ae40d921f5117bf040146cf81b68e6fc321d1c0c8e07436801b480e540e5b065d0ca78fe28a87d3d9833ee190ca9ef42970289854122a0f03a82686d1abe866806c701b30192c8c0602d887d614d843219540e0b7742d8832593aa6691653fa993f46afa1ac50d648668066b83368199e0cf7033c0642541341d410bf8193f46afa1ac10d6486680335033681ace0d8e06cb035f83c88183a5358075054e1217f0147e29d114f28a77d327e94ab42dd1ac54833a359d3ebe8668069b299e8dbc264fd0d6086b246b3219a819b4066e0347035f81a761f5643072138429a433ed19fc8668066b8346c1a6c0d5f06bd035a80a68a1680307285b809c21f5636f10c8654df032593d98363a16f48c0605270a291535c29b214d822ee80b620b77466326e806afc73652922880e36f08bf64f8b106753a81f5f864329f7132128ccf466b219a019ae0d3606af833f80d9005bc45bba64b13b02321a08008b7a440d02528129604a604a7039a81e2e0404040781700170c290214a12a610530484ea04ef0276c0e9c891a43bca1498113c271a144e1c980ef928b706432325952a4296f14700a08117be842e14bb87d64e6dc321917fc065e0330830180a04077951ca077c845b8a5b00874a06217b60f1b44eb8a5685148860e54a9810b8156c0bfa03bca3c1d159c057a03c2a9fa844d827ae38930c86432f01984180c0502029a2a46c3bcc29384e3c14c80a5c053005130287c0a1c0f1b45efa3bd90ef8a94403a72a44435a21de6087010fe51490c86545f0a435516e0c96548781de5522c2925429902898143e050e060f23c6d1dec877c432f014a412fc284a03a7210e011748abb505ea24b8440a858e09050c8654702275c183ca8b6033087aa80a040534478da1df10a3c052904bf0a12877b4286843ae8a27063ba18a83be414a412fca12a13ac0c06183d0c865484aa418516e325a51488c1e44ed043a8643219780c040aa650530c8642f40a2f8516e0c96547baa3e051348a2603148c77947b2810946f0f07864322ff80cbc06610301030183d54078543bca3c6d381087194369037a851cc8532208f050203be214a412fc04e9422c01d390870a082190c8c96545b07aa81e36a89a4e0421c650e3486d206d3837a81bcc28ce060f2297866342ff80c040c0603c2a1de54fd4074e44ed010e03dd8a1454287011301356077c429484e88643213a813b60c1e460fa1de50bf86b3e13ae799e190c865e50210c864667a33590cd00cd706af835e80d9005bc45bba30690cac874a08008b7a453f8150055bca08514340532029701444144c0a1f02870a240d0dc16b0c97c3c6d17d41e0a0da28da643690369c1bd40de649d90754505d87c185bd2357d0d6086b14359219a00cd40cd7066d033ec1a3c0d5a06b3836380d98068e06a381ae80cf00d7e060f218390bd005ce143aa17084fa02f7e08008b7a45b70a0b50948094a04a5812981cd40ebb03bf01e001e1e078a078b82e181dde8f1b43be23bd9138e0bdf43bca15600a52097e04ed8a1280e9ca145422602cb81634284b02d1084784a5a891a4db4216c8189e0cc6417f24ef1c4f283a4fd32367d1b4c86d006d381bb81bfe0dca072b813452b1e119c029f2148009f48956190ea52d529d81bb91bbe958f03680369c1bec072a0380046704484967216f48b8b45dd02eec1234847602d90b3a8200285151176a121123505b13eb127bf5033040045bd22528094c074e44ed088d0f6149fc11abe86b143340335c19f60cf713e909078f30946684eb8c1e86afa19a08024293829a41005154e05a010d8a8d9046bc8e0644a381b403b1627d81197040045bd2252812960eef427609968344a34591a2e8668066b8336819f69f2e4f5c226c13f527b285fd060e91868275c30742e2d0c50325a194e8c3f18ff0e375100a1b581b567e9a4fb4a7e33ebf222b32ad27da46b3a35a90cd00cd7033d033f8fd1c276911fc419c63bc13b029788cda0890701e15768aba420d0213840dc13b13e0411d848d427791484100116f48a7f02a0055c8294853e8358819f13db42db8168c85494f371d674f831e210c1d09df0a0305a1385904ee468f058505ef233686bd21af91afc8668066b8336819f60cf7035907e8c5bbc132810d6088f137521fb05150269d456a13521b3ea1ff1b4d0d5f5115a19a0199e653208008cfb467f29dd90cd00cd7046d819e819ac194c2b250d3653b6069c82d5092b8200a121516f68a7705358289c214e8dbb436f236f90da006d206d38367c0dc40dc70375037681b5e0709038201591155405540413223f817348449025a020fd09a48b2b02380263915d48492422c1d7a867da33f90cd00cd7033d033583298121219ae1a5a1af486be43340335c199e0cfb067b86530cd24306d1af4a7480d7d046e120d040045bd220580880044105c5a760c22e42de91f1610604a5a0b8b827809eb833b0357d05443e5d17b61f060b581d3742da091a836801bd81bec744a09421bbb469b21a710cd00cd7066786531170412853294430d228070ce160c058402c2816181ede87b650fc8ea685f5070210f6c8718438ca1c691c6e8585036801b481b4e06d60377037bc1bfe0e270393039681bee0e5f06e50395c1b56119c138e01e914e3a0ea64ac7a52784ed266f8200a1215190ea6f902682255812cc082644eb843a10bf00bfa07b7a9c004e0c8a6a052b014a8194e8492461f816b865d4321d0a7c8521027d0329d0c629bf62b1e0ea6421c251f85b7014310c80847c42fb040145b7025b80982099e04bf020991e6c882704eb043544db28a6e029c8563c1d4c8438086a22ff84dc0218504fba283c0c808b2e0b450c87463d030fc194e8ccb4ee082d7c5bbc2de94a4e84380925844e548c62e2e190e853e452b01414194e8c3f13ef040145bda94ec4c5407b642c289a6512dc04c10261025f81e6c89d61353012844ca4255547bfa1bb91bbc86f0436801b481b540d9f038c01be01c540728041322e69173604b41298219a01a6c1bbb450f89a883d24100516f6872a4d610e5785b704670293a8621063fa283c18ce05a2423909fa85bda321d134e86ee46ef2377d0de086d003690369c1b540d9f037b037d81c1c07180395039781b5e06f8038101c240e420700070d038a80e5026631293a128813b426705338a46704b38863106330329d1734a3464b4726521eff07a4421c0287c37768d36434e234e90cd00cd7066d0333c19ee0678446d093f053d829b82b1e0ea644ed010e04ca40f7f532881e9109e20a1f0284a6eed08e818740d39259f4af304014242a2ded190e860905b7098c00c82850a4286285dd09f0049c03110188409f20c3f02492168917348ca742ff01250124e047c059d8332d104c8605041fa15a4162c05760a990b7b45b70319c18cc0b9a50be949d8242a2de916f6855802508976514dc05390ac783a9913b4058612aaa1bb91bbc86d003690367c0dc406f2037a037d80e30071e039501be01c74256f12e3296454b3e0f7f51fa28a4c135625f74633031ec17348b9b04b386de1253089fb42ef019a0124c2530024923cd91274139a0802848545bd22ded190e850c50bba127011f68621061f810b008540b9a4653a2f3d09cc0bb705ff018141e6c9b7843dca173832ea84500e499a818ddda902542d634da4a8625554377237791bbe86d003690369c1b3e0df6038c01ca80df00e3a06df01c0013ae256f12d901e91143e1bbb469b234dd0d38866803350335c199e0d2b0338833dc0800846e11ff2279d120c99090415a1c485bda321d4b0c0ea652c8a967c1efe919c11fa2967118f6063106330329d1734852104b3827dd0a0c14fa144c10674a611bbb8643a85dd187e0ca7452b014f913dc142a16f48b7b42e704a84dbc4947d32128ccf466da19a00cdc0d7a06b58307d183c8bfe481d0b7a498a895f51abe86b24334033681ace0d7e28db197508a181ee5214e3dbe16f48a260ddda4e390d388d3a466b833681b140d7e21c9040145bda25b8098204c204bf0209917348f3645cd812d0152e25304334034d81af41bbb45130287c1efe87a4431082ed90bf00c1f50b71b78826a26e94134ea52d04ab03cd912dc07a444eb0287c37768d36469ba19a00cd42530434702fd826e42c1c0b08058603dca3dbd1d4ca26c129889a78200a2ded1b8e8dca43680369c0ddc0da6038d0868826a425b8d78c2de91ace129e21ad0b7b426a2269d2f3889670261114189450ea68ddda34d90d388668066b8359c1b144322466c079151e9216a816ac0f6f52758307d1af48d7b435f235f91afe866803350335c19b4066e06678359c19ce068e06a3834e80cf2249d0ddda1ed91434244d1225014380f58840044dda137112ac082f040da223d428a844c044d83cd912fc05290268a1bb90da006f2037a026ac273410010bf0249c060f235e90d7c8d7e46bfa19a019ae0cda03370333c1ace0d6e06a3834e80d6406790ddda65d4143407b9524e81ed94894050e03d62932913bc09db0753289d879b4100116f48b7b45fb02e2d176e24a907bfa8ff80f48a43f0753222ed428a888e040da15482252084a079b22f1912fc23e2462783038495804d14dd2a259c228270ce0ddca1774368234682002144018ac07a4521f83a991176a14544470206d0aa4084a178d1e0008010bfe122f81ed948d2246e084421a891a8c8d474334019a819ae068e034e06eed143424814513014381efe87ac4e0422fd824a20f3644bf014a4e7848ff80a1c07ac43d222de916f68bf6092882e2d1e6c8bb704bf014a439e01ea345cd21b4012ce06ee09a30d67485e219a0153e06a2157509de04ed890b11d4c8f3646b3a42f10cd0089b033b2145921e2359d0d688d6b4334019a80cdc0676069b0357c0d780cdb0ddda65d4143407b952250912513bc09db12228ea685f52446828701eb148880a261eff22771e6d23fe03d2290fc1d4ca277487d087e45210f365207860491fc82ddd32ea0b5f03dca2c3848582409450d028981efe8bea1217014383d6490a0143e1e9216f489db079b2180484748fd1481c9c33443f010f0087c0abf02b00367d0da286d0036901b700e100dba038602bb90b04848545bd2225d17ec091b05c5a22d9176e8f8a16f48bf605c5a180447283cda08009bbb469b21a710cd00cd70667833dc09089591046d881b850f811b8377684844c39869c86b3219b81a761bbb45fb23ea9191070cc2f38a19d037726da10da00631063308d19184c2de917168bb7030083cd913b60a2607bfa2ded17d4050e050f81eb10f48897e0294873c03d468b9a43680188412ce054a038e0bb682de2357d0d6086b246b3277040cd0066a066d019b80f6c8ccf06ad0359c1aae067806bf034ec183c8c1f4ddda2ff814340a2602870287c1efe87ac43d222fa808008b7a51cd270cd10fc06d1519123a990da40561055f822ed428a870c11c802fd8089807b945c5a1609111c0bbf05df02d7c1036842416750b7a45fb02e2d0c020f3644ed825f80a521ba548749ea3820022de9089c0600040da2e2d151e082e02e885948ef02321916940b4b02d3041811abe86b04359219a00cd40cda06ad0359c1aae0d7e060f2307d46e42dea144c18f23bf42dea3bfc77ee0df027ee11be209a0da006f409d106d20da30b7a4c9f0c86823894ad85ff8c1e85ff818a066342aa82c1411b0495c36ed1b7c86d006d381c600e08754243b021e215950401481384858200a371d1b9486d006d3836ec1b4c08ca422b082685db8b9a865321c984cda2669095c095b292f05f819750f4744ad012b0a4bc116023242ded190e8718039502e69188e329e0d128d1643340335c1ace0d8e035f14da83691b708318864086d38e57820022de9463e894a04a583bec1e1c232c09990a6a028304fc864321a251a2c8668066b81ac40d7c05bc45bba84c460fc36ad38427e220c00307a461e1de0428886eed1a6c869c43340335c199e8b820a4009470225024ad15dc846c02a20b27883021444c3c432190b788b77432b1b21838c01ca820944c5a16f486b143592335c19b40d4706bf1ddf85bd2764417168c1e4a370d6783340198084842de9190c8b8702e2018400c2206120613019200c92074a077383ba80f1807be07cb01f780fc205c1032308b350a22220545b11cf813350400467b834580908890744cda26690832739645a61058467da8b480cd07446201e653219f6866803448266d3a88266a455c1e6209a889a74edc06418853a880444d80dbb4f3081351134e86d003d0a25b81b3e21a603d921490456a0f56428f0286c0a6893d20a05040149d08b7b83340335c19f606b1327f1d9d08012225450d028980a1c0a1f07e321ec91eaca291421708814453e8bea03e827431101c246919f68cfe43340335c1abe0cd605bba64240eb489de1139a20782d007e20fcc48815147c89c05bdc895944cc091a467da19f919fc866803350335c0cec0d5f06bd01af019ac0c1e513201f410b6007da4302289dc0eb489de043f22738200222ed428a889b2ecd0b7b48a183ead4402226c0a52a76d04d3c1bb91bbe86d006d38371c1b7c6c8217d407d042002246919f68cfe43340335c0cf406a2066b02ae9153e0599040da236c241474085bbc1215190e8d9f46d3236ad0da00da7036b037fc0e4c0dca072b838dc0924958f08ce070200a540c7f429f218c40a42329e4468091a467da33f90cd00cd7033b019e819ac08bb50ad2145911682ddd3a6a86b24497033680cf085160930049a42ad0d5f4358a19a019ae0ccf067d9dcf91028246919f6867e467f219a00cd40cd7033d035581abe06a106ad8335816eea207420022bbc441888ef040da5b81080088ff020b0b2782002241d0b38a20304238aa682d807da8ee8090782d9011d8e86c48cc20042ff82c141c610e3486d006d3836ec1b946c820b1287e60a22265e080289de043f0430d0e30871a471ba1b401b4e06d606dd837281b56158f0465a414d0f1c3afd17d43bba1b7695704368038382b4c11244134121520948718438d21b401b4e0dbb06e5074cd115e124a43a212161e3685161ddf0e9f428b0eb782f7099782d88c96870321c110da00da706e3836f80924958f3b0b0c9f43870668033501a481a5685a6084410ea16f68b9702e603a3c1dcc7d4e190c8d5f4358a1ac90cd00cd7066d0359c1b140d7e0833831dd0cbc307a0b107e661c0c8706436801b581b3e07180378a1a68f1a0c968513014443cd4100516f689de0a52a269d098404c135790511050f8f1f839327a68394436390d908668066b834a81a4e6c2e0a7027ee09dc139a190c8c9646c721b210cd00cd706bd035a829781d70060fa7528e9bc120513fe14d20802899e0260886004fdc7db8307411c841342fecd9ac18202c142c682d1412151b8e0df60249214a828641bb90de086d006d501ca80e50119c18ff053913f7190e1b3f0b7a43072177060fc19a0199e642609e027aa20ce1e343bb7042410370b060583816101d5c9fa50ead05113a61075143a92287cfcd41438143e3d1e08008907424221090ee1c8515120e987319df04a1109e22f780fa007c103c1052f11ace86b44334019a80cf40681428905b20b750586117505110fd6a8501125c241e3f5a85b20d94224bc483c81e10b0c211e03e801d000f6c07c103e701e081dac84c212fc1eba0cac64be080099060d0da357d0d6286b243340335c19b40cfb067b819e0117488bb482aa24b811341dc30905040045ed8845d08140816022001d20fdfc1001414e20a91086a205c081808ce0467812093dae73660800a0bb107ba3bec39b28d6746b5a19a00cdc0676033d01a881abe0cdb045da2ddd0b78a07c0241223bc0b32120f1037040045bd27ee50948094a025301df80f140eef478da686d3e88051606afa1ac90cd00cda067d834b81b1c06cc033c02469393008ba42d9024b8113c049903be274d50ef28530050f8276c0a52097e077b27e20417ea0cc4627843f86634100536d004d1441b820990852050c46fb237dd0da006d203930395899fc32193cce325a0c040c0608a9040045bd229fc0a800b8a07b3810140810055c43512351d0cd00cd7067781ac411748b77424d100487871fbd8ee20b7785bd23219170e05c4030881848184c0648032483b9d04e41308268c82411abe86b243340336819f60d5a033c022e920b08476024d0b37820022ddd0b7885b2082c25ed819f68cfe445da19a019ae067a03510355819ac207c0593a1209083008ef10370400458f8236c3a16157216f48c865029a18440c240c2603c601ef80fc2079843e821d6917b61fa647e3236990a2c13454fc40369c1eac8e57050f811b8233804844dd3819e919ec87b24334019a808f00d5a06ab816710ab22c9e0800a04a420502058122c091703a0273650b0a7956406484a403ae03bec0efc0f0e03c503bbd0f04874e42c282f6c3f4c8f1b46d321458268a9f8806d383bd91cae0a1f08ce07e6cfdf47fbc1d5687b603e083e7c1e0c07ce07b703b580f289fa646d32369c1cae1ffe4583880580fa4906745130359d1ad48668066b819e819fc0907423b1055828b04d153f10119c062781e99374e0a1f03d7211b808f00484433d219a019f6068003500356820aa85b205250784416749e3a154d19060d0da357d0d628668066b833ec1ace0cf70cd22419c14340a1f03e927e203d34161417b605ec02f507ef43fbc8eba076581dc81d7c9eea474d21dd914340a1f0fd327e203b147f113f9a8a2e077f03d9c0f780ea647bfa73653f4c851606b3a7e200cd007a4469b0287cdddc100116f49fc5453f815000ab886a24ee60d478fe11cd983c887ebd1ad49eb93ebf18fc190d1d8439b31ba70ef90f8b03e7241812968736634d69cd946b3a35a90cd00cd706af833f81234849a16ef079447931cd985ed02f5817bc07d003a001e081dac75fa397610060a920aa7158d0907424c091a861b011b80c7884844363219b867d411e0ee4411e0483c2a9c5654100516f69f8e0fc2a4671199c072a4da681b400ddc7dc208028b7b439327dd039443259187e6ba21b4c948e3eff04a13caf06424ee107ddc5bdc30fc653c1b400e54467216f68d9f46d5a1b400dac0726071b87774321419050c8486323a1106d006d501c600de004d449d089a785bd232190bf80bf6064b26de117761f5846cd21b390cd40cda06a501aa4d43433683484359d1ad48668066b8357c19fc6c36149e246a16f485dc34e50b7a42e70174026e475e07d54316cd42c7add0bdc0bd702f482f6c09427cfe08008b7a44a501298080844060964088f09bd0d1b4347219a00cd406b03281040045bd228983dd41e210f96215000a840b8a0202810203d96866806ad07cb83dd62cda0bf819620b644012107e209a08008b7a464327c310cd00d1b069b0357c1b0e0b7742de216c80b620c9642fe028fc1956060e429a231d91234862c033f233f90cd40cd7034c835a80a509067427082528f33c100116f48cfb034001a801ab40d670833a2528094c0404040787bb132808c86435821ac50cd40cd70347019c43cce043a464b216c40c52091a423b0293c126e8b3a444f8aa68ee4211d8a584100116f48817020602338119e0b8b4f6b8906820022de9085c04a10f6b2205c081808ce046782e2d09049af81acf040045bd27b29171404050204028983b9084760802219a01abe686e08008b7a4f5f22528094c0a260ee4211d829620d1b06af8799cee4c2de91716997406b522ddd19ae05b22a0f0c864f50879c83c420c1f42fe032590b62062905bba1ac519ae0d8a05130c7783722372d0da40daa06f50379ce7541bc80de873aa0800881702060233c08d219743d2d04f80a1506d006d50367c0de05e72190c9e874298829983d180c9645ab817f0185e1bf7183f05b10314831dd166e9c111b0f1e4e190d0b7a46c72363d0d90866803350335c1af40d5b06b50307d183c8bf605c5a2ef8177e167208008b7a42a0015082cd4321914cc14e9467da19a01af40d87060fa31dd0bf80629192d05fc347d1e6104652232d115c08ab293f0dbb46df21b401b4e0d9f038c0377ce24c2de93c96321a2b1e40be34369dc51abf0c8646b3a35a90cd00cd706af81b2016ee85bc42d89a858f22018390bf805ce064b22e2d149c69ca16f48c86430501770180c0b8b464b22e7816ae0a3f0cb1187a16f506c83b6f05f93669060002a8857a82fe0c1f85bd23219183e8c1e432b017e4195405bc45c5a1ac5177c0cd73c490c86432202fdc3626307e1b1418e61af499b81afd0d7a46bf219a019b406b232811e0d02de26c281abe86b1460f219a019ae0d6706a39e018c1585bc8200211e4126e884b16751df805bba357d0d6286b243340335c19b40d6706a3835f8183c9505216110c90e858aba85bd217480ba2164617168bbf05df059a85bd232190b641d4e0a8302ae915768c1f460f22efc0ba406563b230b7b4643a37bc0e4c09fa463fa259c0c620c660653a2e692288395e3056686e157685d2183f0c3f03109d0085bd275990cd00d7a06c38307d183c863c463ba1744177c76460b322aea19ee66920cf48cf743340335c0d6266ce36422dde120e9d35433d216c8a58c126845d420b840dc30fcda6c357d0d6286b243340335c19b40d6706a3835f884cc1764dbcc32190b78989016ef096702610b9a82a49d4b820025d003b4814da46c721b210d928668066b819b80cec0cd6067f97368200235e91afe866803370333c19f65d3210d4697616f48c86460fa307936180bf70ec8a2ffc177e0c964e899ce985bd2321917169d3746b3a1980d6942aa808ac413a0bf40bf729a91cde10370c5a198d08af119508bb46b3a19a033b42469195e09360a690b7a43e08415532822e2e0af824fa161c2b1e16f68c8745f5817d817dc0bef064d06a0c3acc2de90d120d7a04cd2178060f4744c64b41669166c850018bd1cf908010d8e0643216f116ee9d5b064b252c1126c0cab0e91a52b031e432190cc00cbe060f2531063bc2f780bdc1f4a1b0e18f20934246a1abe9d4d30f1104a159506d20e3314b10d4506680667992b85870acb85bd22e980bf2099b4e8f219a0344c100119f6867e467f219a00cd40cd7033d01a6419ac1c06040da106424242de929dc321a120e9cbf16ef08ca456525280ac7c1001119c08cf0903040045bd235e90d7c8668066b8359c1a2c0b8b44a5099b864321a700d7c053446570c1f85bd232191ace0d8e064b26eed38a6869c45d30335c1a2c266e0cd0363a09e2285e0d120d3606bd1cf385250a068e200b7788071058854f881b86330b9a82a50b9a83108b9a869589ea8200222ed1174844e2ecd1ce11abf066a39b51c2f1735084a10370a56142d07d045ab02a28389616f210cc6e5a097073d20800899a441589978256081b84cda307d09b214d20e32871a43690369c1bd40de604d589ce83510357c156e8ada0b79042610370cd70358997583350cf68334033ec82c4216c4134529c20041284e6bc19a067dc18a46634355c59346d485bd42a282c94100138a21cb4440b81030119c08cf024481228398485300e5f02de90b7886b04dff2707d295e866a05cf0365832c472f8120c85bc4a548cf782d60707ccbac10e8242421e810ec209a08f0241a36d4329e0802887b043b88268e5823d9c1f161c5832eb0b7a46432728d16940b4e078704181295e86b04dff219a8173e0d4e15b7040045bd2725d129404a6077d86e8d0d609c1f433501a38d1f41438e30c321939188a2f028d02de932ea86b04dff252bd0cd405d025730b7a4643271c038081ba346afa1ac137fc94af4e0fa19a00cd405be05cf82e7817b4064402d6033ec0d000d4e0df7a6add12348adb452d869580af26ca208008440044307198cbac32191a9e0d8e064b2180816cc2bde16f49bfe4e0fa16f80b586b3a08008b7a44a5825381df60f0e048d2292811d614060d609c1f4335016b01a9c6efe377694bc272d0b7a464321848184c074807739c3e8358271042c8c100516f689db026a2269d0980097f357906b043350d5786afa704459bc65d51abe8668067d8356820b08b67023b0b37837b037d809e2142a0802843e021e08268d958c868643a1ca40e586d5616f68d9f46d5a6ec1268a86d0036b0199818be0726071b9b43836b038dc82547038643432190b60197546afa19a01a9e0d8e0dcb857a82d802a6c32ea859a46afa19a06ad4286c0a3c14d21abe86b24334033681b1c0d7e37b9104316f70d9f104d04ba025c05288e00a17b0295e6e8e37fc6e8e149414d235fa124a16f48d5f4359219a019b40d6706bf1bc28643235e91af686680335036381b2c0658192d1be9056da35390cd406b008301b8f86432159835ae9b94433401ac10d648d8e0335033681b2c0d7e032c06e5c30742de9190c85bc46afa1ac10d6486680335033681ace0d8e06ab836581afc14bc0307218080c001b7845cf82e78363e059142d30c968890106785c5a1800307430dc5c5c100116f48a7f02a08adb8643228bc0a3014d2147e14d20c380a3e13d50b7b438c01c7817348aab179f0c8746cfa36990da00da703930395c194e919c36d90c6629191ba41bbd09db36f506d20df105b037050b7745b31aeb833406cc86432359d1ad48668066b835e80d900c1e43010c968437081b8ca6099b8d4b86e3d29789b6643011aeb85bd26dcd0c040600030506e05190c906746b52335c0d900c9642d61ac585ab0b768dbc22e7c34e68668035302d58d3ac13004d3c25f84d3c17985cd42de917168bdf46b3a19a035cc2d5816ec8b6736c10df70a19052413970f06443f0e9e861f0642837704d4839621b5837341bb936721bc21ace8d6a43340335c1af406c8351505b0355d10670a5e079a8200a2ded208a0acb456522e69152c0556104d0ca748ce0317c320c17b00bd42e2e0da41c262978949132570c87438c21c690da00da703930395c23380ca7431806418321218805cd4321d134e86ee436801bd00e5404e942960ca78368036a80e540728267f0b5a19750c370cb10df646fba1b400da40dff072b11d28d1e8c1e83680df685b30c96876583b7cac7c11d849bc3018149c272a090a87d403dc049282c488cb8d0b8c868ac790a785bd217e435a6307e1ed407c603e22429c7c3416f116ee85b10d5821280c98c32191af49b0a4334016b01b1c325a29d22dde0bf46bf209e0279e1af48d7e43340336819f606b20a7485bc85450ab787cda116079d429ec2b1e8c7f4d5c0dc782f60c1f8533853a535d8307a0cd019ea0800888603a122d5809421ace0b790c864517814640a34137f28b1146e19f70b7742de22d9cd58432ec653c2419090884221037040045bd235e90d7c8668066b8333c1ace0d47040da2e2d086405ea29e90d5f06bd02dd90af0183a173c19620cd06b42180c271e1abe2dde180c325a16f48d5f4358219a00cd40d6706a702e2d0bf42b7a20ce8d674a0f05bc83680369c0ddc0da6038d01351104c84b417350e9b443f0ed78368072686432357d0d648668066d036381afc691e190c85ac32a10b7a45bb2246919f6867e467f219a00cd40cd7035c835e80d500d6a03072419c0b9c056c05efa2eec2bd42de91a9e0d670d1e057a85bd217a80bd80b8b46b3a35a90cd00cd706af835e80d901a8a43011a7c86432183917ee1a70192d0ace0af50b57192d0656192d0f9f42c49a3086afa1ac90cd00cda06bf1a6f85bd232190bd80b8b46b52335c0d9069c616ec857815b71a5c190d0bba198d14ea192d0b6616ef06a406a78359c159c68f608008b7a42f5017b017168d6746b5a19a00cdc0676066d81171117484140218081b867d8363812348c9645b3816b05bb42de9190c8b6702bc0246919fc8cff466b819b81ad406c905c5a3259173e05ac15b7060e45fb8c9686c721b210cd00cd7033b03358321222ea147e137234742dea17762e2e19fe246a15ec860e45dd817385c5c2de9190c8c1e460fa18000c0464f22f1e194b42230685514ec04a10d13256380fb2986932ad07594d0ea357d0d648668066d0333c0cf01909117719b34cde94fd8643216f116ee8b5702d9016c4ca841284336a8a6e029e067a4340e1a0a03aca22ed0cec86683367158f4b1c065583ecc10011abe86b1435925c1832e80668066b833681e5e87e24667833dc0cf00bea045d81d652b1e894606e3a527d0da0042003770206d134e84c103d8a236c0a1c1212080099bd46afa1ac52e0c197403340335c1e5e87e24667833ec1a3c0cf705f5064240eb2958f4b1c02518117c0dc7437221f65293e86d00369010800ddc0dea040da269d09d0082a04b7013040f4087b14603814900a1c0906448d224b84e5c641832ac190903eca56383acc19a019b406b2336719800c8319b28cce85bc8cd181d65089419780ccda3cbd0a2214bc46b3a35a90cd00cd7033d033f83100246a117686764bdb219a0307c983d05ab864bc5bbc66501e5e999503aca22ed2e8053ea089465e216f48c86428885c550cd00689069b035e81336899a460fa3079174c05e002fe013641716853446b521984c49465f00eb2990632131068104d044a0cbc03cbd3274653213bc158e0cb687d982d80b7786afa1ac90cd00cda06b3836381afc62d6080284854cab2357d0d648668066d033ec1ace0d8e06bf053690bd0091a424b01249293e8dc74368036ec0ddc08ca442b09a78643216f116ee8b5705b382d9812348c96467fa19b8364c5168200410010942188e4c5c063ec324e99060c8481d6513bc6292201a35aa19f6193112350601060302e2d0bf2325a199e8cd6466da19a019ae066e06bd01b201ad65bfe0b642dde0d92325a190c8cfb06c705d6c48d4100110be0434103706d21c0f04004c83064240eb2990d46afa19a019f619120465a1b792ae086d2021001c24103685764435816a81e5e985a123518360ac7a15d91b8e86d00e1116fe4c51a1c2121a0563e08008867042f081b86432333d19ac8668066b8357c19fc06c802de22ddd2eb8246a0a920aeb438421c250da006d206e381b781c0e18cb0c672100131d007e24bdaa63300bd00f2f443798e38200263741e5e886f02f7021ac08620759440da13b82a08333e080089de04ed81d650f408867042f0206d199e8cdb4334019b81af40d6b0833950182002232cc64c2fa8bdac10012b1e075944338217810368ccf466b2336d0cd00cd70337035e80d900d6b0a6d217a020ce17b50fc50a1a053b029dcc5a4419ca6d4100131468d5f4358a1ac90cd00cd7066d0333c1ace0d8e06c5035f8311007e2428b05168797c1001190c96fe42de22ddd0e128b57036901b781196075944338217810369018466b216d019ae06c8192d0b5703300c968c1202bad0aec854902d5061c8a59c321920ce0c1f460f218f118ee8caa032f0c96820021211120e88db0475081b83690dde85dd82ee859d4357d0cd00d670a5e178b8483a335c67bc60f80eb298360c2ea29d82b1c07d945b382dd91abe86b24b83019a019b40f2f46b3836381afc05160a6d2419c3f1461681e5e97060b7909de0ac70232d0fb28dbe4ab822d9c1b4e0b7646ef8357d0d648668066d034781ace0d8e06bf053690bd0183004d3a1ec512dc097f052501e8108a453360b78840046afa1ac90cd00cda0667819e0bb4c2db8128e158f45af2371d0da038ae1b7c957046d3813041bbe269e1abe86b24334033681ace0d8e06bf14da838421c250e1486d003690369c1b3e0dc7037a0385c1c5c06de06ef01b602ff807594ac78232d09dc09de03d023cbd2e0c18054c03a19a01ace14bc02889715833d01444bedc5c782a0c54060cec86794334019b81ace0d8e06bf96ff8ba005d581e5e97d90bf305ed816dc08ba445da1130111c101842270226c0fb287a042c021605154e09db02db2295c27442db8092c17e1045d21130bcbc33bd0cf08cd7066d033dc0d640907424c0b77850d014b80a600a2602870287c0fc487b143d522fa82f3889db03d025ee9113c08ba433b233b919de86794334019a819ae066e0667834781b1c068e035d035fc2f66536a2f6c08ba445da226cbc9452c433b415240b422b2e080084014242a2de9092c089e024925e7c104c842002608206d134c888e04ab0137917ec060a05efa17784e5c2a5812cc08df107f0401426a2269d12cc04c1104d089f03eca16010b028aa70b6d088e2031053444ff84f0821705ccc0eb284a22efd0b7a4358a1ac919ae0cda068b035f81334899b460fa30790bc00ba6171704004200a5d002eac0f2f421e010f8104c8d9f436801c202eb486680667833ec1b1c17650b7f21ac919b406782e6d08ba445da2268111c206e190c8446045da19e112348cda0359016f116ee8b5702da0c96833b0357c117684462dfd04004a5e05d2d0cd00ccf067d8363829b48d7f4337019e4b9b42de90cec068906bd022ed183e8c1e45fb01368171685e00999040046b3a35a91ad68668066b819b80cec0cfe066d822e91176888e296d0401443f021dc10f60f2f4413212840a220d9f4368a1b400da4070806f505c182dfc8461022f0527d092c171d4a8494bc8b8aa19a00d120d7a04cd2540412dc09cf0f41040045bd2333c1ace0d8e0a6d21af919ae0d1604cda26690958095a040da25dc5c5c357d0d648668066d0359c1b1c0d7e0a5e14da8a690576858302c1c0b08058502c301f651f548f9f43aca58e02b1e16de4217021f81e5e84a1028885b992b5c94bc46b3a19a00cf45b822bbe84ac04cda345d19b4067c046d848482d505ba820022de92b1c8538053b013b813bc07a04797a5b050a620a660a74a33ed19fc8668066b81a241a360d6a0a5e058a90958099744cda12e408280b8b45fb04de8200a59442ae005110b4605851104e04ac04132367d0da00dd706f781c2012d616ae04632527d092c58ee090a88bf045782bad0aec849242a2024a82d48086b13370b7a4344a1a291a2c866803350335c19f60d1e06b3836380d6c069c048d257890a4c04b9029a22e2d0a3c0bf605d5a1ea90c2c27ee08028c170306056b9297887ea43f4a209c09580d67435a235a91ffe08264334019a819ae0ffe06cfa34d81a3e0cfe06a581ff80da00acf07fd8375c0fd08ffa04b581ff00fcc8ff707fb01fe80ff207f807f783fb81fd60fe703f883f7c0fdc16520463211302b2084c903f2224691fac852603f6014d1139489af1f9515e4293f0485422b02aa80b008e174368036ec118c844a0249212580a22163d4ad7252f11ace8668033d0236c10d612122be884ac04358266d29621a2608028dc74372237290da006d206d381c200e180da60ab40209908ac0aaa0b01040045bd2128014be0a660a74a406119f6867e467f212e00cd0066a066b81a241a3e0d6a04cd2265d0842095a085409cb8200232190a2215cb4afa055c02bf0844c02188206d20308ccf4334a33590a4c066803350335c1a6c0d7a068f81b200a688a3f064b23018183684d8139508c64a4fa125808624062080084854210011581554081b42c0233591c2e8cd70368033f81b7608c6422501249092c246a09c226ee16f48c86445f95b88200a10b810fc0877043d83cbd104c84a1028881b450da40ddb06f50572c0f4084ee022c0273d09d08529098d040045bd256f410368ccf466da19a00cdc068906b58266d1334895a025c8b8b825c026691a2e8cda033e15918ac822bad182c14de06030151017168c9644ad030dc5d5c10010bd00c17030601fa90fd28fff07ff01ff81ff60ffa03fe03fdc1fec15660ac7210b810fc0f2f42508144429788d6746b5a19a00cdc067a066d8206d11de241e089854762b041216090a9580422b02aa80b008e17438621b400da40dbb0372040bd128c0947092504014242a55c0205e894604a38527c09248dc746e521b401b4e070806d302bad152c209a08028dbb436f21b400da40d9f038482099152c044915d704004200a14f009dc09de03d023cbd29788d67435a235a91ad6866803350335c0cdc0689069b033781a3e0cfe06a58336c29d20acf040da1fa1084004b803fd01fe40ff00fef07f7054d0104c887b054b0112415d68709436901b781c0e151f04632159108980a9a0477842886cfa1b450da006d203840376c0e18098b07e723fa81fcc07f107ef81fb82a428461023002bad157c16022a3e05112a39040042108537c4e5c1f91132c8fd647eba1fb01fb48fdb07ef21fc10fe487f443fb03f3d09ac09ae029a23f2909c008bf1f970d6a466b833f848d452c46bd42a7c55d419a00f408d7a060fa307917ec05fc29e50668033b08bb822c04e8833b219e50cd0066e06c7035fca6d4154055d42d5c32c42de9190c8601060302e2d192c8d6a466b86c882d605bc8250091a867da33f919fe8668066b819b81af40d6a036494da8293091a8300818000f4084580fb30b7a46432307d183c8bf602fe02e2d17fe325a0b5416f219ae345a0a3c09570a660534860389cb869b21a710cd00cd706b3834582978265e0c7894ac0d7d06681a6d11201a6d0668033501a300d1c09aa136f0b7a45eb147c826a2269913b6263a0842206e1234889a1037141e1acf05bc46afa19a019f6246a1abe94050d65052012570cd71b150d7e466d06b2866b86b182d9091a84cba21184cdc277826a419a01a3c272e159686d01c0d118220950401481484858643a46700c848641430f018c4653c100116f48976025d02e2d10368d6b43370cdb86638c0f86d38395c8ce42ded1b569487036b038dc5cd4321d1b3e8da649a2a1b401b4e063103930395c194e861e0c850bda1717099744dba456034541215190e8b6e04950124911ce8b5e4295014840cb414fa0cd035ea183c8c1f4847218000c0207b9479b2162008b0232a080084a1029a234d90d388668066b8333c1a2c099a4218821ac40dc275c2880944b050f81e91273a89560a24a259c0da00dbb084684f2c9d942ded0b8c4cfa1b3e133e4200a12d012ce082643d22130414361eb208028b7b49e883dfd280213bf0a08a2558283a8dbb46df21b401b4e0d9f038c01ca80e080e4f05cd24670096805d902ed0209918fe84c1042d0313c0f588564428122c1820dc8d2e43340d5f88468128421d0853445fd034dd1ede866a02c481a3811968446136f10230820842342726858902c4012841ede87b9429a234d91a748668066d0359c1afc433e16f68b9b09f68408c09a886ee43680367c0e3004a109c9a2e690a6885880260034d90f728f36433403478865c100516f6895609ed236ed1b7c86d006d38367c0e30070405cd22618179c0826441f0159117ec0b0621d1108d09e5a13080f5884a1023c014d10a0290d71a6d139d44ab04ea4211a13c245fb10e885bda2e691c6e86d606d584e4d0b120f6f42fd10e889d90447c3d2419a868fc100116f48bb702600130817168f3643d621ad10cd40cea068f834bc99342ded12ce10e845fd03dbd21f8058905cd245009c9c100516f68dbb43680367c0e30111f03d22259c12cc0b9a44c30826881181351211a06ee43680367c21064e4e1a748c1f466d0d7e8200a23291196885608ae082685bd212840a688d36434e234e90cd00cd7066d0359c1b140d7e05c5a31dd177c307a0bd009d7020024c781e6c936507bfa419d17ae0d67435a24c890cd0066a028801a101a360cea068f8432c138c89c7445321828080404b209b9040145bd22ded0c70132d499f217181736129e433401ae41af40bdf42ee01438143e07ac43d22130412ce06210811813512082108d06ef220990c1c86d2054b817e01c742eda1b3e8da643680369c0e4c0e5708ce06418200a2ded0a1c0a1f03d621e91098204c205cd21c611c6e86d0036b01bb81b5604d444b3082685bd24c890b9c05d00250814d1257434de219609c64280a109045344a790cd00d360250853484bf01eb10942050e029a234d90cd00d2e22ff119c0c8509a74377237791bbe86d003690369c1b8e06f2037a038380e30071e039501c241c740dbe038004b1925ac4bfe104c8448092504a105bd22ded135612e2029a234d91a748d3b4334033680cdc0d6706bf03598171685bc45db817700b540b9a4307217e017f40f6f42c481528205e05690ae9048542870287c144c07ac43d223dfd0a52119c029f213990a40419216f485ce02e801284135604dc4347219a81a6e0d7b029a218390a1c0bfe03d6214a44e742de916f68f364956a2e6c0b9c0bd702e802e691efe84a1095c219a80d1c13721a6e0d7b029a218390a1c0bfe060381eb10f728c6602aa0bcf894f219a01a6c06b905bda12840a688a1f051301e911efe8bdf45db84a6112ce2e6a16f48d1e06b382e2d0bb805de138f0b7a45bda1ae41af40bdf45db817701734860e4310817e017f40bb642a50f6f820022de90f6c858502508275c24620f364933217a00bd405ec05c5a359d0d6886680335033981a360d360351033a81a1e0d1f029a2143824ce09a746efa369c1b7c110744bda213c0804444212dc45f2248a053442870100116f4924b088d049450cd006a206bd030790c020b8b48aba1ad10cd40d0f04bda10c8109e2aea08008b7a46b3844e5171690b222510bf6060fa43a11af484b003341139820022de91a6c869c469d219a019ae0cda06678359c1a8e0d7e060f2307d0c020b8b42e902aed086404361037119908de0100116f48b7b48fc81341134e895605d7043a117ec0bfa0907014d11a6c8d37434e234e90cd0066a066b833681ace0ce703470351c1afc0b8b44dba3079177e088f420a010602ae4100516f68a1f051301e911efe896602f882e690e32871a471ba1b481b4e06d606f5037981b5609ab0413222ac8e341005090a860905b701bb91bbe86d006d38367c1b8e06f2037a01ca81b7c0700070d026ac238c9098022c022b822e2082642492209c22b808cb42c5215a823a2053442870287c144c07ac43d223dfd0a52052008ce053e85bd234d91a6e866803350359c19ce068e05c5a223c17ec26ee09cc89cf429482ff80f588c1e4287035f90a688cda1a75048545bd217a00bd405ec05ed8269d17168f7f43772377d1ace86d006d3819a01b8e06f2039501c001a6c053442870287c0f5887a44294846700a7c852004d581249115c4372190e8cce03330ca78200225b812fc07ac4287014d11a6c8d37434e219a00cd40cd70667834b80d1c0cf70280a23b810368436024221064105c26de20481c6a0cd41b120da036ee20c6897e023c07ac820022719219609c744532212c0842060a020101571151444220898045803dca18000a9c0c1e46bd235ed0d7c866803350335c0d480d4f03470351c15ec8ab7456722b5815ae26ee088c0449089f10ce86bd0c1f8335068e85bd2454117168d1f433506b484b30259c8a142de921aa10cb05c5a10011ace86b44334019a80d440cea068f90fd86d3871a85ab05bc841322e691b5686d61c6f0f6f46bda2fe80cd4068e1377040045bd2333c1ace081b489482e2d17ec0c1f487421af917540cd706a382add108e2aee12f4435616f490d5430081788183c8ab7435f2335c6a3c19a06b3c30d80c7884f44362219a8695c2de91a36868e4334019a81ace0d7b05c5a30790bc04356080091074423021280ab889ca454501828111e26ee138c89c742260182808c48446137709b7426e22fe8447c182826e443804e34100116f48bb7026002e2d1e6c8d67435a219a00cd40ce6068d833a81a3e09b744e32432c111e8402114d06d00ddd04dc460fa1a390cd435ee183e85d10c790d2e43340d2a84532212c08422aea0cd0361e090a8dc7037a0124914ae139a0cd034ba17168601060f2271d1af486681a3d06d01b8f107716f5044907b7a275c823c2758180e271e21802dea16f4863c463ba186418ac2e2e16f685f402f90b9a855da2ae9151c0a9e1717040046b3a35ad0cd0066e068d81a8819b60abb440da20d8083026de08008b7a455da2ae9214c0bbf040da2a385c5c18045c5c2c3c817c2de9199e8cdb4334019b80d440d7a06b582ae9183c8c1f45df817485c5c422060f422ac08ac108f479b21ee51a3c8c070334035e860f41130839c2fd85c5c2c18160e058403dca40bc7b7c2de915768aba454582efc5c5c2de90b10058903dca3dbd20dc8d5f4359219a019b40d6706bf03079183e860002fd0b8b8455811581e6c87b9460389ca82c4016240f728f6f42d802d582dcc1b406cfc2de90bd20bd7171708ae0925096e04bf014043d64321916940b4b16ed0400475301d501d5e4042177e2aea190c86480324891a83e701ed848d41215119688ca4225022a82494232915948dbe46d3870485bda2f980be02e6a0b080bfa183f058902a50acb85f3817c45cd42ded1b3e8dab436801b580ddc0e37026a22f9c5cd410051b3e06f2037a0209913560987045584e6854f0aba8200a1215119488cb422b022bc0892044a0413212491b4c8da71b950b7b46dda36f90da00da7038c0377c09a884d042f2017d05cd410010f7807c803ee1010820021e441e4c0796040da246919ac8cd719fd0b7b44fda27d90bac04f245cd237b91b5438da08008ccf067d8206d1f16246a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19496 23591 == neg 12 ||| neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 76 ||| pos 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 12 ||| neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 76 ||| pos 86 ||| neg 96) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19496 23591 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 18 (by decide))⟩, ⟨(sz.holeEC 19 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 1 1 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩, ⟨(sz.scPropC 2 1 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 3 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 4 1 (by decide))⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩, ⟨(sz.scIncC 7 2 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩, ⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 12 ||| neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 76 ||| pos 86 ||| neg 96)) (b12 : f 12 = true) (b13 : f 13 = true) (b14 : f 14 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b76 : f 76 = false) (b86 : f 86 = false) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [25, 27, 28, 45, 65, 85, 87, 88, 97, 106, 113, 128, 152, 172, 193] := by
    by_contra hno
    have : (neg 12 ||| neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 76 ||| pos 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 28/2=14 by decide, show 28%2=0 by decide] at ek; simp [b14] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b14 : CertH5.Sinz.extAssign p w 14 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, true, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b12 b13 b14 b22 b32 b42 b43 b44 b48 b53 b56 b64 b76 b86 b96
