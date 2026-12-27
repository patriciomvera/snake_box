import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531)))) (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1105927)))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 1122313)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 84122371432583))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 85221748859011) (leaf 1155085)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293082253))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893927177397289094) (leaf 79724190736521))) (.fork (leaf 97316511015053) (.fork (leaf 114908697059469) (leaf 114908697059465)))) (.fork (.fork (leaf 114908697043081) (.fork (leaf 114909770817673) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46732801155093))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 117110136316053)) (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782145159))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 48929945346069) (leaf 48930482233367)) (.fork (leaf 48929945346057) (.fork (leaf 48930482233365) (leaf 48929945329673)))) (.fork (.fork (leaf 48930482233353) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101715094462613) (leaf 101715094462601)) (.fork (leaf 101715094446217) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 18144022454295) (leaf 52229017165851))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 55528894308389) (.fork (leaf 55528894341157) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 125906229469349) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 30239724199943) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 1384489) (leaf 26940786663461))) (.fork (leaf 22542605918217) (.fork (leaf 26940786647049) (leaf 57727649128485))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))) (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 61027123585067) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 96218744414351))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 131403384971407) (.fork (leaf 105015105872015) (leaf 131404458745999)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057)))))) (.fork (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 33538661720085) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702322573461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135802102669463)))) (.fork (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 132990990575935767857922200))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 136617030250594996665729156) (leaf 1630279))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127008023044231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 40136939708425) (leaf 57729259986953)))) (.fork (.fork (leaf 57729796874309) (.fork (leaf 48933166948361) (leaf 57729259970569))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595131529) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 44535388921869) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (leaf 51132727140365) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 1695823) (.fork (leaf 61028331806795) (leaf 44535523139599))) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 61028197523471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 122609439662223) (leaf 131405532684431))) (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 1712209))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 101553901350691461298454544)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045589)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 121510599237843) (leaf 121510330785989)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 134704470319301) (leaf 117112149942421))) (.fork (leaf 134704470319253) (.fork (leaf 134705007206597) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638))) (.fork (leaf 135804250415303) (.fork (leaf 122609976631495) (leaf 135804653068499))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122609976631447) (leaf 135804116164807)) (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 123709622395033)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364418639) (leaf 69825364353055)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202699579599))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 123710025212121) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 123710025179345) (leaf 141302345490641)) (.fork (leaf 123710025113761) (.fork (leaf 123709890961617) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174052606756505026764))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192107217))) (.fork (leaf 132507192074449) (.fork (leaf 132507191877809) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 141303419347153)) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 64328208916533)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672215) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833435)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816731))) (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 70927023825007))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4227337))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4358437))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260185) (leaf 4342105)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4505993)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4473273) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4456903) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4506093) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13825564750)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 113259361976336) (.fork (leaf 9664421904) (leaf 14698020880))))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))))) (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))) (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308830248) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 113261241024556) (leaf 11543470124))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 113261375242286) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))))) (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261912113206) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))) (.fork (leaf 16309141582) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff3256214a00a5211ae5ddb38f45129450c321e823ff8c95885280294846b9776ce3d144a51430cc20a9a9ec8b66048702698404c8fa84f105270293cc7a28b0f3250191b2fb559168129409f7324a03fcc1cce0ec6078b83e681f6c0fde2d70077687ff09c814e28648651f0384141ff60e6f076703c7c0fa20fbe07fb18d883bc43ffcc8b40e77073d83a180e880e97038f16b8073d43ff81ffe645a322e191ac1cee0e7b074301d101d1c0748474b23a5c0e3c63f2320ea16430d1d62cf21159168c8b6645c323197da9c7e461053211e41db1f599168c8b6645c04a5191650a558faac3e83b1ec8421e32c6a41feac85ee105056d83fcc1cce0ec6078b83e681f360fb607ef03f7c1f94e39b421218facc868644045dd889190bd0070251ee835cc1b5e7ef6c86a8daf436d235cc1af606ce06cd811d9c7d6081e422a1fbeb1f591de86bba1af01c5e101202c763d187ff03fec1cde0ece078f81f441f7c0fe707f928f81c83a8590c7f155200593552787ff03ffc0f20e1050e7d0ffe07ff98facc7a28a4f02948404919946048438b238bd1ff60e6f076703c7c0f2007d103e903ef81fce07f407fb03fdc1d2c8d73035e08f811b2e0daf06bb98fe1115c10b910128232dc68a61fb1e7d0ffe03bc362cd13dc0b1704a55ae087ff98fac0a5405280244981210e958faac6c23ede1ffc0fff31efb8d4809120488138a039dc1cf60e8603a2634e87ff83fcc0ff40e67076303c5c1f340fb607ef01d21bed4d9d544878252b1cdc3ff81ffe639107f781fe01fe48ff303fd0399c0e680ec6076383c5c0f180f9a07cd83ed81f6e0fde07ef81d21776c5f6a6ceab812112940ad707eb38e60c736842431d5052ac4c4a08cb71d5987d520ea36be2716891ac74c8bbb1123217a2daed8e7d1ae60d720ec62366d1af606da23bd0d9702332232d11ed8d2e0eec89ee058bdae08278827dc09f004fa03bb21f09aab23dce1ffc610330fa18d48c6c2635d427881498c090e04d138a09c81c704e10503fa637287ff03ffc1cee0e7b074301d100e920e96474b81c780ad80e8b71b9839e9b0ab62ce115d8b721ffc610511f023fec1cde0ece078f81e400fa207d207df03fd8c6c4077844fb98d0479f555e2a9043ff81ffe0fbf70828e8a87ff98d5c0e7c0e87074781d2b0f843ff8c20a079003e903fdf0ff43ff81ffe07fe7082874c874b23a5c0e3d868e1b5e0dda04afa2959083009963f5f0ffe31a0a13c82e723e1e0a820bc607ff18ce81eee89f6319a61fe87ff015c0c6600f8744f9187c12024a75d038b34d5c717d8c91149e0529080929d74c09087164717a9c811ae606bc112fd54c87ff187f90a4c0a47302422b3c4e408ad630e315531c5f06314440f865ac3b7804360f63630d423018c38a6a60476715762a1859d910c888598c00c6088462040f235c91ae606fe31098b5a8940235cc1b2e087708c90b4f023b2112025020d97036901191087811fa119c90f5441d8332d199c8668466ba1998199e06690336019c00d1206b106b7033981ad60d4f1a7d98b80a766845144679497697a42d7d18560506315a52da87ff03ffc1cee0e7b039f03a181d0e0744074503a381d1e074903a503a591d2e074c038f03328c3e084f102930291c13ee09f204fb181214e30874243a0a2b3c4e40856a02b61510d178c554c692998a7d08c00454c5610c5e422323128166e5636c54c8b4f02c004a040b6085500378037c8c0b895ed15e762a1023b236791aec06c408710b3b098a8b5ab138a23b816760448314c98140232416c118dc855006cba1b311b348d7306bb01af01ae40702038b036181b4c0e3606ff811f916b48b3f02d203259192e081e442f2207c09680bf2297a0329da7a40c27061d81711174c60a504aba14580a3260a143336200b1039891921ea8ccb43352199819ac0cff034481a20c4b20c6e423b326c80d9c8d7306cb81bf808c88b5a444382ce8a6de8654192d0c6e42a802d3c0b480476436721b451ae60d7e03610365c0da806de038d01c6408c88c96444394603103431b91ffe0550023b21b391b3c8d9f4368a35cc1aec06bc06bf01b081b2e06d4036f01bf81c34071a06fb835dc1c0e0719023222079085c622445a781690192c8c97303794f48380039fe0b608c6e45ad381690b320b3a02ba029fcc4080c964585217115184865a02fc013011734305a1ae486ba46b9835d81b2e0de606fb81191c0b48574020d0f804585452acca7ca309085d81be3ed28a0a29e921983035c1a240d6382921ffc610503fa61f082d8387d5177626a345cd07e504adc7e504afc3ff81ffe0ecf7082873c87ff186f9c20a0ffb073783b381e3e07d107df03f9cc3ba07786a90227b8129409a62d7038121162e8f8218dce1c846cba1b311b348d7306bb01af00d9c071606d3037fc78cc8476459d8112016b485a4064b2143010ec11fac38610b93b190acf1390354991f0435dd0d780d9f0b7fa21dcfbac3ff81ffe0e77073d83a180e880e8e03a483a591d2e071e30d1b8669c2de89a708b0b81211c0e8e0a4303018200d780d7e12f30367c0d7c27543eeb0fff073d3641513dc094a04d396b81c0908b17b58d617044d3981210ad8618e46cba366d1ae60d7b06b901b684ea8477ac30c27540465a7dd50d9c881e46b9820d9e6bc35c91aee8d73035e01bc01be406fe06cf838bc08ec8b3b022402d69119485a4063721540192ce05c42c0029a918762bce1ffe0e7e427b1859cc02e852402691843d16764e021ffe0acf1390215b01d16b6df3080214840a4804d00269030380e80e14d459d81120c29e8d7306b9152e90d988d7606c30369b08341b080da5531e18dc8fff309a2169008ec86ce46cf2367d0da28d7306bb01af01afc0d9706e7035dc1b8e07190ec638188192c883703a12325ca7a476f2c22894ab023b216c11ffe06ce46cf2367d1ae60d76035e0365c1b940dce071d8371c1c0e1d8c432f38188106e0621031481d09135c05c44ede22e28c0b00741461f811244e3431b993640c96459d045a45ad42d790dfc8dfe46b9835d80d9c0d8606d3011d90891531e09a8056ec0913b6d183960489839073486372db7c09ec606a447702cec089060e43078811991b2e8d9a46b981af00e2d83a218dcd4b2706ea35cc082c07160465236690d7806ee06ff82959b1522d6a14360a3f3045a20dcc1b808ca422a04a06a59416c118dc8fff02a80365d0d988d9a46cda35cc1aec06bc06bd837180dcc0702038b036181b4c06f106f9838d80ddc0dff0360811f9a98e8b5a421337264167e0cbb040f83259192e51650653a1d0509ac0c27061d8171114d40ba62a8322bfc4edc074269e9182850ccc068903589829412ae8519c1491aa516bf09574255228ee99ac18d91a9406b429e62d3ec0c80d3c8453301248188e533044aba12a9aa3c86b2451d01464157e0ccf2a8721a2809cc137218dc855002332365d0d988d9a46b9835d80d780db7038b036181b4c0daa06df038d81bfe047e45ad232ec192c885e45f914594194e8c3b0497880084bf42fc8194e84c0461d892f861594de823b21b391b3e8d73035e0365c1aee194f3b1908aa046521124103c84d6041709da85a78160057942d690ae8161219fe86824333033580d6853cc46b30d3ec9e046ba91ae60d7f50010ffe07ff83fdd0ff0856e0e9505b0463723ff81ffe601745bf817000b820bde0324019241cd60e6e076501d981e360f9e07dd01fc41fee8ffa03fc21d2919940489086ca38691c3e8d7306bf035c81b1e601b03cf3430c1dde90b90b94221ed161e0b271a77813d80fcc8bc6a95d348a1ebf83bbdbd7a1f9a1ffe5ff34295140bcc00e07fa076381e301f360fb707ef81d21bed4bed25123212189c5c3ff81ffe04890244151191cee0e7b074301d101d140e8e074b23a5c0e98071e2c82af5fc1d168b1704f75914af3c17d2cbed4df4e2fa9b7d5819945fdc2ff3a3c1c1f1e55441e5f0fff2ff117f7d0eb85fd91d150fff03a817f6439f55510aa548752bfb30f1603ed155103ce416c1beecdf804207012281234091b0247039181d3c0f06078501e280f1c0f26020483bd9bb045f50459382128beb884f10290027c813ec0780477f37eac08ecdf344367236790da28d7306bb035f80dbc06fe070d01b100dc4071925a6330c0a99021ca218c86fe46ff237fd0e008d7306bb01af01af606e1038b037cc0e120d9a06f5036381c3c087b442d823e808f4077c423222678092008972fc5a2eec18348a9b53b601608579c31b94ed004a9424d012701df684cc460303259192e53b3101f05b06fbda14b80a600590bbd75d822aa2175d8b7208b27bea15f602a93b430c0f325d822fa82d27120628e0a46bf01af832a17da6b02b7d4abe9c5f536fab1549d199450c303cc97608bebd7d421decd0c30ed93ded63589031845717d49be9c5f53466517cb5102e040c2aa20e4b87ff5f5183c65e0483c85df683c3155103cd416c10b840b86aa8b0ffe07ff82528be4e8a5703970397c1d6c075c03c201f181f1e0fb303ed03edd1f7e87e207e303a2919945f2a2f95a1092f96c154008ec86ce46b981b081b14085f10f7138142c8551baf3c8ee68278827dcb5c03b9a10ac0ffe07ff97a60bd50ded3073b81cf01cf6073e074303a1c0e880e8e074781d241d2c8e9703a601c787afe0e8b6f6b97b65bdca27542f81a45850e048e076a9f835cc0d780d9706cf816421e7d7bdc3f800c1a6f7c235cc1b5e06fe1e452381d0d780e2fbdb50716bde75eea46b981c58bde4553fbdd7070e435e036680db2095f440f220d892c42c9a5a6416c11b5e0e1a025822e7860d435c91aee86be46b981af01afc06fe070d038bc1c14116102c84b4c87ff97af473d43ffc09e209f72be68e7a82d8231b91ffc5eb845c303238191e0e7303b483b580f240fa703f083fac0ff807fe6f5e37b00163c1fa20a825ebd02c80ef384575b84af1283bcdbc4e8541b70955b25ebf976081f8e0730078581f201d740fcf07d583aec0fc807c903c30d228bcf23b9e1ffe0ff303fd0399c1d8c0ec7078b81e301f340f9b07db03f781fbe07485a45179e43bb43ffc149e10126c1001c591c5e8d73035e036bc1aee0e072f4503b1c0f1967f21ffc0fff066503fec1cde0ece076783c7c0f2007d103e903ef81fce07f4074b2d2280ef089eeb58f0ffe07ff82c3cbc0ede1f6f36210380e480790479381cf9199578821ffc0fff2f2b01ff80e700ecf03e903efc0fe80e966ad92d22820248778438b238bd162e0d73035e0379c1aee0e07b3f705b047ff83328bc86852e052f0397c0eb80f8f03ed03f181d14de482d5a07d6af2302c5c773427dc0848551b2701085607ff978bc1cee073c073d83a181d0e0744074781d241d2e074c038f0f5fc1d168b17073d227dcaa7efc1618dcde2046470323c1dac5e250779a2c5c0fd085ec928309f7021205b9c24fe541608ed5d82bb0f0ffe07ff83fc90ff40e67039a03b181d8e0f1703c603e681f360fb607db83f781fbe07485a4501dd9bc10901267cd96bf87e542c5ecead779cbc0658152a030f3a87ff977d919945dfa472f81d701f1e07da2ef98e8a87ff955101cfc8e4bbbd50ffe03ff03efea92416c1bbd4852e029803f180f32d0c307733542c9c0555100f405d82bb1905b047ff03ffc081c048a048d0246c091c0e46039203a780ea00f06078383c280f140f1603c621e380f208f260793810240e7c8ef6466517608a186078643b622128bb78551b023b21b391ae60d97037f0a66508cc85ae6e54a2b28a34413c413e409f603c023bf915ee548d043da215c0ae05dae42c62f0b125d634fe0c6c85701f82a16310dfc8dff469fa1a810d428d73035e01998199e066c03670366819dc0d1706a501ad01a160d67023b2d3ec11dc0448042d8427d08c8877c450f0225c133c185ca355554403ce03cbc0f348752aa973d7f2ced967781d760786abf508ce431b21504bac684fe04ff027fc0a000758078303e5cbaea55441e5d0b1a0b7f952348f8655df0ca0845841834860c443db67800be80bf7042b810c00f44b4d5080f8f5685afb75010a580a5a075b83c281f1c07d807d901f700fc05d4144a50d3f513dc0b172ad983eb90ad037b3427d013e01ed687be6ea4a2eeecf1418d90a8c86914693a199819ac06b406b33bc3aaa20798ae96a202c087c0e9e075781d80ba5cb48a074d22c5c13dc55b3189aa20dc1634244208b096781f6ad55103a8c16c118dcdbcc4245024681236048e048f039180ea00f0703c503c580f1c0f26020482de816fc5c424587972481e1edca903be37304ba0604764367236790da28d7306bb035f81bb406fe266821c300e320b5e42d721970aa0a5b3a18dcdcf446b9837680dfc4cd045af216b90cb8059e047d8325914ac8e2e64d9d50586c3837581c2e0716176ca31b90aa00dfe46ffa1c010e028d76035e035ec1afc0dcb0378837cc0e120e0f0715038781bbe0a6a2a84a19040a18059e052b37354162e1db2aa368837021203bd9b8d0dcc853b601870182e8c1a477f218111777730a18d684e2260302eec1dfc8a2a427a49ab82a8013c4b8c889f704fd13174abbe38621f82a1bf91bfc8dff46b9835d80d7806f10707829a80bdc0c1a53b6170f015ec844820e95c95023b21b391b3c86d146b9835d81afc06de037f038680d8806e2038c92d31986021ca18dc8bf204bd8429064b4216c142c4c5b097d54b92e413721408ec885b050b012f90dbc8dbe46b9835d80e2c0dfe7e4306ce46b981bf8820c31b90aa05c6342788a9d998ba55df05a397115b89005ae46b9837f91bfe871606bb01af0192c86f106f98383c0b3c0a6a2e32227dc13f405ee060d29db008902bdab1581db254ec8c6e6e22a35cc0d9c0dd6038b0fc851bfc87004380a35d81af60d7e0384838781bbe5c48064b2143014ac8b1703b62112010de08ca44550a2a8637219040c049ebe0dfc4cd042b305aeaded03bd9a186076c6e03a20dee1cc31b90aa0065117ed062c027b02f18b8380f0f5483313d4514685900348a349d0ccc0cd606a501ad01acc3f055a7d818c90c62a64c06ff321240f008d76077f227c81b96044973830c6e6e05041090dfc8dff46b981af00e2c0e0f02f7030690c1886020603832591df68bf202675bdd870f235ec0e00410ab7fa8e1a470f2387d1ae60d7b06bf01b380e000d8fb79f062c027b02f18b7b805ee060d21831b7d00f0f42c80a505a91a06fe443da35cc0d9c116e44f9027d80f00d54c1dfd0c6e43010301c1df684ce082121bf91ae60716064b22fc856a21df21c1cdbd41c1f5bcd44fb8109012b68daf436ca35cc0d7806ce0363037fc10f6859020b35b840ed95b98471f8395c0e645b995bd9a291c09f404f82dd8a9d303282d9e006b9235dd0d7c8d73035e035f81c340e2f0705030690c1885f405fb866e5e525574c7b523df42dcfa38691c36870e470f235cc1aec06bc06bd835c80e2c0daa071b01b640e016bf61834860c42fa02fdc794884367b3955441c955b832aa203cec0ef40f3703ce03cbc0ea56e362dec17c344f50f2badc2b6e2909e2ac0eb70e05902a8d95eb885ca1640b7fd549d13dd5f3616be894a2da122458122e048c074f81e080f125b5c45dd845850bd0274c03812381d1c148d73035e035f81b140d9f035f021ed203e0857021803be9b6ba84fa027c01df91dfe850e2daf843cc77bc266c14144b3a47ba8fd2b3c00ef76ae9236291b1ed83946b9835f809f404f8038101c581c3e077e477fa30690c188a0a02fa02fdc33720efa44cd8143812e4912109895b31458796ce908e85b3c058b8e9b8b66226bcb34c2c5cb66689f70212059b46f0223ee24bf07710775d5faad9596c810eb207cc0b3696bf83b8c16500ec407f211f72de050c5804f104fb813e809f0577a1dd708ce431b36bfd1656059603b081fc01fd434fa5a45027b8ab6607e942b41574cb3c00f4b6d850c599b612881f05fbbd2f841bd5f797a48c59914de05604697a1a610ccc0ccf03488352ec56d6bcaaedc27bac284407c0b608c6e486a87ec016b6895e42d201261192c85d0ab3b0440022083b2cb5c40e9b44fb81090234c08c746cba366d1ae60d7b038101b6822c2f2fe115c09eeb06d05b047ff03ffcb5a685c0073703fdd0ff0874a4665015b87afe58b20fcd0ffe07ff82158b58e881b0763a3b3d0e788cca02b70f5fcb39a3aee15ef6b160ad83a2e0b608ffe07ff96acd0a5c0a5e07c781f681f6e8fbf4745215b809120cca2d5a964503eb42c780bd93a4e1ffc0fff2d5421e310f20873e42b70122419943d7f2c28078687ff03ffcb41485412ce683fbc1fe48f9b07ef81d21ac105a212d4b95f5d7da4848609c59161856782b5c1facda2d03e1213e0b4d20f736d45a121810f4130508ed5a6a441b865050878585946b92c4950bc00d7306a52352d0d4cb4cb46ed01998199e066903380339c0cf80d0a034881a600cf0068406b58d198117e88872c35052ad14ac8a273c631305b4b75a671b1cd8598cdd220e819968668466ba19980cd2066c0358835ac1a9e58aa65d75a384cdd220e819968cce43342335d0ccc0ccf0334819b00cdc0670067381a440d2c06a20358833980d3006b0033c035ac1a9e34661a7d962a80c62a7442d1e1616045dc23391ffe08a64467d87fac2cac4951a9486a64333019a40ce00ce7033c0d198b0b022fe4df4d70a1892a66e81a9486a65a65a19980cd2089a0673819e0fd5c293c0a5410126c2821c591c5e8ad70305035cc0d780fd66ce7836bc1aee07c24ca0955644df4d70a025823dcd624a99bab3450fff2cf92293c202487164717a35cc0d780daf06f3835dc1c0e59fb4665160503a443ff81ffe0ff2474b23f3947c0084b058f155689b6c3ff81ffe59d56ced967a81d2c848911f055b287ff96778b3ca0e8b42b63d7f824488f807aff576eaba48b1aa91b3da95f91994187ff83a3db3ac1f921ffc0fff03e923a1d0f92a3e07aff0ffe07ff83fc90e908fca456dbe138717ac099356c3ff81ffe591403ff03b3c0f2007d207df81fd01fec0e966a9021224134c094a2c2822b3c4e408ad62abc03ff8ac105542058d1667cb2ce9012438b238bd1ae606bc06d7835dc328204b0535683e1d4e6cd70a2aac8c49533740f775a65a24ac089cc76e119c8b5f42d823ff817765859537d020dc3374883a1351a332d199c866849a7a6c3437460b8a05cd02e5c0ccc0ccf033489d1016e6a5ef43380339c0d220ce6034c01ac00cf006220e998d1981eeed96d4467823b84c8e08a6023b2a309117686ce42840221c1ae60dca139508ce446fa223863d208bb424032fc82d823ff80aa0593e441b866e910740ccb43342335dae1406660334819b01f0e86b106b58353c69f6312503192cbac184e0f775358236bd0db08d7306bb01b381b8c0dcb0378837cc08ec844a059d8142415ecbdf742e88a6a87ff161655e92312542f0035291a9686a65a65a1998199e066903380339c0cf80d0a034881a600cf0068406b59615868cc0f87445fa221c7dac0f776c35164704d608daf46b981b3ac2c4650508780d724a55a78c51ae60b3b02d24a0e87ff83328b158073c039f03a1c1d140e8f03a481d30b20ad9034527161544e4161421ffe50c31cfd0fff04a50269cb16e848402910292887a486ce46cf2367d0da28d7306bb01af01afc0daf06e501c201c340dce06fb81c301aee0dc7070381c6422c258bc058d163884e4012d40e8d0fff02ae015a0b0b2af491892a35290d4cb4cb4333019a4112e0ce7033c022fdb0ac08871f6b01d090e8293056c62030690c18be070cdc89db04ba03df7425609df82d5020790b60882f041701619095c8c5623790fff041b866e9260a570a0e855850456789c810ad562a2a1869c621ffc0fff07fba1fe1b1581d2a624a91b20912056eb0a10fef624b050c2bad08ce47ff95820aa84587b441b866e910740ccb4667219a119aed70a03330333c0cd2066c03a1219b80ce00ce7034881a580d4406b1034c01ac00cf00d6b06a784c1468cc312513a20cbac5696847644770223811be88bb42400cbf110ae329010b52f492c2cac4951a9486a65a65a19980cd206700673819e068cc08bf5ffe0203d103e399a111d063642820142063b6a8c24537810400928088e4547210b03f2e85f60553019010ac486580ac33b1e6ee704764477088e9aa488ce87ff813e809f007416aac874285afa3ff81ffe583645b702f780e6c0ecb03c703e7c1f7607f207fb21ff01fde8749426a03328b06eb4651bd9a13e809f157761b14bb1c242f50c31e770ffe2beba292c149e0529080921c591c5e871846b981af01af60d8a06d781b781aee0e0706dd96080b03a8fb746650fbf87ff01ff919941fea1ffe5812466501cd01d8e078c03a436050a1863cea3282224623bd0ffe07ff83fec0e700ecf03c801f480fe80ff7074b3548112941941081682c5c10f68fda442b8407c0ad0554204b395fe4aca48bbb23bd05b047ff066e910740ccb4667219a119aed70a03330333c0cd2066c07c3a19c019ce067c068501a440d2c06b1034c01ac00cf0068406b58353c4d5ab1251351acd0c17340b9604bf07a887ff03ffcaf9a07fe07df83fdc1fe48e966a902269aad943ffcaf1450c303ce03cbc0ea40e4b073f21e780f3211ae079d21e801dec0f3f058b818b0af6837dc441b866e9ae140796458d11cf14a0d5e8d33748ccb43342335dae1406660334819b0759a86b106b58353c69f631250318b21243194f0e416343f056aef81bf91bfe8d73035e01ba0af1e89cb1d66b5e45177631255e228f9006c80c59a9e7e377377f709fb43cb226bc6bf626fa77f7094a04d3818b0162e5703427d013e0aef48e5f03ed03edd0fc40fc607bf21ed9aab2ed5e16be86366b9795d991836060e060f0307c0ed40f2603fb03fe81fe687c459ca15d9d1074308745ddb4f79a3e3c0b842b03ffcaeba8762078b03f7d1fcc0fee2aee8e8faba923c781e4e0780477f35c2833743c392ba9afb59892d3cfc407c3ffcae948ed603fd21d311f148f7a6aacbb2087ff95d000e78074843a501d050e84d5592b85066e9e3b55ce00ff00ec71f4ca1f091ee6b6752aac8fd6ab98a1d980eac8eab458d1556470b83afaabba8b1a8a0d05b0463723ffc11d60e5a03ac83c1c1f3687d003ea03ea80c8c0e8747b523dedaab20f96458d02d1c0b5c86fe4380235cc1af606ca06fb01c080e2436f3470f045840b74060c462b82b2c10dc0456416b0ccb466ba19980cd806b106a78c495324431b9adea88eb0280814081cb40759078383e3c1f3687d007d50eb41106e4c2e1ffe56e9039e01cf81d140e8f03a421d281d2e074c071f154fe1e8c16c1ad7a852e02980397c0eb807da07dba1f780fc40fc6020515b25624a8d4a43532353d0ccc066903360339c0cf00cd71a33066e8117e8887058d0fc1570c406fe62fb0af2aafe0ed5d16343f055c31152340dfc8d73036715af9106f3b4e7764ddce0b60d66845dd817a0acda5692448d0246c123c0750078b01e311e3c0f260793957f016343f05437f237fd1ae606bc037301b6412b68837279f86c34101e8ccb433424d3d0ccc066903108339c0d62067813240d1980f0088be444b89deab4823fb927ad5a311d8e8766076b55d382d8231b9acea8c1b0308018440c240c2603fd22c68ac18942d06cf21fb91aec0568137c81b101b9c0f8a6426228980940276eace290d959902ec7070d49d3022c2b81711eea4f1840b823a80e688e6e073b55d3842b159810ec40f1607efa3f981fdc378147dd56152b13a206808800441044303b1d0ecc076a2b288fc047872388c075f33cfdbb9c20dc33748ccb4667219a119ae86660667819a40cd80691034b01ac40d600d6b06a78d3ec624a06316afe018c94c900621061392124163438621c2e02bcd0af4b03c075f216640a62054653a202add14d60a6e042b818990ca8c8a2ac3a878c478f0c1351b5e86d946b981af00e2c0dff6fb305b046372fb4961068be61bc08e169106ecfae0b608c6e45c3018400c240ed605bb81fe9ac140b1a228b167486cfac0988f255670624a55fc2b01066e8766a203e199686684333019a40d620d6b55eb3c395bf199baa3e19523422c3574a3374883a0665a33390cd08cd743330333c0cd2066c03380339c0cf80d0a034881a580d4406b1034c01ac00cf0068406b58353d9b6c3869a916387aab9055cc2aea236291b1c8d7306bd81c580e00df66aba4cb1a22c30b1a0b7f8fc1532823f281961087b83f901fa91ee4d5590f830c6e45a3956cd0b300c8b11f7293d40dfc870046b9835ec0d940df60389038780c188acb0300021b818ae0456161d36757be90ffe07ff83fec1cde0738076703b3c1e3e079003e881f481f7c0fe703fa03fd81d2cd52444a50d2280ef08b1aab230b9e194f0d4a43532353d0ccc066903360339c0cf00cd71a33066ea0a843ff8aabc0fce44f7016c11ffc0b172abb816b90dfc8dff46b981af01ae40d87036c86504205a0fda480f955e0aac28bbb1351a2e691f143ffaab9c3ff8285a0fda6ab7a13e809f00f776aac8f878b7f816903282556145dd89a8d17145566441d3b1e8637297bd192e0c966a3c071688f20d2494b9837fe0a82084b122111dfd0bd48fe6162e26fa5892a35290d4c8d4f4333019a40cd80ce7033c0335c3374d1b2a5a2557a693890314705291091afc06be32a107a068619540ea53427b87872b4f34de50fff037f237fd0e008d73035e035ec1ae40702036c8387822c20c1a5e45220dc4ea83c77073d23a2d13dc0b176fb90fff073f3430ea90d529876d41620178c9a761ffc0f3e6a90153d6a5343ff8a1863cfa0c6c86b4035c2b4eaa8a2365d1b348d73035e01c581bfebb66241a84664380211e81af60d8e10f708ce4677033d919042cec70c5541a18dc8c9665bea7ad82240af282b30265c302431b91ffc0fff2a7aa3238191e0e76076b01ff90e988cca02c8055cc09ed434210ac0ffe07ff95389149e1012466501c590e328ecf03e901fd01d2c8d7306bf09d74241606d10903847687ff03ffca9ac54ce427f01d640fa48e8742c805bd82f8684f41ed50fff03b103e5c1d1ea3ee42c80a88909e25b9e1ffc0fff2a5681cf01d2c8b26a98d44f418dd05505dc93f05437f237fd1ae606bc03670366809ec1aea0fbaa291c2baaf7ca28a6232a1b2e8d9a46b981af00d9c071606ffbf2186bf8365c084c8416119550117e350ffe02c8152a10eb03f741d9f16ff085c972887ff03ffc1dae0778477581dc41dcc0ef303b903bc80ee00e9a077701c841d360e7a439003328a886856e02a091179177636222a3b548886c5236391ae60d7b03803bc29564b31742dfe29415c31015700dfc8dfe4380235cc1aec0d7b0367037d81c2e06f1920d0d73037f3f0585879516509ec546b442d821ed1b148d73038101c58a8cf51aa7e303b6e10b6087b52710d8e85a7016c118dc85a4064b2fc75142e085b05f9126f410f685c446c7a4e6d79ac31b908ec86ce46cfa1b451ae606bc06bf038680e340e07038c813d84d828b4e02d2032597e3a8a172a650fff02440122473d43ff81ffe543a03bc23bcc1dce8e7a4665015b235bc3ff81ffe5423074b21d301d168cca02b602c9c85c8473243812381d1ae606bc027b0365c0dfc0d9f05af216b9879e95a77be50ffe11f01504c1f9c884a05939505d149e10124e2721c5924164acaa82aa5ca2e4c2d7a09e215777be50cca09769503909e215737be516e705af3502424fe172608ed084a03e401fa1fb343ff81ffe0fef07f923fcc0ff40e67039a03b181d8e0f1707cd03e6c1f6c0fb707ef03f7c0e908776448794f9d149e1012438b238bd1ae606bc06cb835dc2172058e2c39514f456782b6c15ae0fca47eb34d40178c058e29ada13c40a400a4704f9027d80f848f73692994b490b100877a79b0cff43330332ca7988a66a64753c208ed063646a501ad0a788190216be85b1053305f48547c2d7d263854ae18dc86ce46cfa1b451ae606bc06bf0365c1aee0e07038c94de0192c8c9729d31587831b2332d199c8668466ba1998199e0669033601ac40d180d6b06a7d37b84672221c103c881f29b2212d0a71c90f5697a34dbd19968cce466ba233c143e0cbf03330333c0cd806b1067301a301a9e045130b9080f4467218d919968cce43342335da62686660667819a40cd808cf0358833980d180d6b06a7811440c80b4fb050f985c832a0514c08c88887040f2207ca6c8d36f0f2b1f2f831b243d5199686684333019a40d1206b106b58190169f74b6a0f4c899e021804bbc1ebc850e024d07c9d269443d610ee047643672367d1ae606bc06cb835dcec64367d0d780d7728a708ee027b021dc0b1c0bc6292821480148e09f204fb027e80f848f73692981120a4dc07a6442d94b49a59c8608297a14c4ca63e5333433301a4699043179139c137219dc10154fa7080f85afa12a912ae893a028c82dcd185c13bf462f21aa9139c0cd6068b04dc8683219b00d281d67151f44640407a207ca62a891f0255233fd0ccc0cee0fa71015826024a0436f42d7d19968cce43342335d0ccc0ccf0334819b019fe0691035401ac40d18067806b58353c202ab4fb050f14bdd14cc446405b9a12a918940c5e426c84e985afa2a3d277e72fa16be863647ff843d515140ccb4334219980cd2066e033801a240d4406b106b582168088c34fb296d01901463c859c1fbd2311c0b8c049227cb0c2b028303179137489bb462502738129c50e23f1890f54665a9b15314c2d7d0c6cd2a0487aa2a2819968cce43342335d0ccc0ccf0334819b00d5006b10346019e01ad60d4f080aad3ec143c52a6295483d79a4ee527d0232211f9112e05990c2e064b50c808c9a05f50761062f4133809340867269505f40fa4264b51ae605990369047e82d8231b90aa01f3f07af349f91ae60d97036901b780de00df2070d01c4008c8847e67eea10d80ca20c0b02fc01880103c86ba435f278c51aec0d7e071d838280b888629032f21600a1cc35c8fa6436991b4e8d7606bd8386c0dc13f761b2e86cc46cd235cc1aec06bc0e95036f80e1d3f76119c899e292e8700150f2a77d1eff833fd0d0290155a7d819980cd20867068d87b7d11fd2a3221ea8ccb43352199819ac0670067f81a240d100446a30115cf42c501669315547d4a458a15a42848223c1b2e86cc46cd2784c1ae60d76035e0361c1b6e0dc6038101c180e2c0daa06e581c241c6c06ee052b216c118dcd1df46058f6a93c7c85f8065b814500b88887251f09fc182d823dcda42e8a16047d823d808cc8d974366235cc1aec0db706e301c581be6070928ea346a149e0a76c02e70af6a90a14751a3e61c5a21ea8ccb4334219a919ae86660334833580cd80670067f81a240d620d6b03440353ca3ec044602241460008cc87a646cba366910b61e3e46b981af01b6e1f483d33058a7dfd060828f8a35cc1b2e7fc21b6e0dc6038b146a0a3a8a15a42848223c0d988d9a4f09835d80d780daa06e5838d80ddc0a56463734594192c851405138259c135c451c04e321385187e24ba119c8f734fb9a61280890046646cd21af00ddc0a56450d87a7c0f4c899e0505012403800a879467fa1a010d02a77d1eff81998199e0669080aad3ec1a1e06b803450346c10ce0a3e447f023fc3dbe09ab0cb02137117f60c5a0cb3064042fb1a6d887aa20ec19968cce4334219a919ae86660667819a419ac066c0338033fc0d1206b10346035ac0d100d4f1a7d945910b1404460224011993c2606cc46cd235d80d780e360377145e01ee6d18003d32216c142c1e993c7d099e0505012407b4c89b74254a30b8272826ae18dc89af0284826a814acd165064b21450144e0f5e44b381f09099c451c255121268189407a65ed204a9861f4fe6863724d3d0c64a6480613921240f848f734224885690a1206cc46cd235d80d780dcb071b01bb814ac8a270c80a14b9f6922eec09ec5130441b944e111dc058e1f3ca27d842b48509090d84ab11b2e8d9a46b981af01ae40dfa0377040b4255c295a7be404764af5a367d0d780e07081887e4c7e5544741f94884a0818a1c091c0e8e0a46b981af01afc0d8a06cb8367c0d7c087b423b211e824101f9208c90541287f81638a1a088ee1f3ca27d8111e05092883144211ae60d7206fd042e424364287495623669255c06bc25670d972878215a842d87d611ae48d7306c5021ed9fcaa072a1fa91fa229150cf4587943a8a1a088ee02240f9e513ec0509121ca35cc1b2e11114465242e511540d7a576aa35ee7edd434111dc0a1602240216ca1c61f587cf305b042a8035c90d748d774f18a35cc1aec06bc030102d2c1c1c0e1a037c037b8182e8a9f02fc047dc5674f7c8b6847e3113ec058e121ca35cc1b2e50c7022488ca8455021bc0f84a7691ebd05b0463723ff81ffe08ae04f5940b10908052a0291029280a50502f283103fbc0ff00ff247f981fe81cce0ec6076383c5c0f180f9a07cd83ed81f6e0fde07ef81d21090c04764367236791b3e86d04368a35cc1aec06bc06bd835f80dbc0e1a06d7037381c760e0706dd81c649fd63ed245dd840c41f94841e058b926803f188fd6683fb4204192c8bf21dea0c17830102d2cc9642d7d0f4c886f04cf0b7788a7e28b107af2a344101e88be43e129df4103e1c35444b8dc3519fe868245330199819ac0d4a06b30ad9516e6862105d30251def843ff81ffe04890487039dc0e780e7b039f03a181d0e0744074503a381d1e074903a503a591d2e074c038f011d90d9c8d9e46cfa1b451ae60d76035e035f80dfc0e1a071d8381c0e32503c42b609c819fce3a2e18dc8fff239903a2d083c49a003a322c68168e05ac459d032590c0464b21ffe0e3e42448734842b023391ffc0fff28002201c0808080a023701c791c7e0e46072b81cb80e640e674735039ac1cde8e720739813501994056e220ba2eec1635404288021cc2a01607304818b1ce832a0910a0a820b172200b24587e0a86fe4380235cc1af606ce06c734d687ff03ffc9e780fef03fc03fc91fe607fa076303b1c1e2e078c07cd03e6c1f6c0fb707ef03f7c0e90bbb627ed22b6c15ae0fca47eb2107a4d042cf8653c10d825de881e4225035c93c628d73028a281b84bfa132860b41b904d753d689f428837020f0d23d1f948ccb43342335d9f3606660334819b0202406b106b58353c7da4b4fb1e16040c5179e070247032381d0e088e0a46b9835d80d780d7b06bf036280da80dca06f3837dc1b3e06e4035f021ed103c841a020c0153108ec847c023d0216c33dc092e07b9af7dd184e0aea062f21884585d3d8c1f94cf9b08090fb4917773e4e0e2c8e2f46b981af01bce0d77070386540b444fb4920628bcf0381238191c0e87044705235cc1aec06bc06bd835f81b1406d406e50379c0e100e1a0362037dc1b3e0e2f037201af832a0087b48168407c9ec88c6e440f210680830054c423b211f008f4085b04970f7dd4ed80c3e05750305d192c865c0b094f601ee7054105e302c5e7ae411d910e488ee04159a889e1c93cfe39742c3c9e7c0b1b07e530e8c178c49a01e1c83f599e9e086f1ebd04ce13bb09df44d7208be67a433cfcd86c23396ddc266f467fa19980ce4194e446782299103eec6a083c0b1b1f950c6e47ff03ffc9e008594059702cbc0b30076003b101e241e2c0f9707d901f680fe40fe603fa21fd81fdc0e8f4665015b809a823ee437f237f91ae60d7606b9037d80e040df3278ba10780fc88b1e9e050b1a278101f910b608b1721d182f1893404b1403f523dc910de07ae53bb022fd117c8887044b82bcd0b088c3f3eb319500818c29d82d823ff81ffe4e88452b814b814bc053005c383ad80eb8078403e303e3c1f660fbb03ef03efd0fc40fc60205016f00b7c0e8a4665015b809a84e92277022c7c9da20b1e0fad4ed01f82ae1880dfc8dff4380235cc0d780d7b036701b001b1c084e043da445023b52681dabd3a4d17760bd621ab831b998b63f055c310ed5d0dfc8dfe46ffa1c050ab80d7306bb01af01afc06ca06fb0385c0e2c06c906d5038d80dd00ddf27550305d9d5a0c9642d202c1d0b08862a08ad0c6e459d0327c2bc431b918144e98064b2181116744e95057921ed9110e0896447b126fc0f488997201da2959139627ee18dc85a4032d0b078285030fa53f53a3454bc20dc083c07d6458f015311bce8dea46b981af01bfeef0a18dc8ffe07ff9333d09fc050105030281c1d5e075903c103c1c1f1c07cc07cf81f400fa487d407d5011c40c8806460743aee481994056e058d016c19b308bf72732220dc083c07c95ef6a2eba728c16c19c8c8bbb05d7139501ed4ce5103e4a2c5c93403ad047cb227bc180e0f7b53b48f57a58a22c5c0f9290314381238191c148d7306bb035f80dfc070c035f0f18083e416c19bc4bc2c45e3035291a9686a646a7a1f250ccc0ccf0334819b07bda8ce7067981a581a1c0698033c01a1019ae195042108d1981ae486ba435f235cc1aec0d7e036401b500dbc0dca06ed0379c1be406fe0384038681b2c0df70386038282d648b5e42d7230690b320b3f02fa015981f2ccdf644d7822589bf405c45794a24bc176c0601025a012f9152e8f5742588215c0a6204ce055b22add1576098a449b080f82d822e6c0b9c3def152f05b047b52a9f19b5a860102e2217e0173605ce05cf010c01e8c8a974272229ac110e0ac742b22fba50aa507029b46bded4ca8210841ae486ba435f235cc1aec0d7e036f037281bb406fe070d01b101c140c1a42fa016c19b5e0f574a788301c0c020f6a553e217110bf00b9b05cf03d1909c8899e0fb4ab7784f54c3af0443833fd0d0088ba43330333c089c089a06770341c0d68067a0685befd82608f180439416c11ed489ef022b0f1800c08a5d005db02c2d15ce2a5e0f928b1724d012c5075a08f9647b52301c13de0f7b535c8f57857b9339109684cfb66a622eec2062cd494381238191c0e8e0a441b8d23d1ae60d76035e035f819968cce4334219a91b140dca06f381bf81c340df706cf81af80ccc0ccf03348335810f68b5e5e300305d0d120696068701a100d100430042b825e80b3227df42fa012c4103c8418020d010d80a98946807aba14c415ce0aee026702add156c8b0b427202ae80c420f6a498f0262d1314934f44d5828ac094c08b7136f060c5ef6ad31070d42eec20628bd602f201c091c0c8e074705235cc1aec06bc06bf036281b940de7037f038681bee0e2606cf81af816bcbc60060ba65400b3227df42fa021ed0860085704bd02079103e0418020d010d80a98946807aba14c415ce0aee026709dd8161684e4062ba3da91396277d1a331344d361b342a119c88df5e5b0282c11e688ba4679a22990ccc19ca119c88cf02880203d19968cce433421998199e06691b43264b51a1c0684055d372583e4a107899dc8bbb058b9268096283ad061d183da913de0f7b5ccbb7e08306238691c3c8d7306bd81b380e0005ae45a3926813efc3d19133c4cd046b9835c80e044cd203e4a107899a8060c470f235ec0e0005ae45a3be9d85dd82c5dc0d465402062f7b60e11318e0b608ffe07ff815409688848a048d0246c091c091e074f01d401e0c0f0a03c501e381e3c0790479303c9c08120b7a05bf01cf9771c0cca02b713191106e041e1a47a1e19199686684333019a41a140d1a033c035ac68cc0b1e262e8a50586ae06fe46ff21c011ae60d7606bd81b381b0c0dcb06c7021ed10ae4c8e060ba43cc0ef8885f53678267808f531a25282cb4a037f237f90e00a82c06b9835d81af606ce06c30372c1c6c0d8e043da215c21e608ce4637215400ef8885f44cf023b808f8047a046fb31a069f64b7f431b2325c94fc8640461f014481dfc8a0a147d05f413b6069b409c83bfa1635315a18dc86fe070d02d79182e86514f5b0708662c8709836f236f91ae60d7606ff3bc282a80fc1570c406fe46ff237fd0e00870146b9835d80d780d7b06bf0361c0dc206e6037b037bc1c2e071606d3036f81b9606f10384838d80d800d8e070f0377c153e4bae45dd93099986204be442d9074850b10748637330a918140c0604bf2285c64b431b9182e84cc45f91d5e83be2267897fa27af460ba9b3c192e0b3a02fa09db098080f0f660a03bed29d204cc477f21480271418d94dbc277b1a33130240f009f6965ed233fd17f606666df3431e077f227bc271418a013e618d2168e2a764567214f0109c15f91f83087b863722fdc18144bd3426089b784ef6346625f22180854ec8c96459d81430194e8c3e077f2700119fe86814333019a40d680d1b1a7dca8c8637218114ba00654065d12f680f0089db44f78658077f47da50a1c049a067fa19980d0c0430098d0636463723bed180c0c96464b82ce8976e9f69467fa1a050d04866603348335819dc06b4068d8359868cc0640450f8311c69f60c5e451f2309c0a0929fa20e8850c0653a30f81dfcc03b5fbf2221c10ae11fa18dc8c1a4306217d09706cb92077da3018192c8652064f82fc80ef8899e25ca03bf9141404900a74af0b11a9486a64333019a41a14068429bf04e442251074863721540098204ce25c3893c04ed80bf643be21904875f2dca18dc8bf2064b21808439431b987464b7c45f9032590c040c0610e50c6e42a8093c04ed80bf643be21904133c4b6e426090c780c088efe5ecfaa76877db2d6c0f008a26052b227bc1dfccb1442480f0b1177c0d4a46a5ad9000ccc0ccf067f833f8127e12a24f54bc2c45df035290d4cb4cb4333019a4089c089a068501a107b4834e702590973860d2fdcc30641c590e328d7306bf01bf80da259d21ffc0fff2584a10f808800e9f03ac03adc0ec20ecb03b303b3d0ed40ed6039e233280adc04d4222f22c689658841e075db2c6a399416c170c44b1a081883aed93400ebe45a3816b90dfc870046b9835ec0e2c4645470f016e80b98aa120e048e0746b981af00dfc0e2f6fb343a32026022f96734c72e43330209819fe09564255228ee35143ff81ffe49cf073b839ec1d0c0744074701d240e940e96474b81d3019944af2441b810781d16856c058f05bfc8f86103185290fff2543a2eec95144a8847ff815b0882e96ff23e1826680a42052402930134009a40740473fa16c118dc8fff1e16217841a948d4b4353235391a9e86660667819a419ac066c0673833fc1a3406ae035881a300cf00d6b03440335c68cc34fb25188fc15852886fe46ff237fd1ae60d76035e037180dcc0716071d01b241b540dcb071b037a89518074144d512a8118b64aa203a1328ec192c8c3e253f22fbc782c05c444e52315808950c120a1c049a09d305b04637222f9117e8897044392a4818be86211f51a30f8187e0c96498fca118613818697bee85f605078247e188418d91415285a1ffe0b1e1b6f8e8b87ff928c00e828b1a07ff929f50ad8272064d00e8b859d0ca787ff85bfc8f864a6f0745b2680162e4a0d4268013480e808e7f536f0eef8407c16c118dc8fff02a0840c48e64899a0290814900a4c04d0026901d011cfea776136f09dec68cc4a311f82b0a510dfc8dfe46ffa35cc1aec06bc06e301b980e2c0e3a0364836a81b960e3606f5128cc0e84ca3b064b22ce8187c0ca745f78f0580b8889ca462b0221c0894430421a908bf82d8216900c54065e45ff817110a68136c152f1dbc6085a769858b415087ff928501d16856c031b23ffc163c47c323992266809a004d203a0239fd14141c00536f033fd0d02a77b0333019a468cc06b4068d8d3ec863c9c37147d0541250592682506c31b90e2c0e3a406b06fe16b52720058bc519831b23ffc133404d0026901d011cfebdff13bb0282838008490136f033fd0d00868153bd81998199e06691a330336819ec0d0703430351c1a160d1b24ef100ed0888106459cd2203d84480589022c024d80862082a451f21319120e8a6f065585a2831b21438093426b9451f311b90b12045824e12203d794e84310fa7032a80b44241e1ffc499e51f029c504e40856e020f03fec1d9c0f1f03e883ef81fed268208b03cb6424e49b6842d824bc260416c1172c0b9a1353213010e388d7b0dc108ce4222126a846fc35d838641c590e328d7306bf01bf80da2167316b504c150f30cee4677a1998199e0cff03460255909548516026c04e885e302c5d3d243ff892a08a4605258293c0a5210124332033280e2c8e2e4717a1c651ff607fe076703c7c0fa20fbe07f383fd81ae60d76035e035f81b140dca06f3838381b9c0df706bb8371c0da24975458782c781ffc0fce420f02f1a4b7c3ff892dc0fce420f02f18162e27a488f91950043da10c02d0e8bbb02d823ff8103c847649058207c08340436020c811e80a9887b142e60133817b68baf0585a277c15d409ae07c3a27180934050e0a058f7782d8231b91ffc465b244512211161e491c4308018440c2407fe43f4213509270493f4b3d195089ff91e111ae60d72023b22cec8f0a2d7a924a492c023b22cec16bc8dfe4380235d81af60df306c704448579c36791b3e8d76035e037dc1aee4518103d1950454b035c91aee8d73035e037c81b3e16730af10ffe247983f390fcc04d4248aa5bfcca7c5bfc7e0ab862037f237f90e00aac006b9835d81af606ce06fb0385c0de2070906c70387810f69673040f323e0086c041a020c0305d5e6a25d002c321690302457e408ec885b023d09db057b43ff891de8ff7426a4506a330216c19198852423e185bfc32a03f055c3101bf91bfc8dff46b9835d80d7806ce06fb036981bd43c65021d1234d175e05c445cb814d00af085810a991315453d810600a9884764585a2bac23f523292dfe6542488447c40b7f8fc150dfc8dfe46ffa1c010e028d7306bb01af01af60d7e0367037180dcc0dd606fb036a81b9606e806f5036381bbe087b644e016c18a64081e420d010600832054c423b214d008f4047c042d81711125c0baf105aa2c2d0b480aea7b3d05b042900291c103c841a020c010640a988476429a011e810b605c4449702ebc7b228b0b45753df787ff03c6c1e3e87920785a135235bc16c118dc8ffe23c9220dc08384846460d818400c220612061301da41f4e07e107f581ff00ffc87e85a47a135019968668466ba19980cd2066c0358835ac1a9e3c2c13240ad2d69f60f8a431922c7890920f7a44f7921591ae606ce023b22cec08951d7a0dfc47845e3002d791b3ca82c059d835d81b9c12ef11f0821c90830277a16be86364e99c03f87ff121011d748eca076721352399c3ff81634480e23cb03ff89070479323300fce87ff02eec9060c8215221213501f7c0fe7905d0fc707d58d23d19968668466ba19980cd2066c068d01ab80d62067806b58353e40443ff820620ffb07df03f9c1fec348f61d18332d0cd08cd74333019a40cd80d1a035701ac41ad60d4f8fd90ffe07cf01f450f9084d41221473287ff0d1988fd80fce47e583f3c0fcc04d41221045204c90134f47bfa18847e0ac6f9437f237fd0830041906b981af00d9c0dc6037301ba008ecc51b5e4d0ffe23cc83fec1fec0ff7031b23ff82dfe47bf44cd014900a4c04d104cf81ea10f62befe1a7d818c97e0a8c27037f237f91ae60d760367036a81b9604764477040790a200a3e464d828280c348f7745c501128125c272a8f8216c20e0496fd1c0f0bcb02f485c482d8231b90aa0134f5a7d818840c64bf05461381bf91bfc8dff4380235cc1aec06bc06bd81b381bec07160384838d81bd40d8e043db1e68103c841a020c01531416a847642e60169008f8085b02fd214c847d1074826a091087b1f1cca1fee87e6426a3d8f826a475787ff11d3d1776478d426a478987ff11d4c69ee477903ff03fdc1f9c8b1e8cc14782103d0d8a037f105a86ffa1af01bd444822dfe1950040f24ffc14f613d0692505b0463731d5d0c20061107d381f841fd607fc1e1630e8c1a9486a646a7ad32d0ccc066903360225c0ce00ce7033c0335c117ec15004438fb5a3adc2d7915e690f41bfd080f44472113811dd1b7288bc87e65ec7b1ce8ca843ff81d940ece43b4c45ea358213508e928eba476501da635bd1d151f7407e1235b8faba3a0a306c1ff446b71f9f471d239d81f201f8e0fcb8e5d2f2622d347318dbd0d72435f235cc1afc0e1a07050436639951ac42063117a1f4e0feb03fe0203d19968cce466ba1998199e066c0358833f81a9e0b5f532404d3d8d348baa049fa1339b774207c8e224717638aa3e9c0ff91c3a0f900fcb8e1d471347cf46b7a38722f7a361c1fc41fd646b71f8f46fe449b0209809384704609a822f9809846bb44cf2ddea37d91bf1826a46b7445f3013235fd1be00fd007e68df3099e16ef46cd858d469c846731b2919fe868243330335819dc06b406758359868cc08be445fa653066fc089702270221c11be88ee1a7d8ad2d0c648621061391b708d6e8b1e8a0d05b04637230981f148f7a44f7811d90d9c8d9e46b9835d81b940dce04e3228fc277412d0133c2e0e5d9f09564255270d4133c0a3a051d8e65e361451a622f51a888d7646b747c323dd90f60c6771e9f0f6643d523e298cee3dea88bc90314705235f80d7c1950058f244287ff03fec0ffc0ece03e883ef81fce0ff607fb83f39826a4680234da207e34ed0130673488bf4333026d897d41648262afc168d140b5f4407a332d199cb7e309a7adcf50ccc0ccf02d8833fc0d6206b00313212a90b9056a616bea76804ab212a91476080f4665a4ed90ccc05c825f54675058f119e5099c080f466ba43b1b7743ff88a661ec60a1009ef69a50b5f47ff024d8127608261ccb81ec5699608be47c3a267c16e68ceb6026033581eee868204f787e440f50850869a53f05437f235cc1ae4195085290ffe02a0810788c8684d104cf813501ff607fe076703c7c1f7c0ff607fb81ea10f628b1705e309dd84dbc277b0ccc3aa882d8254b0fb042d7d1ffc45f2440702458122e048c03a701e040f100f1a078d83c7d0f2207920201016d888bc8bbb0255233fd0d048d064333033580cd80cdf067701a181a3e0d5a035a033ac1acc06941a3302c5c119c8ffe07ff822fd117c888723023155c4ef0089f046fa21a81dfe88ee022201df978a891400284027bc0bfc46070f988a56850d82898131c3bea69f63c5443192309c8bea8a7742b4015290a620b1a1c310fc1515ec86fe459d9075a224215a08b0a3c3a16bec4ff62e1214b014b4075a07c581f600fb80fba03f001f84100c0b6705b59111517760b1702a421a450d248d27434a21998199e0cd60336033b80cfc06b4067d033ac1acc0d061a33022fd117cbc51425a0d3ec5696863262e1812a912ae89cf0267093f84db092a85afa18d98b688c1b0307030780c780c7a063d81da01ff4445e45dd82c5de05c2d7d0c6cc56b45ef018f818fc076403fe016c80b680c72063b1117917760af7058b916098b3245874d0f8e2e91fae8ceb466b021bc0d041c351ebf069143492349d0ccc0ccf066b0332c19dc0d5f06af033ac1acc1f8a1a330cdf80c4c4150030d063082a4a15a22b842c684a0037227e0b456c22b82157063b68b1a1f82a1bf91bfc8d7306bb01b381b4c080f4334219a40cf03466223188bf87ebaf175168e25006e47196a19cf08ce62a2221f810fe08da046d83b280ed20401222f22eec8aa28589022f2339d0cec8666033601ad01acf155a0ad0af6e228039b35a7d814e0797818ca16be8b171b11a11790ab80ce7433b2e6cd0ccc066c068f81ad01acead36178c453147cf03e9c162f14fa133ca8261634142d03e5215a05e9214c3434a219b01a0c266f07ab2fc1520421bfa119c8636628ea2ca81656059603f883fac08d4046c063b91179162e369d425a1148015ef147e0ad09c420fd28b476d610b1a8a170a163f85052004f7bd9193d23bfb820c010698f6c15400dfc8dfe46b9835d80d9c06f106f9811d916760a6a0af10b1713d21141877f6942d0fdd10d9470d238791ae60d7b036701c00b3a43ff81ff607fe076701f441f7c0fe707fb03fdc163513b20ad073220d9c86d146b9835f80dfc071905af2f0a42d751281162e0bc62264a252c88fa86660673819f00d22069614ea215a089b884141c5e447f846722d7d101e8668466ba19a40cd8067806958353c68cc0a9e045f222fd8900889b1e5b0a7ec890a407a8984881f041301050699634cd1c033bb285afa3ff8101e8ccb4667219a10cd486660667819a419ac0ce7067f833f81a7c0678034e0255d68cc04ce045f222fd8900a778044f8f2f87c08093f456f03f6917540bab02be22cfca16511ed162e447d43330339c0cf80cff034b02f18119c8b5f44ab22678147408bf623f8203d0cd08669033c034ac8900a7781f020237d796c0a9e0479023bc12548a6605c70ab69bacb7e0840f84799dd94332e171c40b47ed42f18162e43a30255233fd0d048666066b0332c19dc0ceb045f26659d54412a919fe868243330335819960cee06758d1983f0622ea14cc4e52110e0476459d8285810b611fa1ffe4445220ba1c881c8e074e074f839ed0912349c0785a13d8889e8b0f058bc44ba22624bb888923b5e88943f631daf08ae020f4446825524b9c2a4cfce9e2a42d7d1ffe052c052d0296c1cb60e5e03ad03adc1f1607d803a22122469380fab427b02f1888624418458bc42e8587910b80b201dca119c841e1f80815211f5c869143492349d0ad0066606678335819dc0d2f0697033ac68cc2c3f045fa237d11de08f20ab117c30ee508ce47ff91001100e084f023701c791c7e0e6a07390122469380730458d013d888048b172201222b8178c3f3a880317c30e413bbf0e4d0b5f431b23ffc87c2860e060f018f018f40c7b039d01da00ed40e9742448d2701f9ec3e845878d3dc09ec43ea02c80ef2845701079e05d0f89115c09eb020f02c5c69eef02e7ec63bca1ffe4286073b81cf01d0c0e8e03a4838f809ec0fff21e7039fd7c203f2821e8a243823b42c69f82c164073d4483423b43ffc0968099e21c8a121087528b0f21d7839e987603f055c3101bf91bfc870046b9835d81af606ce037881c241c3c0c1a53b610ecc3ee8167315ed05b042a80173853550b9214f4d19908b80459045b0fc347858bada87380fff21cdb0e8c1cf4c2e487273466433c219a40cd006a61a478f0b209ac2c781ffe0e8b61cb8db7e15bc3ffc1d16bc23487690f59e5a2f44e149c3ffc0aa042fc458790d342ede4378441b90a781d16841e073d2fc150dfc8dfe46b9835d80d9c0d8606d307dd5148e3df2459d8112177243ffc86b2429e0745a2c5c1cf4c36f0233211209c0418d91ffe0a471ef9227c813ec36df059d81d090e829f6945af2573119febc45032a019980e8c86b4143ca19010bed0c7a7e0a9aeb0dfd0e1a470f235cc1af6070078cf3c2c136f0b7784cdea77b82170fff029102928149c04880487039e908ec86ce46cf2367d0da28d7306bb01af01afc06d406e50379c0e100e1a06e701c301aee0dc7070381c64162e0c1a430624b5033720e8b42fa09db0336c874052e8020dc782c431e03a0a1389135c881e420b020b9ef841240141443101e160255d7dca8cff4340a14400ccc0669035a0346c69f628fa1a9486a64333019a419fe0d0a068d035ac095089725a7d8130851f4221c7e1a881e5e0b02259112e082e093684e287ff90b856dbe3c2c4745a35291a9e85920333019b019ce0cd72176a20dc85210a7a1ffe42e3452701220858e0e7a43a0a22f97ff822fe2b3e56827e0a9ce80dfd0fff21548b7784f540742546901d0513de0b1a215bb0b1c2b3e429e4ad0039e9117e88871f82a37f9527e8d76059d01428187c0e361ed10ca787ff829280910090e073d211d9117e86ce4443835cc0da80dca0384038681834a76c7b410fff0745aafb151ee890e023b21b391b3e86d146b981af01afc0e1a0703bdf387ff820dc85448592059303a2d083c39ea1ffe4290214f0afb0745cf44e14a41bf91bfe870046b981af01af6070206f503879e54cfc151bfe86bc06f5136d87ff81220121c0e7a423b210780d9c8d9f5e570e8b84fb046682d8231b9091208561fb8210f8088004410221022180eb0076107658fdd913d60b1a0316107d5106e041e1a47a10701d768ccb4667219a119ae86660667819a40cd80cf3067f834281a3406ae0358833dc0d6006780342035ac1a9e34661a7d8f0b0846c264815a5a18c96fc6403603ab2309c1d4eb86204cf015e915e68534059d109050ca80c965e41a38bd14f406bc070385c485afa18d90c8086264e9982e9817540eab4254a27bc123f021a119c8b16201e81168116e0ea75c310fe84133c0ebe610a812a5843c0a3e61120237d5a6c84c2096506364289014400c8084b202fb09728467218d914560a0f05070190111be85a102180907831b2247c09203da4424883aad174c42094507818680c80862218bd08ce42d8228f981bc85f620fb8237d0a200a1e025901d59097489ef042b9021910f68c3f20408d8a821602cdc479c18d980fa0eab60d1a2f1878588bbe075da35291a9686a646a7a1998199e06690336019c019ce0cff0685034680d620d6e0358019e00d080d6b066b8d19869f641bf458b100f40c5c0ea75c310267881ac080f606d2283808580a3e60e381901166ed2fa18dc8654028883259096407165fec84ba850708f39e320d32d82a040361c3103a9d81ac099e031b2203d58c4044e0413028f90eac84a844f78247c83528c27062fa32bc3134271d0af4c08646e5a14d07840bcd216bec1251f8083af9826a414e60ba1050083188ce7433a219d90ccc0ccf0336035280d680cfa06b38d3ec5696863242e43816845f222fd8304866606658203d6e940826075db04dc4ab423390ce0088e446789bc01d76c1760407a2098806c38f14fc88ea79b9ea7e4609b5055c82cc8666067381ac4117cc16a44130203d361addd671e28956430b028ec3194332c19dc0d4a035a0d3ec82a08674433b2333c0cd80cfa06b38ad2d0c648616702d0cff43412199819ac0ccb0677033ac117e888a7e05414004aba12a9133c0ea760a1a199819ce08be44130dd6601e4332c101eb74a80790cff43330332c101eb74a075db00d81d4e899e7da7099e201b0ea785afa1478147434665e4d233b90cf086660334833fc0d6206a604aba25590c6285c8518f0b17058b100f41d768ea75c31026785bbc411b575b3466975b1042c3f22095744ab2fe80123e40ab43ab2199813de06b12069902d8117488267b490b5f467fa1a010d02868243330333c0cd20cd606658341c1a540d4a06ab01ad00ce20d0b068f034b81abc0d6f068d81a681acc080f5a7d90369141c042c051f30351092240ab05b9a299c81bc8b3702fb0d2f9698484ba462d029d8096489860bad0636432021868195e317a119c88df44470113045d42ce8187c2bce810028fa119c8b5f605407e4412ae8956448f81264815686660338034280d62088e4477811e0816c0b735ed221a99386a066903aa21a10144c04b204ed212e97fb21b9a16be8ba6049d82ea8810c880f4613819a118bc866906b5b4fb85afa332c1a94a292119c8b5f431b233fd0d008681434121998199e0669066b035280d6806710685835bc1a360d661a7d8223911de04780479028f98100891f024882dcd174c408646138d2f818bc8caf0c8105b042bd2271d0a680dca4f2c05c4831b24e45386e25de119c89af1fe89009080be84442034300f4116c0ea744cf0700114141960575b01a05197e08df4334814481a3628fa51a40ea75f9402d79167437d9601b01c591ae6580280760ea7601e90130117eb4665e4d233b90cf08cf24617019980cd2066c033e033fc5ee086a6035b381685afa18d919ce86764333019b01a9406b406b38d3ec3a662b4b4319219010c4445e2162e40361d771c0042480282819fe9b500d0105b05f940df650e2c8e2e4717a35cc1aec06bc070d037dc1c0e0c1a4306217e00b888a7a02ed31ea846722f18785885e106a52352d0d4c8d4e46a7a1998199e0669066b019b019ce0cff0344834680d1c0696034c81a881aae0d6e067b819e01a560d6b03440335c68cc34fb04d58ffed7ff808bf4317026e914163c5e101f04587dad08ce47ff0fc35699684440445818b8101e8a67046faff9d0a320a0a02830136817dc059c02542d3090822ff5a0c6c84dc5f9c0253c1d4e8a3e5f940144816bcb7d94320216640e2c8c9e46b9817d01c34306a0c6c8a2b02830241d0b421902119cbfb95e16217841a948d4b43532353d0ccc0ccf0334819b019ce068c033c0335c68d88c5b0fc18fc3508881394046fa28784eb4feb07f5e3fb44227065adfd0422e968cc8cee4333033fdfd0433ad19ac06827f4104441fd0233fd4ed08666058b822d808b03f90075da3af9788af1820b609f690ede03a9d0ea8bf281beca1c591c5e8d73035e038681c0e0c1a4306217e0a094233919960cda0677033d8101e88df424e010c8143c082a4483a29ac167e05ae42c221bf91ae637da133c1c004248028289c8c3ff80d2c0d5705f70ab7874daaac47e9c5b3218dc8b5e485885ae9a4e0fd35161e3f6a44f582c5df9bc23397eca88da074d213d8be1cfd8c09ecfd16119cbf2a1efa05bd809ec17a80be1a5ca108d208d703d121ed1106e10b94e00235c919fe8d73033301bf819dc43aa09e85f0e0c6cbf401fa2013d87e8abf46463f2b039f9b3f1b83b83f1b8467223681d3484f6560708ae04f58fcdd083c3f1b5f9cad889ed4cf1543d14124026e41f21f8dc1dc17e5407a244cf0f7d00f94bf2e1a4e07c882c805ea0516088372e513da95f9190b9837f21c011ae60d7b070f3e4086b92ef3df8bc31b916bc85ae45a51039876da2679f88cac0df87c2f185216899e56a30d77435f21af01afc0e2f07053e078773a2f195a8cfc016938d88a1a9486a64333019a419ce06781a3308ba823d0af685af2df65167671364f4a233a788af1027b52349c7dab3c2c55eb08ce431b2d39c11be8a0e025d225dd11e684b25ed221664166e04c105d302d790c8086fe432a035cc1c2e1812119cb466046fa226845d4233909200a0a0e00253a519fe8680536f09dec0ccc0ccf046fa341c1a16042c3f2f3640101f32c2194c087b96ef2ecf87ff03ffc1fde07f807f923fcc1cce0734076303b1c1e2e0f9a07db03f780e90be9945270243c090c0776423b21b391b3e86d15f08035cc0d780d7e03d3236bc1bce0e1a06bb8381c0e3209ee060d2183125a819b907af2266c7d340f3a5f4e83f2932a0f3e2139489c6448f826b90950849913bf054105e302c5defac6505e454f84911dc3e925f4a027b83bb4d22809ec3cea7cc607765a4503ce97cca3da91f02a15047d06921b486a827d81ee68bc60fc918fe83062f7d07cee90f5466ba19b01a9e37d202c70f9e032803dce13ecf9c67cd4850904fb0f9c5161e0bc651650c6e50ad24ab11b2e865c06b9837e82d343dcd7ccc8b0f05e3194085e31f73841f8f6b485cc22b87c743e3e42a08f9181e748b171e1c8f941084019415e2603f590ad031405dd92d8e4624abe476c6f3da903d32f7d062cc881f1dd92d8e4624ab52c428d1ac384a50d8887b523df4058b82f1948341c080e2cf81e1f94bdc442108f6b4ca8420dc7c0a841e0cdd220e81e748ccb4667219a119ae86660667819a40cd806700673819f01a140691034b01ac40d3006b0033c01a101ad60d4f058b8c4944c9007c2427c047b86a5634d8043dac0f00f4c885766cf3d7f1f953dae4415bd2e83672367d0da28d73035e035f81c340e07038c83069792e18327b883f2a0b123c1f1be926f082d8217702a041ad11ad686660334833fc0cd006a61be9266f82722f7b84e54107963ecf130816c1c6496a41480148e9d4e13de277e15fc15ea13de26ba18dcbdc44281028181cae0eaf03c103e381f368f2f42c90f44c103c8a7b054da37a90d78070e0306210c017ee081f020d021b8086c0418020c8f2151eae8d73026701b981c2e25d0027803ded0934050e026323439199ebd0269380c6e5ed7229ec16363d13054da379d1bd48d73035e037d81bf40e170387040b42410060c421b097400b0c865c0b4d081e5e97a35c9779ef6724ed8f68a69da087b442dbd2e8248028284ddc2d7d092243be1b540dcb1e0b09ca822504e4852b22729170c20790d748d77435f2f1301aec06bc06bf01b101c5e0e0a6c4909fb426b04f08637219200c92076603fc2436509120e1a470f2387d1ae60d7b06bf01b380e000d8f5d5d05b0463723ffc129405ec1eb22170417cc0be703b302dd80ff0874a486ca122410960e1a43872d6911ae606bc04d781b380db2219504af21065e97c3ffc7a8a3d3e43ac83c1c1f3684710743a122410960550058f0f44c103c8a7b054da1bd11bd48deb46bb01af01afc0d86036301c381b6c087b460d2217d0832097a12bd0fff078b03f7d1d1e848904258f2551f743ffc79ee0ec703c601d2110963d3245270121808ec86ce5e6e0d9f9e86213e81636f4764b9618320aa0047643672367d0da28d73035e035f80d840d8a070d0381c0e32087b460d21831792e217e27fe3d13023b266d42d0e8dea435e01c38183499d00c190d72435f235cc1afc0de7070d03829e54cc20d242e352b183d04c282422087b4306211d908f80a5644cb87ec012be8daf46db235cc1afc070206f582c6ccdb416c11ffe3ce6448d0246c0ea0073e42448212c12bc8daf436ca35cc0d7806ce0363037fd75743ffc79ac873c42448212c792a0b1e1beca1c59795c38be1ae606bc06d7838681c0ef2fe1b5e257e7990890e0527011d90d9c8d9f46b981af01b5e0e1a06bb8381c1834bc7779153cc05e3ba35c91aee8d73035e01bf81b3ef2f6792af2d27914306a1114d27e0b2459d216be863646a501ad016e686140c8108ce42221019858f02d790b5c85a41de1242e11ae606bc06f3838681c0e0c1a4cdb060c86658345c2610203e119c84280214810a80e4c872843952393d1414050e69ab051e1a3329bbc319416c1264431ba0dfc8dff4380235cc0d780d7b0381037a81c3c0c1a56eb060c82d82257d0960aee105cf05c486f38164854dc16c118dc8550064b21c591ae60de703840386815348c1a42e70bf68423881e87ff83a2d6fb8bbfb5892a13e009f40d4a435321d090e82866603348339c0cf0d1b20b240b5e459d907486a7ad32d0cd8089e20f70b47058f05ae822608df9e2dada7479bc2d7d0c6cbc0f4307030780c78f02e5e863cba1e16877a57a18ef783cc23ead1e8e899e05e32dd486b9235dd0d7c8d73035e035f81c34d1fe0dfc870046b9835ec1c3cdbbe787cbc376fb537da459d02c680b5cbc2878613c1f1892b8199b5d238691c3c8d7306bd81c580e000c6e459d032591694938216be8bbe02f08b73859d3bd0838b235cc0e100e1a02b327af87ff83a2d782ead461aec386e1a948d4f5e0a219980cd8090b06738335dc1f4d3ddbe9416c1173c24ba119c86a65a65a19a411364ba677f68f4e479da26796dc4e169672e06304358a359d0ccc066c0665833b80cec339a03de213e813de0f3f4fc507c487ff81540779c074645a38e0d90a403bd5073f2db7577be8e1a470f235cc1af606ce037b037bc0e2c0e3a0380011d9153e2ed95def218080cbc857e159d37246d750c6e470d238791ae60d7b038b01c00192c859e16b7094a4dcb2f3506038171112ce50fe1694325a1ae6386a15ee3bc7458f8d19456360f365bb2a9069d8f8dd9463b6881f76c91d334ebf06ce038b0bb6423b426795f643ff81334052908d72edb47724374a1dcc03ff81ffe0ff2426a074887ff03ffc0c583b1e1dd301fe01fe487fa07db83f7c0e9084d476350ffe1dcf214a4199407fe07df81fd01feeec6a1ffc3b6944cd046b976da3b921dca81ff80fe8ee2a1ffe04d40747bb7f87ff03ffc0fa484d41d0f0ffe07ff81e4109a81cfa1ffc0fff1dbf83b3c1fee0e96426881ea15d6c2dde0ca63aa8846723ffc09a804d0026901cf00e8c8740473fa2d1c16342776175b016b9329808df437f223b883ac3ff81ffe0e3e426a07389db22103011d40e6e073b3b1a9dafa1d881e2c07da098aa3ee82d82ed6d0b840b86764705b05dab8ec690b82eca60b608c6e47ff0297814be053003ae03e3c1f5e87de07dfa16f816340b4702d721bf90e028d7306bf01b381bde0df6038901c581bbe0ace4583a16110c040c5744eb813b008eca787192d08ce42990dc31166c059a1b81a18586efe8666067701ad06eda237e1ffc3b231d8d21d981feea5cb21b30fff076b01d310fdc8b1a285b08ce5bd18b5f86b9835c8ca0c233916be863647ff0ead914de0a73041381050082434cb05b9a299875808ce74675a19d94ddc0666066b019b019dc0d5f035a01a081ace34fb15a5a18c90c4c8c2e02e4032bc195c04aa179f8237d11dc3acd1d7621c900f1887904787a33281634a9da1ffc0fff1d6e83fc90e680ec707cd81d211fac8f3a5c0ba40491c5e86bc06bb902d87ff0eb5520248cca038ca1ce01d9e07d224410ffe1d680eb31102c385a0e710ffe03ac8e1683e949d19c7743ff8758e8ecf43a92cec875f43ff808ecb7dc036723f691ae60b474d8308be422f2242c68cc8cee4333019c06efe86160617088e87ff0ea5c0e700ecf03c801f481fe49bbc1d4f8653075508cee433301a45d4dc433911dc0476436721b451ae60d7e037f01c65becc3ff819d68cd60693815250ad00fda458d2b1c9d482404919940e2f439a03b1c0f18470e74e239c043ac83e6d706cba8407b52e9fd4ddc39b307bda13e0797c27bc09f40f7b4797ae2f1ccbc18d971d8851e1a332e2f019dc8cf24797a19980cd804f8035881ad874b23dee0b608636448d0246c123c072403c62e74c1decba58427d013e01dfc878053770e65d68d8851e0677233c90ccc066c035881ad83a66e60e16be86365d15a339d0ce88ceb433b21998199e0cd603360341c1a9406b4067d0342c1a4e0d671a7d8ad2d0a9085494319229980ad00aaa05558309c16e68f0f431102c68168e064042d7230ac19360dfe477f212501aec1f9706e581df10a10138a119c8b5f4ca60e83d14cc05484348a1a491a4e866606678335819dc0d2a035a034b81acc3466046fad3ec117e88ef0479018c90b8c0ab6455ba15a054f42d7d0c6cb9e94333019c00d2206b102a4215250a6405680787a2c68168e05ae437f235cc0dcc39f05cf52d90071d89d3305b9a147868cc86314679218880cd806b60c812f70422f21884112e044e04ef07809ce1088e846722d7d19960cee06a501ad068cc08df45b9ad3ec117c88ee04130104016342a760787a15a04e7e0631431102e9d201c23396e9438bc0787ae6cc329808bf445f2e3b0723a882605330e3c50ccc0b1a06770237d11dca9da0a1013861ffe3965039a03b1c0e90b98207eb2e6541e749f6a5c5e026bc73488ce74675a19d90ccc0cd60336035280d680d2706b38d3ec0a9086324318a2999cccc6530117e88be5c8ea209814cc38f14333033b8202a88ee22190cfb06833816822709bb845f418d9702e84f8027d01f091ee6a6ee1a362d90071d88cee4679214780ccc066c035881ad83eca180a0c6308ce45afa15a05e920549539f81a450d248d2753a201998199e0cd60677035280d680d2e06758d1985696994c045fa22f9202a88260208023bc11e4378a156f0b5f431b2e5387258851e1a332e2f019dc86784679219980cd2066c034881ac40d4c06b602a42ad2d0c648a6605b9a3129c9b42d7d0c6c8ce7433a233ad0ceca6ee03330333c19ac066c06a501ad019f4068206938359c69f6054855a5a18c914cc381605b9a18880c808c2b1c9729d186fb88440044338b483a90e3b9c1b46530117e88be44438225c104c044e1c6d8e0d971d827461c772dd2871e83901046722d7d6df005484348a1a491a4e869443330333c19ac066c0677034a80d680cfa0697035981a0c08df454f0d3ec569686324477823c8156c85c6702d08ce45afa14c414cc38f1433302c6819dc0d4a046fa2dcd11dc0ba671e50e5644f78729954e374b867f89ba1133c255a0f2c89ef1e570b5f431b2ce6966fcb6400333033c90d2206b10336015213a6606b60533019015696862216e70fff04430239808e0073c43ab2e3480ea484f87161374a075f22d1c719636f81b88021bc3aa414c41634386202d721bf90e008d7306bd81b381bec0702038b038780b08853e550b346649f137ee841381050117c8a3a1a3324e244ab42d7d0a908a660ec2389b8467222fd117c882702270e26c0a9086914693a199819ac0cee06b30237d11de08f2058d0e17060780ebe53a21176829882c6870c4385c02bd2c0f01d7c8c2717a4815254e7e06914319219980d68d3ee0c6c8bc602ef0c4950ea48d4a46a5a1a991a9eb4cb43330333c0cd2066c067381a440d6206980358019e01ad60cd71a330d3ec707c080f44138113808200b1a1c2e0c0f01d7c8a8e42988e1880af48c27062fa18990cac0cae20a90df246f9a35cc1aec071606ff37d985a389b802d742d7d0c6c8fff1c1b21838183c0c7a039d01f5016cc0e9759cb8e1311776d2f60c6086b14359235991ace86660667833580cd80cee067d01a080cec383d117d11e6101f308744130cdf86f660f3f4255299284ab431b91ffe37dc42808281c1cb407cc023883a1d2d648dda46eda37791ae60d7606bd835c80d9c070206df0387870300f2f45e30e069287e36f313d227df97a10f469c09b7e48ca0930a983d380785afa18d96e582dce16be8a72044f04775699634cd0533014c816e68ade0312046d457dcd9d5beec233916be8fff1ba50dfb823cc8ce74675a9dd80ccc0cd6066d0337c0d3c0d2702a4229980a640b73456f024ec5624882a4483086b85afa28e868cc8cee4333033fc0d22095642a4224eca5ac203d1996a74e537a92c98407add5914ccdcf66908d4ae15ee08566faf0b4716b70c6e458d13789b6d8dd0c6f528bbb1be7b13f85afa2efc0bc42dce119c8fff05e30c4951a948d4b43532d32d6c8006660667819a40898082702080339c0d300678046fad19811dc08bf423c0d8dc0e8c8568058d045a5bd94de05bd6c16b9167e10744563a35cdb0f42c6816bca941459db7a79bb90de99bbc452acca0c233916beb78642b4073204e7e27440537891b10d228d2743330335819dc0d4a035a033ac68cc2b4b445fa6530117c88df44130104011de08f2126ca299816e6862205d3a40187ff83cd90e8cb781058d28ba837f2c1e06ffc339c0d2206b102a4218c9104e051e117d0fff18b32ddcdbb3419a1432cabd60ad06b9a1294290647ff8dda16e94dd9a69f6194c4319219d90cd8359e1ffe375903a322c685174b74b437f21c011ae60d7b03670363808ec885b0415887b82b4073205ea0530e16be880f4665a33396e7a86660667816c40d220690053b8548858d28bb82b4073200ad014c353782349d3f626532168e36f145dd8dc1d129436e06e4d0b5f431b2332d0cd08cd749a7a19980cd2066c033e033fc0d620d6b06a78d3ec16e68632431102ea80c8089564255230ad3254dc11b92412c44c5cdb7549c085b0463721bf91bfc8d7306bb036dc0e04071606df0dbcd172c0c1746038180812ce0c96450b943f82670dc356ddc9dee099cdc262b0a8616061537039652049ac2a443ffc4dc20e7e458d142c85afa18d96df00b734539815210d2293314333018880d6819021a94b4cb43330209c0d2215220b60aee30b8936e0136101c09b70c2d7d199686684333019a419fe06b106b586c4012aeb4fb05b9a172031941c5896a4938870f43ffc178c39fa1ffe2f421cff08ce431b23ffc0aa00b2a05958165808d4046c063b83a396cdc855c05a38d9d06cee0f375b4ea12d06d6036ba470d238791ae60d7b06b901b380dec0def038b01c00153e26d0207b05b04637230690c188bf202fc018080c000c96536305c492800da7110de0f5b53bb070d5099c0936067fa19981a0e068602588da0d17ee04c444c5228b8082022fa5e843d2e1ffe04b40d86821bc1eb6a77602670da0d17ee368643330337c0ce40d070343021a80962098a44c5a1268145c08a6117d066e067f81a59b3fc16c1182e8b9613611f6085afa3ffc362004ce05b9a255d0b920b8e3e9f307a1b38247e88b0c2eec178c0f37583d0c20d6c9218320fd2856817a48203d16be8a6f1b2989cfc48d8a7100348a349d1e6e8666066b0c1e81a5e0d4a0675842bd0ac0856145330104016e688be45d3930785dd82f18624a8f3746a5ac1e8199e060c434c02fdc2b0431b96a568b4713700180832828b5b46bba1944ef2c35290d4c866603348339c0cf0346666fd0fde0fc7b1259ad20d819106e361d1b11210803282b07a035d235dd0d7c860c46bb01af01afc06c407178382825a819b910e509ee626b082b040f221394e9e35ca1c34d3e209e2361a079bb5fb8467213e84e8c87ba03dc03aa80e500b171892ad32d1a9486a646a7a22680ccc066903360339c0cf00cd74de308ce5a888d7c46bec84f11afda13e84e8c87ba075501ca1aabc23390ea20f3b07250d564795cd73469b40751079d8d7c0795c12d1acf41e5169ca087b5a778216c0860060c497782fdc1e5489ee058b8c4951a948d4b43532353d0ccc0ccf0334819b019ce0d0e033c01a1019ae34660258866e8117c880f440f820984d808a1b131d1217183d0d4ac69b0087b43062d67810ae043005fb81e991d4c0f4e039303d2913dc0b171892a15a01a948d4b43532353d0ccc0ccf0334819b019ce0698033c0335c68cc19ba1892222f914de044e0563a1e85167e267949c105b0463722f980f3c8f76427d308384672d6390850042a0725239a80e5084fa1841a17d00bc005de1892a93581a9490fc12ed35781aa421d451d8c8eaa427d0485c6a56087b43af227b8162e3125442b815a0626a8d4a454582a1c0ccc113d034b32cf85afa18d917be05f002f8817c80b640f3b43dd213e8242e352b043da3f5d13dc0b17042b810c00ad0356018eda2a1c69a090a50ac50a6f02b1234bd0ccc067c06850d3c44bb427bc0f2cb125458b835290d4c8d4f4333019a40cd80ce7033c0335c68cc19ba045f299e9a33c233969e609ee02f00c495162e0d4a43532353d0ccc066903360339c0cf80d0a033c01a1019ae3532024a07e5d08589e960be80c1a470d235cc1ae41a0b627f09ee6a5511fa671308ce42f001778624a8b1706a521a991a9eb4cb4333019a40cd80d0a033c01a1019ae080f42270113049ac2746046fac20d085805f43f2f08ce431b22ca80b2c07f003f883cdd0f7084fa1841a485c624a85f4043da352910ae0666034b02ad90a88156a0f30b48a0ee513120c6d0f375a450eea85fb860c85afa18d916de063c697b3125487699ba85afa2e2c24a43869217443ce0b608c6e46c52363d1ae60d7e69bb08ce4216101982d8231b91b148d8f490b835cc1afc0794438101c581c3e4c921c948726490b8484421e621ee133610de489084ba88110289852b433e81a16049412ed0d365a648d3786a521a990ccc06690673819e068cc22fa1ae60d7232a10ffe07ff815a4153c2abe0bec327a16be863647ff03ffc0b700c1b030703078183e0c7a063d839c80e74076a079301f500fc407f607fd02d980c740ffb47f9a3a5d19940489026a015b8691c349c1f9f08ce444f0226c80cc2c786920244209ff8d2490dfc8dff46b981af01ae44f120b5c909616bd159f32a1041c101f348907792d228178c3cfe08484bc2115c09ee1a30a15a068fc3f6e32828d77435f21af01afc0e2f4e9b0bc619d90f3f9a39219e10cd2066805e30ce5c1e7e88be427c07e0c3e242f181e7e84f8027d01f110f7888ce5a33022fd117c8444044d08df94fe88ce827e0c1e84e941941335f0bc6079face5c680007bc427d0c1e86106860c42fa02fdc6810342a4673a19d10cec86660667819b019960d070697833e81a160d670407a125018be8a361a18265051ae48d77435f235cc0d780d7e037f038bc1c1412d40cdc83f6d0f648b1a0537821980b5c8b3f158f1211090b821ed10ae10f30fcb87a9845f2d078101e881f022701f11103c8d77435e0367c08ec8b1a5e4d08ce4334219a40cf034064ca0a35dd0d7c86bc06bf038bc1c1412d41a0601ea563b6b37a4ca61314863727e8517e40cba192d08370cdd24844242e087b442b843cc66f41ea667d433bd441b866e919968cce43330333c0d1206b119c1a1a3018be8a0a0517826e9115e04ea03e2213e04cf20b1a528308ce4673a19d10cecb39403330333c0cd807c44665833b80d0c068a06b3813e0101e8c5f583d0207c145e0a36051d81831137484dc45fb81110123e08df440f235c91aee86be46b981af01afc0daf071783828095c99b9096a012640f649a681fb708be59cd219980d623383462fa12d0145e0a3b19d80c76d4dc00b1a2083044e08f30653066fc88270208020980f888cef427c0333c60f40d0e034c01a900c188b4605fb82b1c098c0fdb460387b28665833b866fc203e119c890a0485b3868673a19d90ccc066c06658345c1ace080f462fa1138145e13aa60f4060c430112c1828f0237d4ddec02e0cf8068903588249c6144317e119c994c045fa111046fc332d66ea8666051b01ac5805c332d0cd086660334819f01a140684024a1f9799578cd9d66c80f36479b8c495996c3f781facb12566810fff18928cd0d66bc8e66199a8e8e93240abd4269eb2eb13a30cd5d66781cc6119c8fff199a81cf00e7c0e87074503a3c0e94074c03a321d09260a3307423b223b811be888e04850120045dc3ff81fce0fda53240abd4269eb2eb139e0cc1d666e8a6617a0854692f7a125181ec33280adc333047f58ccb43f74ccb10ec20ebe5324331799730cc8066502648663308ce431b22ca81656059603c503ecc4cb81fa60b608c6e42e00170417cc0b76183db083998a23ebd55ea134f5975b30f957a84d3d65d6330e4787a10c1983c485c2614087b4b59010c0660e07ea65a508ce45afa9cf049be32fc4467828384c8e9f974ad4a172024a423390c6c888e046fa242811768482197822a1814dc231e4637862685afa1519158e8a6605d38b73831b274cc0c80a5ef461715a9827c0cb7c1ef607c107c303df80f00cb52119c863653242165016540b2b02cb01f3008d4046c194c87e9994c021ed163432c252211161983d0c20d0c1885f405fb810c0156e8ac742cc82cfc16b686fe490a8dff858d0a5050dfc8dfe4380235cc1aec0d7b036701bc41be60709070f011d918348b3b023d09db02bf22bda10ae042c1892823390c6c8ffe07ff8ca410b280b2a0595816581ccc076103e603f791fce846c074729c500fd28cca1330a36291b1c8d7306bd81b380e000476459da1f0846723ff81ffe08df44850c9dc1cfc8f3a472581e800ea4079e079f23cbc0f382718079b233285696a648157a8937c63d28a66058d292d87ff03ffc5696a648157a8188464c6073103f703f594e400ebe03f601d191e1e0faf07ed21f0110f684f8242f0b5f431b23ff81ffe273c126f8c7a50b620b8a0533018990a8c86540637856a50a240656053581670184e0c2e02e402abd111c2746055f022ed112e3215190f2c9051cec07fe5914074c87ff03ffc645c073c039f03a1c1d140e8f03a503a590e848740466501280144c25df44efa45853f4e373a10ac0ffe191403b3c0f200fbf644f0cca643f0ffe1910a4049199426a313568f87990f89a8d837415b990a43ffc0ff40734076381e301f6e0748583528f75268c266d1c9c21ed1b148d8b4363236391b1e8d7306bb01af01af60d7e0367037d80e04071606e581b641bbc0700070f8a9f021b231ea18fc81fe80f180fb723e705b046372c12847dc047658f6847cd192c891a048f03bf90a18138a0b608c6e4309304798240ec7846722d7d4bde8b734330029b8174e063242a3230ac154e088e02b02120845dc2d7d0c6c8ffe07ff8c4d4636485f002f8818f818fc073607fb21ff01fde874947eba3d391994056e026a015a06386313c17a18f3b8467210b0101e8ccb4667219a10ccc0ccf03348339c0d300678046fa2428117c848202400ac6846722d7d0c6c8ffe07ff8c59918360c7a063d81ce80ed40f2603ea01f880fec0ffa05b302da80c700ffb47f9a3a5d1fb687a94665015b809a805681843a2eec178c2f4f5890210b0101e8ccb4667219a119ae86660667819a40cd80ce7068501ac40cf0068406a78c02d11be8a2f051b028ec0a3c08be444b82268090007c4427c0c28560f405f4030622fdc472604b203d9225c90940060105130247c095c92b55d950ffe07ff8c501159e0568039881fb81fac87ca03f483d290e8c8fda426a03328627e3153189e0bd097a7c2d7d0aac0aab0407a332d199c866849a7a1998199e0669034881ac41adc069006b581521560405d414ef313e4d86b1258d868c3b589dc25298924c4d85ea00b5f42a52bd50a5acbd283f4c233916be887e043f81d900ed0075e422f215a019ce8ceb4333033581a940d270e60a44d45afcc4800f520f4e17a58f4a85afa18d9608c8bdf02fa017d817d630d5448f82d7d0c6c8ffe07ff8c3bd183c0c1f039d01da81e4c07e207fda3fcd1d2e8cca02b70c21d17760c1a5841a38690e1c84f806b981af00f888d72036c86504101e895e4665a333909320666066781ac40d18300b451784e998748c3b15e941f2a16be880f584f10ee87ff03ffc159e0568039881fb81fac8ebe03f601f280fd20746478783ebc1fb48cca185e8c20d0bd0274c499b0ffe07ff8bf5c616a8acf02b401cc40fdc0fd6475f01fb01fb607e903a323c3c1f5e0fda46650c2f461068bbb02f409d3047ba933609f007c04407a2d7d19aea62943360177893642d7d0c6c880f4665a335d0ccc066c034481ac41a9e30955850a13e8613c0b7343070307c601687bc451b04dc85afac27416e685de61150ffe039d01da81e4c07e207fda3fcd1994c24a1ffe0e9717a4874685afa3ff861148bbb02ef02dcd1ff6856e6107308717a481fa52f7c2d7d0c6c860e060f2c7e860d238690e1c8d73035e035c80db2194123bd23dd4a030e1a4387235cc0d780d72038101b64328247ce1ffc0fff071f215b839c43ff81ffe07fe03e9305887ff81cd01d8e078c07db81d211ebc87c242500289813be86e646e7235cc1aec0daf035d065044afc1fd01fee0e9643d8a3e1d09400a2604efa977d1b9c911f328305b0448d0246c257416c10a60c11e110c0b1a1617300711be02d7d0c6cb02442f908dd412ec851912e70a0f3f2f0ffe07ff82b3c0ad0073103f703f591f2c07ea075f01fb00e8c8f0f07d783f690f808cca058d0bc9808ec8d9f4908a1af01aee650616be880f4665a19a119ae86660334819b00ce00ce7068501aa00d62068406b58353c3f2e8a361631214c860162f3905b9a17785e6eabd616be863643070307862fc233916beafda4234811a812162fe117ff216c97efc2d7d5ff68b665fbf08ce45afa203d19968cce43342335d0ccc0ccf0334819b019ce06b106b70bf790d600d6b06a7822fd0bc005c8047904d3d4c9015a91581062685afa16c432d40ce7033e022fd088812525ef62fd543e703e985e961f2a16be863657e3217c40c7c0c7207eba15a02fa68666034b01a880ab2855a4299059c979b82d7d0c6c8ffe07ff8be451836060e060f01ce80ed40f2603ea01f880fec0ffa07fda3fcd1d2e8cca02b70b1f91776196a04672339c1a1406b1062fa28bc146c0a3b028f012e9117c880f4667219a1199e0669033c01a1011be84b2424002268472687c445fb82c6809f0060c57931076846722d7d101e8ccb43342335d0ccc06690336019c019ce06b1033c035ac1a9e08df45b9a24280bc00926045faabd444742d7d0b680b6a02d88bd2c0f9407e917a8017785ea8af6d101f0ce7035884c1c45fc2d7d0c6c8ccb43342335d269e86660334819b00c4405d403380339c0cf806b106b7035ac1a9e0548557a819010aa82c620330098ac64f42d7d101e854942ea134f8cb50691879b21d441e760f3f02b40203d16be8cd74e64219b00bbc05e024d90bc604cf2dd5855f05598667080f8ca62242808980ce74483a199867b417800c2c172a0fd28568470727890b610c6e5794a1c211ae60702038b038e8192c8a2702d202ffcc96416c10aa02f254f5b2f23218d0bae05fb0c1a863721bf91bfc8dff438021c051ae60d76035e035ec1afc0d7206e301b980e04071606c3036981b540dcb0384838d80db20e1e06ef8bc11142c0a564513832590b3c54ca5e0488ab262b05b0577a817115df8293f026b2efa82cf014313b8431b9192ca7af465d018a8277416c10aa005ba062b0bb8413bc89df426b228fc527e859e176f2458423d084ae4ca08137810bc11fa168e06003ec105b042ec82edc30641424527e892e0225030f84e5431b90b5c8b5e42d210b582d821b501b9404e144e321740497423395d582eb6046fa653150c416c118dc86ce06db81b841b8c06e6038101c5808ec89660266227690b888c06026b232590a12061e05f7a78685afa33b90cf086660334833fc0cd006a6514d087b458f1059846722d7d0c6c88cf0477010b0141c090b045f222fd112e08870222023c811142e215720a33fd0d00868143330333c0cd20ccb06770341c0d0c0d4a06ab01ad01a160d6f068d8203d4cf4081f16520209808202e4b04bba12e9123e0491025922dcd09820bfa026322e980bac8a1b0517814440c420640464f2309c5cba2e6a486ca3e191eec8e1a44f7835cd726cb9581efe8f6e44f78b9353e620d73052b21c201c3426c15367a1690ef4c11080eac8eab44f78b935138e8d731b950b1e098b241d10b480d73023b21bf81c3413cd16bd06d6037326d185afa18d90bec0beb032022dcd0bf805d64655032bc51f42d7d0c6c89564fb482098101e8ccb4667219a10cd4a6de03330333c0cd20cd606850339819fc0d3e0342035ac0d3808a6449fa12c815bc053a05d5012e90af885f602d00640970f02559104ca8621ffc0fff067fa1a010d0286660667819a41a540d1e069701a68153c056902ad22fad6f2c23391ffc0fff02ae0b7c919fe86804340a1998199e06690665833b81a540d0b068f034b80d34080f454f015a4329808df4216028385bca8beb02488977846722d7d12ac9f9114688203d127608260ca602dcd117c86a6448592ea8467210b0121608bf44790222814ce156216be8ce74675a199819ac0ccb06a501a0945342c78cdb41504119c8b5f564da15705b70880b0203021f810fe08da046d81d900ed0045e4673a33ad0cec8666066b019b01a94068206938359c12ac9f9105b9a2ea95b2c233916bead5642960296814b60b7207c581f600fb807e0040302d9c16d605484348a1a491a4c8d27434a21998199e0669066b019b019dc067e068381a181ab406b403388342c1a5c0d5e068d833ac1acc0d0604ab2255d38002d8044b5812d812d404b2455b213085b0808df4485ac40831b22428147c864c266908ce47ff0b5c85aba842c04b70237d12142d67045f217f80900089a0240ad5e8467218d90bec096f03202b59c11be890b045fa22280c3456a6119c8636448501448117c8a3e444d012001956098b127f04ba455b21468146c2c62445fa15c43194233916beacb3169a224580918078103c4010080b6c0957467fa1a010d048d0643330333c19ac066c06770347c1a160ceb034a0b4d811bea778053b815250a908aaa0555897382160283825c4b3445a5e8636463f81fc15a8c23390c6cad0d44ff01f3808d208d715048a7515a2e05484533014c815540aab166d2af680ccc09564665833b81a94080f449d9052968a025593f22b33219fe868043330333c4daa8d0b05f590a285afa18d956a28bdf02d9031c859feaccc04ab233fd0ccc0ccb06770b290407cb3690ccc0ccb06770203d59cc86744675a19d9199e0cd603360342c1abc068206938359c3800054942a422aac0a6404ba430d028d831942339329808df421602838121604ba445f2342d104c0ccf0340095683380339c1a14069102a4a152115560532163104ba846722d7d0c6c850002f92b51846722d7d0c6c8bab020a06c34101e8b7348260332d199c866845ef817c80ccc0ccf03348339c1a140690033c029dd4ef008df421629d585afa18d91ffe05b80307030781d2eaca9433301ac43184332c101eac9c0e1a821bc3d942339104e041404ab21a0919ac0ceb0ca62c8188c1068285afa18d958fa8b6f02dc01838183c0c7a063d81da01fb6856804672b1fc0a9286914693a1a510ccc0cd603360332c19dc0ceb06830a800407c237d121622fa14de1ba30c610b5f56008b16458bc8cff434021a091a0c86660667833580cd80ccb03388342c19d60694162fa15a05146854a448b012300a642c6204b922ab825c4146814140a0e56cd0f0e58250b5f44ab270003f220917587508ce45afa14b014b40a5b07c581f601f5c854842b401a450d248d2743330333c19ac0cee0697834b819d62c3f046fa10b012160558447908bf846722428117c84800241056185afa18d95824856814582972417be05f002f8817c80c7c0c72160ca1050101e8ccb4334219980cd206700673834280d2206a2033c015290a642c1c42160a7f082bcb03d09748a0e0b3905494348a199819960d2f0407a10442b141f281fae07e951ef0b5f431b22eac0828080f4d868332d16e6866605ef817c41fae869602b4055a846722d7d10160406043f021fc0ec8075e422f215a019ce8ceb4333033581a9406820693825593f22054945d58b73846723ff81ffe2b514214010a811bc071e472301cb81cde840002340235856a4841e15b02bd0829b0549834021a09199e0cd603388342c19d604ba428d028295b342d7d56fc2bb446a52352d0d4c86660667819a40ce00ce7067f81a440d620ce60348035ac12ac9c0015a5a2ea8576a045e4447214c80a909f300a9509cf114d0b5f45b9aae5057508691434a219980cd806b406830ad2d1754255a16beab6545d5031280ba8095654690152119fe86804341214c80ccc0ccf066b019c80ce20ceb04530223822f42d7d0d6286b246b32359d0ccc0ccf066b019b00ce4067103410349c0cec09564e00024e8175608a602a4211790a64223a16be918d15ae02dcd0a70062402a4215250a640aaa15b2a1ac91acc8d674667833580cd80671068581a080cec04ba4e0001468111c22fe56968631435a219800cccac4217d604910fc8a4b344b9c35290d4c86660334834280d620d6b08a32283c0bec12ea56061c8253922a0915a4ab30832c8640853ba17500c6c93120c630d4a435326c350ccc0669041d833fc1a1406ae035881a1038001f9104ab270d4082804b202a4215250a640aaa0555812e9146c0a0f4b7f063647ff03ffc55f8876103c503ecc1fce8c73074721fa556060eea420f02c685620866606658203d103e0b47262d0b4702d721bf90e008d7306bd81c080e2c0e1e543d089e05390afa85afa33fc0d5c06b10e0007e4412ac8b7345d582ea80a9086304299061a82c817c393a72451917d60a0f030a0198064f4aafd106e041e087aa332d0ccc06b155dd0b5f431b24d3d25f20640465501889486c2c681ffe2a151564aab9055be8750078b03c78535c1cfa1ffe075c03ed01f7853463a2a542e2a22156da992156bc3ff81ffe07464be18fda87ff841090dfc8dff46b981af01ae406ce06cd011d9205a044803a1222a823243ffc1dd6076c077303bbc1cf48e9b03ba2a50548741bfa51eeaa1d467fa1a090ccc0cd60665833b80d0c0d1706758203d103e0b1a556105901d3708ce45afaa9c95162194c046fa23b8121608be445fa225c104e08870222015210a620a6605b9a2e9854ec05b045a3816b90dfc8dfe438021c051ae60d7606bd835f80d9c0df6038101c581be60e1e06ef8a9e454f82a85452f014c02c2411d90b608ffe044301d981d9e857a42e222e5c96a43da92d6489ef1ef70c6e45970166057941d401e0e0f1605a39f338467216c11ffc2a1505a3816b90dfc8dfe46ffa1c011ae60d76035e035ec1ae406ce0373037d81b9607090707838a81c3c2a321511a24681236091e03a803c581e3c079045bd02df80ed8847644770237d548405ee13d50a34818348780477f29db049e009f209c509fa151e81e011154062813bd049c050f0114013ac8621031a29db0182e8bf70603870e077dc16c11ffe0a5e029803a291dcc8b0742c22a83910de0621044b812700f58850e13ad2a17103d0ffe07ff81fd12f863a3e22904b5216be9f9104ab22dcd127628d1101f0fff14b6073c87ff03ffc1e0e0f8f03e923a1d2f861dc60b608a5e029803df91154161216be8691434a219980cd80ccb06a50341821eaa29a12ac8826045f224294f7c2238cd04233953dc8cff43412199819ac0ccb0677033ac101ea77808f32242c46fc233916be9f9104ab22dcd1276053805d506c40101e85484665a19a10a640aaa0555819980cd226804685019e00d08089b02590237d141c12ea16be841e02a52152514cc26d54333033fc12ac8bab020a10ef82b40a2c1106e041e087aa332d199c8cd743330333c0cd80691035101ac40d600d4f058d03ffc5356299243a803c1c0f140f16078f01cf90ed8a9a044f9099203c043ffc0eb80f8f07d981f680fbc0e8a47732a68113e426481efd299946b981b3808ec9168484b0459c5af415400d840d8a06cb81bf810f6920d10bf0ffe07ff8a6311fce8e8e4bb70eea87ff8a5e80e780e87074789cd01cf48fff132401d09115408cb46cba36691ae606bc0367037fcb3a43ff852d8297543fa25db8775c3ff852de07d252db127f023b264d890245db80ee20af752d30ffe0767a5db874dc3ff84884296003bc299201f0e88aa04f9049fc90245db81dde264809a7aa44c528286fe46ff21c011ae60d7606bd81b381be6070906c70387810f68b5f42d82a4b508ec8531053302cec08f40b73457b22e984ed814400b8905ae42d22918863721bf91bfc87004380a35cc1aec0d7b06bf01b380e2c0709070f0377c08ec8c9653d7a14248a4c2d7d0c6c8546453702dcd0c4c8beb032a031bc523086fe4380235cc1af606ce06c7011d910f688ee042b8167126cc31b90b5c8b5e459d0a2cc84b42d7d0a640546453702dcd092287be16e686160c650ffe07ff81e991cfea8950f510ffe07ff8a31851ee07a403be039380f4c8e7f43d421ea81e948489026a0332944c43ff81ffe099e145801cc41d7c0f0f07d781fb80fd40f9607eb21fb00e8c8fda424481350199428b2545eaa2c418dca8d207b7a14240a1427df436721b451ae60d7e0384038680e3227af464b21971360ca21031b42d7d19968cd749a7a19980cd80cff06a787e4412ac8baa16e728c244cf0a2c04e403f5a1ffc0fff03d3239fd0adc1ea20ee8a7aa504b131502d722d790b480c6e459d82ce84fbe9c4c192d0856514526b73ed30b5f42b40732051468691434a219980cd80d4a068307e4412ac90dd16e71a1f101f0ffe07ff8a2500f48077c03d3239fd0f5087aa07a5215a0399027a213f48edb84cf0a1b550e4288942b409e905104a62603b62a1e413ec3bfa0c6ca7ab53d5027bc1ede99604637a79a82b409e904c4c2734543c8a1e84f5c89ef1dbd09f250ef14e945f59daf87ff09ea80f848f8747c527e987d7a9e904f540ee644f90f7e94280a0fd0eb80f8f07d7a1f681f6e856813d209ea84c4c0ee647bf21eb10b2008aa0513029591bb486ee46efa35cc0d780d7e0367036680e020476490608ca82d82246c123c0f0f42b409e904f54262603b621e011df688aa05130295913b48dda46b986e687ff8a0645072074643a0215a13134a068504807ea07cb03f591eb4a6de058d0203d103e282d53d4087284392361d0d888d7306bb036280dfc0d9e20b505902e930ffe02b409e904c4c076e47b303d794fd21ec610567ebe1bb4295a1ffca0561ffc04c11407a9ffd1d8e8ecf476b03af94f4827e91d370fff03a421d194f480e7a53d501d09144c08aa052b21bb90d7806c006cd092291056109a1ffc043613ee858b02d640a5644cb828984f56856813d209eb94fc027e813f789ea87c3c31b94f5e8642064b89fa429841f0a0b205dba18dc8e1e490da35ec165c0b2f07efa1c005adc4a0438441fa81f2c11da4fb627d84f57056813d209f59144c27a914ad0c6e53d7242e51ae48d7746bd235cc0d780d7b036a037281bb40708070d038bc0dc816b2052b2265c0a2827b3432103218192e09ae13daa305d0be80bef13b6053a4125c04e24f190ffe0a610f87863723ff84f5e07fe200310d94f5b27aa1dbf05b042a810f283e029da0fb4c6bac6ed41b111aec06ba329f199811bf05680e6409bc12986890a0693a203d19ac044c067588be85afa700132c08cff4341257b1197e0666066b030b81a940d6605b9a1888318c3dbd1ece856829850c1745d70c1a82860a56852b237691bb68d7306bb01b381c6c047642cf0ca7833c27af419dc8666067fa66f84850226c45f4339d19d68666066b0332c0d0499be17de26a61835082e020b09de82d8231b90aa044ce3b788636467fa1a090ccc0cd606a501ad01acc1f6503202311c994c3ff81ffe10124665038bd1d2c8778435e035dc85cc108840f427c813f409f604fb956886b98d7f934b8b5f870512d48ca0a40948b0c35c91ae60e1a086c993f827c013e87b3c18d94e7826104330032683194359919ac0d2748d90b5f431b22fac0bec260152fa133187ff09be87c3c18d91ffe0e7a44f9027d80e8487414a66a43d51996a62949db2199818de066006158987c0a0c0a6609d824ff87ff03ffc4e360e9642b5074687ff015b815ac3f6a1ffc0fff073f215b879f43ff81ffe0fe742b70e8e87ff03ffc083c1cc80a61a1a451a4e86944333033580cd80cdf06978356819d60d0613378999c086805614563229b85ff415a04de68ccb49db298a50ccc061449ed26a10c6d056849bf267a11bf05684d2712c319dd06764fdca19b0197e0c4706b38631833e033fc125412aa1ffc0fff074b239f949c086fe5365870085afa332d19ae86660336033fc1a9e1b100fc88b7385afa332c1a941395101f094713bf0a7e103d05b043062305d172c93c21ae60d7b038101c581c3c4c1a264a38be0ccc0660061592fa86b981bf927041540103c8d7246b981b081bb4264910bf041e0ede233fd0d048666066b0332c19dc0ceb3f1504b044afa125881541c591c5e8d73035e036bc1aee47a20b201de20b608b9705cb0ca791ee896f92ca49a7918de1fc948d91d6740af0b5f429b0463422b8932845330335d269e866c0312126c84672107813d61cc80a61a1a450d248d27434a21998199e0cd60336033b819f40d2e0675834184cee237e199c866a4667833581a7c069c3eff09e63f0b06fe48f60dff8485822f9117e84440479023bc101e88264cdd1c35101f0b5f44ab212a9133c092a453302e3855bc29bc0ac28411020802559147422fa10f68430042b8158520ae156248d88ccb4667273210ccc0ccf020f01a580d300f37490b821ed0860085702b0a2a182ac47f253eca8156133c24aa0a10295a3eca98a6119c8b5f431b291b119968cce433424d3d0ccc0ccf0334819f01a140d6e0358019e00d080d6b03132237d0c8085b10507010b0166e0660064f27e5d185612524c484cfa0c6c8668502a134f8e6425ca883a8d97831b2311c298486404f5f10f585afa18d917d40c9a0330018c90d628d6643330335819960d4a0693843d436222dce16be863647ff098050d2286924693a1998199e0cd6035a01ab01acc064052fa8bee92ff229bc1074152616be86364dd18203d0cd0866906b5897bd0c8085c62b5306914333035280d681c3416e70b5f431b2203d361a1fd7433422dcd0cd2062240a50d9746cd235cc0d78070203870458460b431b90940095f46d7a1b651ae606bc06e301b980e2c06ee04ed2325914ac850a09ad05b04637219680bb418120d787ef22502386a24d6530e1a948d4f4333019b00d220cd70407a4ccc14de24041db5061a0c650ffe07fd839bc1d9c0f1f03e881f481f7c0fe703fa03fdc1fe4a43b07ed296a90a82254d12a4a28fc0c5896a649e28fe616be85b047ff015040ad0252e52bd835cc25e0244b127881b380ef085c4423b227b8174c08ee1219a8204171c43be16be8ffe1268a24584a020ffb073783b380fa207d207df03f9c0fe80ff607fb83fc94a528ada056b08f811fb4a54d12a4a28fc0c5805b04637215404a5c8d7306b90361c0d9c0db706e301b981bac0702038b011d90b888baf02ec8256d0db086d946bb01af01b4c0dbe0384838d8203e09670439221d8103e0418025f017e84aa089de45138135921700c96423f226fc653c3ff81f0e89e740591012433201c591ae694ba0c5805b047ff094b91ae60d72036701c0808ec85c4447702e980bb2095b436ca1b690d780d7b03770366c14ac8509047b044c41eee877844f521b682d8236bc1c1c095b42ec8bda87ff04bc04896077843d8a90ec1fb485b047ff093c447f285c442b4027b8174c05d904ada36bd0db28d73035e01b381bac0716036301bb808ec9012043da23b808f8085b042b810c041020a5643d4280b1133609cb49db24f3499b243a1c350636431921ac50d648666066781ad01ade0c9e0c81066025f50fdf42b7245183fc215b9233491151f4431b90aa0065217ed0b5f4dd186c34101e8b734665a29980b9006660319228bd1cdc35ec0e000b1a0b5d053608c6885c50a92862409a799ba88bb22add14de8df616be8b73424a235290ccc19f21ffc24ca4735839bd22c2a44b121da3e891fda150448dc8acf11fa016c11ffc21ed112322b580adc0ffb076703c7c0fa207d207df03f9c1fec0ff707ed21711174c0baf02ec0176412b68daf436c235cc1aec0d7206c381b381b6e0df6038b036f80e12101212448407c12ce07b1423b221d810e4881f020c08dd449268504050b01ea1133625de1ffc0550025f01ea10bf4099b04bba1460141490160b20232e10ae101f04b383ff808ec887244770207c0830247d03d42285825f43ff81ffe0550025a017e8101e8ccb4e642199819b6083e44f7086d81eee85094421246a122b22468cdd04cc8407c3ff848ac245e47fba332821b28e1a4387235cc0d780d72036c9fbd82d823ff84876244b02e224584174c0fe748670e0a5222835f80d7c102d47d10ffe03fa287b519940702498ba3ee82d8291140b8885d904ada40846d7c38291afc06be203f07024703a35cc0d7806fe071784048830490e11ae60d72205b05b046d78256d0bb211fa0b8905b047ff0154047d021ed02e224584175e05d802ec83fec1d9c0f1f03e881f481f7c0ff607ed2256d25e0056806d7a1b610db2877846b9835d80d7809ee06b901b381bec0716038481b1808ec9012043da23b82410047c042d886d8410207a842fd088407bbc66e82a4c15a014dc0d2f06a383558158e85d643120b4691f588fd00b608ffe02e2245840bcc3f3a0e048e0a46b9835f81b5e06be3f7b0c6e459702cbc5adc3ff81fee85ec0fcd07024703235cc1aec0daf03620256d083221ca1ffc056e056d0fce82d8231b90aa0091f04ad0895917cc05f4118aa18200bd81161490b8303c0e048e064705221ed1ae60d7606bf0215c12f4043003610365c0da80dda0378037c80dfc0708070d0375c0d7c081e4afc8126110be96b205fb2207c10dc0436028487fb008e408ee023d023e80c820c97064f8295914548a1b04e588d0846d423a011ab0fca91ac88e71161e0b5e3abf236147210691034b01519101e8559466721578199e0cfe0687024f826348d6d16be863642b408df0470623744307030780ed00ef24dd1827b8318423390c6c8b2a02cb03afc0ab4996a0d2d08ce431b227f80a000eae03d1225d932d4342a46b8a357057b22c680f4c877647af2266c13dc23353faf0b5f431b217c00be40f4e47afa266c1316912112e70fb647d7243ed0ad00b3f4677235a11ab0fd682b4235891ab0e6791aaa3b1916344182469e89ee03bb243ed167e0af7465b0b5f42b802bd916340af703d323d7913361b0d0feba2dcd46368a66463f0b5f448b812301df48ef744cd84b304b9c2d7d0a580a5a052d815192130158616be863645d502e9c0c4404c643202561868742339146e051c028c027b81db689774685219980ce40cee067b01148120e237e0ccc069603510167055bc19f80d0c0d5f049f0131917f6189a1ffc0ffb073783b381e3e07d103e903ef81fce07f407fb03fc944e6228e07e723ff84508229207ed216c118dc8ffe02a8018b045b68d7306ed038380e100bda45f9a17e9174c0baf03208194812560a5647bba27a845c004764977836791b3e9faf46bb01af008300dce06eb8371c410428aa1ffc08ee10db01de10b2078fa0b608ffe06b901b380dcc0dd6038101711174c0baf02ec08abd10ec22c807bba27a8452c07785135a02687ff01540125605fa440f21c251c2c881f020c010d81aec0d7b023b21b301bb60da702848809814ac877844f7080b1144e09de506da0d685afa3ff80aa012f003bc227b8452c892b02fd220790e12870a440f835d80d781ba30d86811d91b1606f2037d02dcd10f68a6a053320f887ff03ddd08ec88ee436d0ad6043704a040aa08a1e0b608550056d017980b88870246b9836280e10226410f705b047ff02c3c44f40fce456d017980b888702498b906087ff02c5c44c60778492fa897410ec89b60aa01012466381c5917e68d730e11047650aea1b311b348d76035e036981b5406ee4387097a0bf506ce46cfa35cc0d780d9706bba02582a8024ac089205fa423321c251aec1b3243088d7306b901b381b6e0dc60373037580dec0def06fb01c080e2c101210f68890c1ffc07f808b08ff282d823ff843d4892b040f2207c0834041810fd83fec1cde0ece078f81f440fa40fbe07f383fd81fee07a8423b217110a120ba602f302ebc1f9ca21c458782c5c42ba877843662497d111e0b3b06bb021d81b4c11fa1ffc221803bc227b91084497d404c888f043b01b311aec0da6059d847e85afa31b90aa01ba30d8682dcd14cc20b5507821690184e0c96458d0112816760ca7471ba1af00de406fa05350af682d8231b922c2856e05f381924182e8e1e486a835ec0e000b1a16bd0b5f50770b7387ff03f9822c21fd20b608ffe02a80865422c205c447fd839bc1d9c0f1f03e881f481f7c0fe703fa03fd81eee8ba602f302eb8175e05d8026b02a7c1f9c89ea10df22c5c404a877843662366924be8d76035e036981b5406ee043b011d9432e8b3b0224028fc23f411d911dc0ffe10d381de1436c0fda456b210785afa18d90ad020810dd186c3416e68c2e0319232fc0cc0064046b5a19a40cd0203e24be8876101321b311b348d76035e036a80ddc2197451f82079093091f5021b07a645154853452b419a46b5c16c118dc8ffe05f3819200c920ff742b70305d1c368e1f46bb035f81b540d8f043da43cc24c43ff80d840d8a06cb81b480da806de06ed01bc01be406fe0707038680e34217047fba1fe11994056e21b31fbb41ab0ffe101083fec1cde0ece078f81f440fa40fbe07f381fd01fec0ff2503ba23b842b20fce50a722c3c1ffc0b170ff807788447846682d822b680bcc087b42e2223e81c0e86bc071784048163c2d7a0a82851a142c1262194e325a18dc89c64653826b9144e325a0b608ffe031602f69174c0bae05d781760426a89ea04f3827b81eee8f8743bc2223c1154231e1ffc212203bc2497d15ac059002332232d08f408f60447812612c38841804bfa35dd3f5e86bc026411ba87ff01540115c0a6a108b22b3c0ad00fda4437020790d74a10c1aef0ffe02a808419103e2081040f23f690d748d77456b035d80d7806f806f702a7c168e2b3a16be9ba30d8682dcd14cc20f8043da2b58414c892b0284882d0412420ea14ad0ffe023d0216c11f407a850782309c16342bda0c64866041d912f9030b018d9239e56aa18dc887b50532833c41a08a27106d811f909c004de065382779192c8dce46bb0e2e85ab02d3c21708586435e06fc826f047e85afa463424f4880f453310ee9062202c8637210d80a28081e46bba1af01c5e10b8064b211f909c0329e18dc8dd74376235d80d780e2e037e082d50b500cbb05a782c2d192c847e42bb0ca7858d0586820c020790d748d7746bb01af00d880d960371036e810e4845644b30289826641261142c097f504a21060103c86ba46bd235d81af606c406cb037380dc80872422b213580990276e41180a564809216a416ae0e2e46bb037dc2c34132012ce86dc46dd235d80d780dce06eb8371c405884d613bd0a6f041d015250d228d2743330335819dc0ceb0ca610ce82d823ff808ec8d9e46cfa1b410da28d76035e035ec1afc0dce06eb837dc1c760d7706e38381c1b76071902e2240480bcc0bae05d7817601f9ca025101301de113dc2051103d1fcd4fe4a311c998c311c0cd20d6b0c810c6e440f84bbc083009671019821ed4078a03f451f880b1144e09de464b226f8194e8b5605a785868637229590a1480d618dc84d6024c2277812fea02c050b832590b48197a0aa0085f4495812f009ac0a5644ef018d91ffc0a2a47c3a19503efc203e0b2058721ffc0b0f058b876303bc431b9179405ec08b0a38191c0e8e0a46bb01af01afc0dce06eb837dc1bf6070c06cf836e81c5e06be080905ac8400c0476459702cbc1fbe856e16b704721000a28583cf67f0a0990259e3fac087b456b815b81fde0ff3073383b181e2e0f9a07db03f781f949fef458782c5c0eec844808cd1feb03bb21261111e44c613dc081e46372207c08300436024c2142414ac92ae0fefa32dcfe4431b9192c8a2a4feba188413bc84de059f047e89a7880f823e0207914ac9fce4637232e8205a04360c090876182f054942a3266e914cc4eda3ee418da0834041805872161915cc044a08fd085b12ff041a17750e1a4fdd070e822408c78815895b836c91de829b11f186b99faa831b2339d0cec86660336035280d680d673ed70cd619d70419040f221c90d748d760d891f85202b06bc036c87e984afc35d8703416c11ae40702040f225182e24142012560a5646ed21bb91ae606bc06b901b64328212c212ee897644cd84b2841b081e820f016383bb426780922255e1a949f8243330ce787b9a13d0fb9c2339083c1f85046fa2268ca5c242c117c844e101f1b9e44858111045fc2b7857dc332d0cd08cd74333019a40cd806b106b58353cfb5c1199089011da3aba3dce0d228d274333033581a9406b406b307d94320470cc7b9c267812ae89564248939485afa19800c6286324625114c82d8215400dec0def038102a7c159c853e0b8910b904fb021ed24fe06c6423b21af0111e0d9a08cd085a156d043202281edf856b83f593e7e101f1ebd0ccb43342335d0ccc0669033601aa01ad60d4f3a5504ce024d0143812ac8cff4333033b81a0e0686080aa12c410ce261e08ec954d0b5d10751bb5056814ef1ed1058b81dd913e407c24f922216c10ec55a2099c049a0cb5895682d827b6c3de01ef7085c87c291ae60db70f69236f91aec0d8b070d821ed182c8ad705fb8301817fe0fd647af21711099c049a05c507be04ab416c11b1406de070d021ed09808c16456b8247c17ee0c0605ff83f591ebc85c4426702e2812ae91772a570d7246bba35cc0d7806de070d036e8f56c16c13dda9ee91ae510b902d827ba020e88d7339cd04480f70235cc1b6e1ed246df235d80d98445a1b2e445a19960cda0407a29bc8a3c1c091c0e8e0a46b981af01afc06de06dd01af83c2825fe189c1eb646b981b500dbc0e1a071387af11c0e86bc06cf836e821e6097f42602259d180c0c1645e7092f86b5a19a4334416c122900c16463322ffc187417120d9c0db703810452021e61eac435e036fc0e1c1e8412ff05b046d5838a818cc8c3a02e222ffc182c8e1b46bb011d91b7c092f34151e4a4f2ca23b810b60a160f3c9e9586df81bb812fe9e5a14ad05b0458b81dd908901e130d05225fd3d0490b946b9235dd3cc88d73035e02e681c340dba060b230184b3c11991b2e8d9a46b981af01b6e06ee04b3a132052b417e0162e07764ca02112015ae1e130f32042e408cc8d974366236691ae60d76035e0361c1b6e0daa03770724c870435c91aee8d73035e01b501bb40dba049782959097c851412cf1e573abf0d730e0510753cab1e530b610d970aaf9df782fc04b0816be9d66097783d79099c1c350d528957863727788162e07764f14878f820e88d73036a024bc3c128bf23af70c6e442d8285808901e31085c811991b2e86cc46b9835d80e2c0da63c550c6e46b9235dd1ae606bc0369038bc320211fa0b608c6e42dd02e280bf01e0d442d8285808901e1304bfa78591ae60d9703690119908fc90b9459f1d7e86b9036dc3440207a0dbc8dbe46b9835d81ae406cc3bc705b04efb22e6820ea0c6e46cb81b781bb40e1a0f012285cebdc29590980897e4efba42e508780d77460ba1af009920dba12cf13b11197107446b98365c1bb40e0b070d0305918348bf7056782b5c1fac9da1030221c311aec0d9e08ed06bc07178c96885c84668ee6a28583bb287164ee3235cc179c0c3a07138c6b86372325917e40c37059f0329d0e348e3646b9835d80e04071432950c6e4edd07718192c8c370ed8a4e2c8a4416c10e2c8e2f46b981af01c4e0e0708a401711189e31aa099c049a12ad0c6e45e7030e818d68e2746b981c58192c8c360635a41d4713c2d7d1414099e02480700129d29391468322ab80cd81d6e034a02dcd14dc40ba3b328cff4333054ac0f8489f20513022a8ec1c31b908ec8d9f4368a1af01afc0d77038c842e4192c8a17061d8762c28a6232e0a4009f20ab421f090c0c1d7a09ca04aa86250b7386372295911968a17085ca32591aee86bc1c5f1c4d192d0b5f448f817490a62081e4eb70207c16e6880f45370332d212e2a3e1a948d4f4333019b00d220cd70817229bc407c33fd0d0086660667835280d6806a939c30b170eed0514192d1c3303bb2243c39408acf056b82b6c1fac8fca4e53070000f4c9cc80e07a1a450d248d2743330333c19ac0cee0697835280d6806a906b30747c10ec1d310e9f2292ce5ec74a1142e06364637211d90da28d7e038c832590ca806404330030ac319411d91b3e86d1435e035f81c0e071939c30702038b1ce18e93241d436f41301123e0957426703d7920ea0dda399b08ce44770216c142c08df45afa72f43a061d0045fb8302c364c0b734d88029b81ebc8c06031b231b9086004ca0563a25fd0b4206de4320235cc192e41561c148d7e035f1cce8e76238691c368e1e46b9835d81af60db7038b036f81bbc1ce10260225fd123e0967425521320101e849c38751cd10e708305939ce8d7339c505b0436a01b7809808b9a125f0d72399d0b5f42d8218d918dc85f402fc02fc80b888c9645d30195016e686404249029980c30172a1c5e86bc06bb8682c407c25fd09900a564aaf027c83e142d7d19968cd74333019b00d220d4f02a52152514cc0a6e16e70a460527840490c1207164717238bd0e308d7306bb01af01af6155e036f037381b8e0dbb03e1225fd09ac096744c7822a84ed433fd1a0c866603360332c0d28703e392288ee0e4a2293c202487164717a35cc0d780d77085c8482c903c1638ca0410d8125e45ca38b2955f02a8041d11ae606c206c501b780dd20e1a043da41e90d780d7706e38373c1c0e04d60e27011d91b3c86d04368a35d81af60d7e0386036ec0e32081e421b0106410dc085f44b383f5938d490310e320fca82d8231b924f00c1a4a1f82fc8990416c118dc8bae02e2218112abc143f432d032e80f848a4713b7107446b98386820f486bc06bb8371c1b9e0e07026b0712920248476438ca35f8368c16c10c188c17481882e581f9485c442ec82ebc103c886e020c03f592abc07c244f909de83e1227c852b410c4263417d80a221902099c498e0c44190216be88ae0dbc06ff9141604440485822fd19ce86744675a1998199e0cd606658343c1a94068a03410349c380007a64e0787029101e881f093106c9816e68ba60d8803d79180e1b9107eb2687c7e542b3c15ae0adb07eb2530c7e54203d16be881f093106f0c16e684920255226dd093826ae133c049012af0b5f4d4906c2032ce07a64dcf06e883774881f0df902dcd24c46f0e16be863647ff03ffc092409574255228e80a2c0519024e01044104c0414045f2339d0ce88cea4675a1998199e0669066b033b819ec0d0f035a033780d140d2e06a301a681a4e10154483a26ac10b404dc430c81718171e061802a4019010b3805a102b48ab782d822e980b8885f8094083868182e901248e18e2f85afa16c137500b7345d3011d90d9c8d9f4368a35cc0d780d7e070d0381c0e3205c44809017e060bc124812ae8a3b0617018c932d41ac616be9b9b05b9a4e2cd93423390d4c9b44361b0ba60d8803d79180e0fd64dc2a207c37241b271f95138b02d821711206205f8040f235c91aee8d73035e038681c5e101218351b1907e5211d90d9c8d9f4368a35cc0d780d7e070d0381c0e32103136630b5f42d8223b8090c1a9203d32216c36101b024d8d06cc01f9490310da586c3432ce1b2605b9a2e980b8885f80407a332d0cd0866603348339c0d620678080aa2428117e8b1b0da9232f836a204aa45d506318cca8c1a84db063283330333c1a1e068a04d589b7846722d7d32ce1b260da082dcd0d4c9ac3433482428974c16c1174c093b0d880171109548f5e42fc0247c341486de46df235cc1aec0716070d84048cdcc6c7d32ce1b260d4e02559099c0f5e460383f590ad06b860b608b8a02490171112ae860102670f5e82d826c30363205c445c51b0e8d7499ee8cb5033fc0d221b1007af2301c1fac8568053705498267024dc4ab443bc5afc41e46a7c2e980c001aa442b40fd6856782b5c15b60fd647e526b84d7346be5202487164717a35cc0d780d8a06bb8653c43dc6bbc33dc087b46c7a35f81c3e0c174306240c435ae3f2a35d21ade0306238691ae60d72329f0e0a46bf01af8ca7c6a91101e8a6e0665a425c2a4c4ccd0d229a8c1a4f103107e526b5c182e870e435e01b00ca8c2d7d0b6085f405cb01711174c1aad4cb386aed14740a3b0d6182dcd185c04920533018c90b9486b2466786a986a521a990ccc06690673819e0117c844c202b0b5f4d0f225590924082605b9a35290d4c866603348339c0cf008be4485101585afa6a910ad00fd6443783d79099c1a1e424910ef85afa203d19968cd74333019b00d220d4f296d0b5f449d824d816e68f5e46a52301c0ccc0fd643489a1f84cf0124034128957467fa1a090ccc0cd60677033acca6c67b83474060c460d217d034d8841e020e03f29101e99b64665a379d1bd4866606b981af01a1407160363066e410f68f5e442b8216c099c07a645051a518d2ca699c336c0b171f950867098d0de746f5235cc0d780d87038b01b1825a819b9043da21c910b6081f0d0487a68ccf8694010f68857042d81e991414099e0248097785afa36290d8c8d73035e01c581bd412d40cdc866d81fac8f5e47e5215a0099c126b0999815290a92880f4533029b8877416c120620fca458b81078333e1a07043da36291b168d7306bb035c81b6e0daa06df0684c182e8b96040f224bc103e1a0903d322858097c843612cf05682667095745afa33fd0d0086660667835280d520b734617029982e5416c118140bae02e222e68341407a64d04a207c40f4285826042678092065b20b608857047d0216c08f407a64505026780920196c44bba255d103e05f402fb057b1103c8c174613835c9175c0d7302e2237c80b982bda16be87024705235cc1afc0d8a035f021ed10ae085b03d3220791414099e02480207c086c0f5e4407a332d19ae86660336033fc1a140d4f0254a25dd126e0beb16e705b046f3a1bd11bd48deb46b9835d80d780d7e06c381c581b5406c606db066e425a8087b442d821c90832095e45cf0498841d080f863724e20180c325a223816c20e048e0a46b9835f81bce06be2d0f0bd7027e064fc0c188c1a440f2106412be8daf436d235cc1af60702038b038ac8af4242845fc34291a16866606678332c19dc0674329d090a045f21130407c38691c36870e470fa35cc1aec06bc06bf035c80e040daa036001b641bd40d8f0cb4821ed10b607a6440f2207c086c0419020d03d791336135607e5265b81e74916108f9a13e012bc87c2424c22e28162e13b6101f0490020f0255d19fe86662fa719410ca81951867fa1a090ccc0cd60665833b819d6653a0c6c8a0a04cf0124012ae8cff434021998199e0d0f035a01a2813560640461584dc8415884e8210881e8415881e8407a40550898090a117d0c6e48a4031ad18d4994406270c9682d8230d8189e17120840207a115c64d61ae48d77435f235cc0d780d7e0713838bc1c144ac625184a1e31fc88f7047d023ec32001926043da56306c543ffcbeb416c10c188c17432f22e580c52171218dc8550041b810901094083f085ca3ce91f948d72435d235dd0d7c8d7306bb01af01afc06d2036a01b781bb40e0e038401b101bcc06f806fb837ec1c760dba06f7038bc1c140a9f0c178295930ae0b3e192d0e1a4ac810d58c6ca35cc1ae40dfa085c84bc01e7498f043872387d0d780d7e06cd0363c88c46388255898e40233236690d7806c60377040b410f692ae023e0a56823d04a3043dc291c13e4044808c02215c10b6081e4218010d8972c16c118dc8d8a06cb81b480da806de06ed01bc01be40e0e0384038680e3418a1043da4bc010ae085b023d011f008600f3a43d32119908c88a0a04cf012400a4009f209042482c25ca86ba46bba1af909820d76035e035f8272206e206dd0382809528966024c81331180c0601064b2171127108b9705f78ca78467218d918dc8550041b810901094083f085ca3ce91f9495f9035d235dd0d7c8d76035e035f80d880de6037c037dc1bf60e3b06dd037b81c5e0e0a054f86128305e0a564c2b8286c192c8c970a9901e991414099e02480255d19fe86804340a1a090ccc0ccf03348335819dc0d0f068b835280d68068a068d83598202a8640465f828f911fc185c04d5826dd09b8888706138af685afa311c13ac8c5e449d117882d8231b90aa00641065d014500c188c1744b382e58125e0bf6442d84be831b231b90a08050c050b032590f4c865404cf0124012ae8cff434021a090ccc0ccf066b01ad00ce2068a06b3019010cc00c2b0319226ed0b14111a119c863642900291c13e409fa0230811880f848bc60c04811f910ae085b03d322828133c049004aba33fd0d00939143330333c0982050e024d033b81a2e06b4068584b95202a89774240017d813ac8c470c8105b0463721664086017f7059f032592c0097fa09a6821c90b0c8c06031484f08306418080cbc8581159d0c6e459f85fc50c8206510ba505a682d8231b91ffe0550064b219500cb8060c460ba2e580be80b4b02e222fd91fac887245d3012d00ad0155e4260853582fa40a8f453785f4d0ccc066e034b0216855bc332c407c2d7d0d2286924693a1a510ccc0ccf066b019b01a9406b40354835981a0c13bf16e717be0bb723b2c1f3e07f22e710c6e45dd85ea111d60501028101d640fa004710b7b05ec10848084a0a8d0f2f8988a25282f540a5646ed25abc377427c813f452aa18dc97864597016600ec40fe602390321c16bc96f6037f237f91bfe87004b73a35cc1aec06bc06bd8291c13f40d7206db81c081b0c0dbe0378837cc0e220dea06c7038782172168910f70c6e4bbc85ca121728d7246bba35cc0d7806fe070d016b916bc90d92b250440022081d982d9889af0b34a5dbc08c8884a05e30ebb8b1e8c6e8b9105d250880044102210239c08e80766020401d5913e408ca46cba36691ae606bc06c381b980e2c06ee06ff81c380b5c8b5e4ba8031b909dc8a56465b0329864b431b919760a26064b221c90ca20566182f0c6e4b9685ce10a02050207bda27c814ac8dda4377235cc0d780d7206cd042e4119688a7103d1728485ca35c91aee8d73035e01bf81c3405ae45af24364ac7431b9165c07c145af227c8b73c4bc02ae65c9611f45b462da089f204fd140785afa272c2e0e852c052d0296c1d6e0f8e07d903ee82df088370425042e51f568d7246b981bf81c3405ae45af24108167e059907d7215a0215e40ba2d6616cc0b7b03dc81eec0f6a0b7c242e51ae48d7746b981af00dfc05ae4ac70b5e8978055cc9c2431b913ec16e702d722cbc2dca96b246ed21bb91ae606bc06b9036682172044908cd06fe4b108dff863725b412ae4050902d722d7911f4059e0b68a42e51ae48d7746b981af01bb40e1a07178295921b20cbb192d11b8241b14ab085c95eb864b2329852b431b90880044102210239c08e807660755a27d811948d974366236691ae60d76035e01c581b960dff02d722d792bac8c6e4653019404e3426bcb55c31b90a02050214ad0d73035e035c81b34587218dc862c0b3ea2cb80b30064a03b103f9808e40c8705af21bf91bfc8dff4380235cc1aec06bc06bd835c81b6e070206c3036f80de20df30388836681bd40d8e070f042e410f6967e0b43240c427a22a6e0aa0081e4afc8217d086c057844b3850fc3104291cb0e459c91d3e07822cd90d7246bba35cc0d7806fe06cf82d79167611da2c9416690b3621f401e5e8424262315730aaf84bc0b0cc1100088208e703b30102008e0075244fb81090234c046646cba1b311b348d9b46b9835d80d780d7b06c381c080e2c06ea037701b6822c21278096a0295912be899610e50c6e44a50579c2c56163542200110411ce0ebb43b3021282636046446cba36691ae606bc038b037fc0e1c10b40b5d161a4637214040a040e570757855a028ae0a5649408dda8637215042c368501028101d642ad00a5646ed21bb91ae606bc06b90366821721208119716150aaf841d12bd48d730523911182d8231b90880088603b3057d91674160046b981c58192c85a402d7237f90e008d7606bd81bc41be60711070f15fb82d821bc01be40e1a0388057e42b6615ea0b608550088f0a6a82d82154016bc8dfe46bb01bc41be60af3457922e7c535456c031b449fc23b411d924fe85202ad104700238855c80b5c8b5e447d816782baa8c6e485ca35c91aee8d73035e038681c5e10d902d20c9687ff855cc0e9415bb42d202cecae6430bc0b1405322b510c6e45af21bf91bfc870046b9835d81af60702038b036181b4c0e36070f03259089015b208fd05ae437f237fd1ae606bc06b9036680890561e288218820aa0153210bd0cff43412199819ac06b406b301901197e18ca2968561611ee05a4085c21af01b340dea0703945a8423081e8637235c91aee86be46b981af01afc06fe070d038280b5c8b5e4818842e10cb818321ae60d72217305a4217111bb16e70d730363235c80d780d9a0a29846486678d6a831b255e425f20632465f819010d688d6b4333019a41a740d37272d06b149cd06b287ff03ffc1d2c8590086321bf91bfe870046b981af01af60d7206cd03638217244621ffc0fff0a55220dc118c04620aae81f481d2c94ab21730568299b05b0463723ffc0aa014af0aa7218400c240b7703a6242e51ae48d730378037c8a1cc20acaa6442e837f452cd21728d72435d235dd0d7c8d7306bb01af01afc06de037f038680d880dae03710367c1c5e0e0a086c854d81e5e11da2a680f6a08ed152507cd847682d822fc8194e8c17460d22e5c175c171216be8d4a06ab02dcd18940a6e27c70c6e42d722d79167e151945dd818311834865c032883259178c1f262a24151647cf84768a8a21e0823b411d91cae54461f1c11da16be85b04637211d909fc0a0703ea01f2520840f9642b4010c010e608724260853c529b004cc4300830280b88897f05c503d19133c049004aba33fd0ccc0d2f06a5041245b9c16c10c188c1a4300817d00b88943f07a322828133c049004aba33fd0d00866606678341c1a1604b212e5099e0248017d812ae8c9e48fb068082d82176425242d7d1ffc0a6602a102dcd1a968ccf034c0356c851c53090cc00c2b031921ac51acc8666066b0332c1a4e1333101f0b5f431b24cf9188e0c4a032021ad11ad68666033481a440d4c054a45330b738625940a87ff83a1c0e90874a27010fff0425021181d0e4432271435de16be8c6e47ff03ffc280e84fe05038395c1d5e078207c703e6d1f3e07d003e921f501f540644032303a1d1e5e8f6a47bda164028e48bbb05e302ef80bc207c945b9a352d199e0d0e0a3d210c0086c041a07aba2a6d099c049a0287013191bd48bf7035e01c38306420791ae48d7306f381bf80b5c8b5e49e714618a2aa515c28c8931505af24a011ae60de709e724988818c379c0dfc054c45778b5e898a816b9103c8d72435f235cc1afc0d9706f38382808c8903105830a9b840f810c0a08450bd08c0514a08a8207a0830131502d7216000aa0128046b981b081b1406de0378037c81c340710043da50ed287e217e17360b97183505b042fc03069173425fa0aa006200535057a85afa332d19ae86660336033fc1a9e04a942490b738218050ad168e086e262d05b04a0a235cc1b2e06fe070d0119116bc85740a08820790d748d760362037981bee0e26043924d3416168c57430082ebc306435c82822207a0c021712103e043607aba13380934050e09a5080f8617814c825ee18c21ffc140347fba41d886cc3ff827f607fe09c08ff283672442d1ae60de7224105b0463723ffc27a88611030902ddc16f60c8a03fd21d3127c28b270886811d91b3c8d9f46bb01af01bee0d7709e88b0b84dda28d862f424e82eb44058353411d90d9c8d9e46b9835d80dfc0e0e070d01c300bdc060c49778410830243ffc270813810e91041a103d0dff487f0a9b8577854e86372367d0da286bc06bf0381c0e32103108428c1a86f5040c49b6c305d172c17ba1856317a0c6c8c2e02490172912ae8bea051d81901188e317a16be8cd749a7a19b0189449b208a8443216be8636434881aa0266605464407a29b80cd08cd749a7a19a40cd80c4706b58353c0c808b734615819380924172a1afc387e0ccc0ccf069b034ec15be15ca14e62dce16be849c049d10ef867fa1a010ccc0ccf06838342c875c381d0d7841ea25d033fe0b60860c460d218048a544e0927023c5e26e88590023b231b90d9c86d146b9835f80dfc071902d722d790b480b3a192d0fef073383b181f340fb6079d24dac3e142a6d14f6207a0aa0047643672367d1ae606bc0361036281aee087b42180207910be92ef040f812d01ebc84ce024d0143826aa203e20622a6e199c86684667819a41a1c068422e30ccb497e933b82d8249bc2626150219968cce433421998199e0669067f834380d0804a944c3a1240258c4cc42666080f431b2332d0cd08666033481ac41ad64caa197e190210760a6f0a9306364348a349d0ccc0cd6035a035980c808cbf0c630568029b043d42a4c1af0703c183118348bf202fc0325917fe17120934050e098d05fc16e70b270818a1c0920e08d730dfd05ae494086fe821608df85db060c865f92058637214040a040faa0797a27dc14ac8dda490a86ee824f09d6828f063188b092d483672367d1ae606bc06d7835dc1c0e116123d10666033001ac4318c1ac431941980185418ca0d628d6643330335819960d270965880f84fb925f821b110c82c80f1782c8016447e5419986a5419a40cf0237e0ccc33ba1a0c866c0d2907a647af21f091414099e024801438093404a9467fa1a010ccc0ccf03430342c098c90a712ef05b04637230690c1886000301114b896604b8895a068088908987841d829c82a44332d0cd08666033481ac41ad6451a0ccc1ac6174c17120b608c6e48b0830690c18860002e222fbc173c0c96425821c591ae636be199e342e0ddc295a1ae6481e22900c1a48af060c8637232ec2d3416c118dc9108093f811d92518087b49438471808f811c14465a481d0834043606cd235cc0d780dd606fb0385c0e2c06ee02c322959196e0c964515231580b88860405f78c17836324a090d78045406cd08cb843da482108f40d7248de846686c5235cc1ae4207a0d9c8d7306cb8232d0830442e0ad005360a8d05b04637230690c188652064b2286917fe05f80b8905b042ec054084ef89ae86a78b738348a1a510ccc066c066583418101e883b049b09568705220791afc1afa2436124509008494d24ae8d7306cb82c98465c1b380e2c101202c8120487ff01fe01fe49211023b2481d1ae6121708f9a21ed0db4847a06bd8366c463c16c11ffc120b0809048c00ff00ff24904235c90d7c8d7306bf036bc1c14116102582257d1834860c45cf02edc2e24489808ec92234363236390d780d7b06cd01c000b2048360d9c8d7306c5021ed08300590243d0d7e036884768885845b92416404a1c3491a646b9835c8904436290d8c8d73035e01c080db247ce1b3e91e4435e0381c8b0c119911ee2d7a1c5e86bc06bb8106040f436281b2e465a0cc0190211968d9a435e117083812381d1ae606bc06c50365c1b3e465e1c148d7e035f102d82ec05ee86678d6f8453812844ef445842058257e13dc083a08c6854986c521b191ae606bc06b901b6412be84a1103d083a044f08be83672367d1ae606bc06d7835dc2056257e16be918d02a4220e8101e8ccb43342335d0ccc0669033601ac41ad60d4f22a30b5f435a235ad0ccc0669035401a9816e68beb0b95087b44370470488641af01aee207a08f4081e4463a35c91ae6365e092c171217d4327a1c5e101214ad087b46cd21af036342d7d1a7c91954667817800bbc0d4b16e70ffe08d52269809a83cfa1ffc0fff074b2269c73f41c390d780d9a0463a110010ac0e1a43872387d1ae606bc06bf01b381b340d8f023b24448463c1a791a7c8666066781ac41ad411464330063185afa18d90d228d274333033581a9406b406b3045190c7045420c608cd61acd087b46c52362d1ae60d7603670369808fc11da185c2dce0ccc33fe156e854646972333c3494259c25f412c44c3c1b181bfe416a08ec9059423d037fd227c119a20ea1bfa0b5c8dff438021af01af60d9a06c7111382d822f280bd017120b60913018dd0b5f45e3013d80a8c86914693a199819ac0d4a035a03598228c86600318a18c90c48061416e70c9645f785c4865d0a56889185b0824e082a85afa18d922800640430703078318432fc188c18c60d78366a16be8d2f434c21998199e069106a5815190bbc05e016e70c9f05cd8bf68892081e8895017110bb40bff0633a327c64b416c118dc8b9b05f78319d0cb4325a0830231e179c0bc70b8910a11a15041a15370d760d7505ce02e60c1a82a722a6d0b9c0bb60b89087b423d020790830119208f443f608cc847a10f70d9702332232d08900418023b220791b3e86bc1aef07024703a35cc0d780d8a06cb8367c10f68466423d0476835e0dea847d0af283330d0a83812381d1ae606bc037f042e05adc20ec407c35d86f9c216c23b4305d0c188b9617ed080f45b9a335d0cd8353e096412e22068103708200419120e6109c084f8433909a810dc21a10a56428a087284cd898b849d880f846723e780fe2237e0b608c6e45f302f9c60bc387d20ec8d7e047d0363c43dc43280b2016ba119c8ffe03e883f9c46fc2339218a08df439610c4859d8b5e8733016400b480b5e485c21af01aee10b90853242591c348d730d9d083f103d0c6e46cf838bc81cc167864b42d791834860c43288197064b41a450d2486660667834bc1a5c05604557a2fdc83bc16408504333c34c432ec52b42ff8563c12444b941998343442645af423391e0c078a11bf08ce43e303ecc46fc423884b434bd0ccc1a4618dc85a4023b2167811f40c96443da408c38b436791b3e86d146bb01af01afc070c06bb81c648424194464b416c118dc85a4064b2194418348c1745d70407c3024335c407c367c23b4203d0cd8335e0be8305e1c348d7303670476846721d600ec2237e0e048e0746b981af01b140d9706cf821ed10ac1059422001104232423391ffe0e86074708df83812381d1ae606bc06c50367c10f68b5e447d04768533029b882941c5864b42b1d0aa21592119c8b5f48260237d0fe00fea16e70b5f43e703e985b9c16c1174c0a6e02e222b1d172c0bf7182f059005a385ae8467216501f2e237e18dc8b5b456721808192c859e08ed08ce47d383fac46fc233909fc07cc11bf05b045e7817902e2415a0547c21b840f435c80832207a0b6084a10251020790b8886be46bf0e0a86b98d8a86ed235cc1ae40436103d08ce47ff01f441f7c0fe70407a237d0cd086690cf108ce47cd03f7846fc31b91ffc100803fc03fc90ff40f9b07ef81984198c325a18dc8ffe03310331c199407fe03e901fd01fee325a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21697 25792 == neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21697 25792 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.upC 0 0 [16, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩, ⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 34] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 2, 22] (by decide)), ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 5, 23] (by decide)), ⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), ⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 3, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)), (m.upC 11 1 [10, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 27] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [14, 4] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩, ⟨(m.upC 12 0 [4, 28] (by decide)), ⟨(m.upC 12 0 [4, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [8, 4] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 44] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 9, 29] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [22, 26, 2] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.upC 19 0 [17, 23, 3] (by decide)), (m.upC 19 0 [17, 23, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩, ⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)), (m.upC 25 0 [24, 17, 57] (by decide))⟩, ⟨(m.upC 25 0 [29, 17, 9] (by decide)), ⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.upC 25 1 [24, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨(m.upC 26 0 [24, 18, 10] (by decide)), ⟨(m.upC 26 0 [24, 18, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [27, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩, ⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩, ⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩, ⟨(m.upC 31 1 [30, 15] (by decide)), ⟨(m.upC 31 1 [30, 63] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩, ⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩⟩, ⟨(m.upC 34 1 [38, 42, 50] (by decide)), ⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 43] (by decide)), ⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 35 1 [33, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 5] (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [39, 36, 54] (by decide)), (m.upC 38 0 [39, 36, 6] (by decide))⟩⟩, ⟨(m.upC 38 0 [36, 34, 54] (by decide)), ⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩⟩, ⟨(m.upC 38 1 [46, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 41 (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), ⟨(m.upC 41 1 [40, 43, 45] (by decide)), (m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)), ⟨(m.upC 41 1 [40, 33, 57] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [40, 57, 9] (by decide)), ⟨(m.upC 41 1 [45, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨(m.upC 42 1 [43, 34, 58] (by decide)), ⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 46, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 58] (by decide))⟩, ⟨(m.upC 42 1 [40, 34, 10] (by decide)), ⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 41, 11] (by decide)), ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 35] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩⟩, ⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [46, 39, 15] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 33] (by decide)), ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩, ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 34] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩, ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), ⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 40] (by decide)), ⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 49] (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 61, 25] (by decide)), ⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [61, 49, 41] (by decide))⟩⟩, ⟨(m.upC 57 1 [61, 49, 25] (by decide)), ⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), ⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩⟩, ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 42] (by decide)), (m.upC 58 1 [59, 50, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [62, 42, 26] (by decide)), ⟨(m.upC 58 1 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 43] (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩⟩, ⟨(m.upC 59 0 [57, 51, 43] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 56] (by decide)), ⟨(m.upC 60 0 [62, 52] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩, ⟨(m.upC 60 1 [61, 56] (by decide)), ⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [61, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 44] (by decide))⟩⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩, ⟨(m.upC 60 1 [44, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 53, 45] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩, ⟨(m.upC 62 0 [60, 58, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.sepC 63 (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩, ⟨(m.bitC 10 0 0 (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 2 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩, ⟨(m.bitC 11 0 4 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 17 0 4 (by decide))⟩⟩, ⟨(m.bitC 18 0 0 (by decide)), ⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩, ⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 3 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩, ⟨(m.bitC 33 0 0 (by decide)), ⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 34 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩, ⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩, ⟨(m.bitC 42 0 0 (by decide)), ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 43 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 43 0 1 (by decide)), (m.bitC 43 0 4 (by decide))⟩, ⟨(m.bitC 45 0 0 (by decide)), ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 46 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 0 1 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩, ⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩, ⟨(m.bitC 49 0 3 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 0 1 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 54 0 1 (by decide))⟩⟩, ⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 58 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 3 1 2 (by decide)), (m.bitC 3 1 3 (by decide))⟩, ⟨(m.bitC 5 1 0 (by decide)), ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 6 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 1 1 (by decide)), ⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩, ⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩, ⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 13 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 17 1 2 (by decide))⟩⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 1 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 21 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 3 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 2 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩, ⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩, ⟨(m.bitC 33 1 2 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 4 (by decide))⟩⟩, ⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 1 1 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩, ⟨(m.bitC 41 1 2 (by decide)), ⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 1 2 (by decide)), ⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 0 (by decide))⟩⟩, ⟨(m.bitC 50 1 0 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩, ⟨(m.bitC 53 1 2 (by decide)), ⟨(m.bitC 53 1 3 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩, ⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 1 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 4 (by decide))⟩, ⟨(m.bitC 61 1 0 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 61 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 1 3 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 21 0 (by decide)), ⟨(m.pairC 4 1 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 1 25 0 (by decide))⟩, ⟨(m.pairC 4 0 26 0 (by decide)), ⟨(m.pairC 4 1 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 56 0 (by decide)), ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 8 1 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 16 1 (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩, ⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩, ⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩, ⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 25 0 (by decide)), ⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩, ⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 21 0 (by decide)), ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 52 1 (by decide)), ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩, ⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩, ⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 32 1 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 44 1 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 22 0 52 1 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩, ⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 32 0 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩, ⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 52 1 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 52 1 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩, ⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 1 (by decide)), ⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩, ⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩, ⟨(m.pairC 44 1 52 0 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 52 1 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b48 : f 48 = false) (b60 : f 60 = true) (b65 : f 65 = true) (b66 : f 66 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 65, 77, 96, 121, 131, 132, 143, 155, 158, 193, 213, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : assign p 48 = false := by
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b65 : assign p 65 = true := by
    rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : assign p 106 = true := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b1 b2 b32 b38 b48 b60 b65 b66 b71 b77 b79 b96 b106 b107
