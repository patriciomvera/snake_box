import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 80999653353768227677749252)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 43432789794823) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 114908697059469) (leaf 114910844559503)))))) (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122109329903209914249134212) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346069))))) (.fork (.fork (.fork (leaf 48929945346057) (leaf 48932092846101)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115)))))) (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 18143888236565) (leaf 18143888236557)))) (.fork (.fork (leaf 51129505521691) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342732825) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)))))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 55528088969221))) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 1368103))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567))) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702949702855835786))) (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 1450033))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 106114751766697)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 64324987412501) (leaf 64325255864341)))))) (.fork (.fork (.fork (.fork (leaf 64325524299813) (leaf 64325524299797)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 99517816152213))) (.fork (leaf 103915996881045) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161687)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)) (.fork (leaf 100617327796375) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472861) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))) (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575601) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681115943860034904130))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 40136939708425))) (.fork (leaf 57730333745223) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 128106595147973)))) (.fork (.fork (leaf 128107132035271) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437))) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)))))) (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306155323589) (leaf 114912724033677)))) (.fork (.fork (leaf 130306155323533) (.fork (leaf 121509793800333) (leaf 130305886822541))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 52232238784583) (.fork (leaf 52232238784527) (leaf 52232104534087)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 52232104534031) (leaf 61028197523471))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843418185) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 140244250521373594172883144) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 119311307415701)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 65426915254295)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 135804653068499) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385))) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 123709622509781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 123709622493385)))) (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 123709622395033) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))) (.fork (leaf 141302345490653) (.fork (leaf 141302345490641) (leaf 141302345474257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))))) (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 128108608430249) (leaf 128108474212521))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202605)))) (.fork (.fork (leaf 62129856946225) (leaf 62129722695761)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 112434676557187077582258228) (leaf 112434528969722038816768052)))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))))) (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440393817)) (.fork (leaf 66528440393785) (.fork (leaf 66528440295513) (leaf 66528440164409)))) (.fork (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615723) (leaf 8389615675)) (.fork (leaf 8523833451) (.fork (leaf 8255332411) (leaf 8255266875))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816699))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358772929) (.fork (leaf 141304224555201) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4227361)) (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4358455) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4342103) (leaf 4227417)))) (.fork (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))))) (.fork (.fork (.fork (.fork (leaf 4473223) (leaf 4505991)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4538783))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4522455)))))) (.fork (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 4555263) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955)))))) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12214255651) (leaf 12215148598))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 15772074038))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x294a3ffcbfd2896e039a03a980f000f1a478f01e48387d79460904852947ff97f7508aa0489039801d480eca8ecf076b0c0b2f28c12090c848fff2fd1214480a28073a073b83ad80f040f6f03dc01f000f828f8607c381f181f1c5fc807bb34ae83e4c1570b40607726fdf81f250a5286692fde87a5efd8414e00a756d820d608cdb034a812d813ac5bf407bf2287cb4ea58212dbb03d19aacc1ebab920406242d3016880ee48f7e450f82758b4ea58212dbb03d190f5c9c01aacd5f32459b16c701ffe5f9a473d83a3db43d68761ffe5f94475d01d99b8745d3f1d7d05296fc823fa86bf5795a0a528fff2fc4a3e990fac07d90d1a5e518294a3ffcbea65f82461b01fe57d1379461ffe5f7503fd01f481ffe5f1603ef214a51ffe0ff643348b0181fff73ce0a52defc0294b7b840a52df6d43e40d67ef28d7d70beac05296fb3179451deedd751ffd052944e7813a00f4c84b6058783d68143e07966d8c5a678294a1698beac0fbe03f08d106ef154ae81ffc2c3cbca30b8e464323ffc175e0bfe0603018100ca2074903ea01ff00ff0df4442d317cd6d2e414a50ef4b5e62ebc22fb8ba50052947fda19a4143456df04eb03dad0a1c4edd1e7f05a607fda2fd87dfc2e39bdd05f2542ec017641d2c076903ea01ff0be2a077a6e9416d3c7dfc3ffcbe3e874603b201e300fa17b0eb63804016f8d210581d7579621ffe5f1403e903e9acca415729ec423baf6a41005096c5f0a420a039ec1d345f0b6d0d1680c73fd7b7c39941005171cdeff453d015000a8207ba03ea81f600fb2599cae5f05296f2c97be91f5e30d8bca35ef643e203e3cbd643dde143e0b8e464337bb5186c0c3a061f1204cbdbe3bde0a52de51427401e99a574b0f20a528fff021c8397c1cce0e8e43a481d30686379460a528fff2f6a239ec1d74078403e801f490fa80faf186c5e29850f810050a528b8e47ff97ac109d05ec844bb83c6d0f200f27a8650f5707ff97b050e8c076403e8966687f3c3ffc1eac07aa475701ce008028b8e6f59a15000a8207ba03ec95cbd0ab94b1abd62d2baba0d59570f4d543a2f5417aa917fc074a03b45e20aebc22fbaf53c3faaf2b41005bd488416bcbb052945c7232191ffe5e6f42ec019441d2c07f86b7a03feda5740a1a0f4ba3efdadbe06b04358a3dad19b60cde068f03468bd0e0b0f2f2e02758bcfc92df20b50a76053b82c3cbcfc86c646c703758136e898fbced04016a0521b610d9406ec0382026dd894e40560d8c8d8e06d70229d08940f5744dd3fe68294a3ffcbcce0e8f07fb219a4a5740a1ab82b5e65074f5d068200a14a50cd252ba050d16fcd1cfe8414b3c10769bcb10401429d15102b7941572cabd74fcb2ae3afa1ffe074603b203f9d0fec5e4a476381f400fa20feb2ccc175dc294c1001bc7c881a03a883c1c0f2252bb03c2b680c0edc85296eba879482e3378d5173e07d82f1b81f81a5741ffa0ab81ea2adf704006f14a1024102c0e7a2f15039f90a52874e4334970a6e6254ae83a741719bc3885ce076701f54bc4007796f0e9680c7df578740a52dd751ff552ba1ff55e0c43ad01ee40f745e114477178340a5287ca43348286aded43b99bc1a0f7742d35979a95d07caaefca1570bbf45e05453d1762d17ec1f6abaf0d2ba0d3b21ac519bc06c00d1c83ed8b24a84b6059b5531a9e38eda820021209bbc4840c022b022b80eb80807040701d79baf0ddec2d018e9f826a1779d0cd80d5f0f4b8eda8673833d8bbc68b36aed1043863c905296eeea29e81f6c8669b86f5d9145f7176bc1f2c5760459b1773d11dc05296ee9219a6d15d68ad0a528a1ab7d305294775212d40fc4b83c4334814441abe866c035a82758bb74900242e0039390e508d8e0365037580d921ef91e6d4da6428e013003782cf6743d321b2837348dde03790160ad9f57670aec08b4702d101698b676dda02e14812d8161e5da12e8115d3813ad556a141d767a0a5286691fb75c292ba740e28294b655d166c05a61c1b21f6914340669025b02758143f6edabaf08f9643ed214a50cd25d3ab677052947cb21f690cd25d746e9d01424141c050c0773a3d7d096a5d7a453b040090e5086ca9b7909d60583d01daeb95d6f87f7219a6e92419a6e14c14a50cd3721e120c891f039a5a7a8294b75610cd20edb2eb121e507d828b3617c123b680e9c07ca07f7568387ff83fd90f28074e07fd83b68bab49ea3b60759cf43ecdb048294a3ffcba94845503ae03b1c0eca8ecf2ea581d79161e5a0318fb5cdca95d0eda8200a24191ffe5d38420b024781cbe0ea603b321da4ba7cd2ba1db70ebe6d0181d411db68529450d5c8785c7232191ffe5d2745d7817600ca007f86e9403efd161e5cdc47fda14a514345b480ef552ba1ff75d2243e896660b856dc291fdd052947ff973c4b9b88a0e2e8aa3c1c1e34d2bb03c2b680c0edc8a1a0f2905296e7ca12d8ba168e7a1c77039f9b4060731450d074eae8296c0da5743e52459b01f2ab41c1570b9f40fb603e5014a5b610850807b723ff813ac5b18aa855c29b6770fff03fd03e98a7b0855c17c1370a4b6841de21ffe0582230097380b9d253d842c3167343f242c3c161c5ce35f2922cd8a58d666e1f6ed2b21a7d5a1987ff83c69a5760b0f0f0b0fff2e679730d0ea20781078383c691e3c52bb03c2b72b1b4065c290edd040047ff810241cec0e7a074721d24b958d2ba2e1494f29b4061cc6b97c875c03dd01f58b90f72b21ffe5cb7459b16c45b910dc8753c08765ae5923b3c1db4d2ba2cabdc88ae4383fecb9340eda2d8e01f281ffe5c95425b03ed8b946879207d796c45166d17b60e9c07da2e4f01e50b49b5a0e0ab807942d8222cdad88c16088c025b1c2e4783ffc1e3407d207d314f61b622855cb6290b0f03ca1722c0fb56c46166c07da29635997a9e3810010b8c8fff2e2b229e80a7c0a7e075d01ee40fa007d243ea03ebc096c5c5b42ae171bd0b044ff1188223b9d166c412d0288b7f9ae2e22cd8167631564773a3e6da22a1dea20968c41da2060a6f05838229d8230044a03e62dfb06f902bfa160ec4121f2c8b0f04eb0fd6d168e3e6e1ffe52ba2e1b971210ed207f847dfb7134b6a01dea161e4ede45830fee83ec570c21ffe5c43075f01f791f7770c61ffe5c3e03b303f9cb85370be120cdc39448f1655d168e1d8ab8525c2bb85f0fff075d83e990fac0f976e14db31ae14d070a95959e387ff9655db67659bb0ef107f62d8b8fbb8294a3ffc11dc0a1a2e0fa1f441fce87f607ddb5b9abb443ffcb82a87c403ea83fdc1fde8fbe450f812d813ad6d761ffe5c0b43c083c1c1e34879203c2a287c90488b470f110fff2df981fe81d1c07c207d301f79b7ec9e974358a337819fe120704ed8287c13ac59576c10969d4b6cc0b36b73f5b13459b598d82d15957adf4a39d81cf4074c073f212d8161e09d61fada2d1c3a142e39190cdbda42ed0327c0fc284b60587827588bda8b362dbab6c4d0a1c574e0f6d04b62ddd01005171cdbca42a0015040820082605d301758ae6eb443059b16c4dae9d6bbaaec08b362d89a2fb8ae9c09d6050f96ed80f62dbbd436501b240dd95d260e50100227d58f3683dd03dddb2f28b470f7d0fff04ed96084b4ea5b9f4903a33f919fe8cdb066f01aa80d625ba643e921688b6ed6e963d2f6c4e080085c6429f029fc1f3cc8231ebf040042e323ffcb726853e053f81f490b445b7607cf23d7db65a1e92b6268bee0f4ba1ac519bc06c02dc196e1db6300b0f2d3395d3879743ffc1ed487aa6acd4220a410a1b281bbc06f22dbb03ffc0f3c8fff2d3016d680fc8d96942c157dead8c5a7385c72321918740c3e03a603b581f1c0faf077ba3ff9b6268bee03d0a13007b32a94a1ffe5b63425b07fa87ff96d81096c3f9e1ffe5abd425b07c2ad8c02c3cb4ce3cfa171c86c64366236381b340dd6071d01371136e84c23e7508ee064323ffcb68c8c8647ff81938b6761fea190c8fff2da1219400ff085a6b3df5b1707ff9655d0b4d66ee0c2009bb2d8c8618ad9b21698b6625b332d975957877781dd03d3f655e120c891fb3cd073e075d81f66d8dc1fdad8bc14a50a40046a2411a1aa50d548d5643360336c0ce20cf6034d01a440d2c08f745332d096ab341e12a1d55cdd0b4c1dd20c0a138214ed69da1ffe07642cf90fe7859b59578294a286ad7e56c3d0ab8f94a0e9c0eda2a1d16c0d1ffc0edb07fddb079c1c568387ff83fd93d465737aed10fff03ef23e5c1f7e0fbb075f01f86d2a414a50cd252ba1fcc0ea00b5d0daf403f0da5c85c736bbd0bb4595745a38fdaad09daec83d821438d1655d81168e04b603df5a7987ff81fe80f840fa629ec22758b5a6d98d6d5f0357d0cd806b506bb8190184408fff062d89d391ed48a1f02c15ac784eb16635b57c5ac0435aa35b90cd80cde06bd019050c80b8f484414821436503ffc1bbc06f22d44226eed44d08819cd56af20a7058217c3b05c647ff96ab91afc866c035c035dc0c8286404f4e077c40c488bbb15218c2e820023ffcb4fc8d774336019f80d2853d96d4fa14381ed4846a062d8fec560ca7cfa0a528fff2d48a1b280dd8071c24108fcec1ed489b742350316c131e40fe0f550fff06ef01bc80f5489bb086721608b510a958b50d0fff2730da7f87ff81b190d988d8e06cd037581c74b49e725c1f920c8486414320277c4e2043a5ad15414a50cd20a1ab4e3100243943607c394d2085223d69b63d1689d62d308e4b47e3520850d9406d8037e0389c0e2d3c5e0a3804c00e37a1b28b2d29b2a35d5079c444709eed0a3804c024af05295f0d03e5c1f7e0fbb03c3039f8688257606d26a1608161c0fb769590d3ead0642cd8b4928f861f0d0f768294b691509d03ec10f4d3ec103af03e5c1eee078607df039f8b45c88ee025b014a5aa728669050d0275873b0ba80080130124779e07a64870968307dbc14a5aa728669a32507caaa73040147ff8209c08280e8f43a503a68b4388b362d0fa1571f0d439fd168e3a1ab43439feb43459e01cff52ba1d3d5a11439f03aec0fac07d907cbb5cdd168e1f3ab4188ec7076781d794f03655e120cd9d71c6516801123c0769075f368080ea085a6b2af59576cee0edbacfc039fc1f7e07e107dd81f89aed0d9dca32559db6cf1967a4b3e08fea03fb03bbd0b4d5da2844259792caba1de9096a0b0f050fd96584832247c1d2c0e9b03992169aca742419b3b859d1b3bf0e9bb29d04b6050f8275acdac2cdacdd43a781fdc07ca025b559f8294a19a41db60e9e03f127a8ece7c247c1d2d655eb2f25987ade90fff078d83e981fec8529433494ae8a7b0b8ca2cdfa2868b3288b36180fc22087ff81de1b3288fff02d287ea8294a28680c809dec13a71e96864336651b33686500328966701f7e8b0f2b41a3d5d80fa86b5435b235bd0cd80cdb066f81a200d18068e06af835f80d480d87034e5992a95d5925accba1fd8aed0d2ba1fdd598f695d01f2ac92d4f610ab96636a57459792cc4598dabb43655c3f0c3ffc0ff007fa07f3965383ef566151fd407f6aed1052945c7232198bda574d460301810b2ca9207050d0fb68b2ea3f5e1ffe07c243e281f22bb44184081740f6b479fa26e8813c8c3f028e01300b2b0051c02604fc58200a24190db006e23dfb077a44eb03cfd9cd68dbb46df236380d9406d8022a2229d360a044572cf358509c10c8647ff96539193e0e9b03b601fe9161e04b68bdb0fff2c37165010a24073a073b83ad80f000f6f03e0a14a5adfc07c94334d4ef87ff964ed1d340ed72b7d87f982e323ffcb26485ce05cf01d200e9407682b938fef8294a3ffcb24686692c9521cf01d6e57680f852f82476d81e500e9c07da074f03b6ab41c14a513ac591942740b0210e700f47025b03ab8143f2012080289066c83a21e810f6081e050f96439b11c86ca036c04528229236b90db08d8e0365038d8b0ff622a1ffe58732c4981d940ecc0f1a03e101f48b0e886ca036c01b88143e0fff07fb33a081ffe07e46c7901de18ff94f9e0a528a1a1f0e8229d089458e32c7322fb81ffe07ea6c6c162e47b543ffc9dac42fc1fbd1207433f233fd0d02866c066f019c40d6a06b1036107a5ec3ac3ffcb1420fde459d0e4b50bf21e9746afa1ac10d6286b246b3219b019b60cde066f819c419ec069a069d0351c0d700d7706c301aa819fe06c00354019c0a7b28589b15d0b8e6a0535c450d8c86cc42a6036381b340dd60703038eab874100108d40c5b2b75023dd164e8c7e4593355a908320af702a4015e9bdac14a51ffe4ed66b7887a5da81406b04358a1ea91ed48cdb066f018400a414f3a080289066bb4210441235622e0dd80704038e4e71825b58839f9d82e391bfe07040e37a15a50bd215460ec48a1f2c3fa1b2ac3b42e390dd80704038e0fcec0ad0856944dba1531f9e41b5a6eac2c1a9dac1b26c3843ffc1cbe57681d1d0704038e576687ff81608b0d48b0f0ecd052947ff9619509d00b0f0f550fff2c3122c3c3e0c14a51ffe5770058783fbc1d1c0e8f03b283c680f8407d207fb216180cd207e46be41612d141c0a1a028481de11ed489d6aedd09db07ff960a00ef084b4028803ffc13ac576e07b521ea90a5286100290160e43d2e1f6217bdd40683212357d0d6086b243360336c19be06b5033d01a540d8a0692030c29419183c0c572b9c336884eb0287cb0423e1d2c0e2481d7096e50e0dc48dc643650365c0e3936fe0c848c8647ff8135013ac0a1f2be483da9904286ca0371037780de406fc039415f78a564392e435b235bd19b60cdf0683034ec0d480d5b06c381a700f5489bb030815fcc0c908cbb0653228ec0f3c8c86426013ca10cb213820a528c0f2bf7214a8146cd12a0a528fff053322918814c90945f70018800f3cbe480260026fd10fe0572424d222d82a447a5d1abe866c034d01ad4afa0851807ff81ea913760610030c21e790c0a70f60a52864247ff829990f5486100523b44484fb57c186bf21b010cd80cde035a81ac43d2ee4ba080085296bc3214600a54579b43360335c0cfc0688034601a380d200d5f03620275c3d2e1f621c9721ad91ade8cdb066f819e00d4806b9034e102e881803817431f228d818b41d7c44cf21008109e08bba5730fff035a8e4b917dc079e4260071bd09b886ca06eb2375d1bbc06f20391036380d900de606f58276854a4d4254d0d052947ff95dfd0cd8069a0533214803d543ffc19ae067e034601a381abe1e971c9721ad91ade8cdb066f81a900d3840ba0f550fff058787f9848332085a7de06ca037111ff0cc655d81ae5c3eee7e76548942b4a29bc7f448a9b63e9575e6b970f77ab97012d8ae9e8539053b040091c9c87284394a36380d940d9706eb01bc00e395cf2143f5d3217dd5b7eae5d5d2e34f34f0a096c09d6ae91071c81271061436501bb00e385739429c840091c9c872946c70365c0de00ddf04dd8d89c79b4287ea104317e3ff41005171c8fff02a0015040f7407d107d3212d9fbd55c1cae528b0f2b74a2b5eb9455bfc143f5c9a0f895be690488906464321454145c0a2f02460246c192e04b60587827586f9286ca06d381b580db006f203910229dae1611520ad2d40a48200e0682ee226dd0bec15a20802844e42070d6b4224c2419190c8b4f02d4012d8161e56e86b7b05c282c2ce4a829c014e86f955bca1f1e0febac370529425b0f9cea77c38b94e22fcee0a528669a9070a7771a30b8e436321b311b1c0d9a0703038e9c01d17ceadad39647bd42c3c13ad5b96168e1fa69c988e2e438c236380d9406c6a91304826b0d22cd8ad068bf70f4ba2fbc0bf20b3a031e031d81abe86b04358a1ac90cd80cdb066f0337c19ec0d26034d036180d12069506a70357819fe06c003490481cad0c56ab4232811a0119c1ab6048b35ab87fa256b2025b157a0901454ef0f4d0b8e42ec01f99902d39420a52852a028c9acf8200214a5ad44852a027f227fd684a099e4427847a8200212090a52864247ff829990a4405210324216e4122cd693445b811e96bcaffaa0800848244eb89cd1133cc8180427810b008f4892e032c21854184c16020a52852004eb568087ff03ed81ff753e6080084824294a2e390c848c864f4ba17e416740c7606afa1ac10d6286b246b3219b019b60cde066f819c40ce40d0e034d034e81a8e0d1e034a81b1419fe0d1a036001a480ce00a66428c158e013ae09fb4878a133008ca04780467023bc10368916451b024bc09323948425f0192126ba083e433122a1c151e8af6057d015c50c0a04b62b1ca18101e7e8fbf4587813000ad284e048638e07aaf4562d8241214a50c84903d028c8192126ba091644dd01989094a139a09048529432121194119c09164249028d87290864849ae811280cc48a1f02db14f090a6a53d520050a1f904904b60200212090a52d5ba07ada7a5d0bf20d5f435821ac50d648d6643360336c19bc0cdf0338833d80d04069a035c035dc1b0c069506a70357819fe0d46036001a480ce012072aec211a0119c081b448b357c014ccd5b5051b556a8294a19090a54052204fb877d50c90865518fd0b8e46432176818740c3b030f030f80ba405d50325019301fb487f243f0a2cfc161f115e080084824294a19091ffe08fa447ba10641036884f0213156ed0a540522029081921122c88b704970275c4e688c5b031c016e40cb0bfd1030a830988fea2bfeab6a6a5a0a5285202ab215681ab3e84824294a19093d2e8d5f435821ac50cd80cdb066f033d80d340d77034a833fc0d800a66481e814640c909e95122d5592ab1f0ffe07db03fec0fc49ea3a9e91e97435821ac919b60cdf034a81a4813af559a0d808cde0358d5608200212090a52d55f4f4ba17e41abe86b04358a1ac91acc866c066d8337819be0671067b01a680d700d77068f01a5419fe0d1a0349019c014cc89d72ab5228d8137409164d6622338099808f7583208fa8321219210c480c5718fd046a062d90f18294a296c095c34540f4b83ff81f6c0ffb03f127a8ea7c424191edcc0e22410a1b280db006e2037e0389c0e2c071803940229d08a890022aa3a245c12741f269b8309064248a149812ac4f0f0a794ed92410a1b280db006fc071381c580e3007289e2f07e2425b154c5347286c0466f01ac434ecf86a0a5286425f44217f034ec85f804eb0357d0d6086b146b3219b019b60cde0338833d80d6a0689068f01b1419fe0d1a0360019c01eb6d50542c2018400c308c0f04dd01921148e1bc34c358267daa10077c45a303f9966ad1ff6240e11ec2a7d052987e7a2c380a52bbcf080107cad240e11ec050f93db81edc8508a55d04b60294b53a1a9e88531a9e754832a752283866d2407fa7850b0f04eb12091a90a8a0e9cad482245f7548783f12b0f0a90609d60583814a5a9961061436501b241b3c0dbe037601c081c3c071c2a4e2283814bc532948012e358779e077c47e7a1420a9628f6e45f74093aa41814a5161c0fcf6a4e2283814bc09d62994a40091c9c8e4f439421ca51b1c06c803650365c1b360dd6038081c380d92071c2a58a2fb9e8fc14a569e234fa2954101897fa4c12d035aa1df10cd811ec02ce104410a1006b4035d12c4418cc0f5b4308129d666542758a930406260f8548b85f71522d0a721002472721ca10e528d8e03650365c1bac071c2a4504dc850fd3a3a40a07a28200b518c5c742c3c13ac04016a330b8e8200a14a5171c8cce0667868e51afc8d7f4360219b019b60cde069f01ad41a9c0d5e033701ac41ff60ffe07db15128096c546045f7069d80fc489d60587841850d9406c9037601c100e38fd4a80c4d45503f122758a7849f2a42ce1044123d8543c288f8fcf858782758a7849061436501b240e084dc607e7b0389a8163d6e0b0404b604eb02c1c0fc4a7bc436501b240e084dc6809906ca036481bb00e090c120800d41e0b8d040145c723ffc12ee0f1b43c803c9ca85550bea84c8795695d53cb83cab4ae80f0c8b0f050fd42683cab4ae80f0c8b470f1304b6221d0b8e4643218480cb405e5182d0ebe04eb53c2aa0b2306c184e05d042a202afd0aa8493a1037048242e323ffc185e8c0e02e822a9c94288abf42dca2b69bed418429e641151114e9e685c71c2c287ff83da97e92b84904ed14fc108c4059e4240a316c1b7686de46dfa18f91b1c06c806cb830fc1c6c0deb1f9d8c64c27cc3ffc3f5436ed1b7e8d8e06cb81b181c6c0dda1f9dc093822a2229da7c20481424030b9cdf1c36ed1b7e8d8e06cb81b181c6c07051f9dc2c28903d3c487ff81f79a5743fda120c8e4f439521b201b3406e606e3bfb2868f034688634fcdc2e342c3c3c341001102c52ba1cfd0400420614ae83af42ce871ea23eea778878403cab4ae80f0c8b0f7fe9040069da220681e0e0794695d120903c2cdf18321414a5a58652c629d1a3eb80fb48f96433482fd80a52d3a4586c13fc50f3285841f4607cca3ab0ee78294b4ca50cd252ba07df039f80ebc07e007bb0d1080f4cd392450d0fb35a0968eea45f752bc826a014a50c84861029b383ba98eaccda645f707a5d7d181ed726d02357d0d6086b147dba16080cd80cdb066f01ad41a3c06c5068d01b000c3089ba060781921148e4da30de1a13991f74898f0225026dd08a08dd642228363862a8c10e0a528642699fa2fb83d2e8d5f435821ac50cd80cdb066f01a680d6a0d1e067f834680d80120729a203edd160c061843028303c1e6c89ba03242291c37868a6644c781460136e8dd669508dd785870fac1766086ca02221b87a03134b1c7f7410e1208821865686006b5435b235bd0cd80cdb066f81a300d1c0d5f035201a70a65645f41f6f40ba27f587b183a703b681ff407fe03e481f89160e2c3c298f01df18eec3f6e11dc52da0200212090a5286426973a17e00bf405fc0d3b2357d0d6086b146b323d6d0cd80cdb066f019c40ce40d0e034d01ad40d120d1e067f834680d8006700903847b0a5d8a049430801861181e09ba03242f9b0148e0a665a20261ac0a32092f024b0206d097c0545107d3fad436501b240dd81ef90f45406242ce104419b100fdb4f5a1046047743fba07e7a47b07286485d95eb0529452f814c834728d7e4360219b019bc0d3e033701ac423d81a7620312167082208fdb458392d1e79ad04ee031429e81f2ed2ba1f6d055c241221005171c854002a08d10ccd2c160a6d041e510ab94a720904d2b2048b2233808f48cf65a2c4dc48340b03650ce206c2347304004241320bd11f488ce0234357f86afa1ac50cd80cde035a81b003472e4ba1b1c06c8026001bb80de3212a0800852942e323ffc0cd20bf6293ca25b8097004b9039a03a980f000781078383c5c1e348f1e03c881e48096c052966de81db914340b3b04eb03be96f728a6e029c840091c9c87284e618729832123ffca4c68c36064703a5c1d34076a076b83c981f1e07d807f581ff00ff2d268292a0ef68294a2868167639e9025b406287ff9494517fc074803a501da01e3e07c403ea81fd01fee0fef692a920803bcc23b8096a3ec1459b4826848323ffc9040519528cc1466da490891e28c907668483232191ffe521245a7816a00ca4074603c601f441fce8fea03fb03258096a3ec1459b02cdc0fdc87e9690e027580a22477e1b6222e1914dc301c46dda1b791b7e8d8e03640365c0d8c0d9f0377038d80de2072106ed0d670137647a51e770b0e02e1238b90e308d8e036501b181b7c31074537b8e187ff946480ff007fa074703a3c1e3607c207d30fb0509680b36059b83f790fd489d6028889e746dc045ac56b1036ed0dbc8dbe46c701b200d940d9f037001b940dc8070905838b0200800890647ff81ea98ff0386628d7a2b5c6930122b430801ad50cd80679034801a880d4c0d5f035a035f80ad451d545370299c5fb60491423751ca848334740092288bf05b32cef820022419127e09170237146e0a38c844a1cb3acdfc57f410050b8c8b8e4228212b1088805b60417215f95b6e055202e8210c51774f87a0a528fff051f814d40a4c2ba447b52329c0a13071a1ffe061203f2301f50d6a86b643360336c0d18068e035301ab81afc06a402c401840114e84544225021fe0b143ffc0ef08eefa3250fff03e0146483e0c3ffc1d8e07656838212d8120c8c8668b9214480a2a05160517839d80e78075a075b83c180f7407c503e40325c1dccd0721c1f81ef97c348b3707bfa14a5a2e8853905838d67e3eec14448facd62e0a528b8e46433451d139e04e81b0a1458d0bb40bb6061d030f81d36076c286d8ef783d2941c81d5c515928ad1456d7c34c12d8ead0731a2b10439a2b10e670200a2e39a2928977039a82e9c175c0ede603121444166e1a725a0fa3c59a15c1e260e7048260ee1511c039883bdc0e64077203bd03b780ea007742839101893d8c8776458382758a26c0a1f9f530401429a829b80a7210024b01039391c9e872846c701b200d940dd606f781b240e3841f05b3f020b9130c08c7027d2313e0f8c2c3813ac3bed82310401448334434a1f888af022c01165b8cc32191b768dbe4846a36380d9405ba07271f3c8200a241910f4087b283903a1913ac051102282c07836c432191b5c86d946c70365c1c9c07197e7550e42874143e1160f1806a1e687d603e72144413ac7b12160e3e1a459b01005171c85112875225dc0f20443a8fe40fd79b0b0b8e42ed02ed8a0e517b6171c8c8642c113fb8a1b085da05db030e8187c3e1a459b01446409d4310a17c85390801217001c9c872a6031236381b340b3706dd8371ca192b58d0f9d50c663be317e478b4bd850f1301b6171c85d802ec8f869166c47f21faf040145c7342a512ec097705d382eb87c348b36059b83c590f12851104eb01361683e8dda43650365c0dc40dbf8bf3040145c7341cd0a800541054302098174c05d61f60a2cd88d7c87ce428882758a0f2508d437021b850dc48d8e036401b281b7606e91a0fa120108e0269e0c2445f946dda1b791b7e8d8e03640365c0dd00e1b0386037681c7e05fe04dba269d08e005994597a2dee3a1438b90e308d8e036501b801b7d17e6a0e28b367c3547f29b0b0e7e077523efc1d7c078607cb81f841eee0e7f025a82758a08e504f429c840091c9c8e4f439421ca91b1c06c80365036681b5c0dbb036a81b241b8e3ff642e00229d6c041baf089d0511282622cd9bf6d0886031414a50a180509281e07b182c114109166c412d0288b393a025040081e6cc0485cb80ec61e1bc2419190cd02345a7816a01e2e07d003fa03fac1fdcd02807dda2fd8a0520eef425a8f869166c26db9b790b3b7c354821436501c60161e04b6170f4f3227a913fb8a03c84b6a03b07949f0905c66808a2e6c0b9c0b9e076703ef990400bf603bcaf9d9166cd2f20800852942e33400512de04b8025c81e440f0a8bf62802228681676e8660edcb4bc459b37b282e3219099fe08bf627faa2e7c186e3eaf459b02cec0fd8c7f21ded4fed67f883b9d20a01e661676df5e0fc00f969fdb47f11cfd4fa903af13ef5161c0fb74483214a51e6c851c0260041409f5687a64e6303ba917dc386603080286836ee392e43ee21ad50d6c866c066d81a200d18068e06bf0361c1374409e461f93f150d940dde037901bf013764112080286c9037601bd809b084fa42688231c417414a51e6c851c0260041401dd48a1a27d5a2fb89f5419981fd6a14f10d941ca7437601bd83dfeb49a9eb73dae166ce7ce17ec48201f0d22cd8166e4d85642c91fc83d8ccd931fd6a1b2882303fba1a4c03bad725cc0d91bf601ad50d6c8d6f43360336c19be0679034601a380d2006ae06af81ad01afc06a406b38361c0d3933de1db407da03a701ff81ff407e2425b13d519edc3e1a459b016708220cd8807eda7ad082300fcf5fdd08ee8728611ec95eb0bee27ad81e890a3804c0029e21498120c84dc4e63037591bae849146c701b20088a06ee0378826edd98c37d90df88d8e036501b181c6c06ec8127077c482807a28294a19a414be0532076d01f680e9c07fe07fd01e500fc49a3946bf21b010cd80cde069f019b80d621a76025b0f869166c4d8648f6016708220cd8807eda7ad082304a741f9f4821436501b600dc406fc071381c580e30072808484f178483232190a3804c0029e337050a4c09bb0248a1381137e893627762196809f4bf3b53888dea8483232199dec8a3a051d81245194c8b77058792091114e889b022a22e1d168e05a217f1b39859cb68aea06c7a1b311b1c06c806cd037581c0c0701071d0fcec159c89b742690ab78483214f19b8285260248a16c8161e482445c3a16897f3c2419190c84c004dfa1381126c065a027d237a91bd68d8e036401b181bae79a29ca01f9a0980051c026e26bb027041b890d9448211edd0fff276101de113ac4ec821440b5887f468e064382a36381b2e06e006dfa7e88363236381b764288024030b9c240c3ffc160c392e5fdd0e50c81b206b5435b235bd0fd4866c066d8337c0d18068e06af81a900d3809d6050f82e396f9286ca036c01b88114e844a274d21b190d988d8e06cd037581c0c0e3a1f9d813710ad0856942f4ad9b8200a3ffc0f54c0ba07b533a151c6c8d8e070313a300acc8aaf041726c143cf41005120c8a9a04172226c0922849290073f3b2049ae38dc604287c707c4e7c5be4a1b280dc4f8766f9286ca036c139859cb686cc46c7036681bac0e06071d02e397e76056942b4226dd152cfcf285dc1202240e8b3a033f219b01aee06414320231580c5877860db006e20200a2419114eb8a45ef908a75cb4af7c8483339550921392617dd208a9ca6853a713b4e511c30388e853b389d87ff81fe1096c09d6725105c2453b85c1a6e1388ea72123aec0f74480a5fc8229dc3346e346120c8c8666fb214540a2c0a2e075b83c180918091b064b8326c096c09d61c43137e50a7237c9436501b580db00716038c0bdf1114e84442705236381bac0dea07030391c9c3885ae02a5017090accc346089d4e0c07732120509009be35e6d8f5b40d98bd7c0314036685aa689ef471d0f9057e766a5e11dc3d6d9c0104014363038d89bf6882e5f9d81c1910b60d9a06ed89b7836d037a81c8e0464031404f88363038d9c064287c6b16911f6f93040145c73379912ec09770753937ad14ee0538029d07ad9c68ce1ed0d9406ec04eb0287c26c41005120ccdc7420882468096c09d626ee238d933c838de7e764dd4470321c111b1c06ca036a01b60cd342e390ad28568454b017710bec0a1f04dba1bb10d9406d8088d22ba822a412d9c474ef3c2004fd7a19ec9f600cf9053a71230c86549f48218e37afced8c9c1444e1a42e390d920dbe037601be00e38189566d73024d11bc04d102f9046e5265423fa171c86c9037601c70312ac09342ee2134481f42fd89b2885a61e6d0529462b0291e3fec10057f5ac0640365036f80dd406ec038e0e221090289b76049c7f9a4120f368294b1fc49b1089cf02740b0f117ec4062459d83d3d6eb21dc29b024d851fb709d667290bf6203122cec904c1dda0a528642664491fc890b2077c439881dc80ef20ef6033482fd87f744062458703bad09a809d6206c8dfb06930392e435aa1ad91ade866c066d8337c0cf20688034601a380d20069803570357c0d680d7e03520359c1b0e069c267ba1b280dc40dce037e01c600e504d40452b0296818ee0c7a26a28192157cc2e50465d816d9be9c3219194e0c0f0653333f832c414a59a2007716696a295c0ee086100321232199a640648465383299149d33f2197637d342db0ae6d1375025a090489064294b348014cc8518029e21498092287704249018409966245a120c85294321228fc0a78c08e4e0b8291c092286485bf012f89181e044a20532c44cefd534309a1a45f70ee106100ee1052942e32321914ae0a5b267ea306c183c2be642e8277e8194e3fe8465322d595e1d33ec3b847b6829e4120983a084a10980bfd68241214a50d9206ec06f381bd80df00702070f01c7084384ccd267101dc599268a57052d90a9983a089070250c8038294a1719171c89f62049b330d14ae42a65fe18136112f405e402ee22f580ba08c0e02a2017850c401dfa465dc234863b9332909803b7e0b8cc1f1426c22ee8131e05d05bd505f08483332c4996e04914370237191b1c0d9703780377c137636271dbf04824249024590ee08529452334378200210050904852947ff824fc16ec08e6029302459993804ac42250226c0ee0882e5ca42291c105e05b91a10081b8200a373d667c8d9a031a839780b34850648b527f98294a7d9413b4077162fb90a990a543fd1461f8a94876fc23b8969c8bee02fd02fd81db407c907fd01d380ffc1a7646afa1ac10d628d6643360336c19bc0671067b01a681a8e0d5a035c036180d080d1e034c835381abc0cff068d01b000ce012070d1c847b0080084014587027581f9ecbe0040da10940aa84c0b262721b280d9206ec038e020b9136e84dc60498263c098248581eb704824371037380df807180394130d01edc8468023d330f9127e0916445b81258188eff46090489064294b1d51092285b6024902459112c0521129d04824483227d89834047a447d330908ea8849142db01248382e0916429e22258147e253a0904893f029312f89122cc08e4225012540c2041617291040042412241908cc0429048b2124809228b7602930df4d811c8cbb03080df802c041005120c8529428403db997d0082e44c30231c09b88dd646eba1bb11b1c06c8036501b801c360e460727039680dc8071825f791d51092298e905bdaf83830902dd811cc05261be9a18d4623468ba0d8c8d8e06eb026dd09b884d27c830b7604734b9d84178151497b286c646c70375894ea13720802882e65e1a38d91c6e871c46c701b200d940dd606fb038b80dcc06e20394026dd131e085b042f0fa451eb68a3f416b052965c712e610d9406e206e701c600e504ba8428403db9812688e7253a837591bae8d8e0364037ac97589c1705af901e53fac24190922b96705bb135682412241996da047a423292e70122c84920248a2dd811364751170d048244a30129051fc1602171c86ec04dba137181260f5b44c7826980bb884c290b104004241220dc116c0916449f92df90d9406ec04dbb024c1eb6898f07b72184008989eea120c8c8647ff81b880e300728039611d51092285ba0e0b83299194e0c4e133322d6c0c0a15ca0904890642a901578722688fa422d022d808ca0916449f87941119c051807b73024d09a20dd646eba1bb11b1c06c803650367c0dc006e423aa210c509228b7b044f093ea3009018916764112076d03fe80ffc0400424121719161c0fcf5a7d0e50c477411ec242e8275895ea8e4e4727a1ca11b1c06c803650366c1b5c0dd6038081c380d92071c258390364725c86b5435b219b019b6068c03470357c19cc06a406ad8359c962205d045dd030380a8841f1455fa25e80aa8081b64a2820f910fe044024608450820022f58154e0c1b055fa15141036cb0502128f90426c414a514bf22720a52b92e5bf601ad51adc866c066f01a381abe06b4033e122e514ac050807b72ff0c7adc10010802852942e32190994e88a5f052b029680a10050a023c90364725cb7ec07b721ad50d6c866c066d81a200d1c0d5f06bf01ae41b0e4aa302e82dea8188e0bd6060d82afd150e0545040da1094956a082e446392b19181e0ade02b702b680c90b36262cb4ac243650367890bc4cfe09048906432121b880e3049eb048b2124809228b7605c32df4d16ac9a2e0904890646c7a1b250d9006ca038081c380dc449eb055b024590924049145bb023986fa686350b35040042e322e39190c8b8f05dd01510157e855202aa0206d133e082f253a929e00bb884d2254121b191b1e86c946c701b200d940dd606f5038b81cb606e2026cb20d0194c8a3b80f304014417307c511ce0dd646c70367c08628f5b42253672871b236381bad07c609801e8a0800840142e3323f894848e36471ba1c711c748d8e036401b281b340dae06eb01c380dc406cc2512a2e3c17740c0e02a2107c5157e897a02a9015501036882f249d020b9725c86b646b72336c19bc0ce603520356c1ace067c24a2811e9107c8465043f9248408a09e636897040042e33279d1b1e86c9436401b280e1c06e22512a2e3c181c0544055fa15480aa8081b649e124e8725c86b646b72336c19bc06a406ad8359c0cf8494508f5052942e332841199e06680d1cb037c1afc8d7f4360219b019b60cde035a835380d6205d045538306c5b6eb783157f04004241214a50b8cc0d91c972dfb06f5406b5435b235bd157e866c066d8337c0a8a069806af835f80d720d87034e0206d0ba0c99b460d823bc93d60916642a01258188e0a665fe8828fc937240a6811d093f044b11d510b6cc44e080084824294a17190c84c972040da1550157e854424cdb26d081b2392e5bf601ad50d6c8d6f43360336c19be0d5f06bf019e00d720d87034e01741183649c1048b222ed112c311342dc012980c90851a14cd04824294a1258116e0a664623926e4814c3d6e0c848c0f056d0bf890cc215fa0a5285c64667819a034728d7e46bfa1b010cd80cdb066f0351c1ab406b506a701ac490f085d046cda306c1b1c0c2f437002b6881be15fa0800852942e323ffc930e8ccf0d1ca35f91afe86c043360336c19bc0cf606a7035780d62047a42e821199babc10010b8c86425c972dfb00d6a8d6e4336033781abe06b4033e0174108f48c1b02148215808d0058042f8232f93e5c100108028b8e4201020bc0a8a082e455fa1548154e493845dd030380bb889a6249d0e4b90d6a86b646b7219b019b60cde067301a901ab60d67033e1251408f48465249a2386d1c3e8d8e06cb837580da241f14218a25e80894083e47ada1102401c10010c848fff041b822d81074057242f0a19545adc119411df24d20a528fff925b05c642e82dea935701ac60a528b8e47ff82ee8181c05dc6490a19a034728d7e43360351c1ab406b50617a15f020d2857042200b5b82412171981b2392e4fad01ad50d6c8d6f43360336c19be0679035d033980d480d87034e12420122c846c4220020f90ae48bbf024cbfd1824123219120e08ce07b7231980c6c2bfe42cd2329ccc74100509048b8e4717238bd0e30871946c701b200d940d9703630367c0e000e1b071b01b381bfc070c03761227081b2392e5bf601ad50d6c8d6e43360336c19bc068c03470357c0d680ce603520359c0cf848b9441781514105c8abf42a90dea917740c0e20f8a1771153e097a16a822f9c0bc28c3f245e811e9107c84650220010c5122c89ba02250ff587adc100108b408370d5f0b1f8200210050b8c8b8e440da10940aa8082e455fa2a1c0a8805d045eb0306c0bb88ab6026201361131e05f043149228408f4845a90bf04004232810a40b3485b60b0104004294a17191ffe0ccf0334068e51afc8d7f4360219b019b60cde067b0351c1ab406b506a7035780d624878023d321fc103684660214815500b723113903305c642a282afd154e05d046070a3f8617c10010b8c8fff022d121b010368837045b0151416b60abf5af105728200a1719171c842502aa020b9157e8a8702a20174117ac05dc426201091110e1e8a0a52bd2e24161212641ad1fc874fc14a50c2009ba24260f2e824121ad51adc866c066f019f80cf8484b122d052009c908b708f504ea4d0d04d644d7219a03472c10b2421320c8321435f91afe86c043360336c19bc068a034481ac4135c84d64d429207c26850466095c16e8149c45aa7fb81a391a15864886b3219c46858e44e0d14866c06bf068e40d149f601a2d47566096c062825b3ecc82351b1ca08140628364c09285fb45ee82002171908580997055fa17802e85046c2e84100108546ada1f7e85850fcd4037171d07a15529237a91bd68d8e036401b180dc006de701b040145c7215000a8207d103eb46439c19bfae8241219f80d18068e23cd0916860f02db83314241912be04b20923106f77570fff03fc843943d5417190c8486010ad547ef6300a2fd83a7424190a528c8663be214480a2a0516051781d680f0207c403e283e3c192e07ca433482fd80a2247d223c083de96f4e8b3707bfa69750df8ad8f436501185754429d87c348b3707bfb1e6515ae40d91bf60e4b90d6a86b643360336c0d18068e03570357c1afc06a406b38c4291b1c06c606cf838d8620e86de46df236fd0d9006ca06cb81bc40e4206d806ed0d670843847a6022a2229d10fe044a20b10f4783cc21005171cb59a027021389105c84c2044f0237c0bb889a65a2f09ba7fad0f7a42d702c386d8885b623c721b191b1c0dae022a222383cc4c41d1b7c8f474365048ad0c2006d8035aa229d0cd8044a035101a997bcc16b88e88c60347172d64c38c51d3480d8475645fb03fe80f2805c64288827588eac8bee05fb017e80bf007c903ff017410d6086b1466d833781a3c0d1a180e214a51b768dbf46c70365c0d8c0e3606ed026dd81260f5b44c783db90c2101fa0a2209d667270906437101c622fc42d7816f62ba4453384ac85c72321917fc0f1e07c381ff00ba205d4064d473c856b816ba35a42419170c8b7602ca01245117e2c6e0a528ffb433482fd88d8c07e65bd3ae328166e07f04200a24190c2405111b7009e748b588dbb436f236f91b7e8d8e036401b281b2e06e0037281ba00df20e1b039281b380dc80dfe038601bf00e300dda071f817f88df08b5f0248a11b816ec470002e22275809b889b7636911c1109540526181711b4c4d3c12b18dc0089e099fb9678200a14d414ec0b7f02562115172ce842009b909066368214d414dc0a7623768229d0b8489560248a7ca479fc2df88dc004014294a1371136ec6d2058fb1b69130c05090417213447b5c2419117e046113ec0124572ce12b208028c3f031f226180c52082e446f810c02cd41005108e2a7e120c8b8644eb02dd8092288bf051d014f1127c9e680a5146bf62ffa14e414ec0b0e13ce8e2ba2d6518083f8429e81cf40f0703dd01f440fac0f9f47db22fd8166f018a8d028bee2357b190917ec3ffa080289066354221e810fc466445fb0e9e85c7232198d4485d90328019462ffc1005171cc69642a0015040f7407d1234c03e5d17ec3eda0b0a1a670acb468e234811a4970c03eee8ca60f778c3907865fde382c85fb07ca80f2a0fee0587017151c5c871846c701b280dc00dbe03e535908483232198cda85a8078b81e300fa007d107f501fd80fdc8b86438c21b280e08466e07ddafb05166e3fba0b0ae2f208028906632fa21e810fc0734073d81d118cc20e7f42a501614895cfb05166e3a7a8c968781078301ee40f7407c503e403dfd8ca60f775f60a2cdc3e5416140b8a8e2e438c236380d940e36038238108200a2e398c50462e2321118ed0a8005411ff98f9785c7232191874061e03f0ae07d0b0b115608028b8e630e2207c08240bae03c32fef00a94111a436501c08156efdde171c8c8646030301c1f7e858572550b8e42ae118910bb317fe8c40896e078381e4a30e5185514f4078407d782c387d6086ca1c86236f814de3fe50903460705870fac10b8a86ca0717238bd1b7c0e1a06c701b200dc007080390bad5861b03fdc0fe4c6021ffd0b0e0b8b0b377c350748074bb4d085c7232190bb00c06060382c39d7cc9e58483461445c3414a50a4041be14cd0b0e8231052943212295c0a4438ea0c910b3b7d110b8e4643230d818740c3b030f030f80c9c074c076b01e481f1c0faf07fb817480baa064a03261169c0fc2c5b822e70275820b48ffe436502fd81b7c3ec1459d8e22077bc10050a720a7607ff22fd87d828b3b059b83bdd0fe48fda42402ad816dc00dbb45bb0229d08a88d8e070d863a5085c166613ac42de07ff22fd87d828b3b059b83bdd0fe48fda62d5a14e44f3ac41e20b486ca036481445883c241985e80ef7622ba1194894c4589470321c111b1c06ca036a01b800db0071822ca10f5509228a76362f040144832245c8b16885a1e6da114514ec093b0b8b18e9022704518483314d88ab8891722b302758080289064309041690d9406c906dd020b908e88886022a236b91b5e86d946c701b201b2e0e0e037881c840e3205c442e2b0df80b2a049e060b01599108f0dda0802840e04eb041693dfe06ca0364837fc1c3442fd86b1090662a9a253c095205c4438ca365c0db209d6114f04014483212450dc086e14371236380d9006ca0369036b80e240e2e036e01b240b8885c5629d2103810be085a1e6da159908a284ea88ad0401423a220b90b2b0bde120c85294667014d414dc0539053b03ff91434451346c7036b80dfc0e1707170229d08a8bcdb04a7868cd08028906449d82218088c093602e1220b985fa0d8f42a881b200acc86dc02ca84748200a24190d8c0db7037001ba00ddc0dee07070386c89c604914249113f8105c98e9022a236bd0d90070c21c00fda8200a14a50c24085f042f0f36d140e0daf43db223a90d900b2e437881c200e4205be056b10bec1eb489bb02900184089c80fce4223066acf4442c19a254100109048906449f8245c129e04a90453a36bd0db086d9436401b281b2e0deb038401c301c4c0721037601c640b84c4bc4212811c808e207f243db22ce836e8bfc806bba19b019ae067e040da481c122c88b611ef040144173129d896a08eb4503a26bc4f7c1848165c88e6056382b58895884440577aa94860bc10050b6a8b1e42110269c26c50e08200c1005120c8bee2243a29b80a720a76224c2245c129e43d50453b0e5087c4e402891e8e064382236380d9406d4036c0229d79b6113a0802c39421f1020b90d8cc2e706c7037a827c41005120cc470448b911c40ad0885f223d236381b5c0e2e02e2a24ee239436dc31d2047442ca817110e328d97036c8275822a50ab8382511b913ad0f560802890642b4a15a110be446046c7038b80b8884a902ca8124508e8932e0dc30401448321b180dc0070004172124586880421231109d688a90aea089339140e19442943632363d0d928d8e036401b281b5c0e060717037bc0e02070e037104169114e84544667014d40a72050407ff21ed93eca443a422287a18483214a509228f5a444d8255809d0059802e121fc9156e0b3a02b3215a115d40bee1fa48fce8200a24190a52c3754667014d414dc053907ff22868877c43d521f8820b98728440207e7310251b5c8d8e037001b941bdc39670248a14100958c2fb05bb01ed90fe48b3a7e9308a7422a2e59d1b1c06d206f50a948224c100587f008a75cb3a10b81b1c0566436d037a80a950fca1b5e86c806db037ac0e18381f023204f88200a2419081c43dd454b811100acc845446d7236380dc00700070d8124557022ade08028bee02b4a1084108e7b220c24433646d7a1b200de20721060b0d8583d0c1005120c8e064703a1c111b1c06c8036501b800e180e26036c01c60092288a7422a2e59d12ac04210222020fc0b848b1e0b6b040144832245c092443aa470321c111b1c06ca036a0386c0e2806d8038c0229d08a8844e4217024ec0b330ba2080284824294b0e34105cc39421cc81151088c0f5a47e722c1809d00610206c82459148cd12a1b5e86c8038603f69118d0bf608028bee02b4210b8086008a7499209b78443011511b5c8daf46c701b201c1c06f106f581c8486fd0dee0ad2884709b90a9a05af8b1a82d882a5c15ac676e0c240c16027c21005084409c60f4309064294a41690d9406ec037b01be01bfe0704070d03878143e0ffe433482868860c431421a2a245c3dfe42fd21ac2221808a886d946cb81c640b8a849e09f10401441730d44114e84544217011195e2436b90db28d8e06cb81c500e3205c442e2a16c40aa2056645578b7aa19a8fda8483236b91b5e86d946c701b201b2e06e0071301c64092285c442e2a2dda17d46c143d0c1005703e0fce61900229d08a8c32d454d42fe8200a2419105cb967442d8226c1b1c0505026c2124535f486d2026f04498483236b90db28d8e06cb81b800e32049142e222dd80fe4c2fb725b0401448322ce80fe48fda42cc21665155e0b76041722a68163c9eff041f90778200a2fb80ad2856844dba137108600847105d083f163d0b5f3ea50b3a725b36130a530401420702adc30980566454b85b5828890af914dc0a76216a30b780902c2e70df1a36b91b1c06e0701b0b7a0b850906436321b251b1c06ca06d701b88114ec04d08a9090646dda36f91b1c06ca036c0229d08a8bcdb04a798e98240236ed0dbc8dbe46c701b200d9406c606d3037ac0db038ae022a227bd09f0aa5204c3022f8224c10050ad285684210b89ea15e0275908ed0aa0855e048161560120513ac09064df1a7bfc0db2849146cb812a4f04436f90d9409d620b506e046c7036b813ac6f8e0d8c90e870ff392e458307ab480e606b5435b235b91adec0d91a4c0bdec0cd80cdb066f0337c0cf20d07034401a401abe06b406bf01b100d480d67035c834580d3809d6050fc28687ff814443bc414a584700a6661279089484fa877047ff812d43d5424190a528b8e432123219846a85a802d483bbd0fdcc26115f301921684207b442380120156c08dbb4314818d81b1c063e55ff238d80a3205dc45dd062482e3219091ffe1cff432b018f91e76862915b0211c00f688c5a02e822ee80b3c855c2108813020f8c10010904852942e321909725ac22903242303c146c06560657824590c7c8b6f031601644129c85d0444b0206d151c35770ae5095a211281ea484561dc2090485c6431c8aff9124c0927024a0ccd1181cfc9a1ffe42280f550c5666d540626081104b5bf6c2cd8725a3bfd2110261c4f5043ffc0fbc87ea42d00fde82e32306c183c2be642e8277e8181e0bba02a20178512f507c61bac86ec46ed236380d940d97036301b800e300dbf02402120583f6380d4483232191ffe0b4f02d403f9d1f768b0f0b85055c059b907d90fdcb1070fd30fff13ec03f795ec2c06c6fdb11b9755505350537014e414ec1002466b104b482600e4e4727a1ca10e52872a46c701b200d940d9706cd036b81b760dd6037801c800dcc06c9038e0377c1b8e417c45bf106d4137706fe09048642448b21250838c8c870607819610c7233753bf505c6432121921702e8c5719b3a18899bb472b476fc12090a5286425a1b82459146c051903242315d9b3c1209120c8529459d904418224059c03ff03fe8161c359c07e7afee8728640d91c97247b00d6a86b646b7235bd0cd80cdb066f0337c0cf2068c03470357c0d48067c034e10621830e0f6e44dd83d6d148c091642490124511cc07a24256222782715061981743d6e09048f5b430804319112e044c0a11211b0122c88b608f53bcf0453a11510894087f20ae81dc81dd6c11a477b01de40ef8922b606c8dfb00c200b37035aa1ad90cd80cdb034601a380d5c0d7e03520431909048529432123ffe0a2412090a52864247ff82cec8224059c03ff03fe81f9e8f5b4915b03646fd80610035aa1ad90cd80cdb034601a380d5c0d7e035204319148c0a47048b219210b720b57060781601157415ca0b044136453b04009160f0126160e09d6058303edd7e1041185ec3412d076d22cec74fd01b480d8bd860b8cb92e435aa35b90cd80cde03440357c1a2c3f5f026b226b9821604d042e8215500a882afe71ac1dc27e5c48ae190c9eb41d8c0e4310b8885b0331d07c9459d8f76a086a2cec0b383f9a0fc48b3a1f75040042e322f6c17be099711d908c38157e841e103740da03ff03fe80f9303f60a4027fe80fe3fd307e7a2c181db409d60294a3d6d09d010e508708e4b90d6a86b646b7a19b019b60cdf034601a381abe06a4034e10381728640ba2070a14387b742c3dfd747ca99ca419090c90b7e046bfa336c6af42c3e06c4ffc4321503590a22fb0a120cc0cc436501b880e30072808010c7180b88b8276337040145c721b240e08071c1f9d8e3000ad0856958cda15301534e0120a5286424533219580c90abe6671b04004241214a50b8c86100290029991374186b0273213911036844c04cd024590ba08499049783038151c15ca090485294321214a8148c0a47048b2df10324412090a528642431f302590a540a460523bfcb82e3261ac72881392686813720dd8071c0e37afceda1a424190a5286e2037e01c600e50053c4e0b8146009228a66449f82dd80a4a8cbb6fa705397ff5052020f1061a484183038181eba9e120c8b5e062702e1909f48b7626c50cd74338219b00ce206b506b33fd2829cb3eb829c840091c9c87284395236380d940d9a6f5906c95bb3bfe29fc5a33380a720a760801219a819ac0e4e439421ca91b1c06ca06cd036ec1bac06c906e39011d0b04402a1c32404b849b1f0085830fcf9c198fb04779e0b061f6f4042479301f607d823ecc0fc104004241300d50912075203ae03b38100e080e02420243991e413040984bf7a80628f1f03ea8fb05f93c14a5805084e82015100ac7d101e9a34e4ffea0802c024171d040145c72ffe48042854002a08fb05fbd4e190701a401c1f608ffe8775500647d823ffa0fc50529450d0ea007f301c2b1c000e4bc801a91ec18f088df14a909d3e7ff41f620320219054e9c400507dba2c39de7cd6946220b7ec035aa1ad90cd80cdb034701ab80d480d5b7de70b0f7067078203dc0fb05f9441e18701a3baa3d6cfeb61f34858570e1067e4340acdc00cd80671035a81b08f99c34381a4c6e56210c8606647d061009cb05ae19a4277d82e2c24190d8c9b1249e6a36380952b8ce1afc86c04336033780d14066e7f49052943080291827341615c4747a982e3412090a5286424533214840a440916432422d5d7f4433ed0ce206be03202fe64320c10010802898f026882739105c889766fd078642c28f0f866ba19b90ce0a3b24336033780ce206b5477904ac09230529450d0fe6047bcdf280df80718088d21711120c8c865be1245410cca70b20d62fd7e7e76e302080286c9037601c100e38347304172fcec726026da18b4780a19ec8cfb4f26019b00ce206be0320a7850efd41005171c854002a0815987cbcfb047f06878644eb09ef10d9406ec050f9a729fc021d707d881d7a08028b8e5f630fd810a8005411a2183e5d13ac6696120c85664cd2a38191c0e87044382a29bc09d40d8e036401b281b2e06e00727036980db00718088d236fc0b888481424e1a41850fbf3399bd85c68200aecc17da4e43208028b8e53de21b280d9206ec038201c707e76056942b42fd35108e05e9700904015fa101369086020ba725c8b060f5681ad55738864143363e4585c72fcec0ad28568426d22a6c0bec177257c22e3a0b8a85c445af198e8617a30380ba0899a21b305295f668fc9509d03ecc0f4d06b546b7219b019bc0d5f068b1a869f660f769f660fbe85df05728294afb301eec0fbe03f1219a409a809d61f838fb1d0f4c87dc5f8403edd725cb92d058301ad50d6cb5a51c650dfb00cd80cdb0320a1a380d5c06a406adbef282d7390c82c102c381f6eb92d1ad28e3286fd8311043ee219050d6a86b643360336c0d1c06ae03520356c7db80eea43d3210010a528fff0c1d218407dc03ee30d54a1098109e04280814027390b008a460b730400441b010602b9419090caa2fe250b5131e84770bf6d850c1ad51adc866c066f0335c1abe0d1618cf1a8682d882ba8088811ae1c4f85669f65a2c3df61414a50fc48a1a04eb0ce4c77541f600fc08b0f050f82759be5c17190c848fff02ae0fa21186c0c37074d03b5c1e4c0f8f03ec03fac0ff807f9425b02759f57c2c39c3dcfa55141c3ea85f5483bd90b481fb27d4a14a60a52bea31f52228683ff4ce4c77b414a520048e4e439421ca90ffc8d8e03650366814340dbb03648371c701a3bda7d14052943ff219a494bc24190a789c170248a2dd825642c38111cecc20a5284e80f590529432123ffc7ca48bfe064781d200e940ece03b403c7c0f8807d503fa03fdc1fde84b61c7783d590a52be7243348ffa8c30a1ad50cd80cd7079f213a9f34414a514ac0a1702843e6387fd2f9850a223e535f2f10028272261ac4cfc14a50ef28a1a3cd70e4e439421ca51b1c06ca06cb837580de0071c06ef826edb13c2c1d24dc3ffc7c340e8e03b281f045810052947ff83fd90cd2f91e1ffea5627c4a88ee7c870c5a062b9dfa826a0f8f5f10c1005171c898704c3387a8294a3ffc160e23ba1dfea29580a123e2a03f22e4b90d6a866c034401a300d1c0d5f03d52dcb87a842afa1ffe0ad703d5248ad0c20f52a0a528fff03bc22869dfec2c1c477438f06aed09a60bb9090644b3012c0248c14a5096c3dee42c102c3869a037a71ee203e681f9c0ebf078783de80fcc0fc703de01d047bea8cce0801217001f9e8e4e439421ca91b1c06ca06cd036ec1b8e353d0294aeff5143405090775ae0383d9414a51f9e86691a9f0eff5141c09d649373dc21ee20eaa4727e0f9a07e703afc1e1e0f7a03f303f1c0f780741050f827580a528fcf43348f7240f6485295a9f0ea0520048e4e439421ca97b8e8d8e03650366814340dae06dd8371c1dd6b602312b05294284814a51e9c84e877fb0e5f1c9f87608200a24190a528b8e456b8f365141c052e052f8295871dc3d98420a81058115e0458022c81da40ed809d6076da28680a12075043ac2f2091b7686de46dfa36380d900d9706f7038d81bd60dda1ece06bbc2ee42e39130e188409b9378509b9090646432f5b10a2c0a2e039e03c180f74091b0294a1f2914340509077323d7913ac3a8a0200a40e90d9406d6036c0229d089c885b1e6d8281930dce222171c86c646c7a1b311b1c06c806cd037581bd40def071d0f5b40bb884d21ad709b79dd70b8e9eaba3b3c1f0e052947fda14300a120f57458388ee824568610035aa19b00d10068c034701a880ad43d43118abb459ea023b581f1c052947ff214300a120f5a45838eea92456861011dd01ad50cd80688034601a380d44056a123222a9c137443d20a52bd26453b019a819ac3d36439f01f441f6c850979b904014483232197a560ca65e96221e810f6e4ce0a52850c63213bc4779f052943a303fb9143438e11ddf05295e8ea1d180fa23d1e0777a28687f74c64c26e42759c70c1005120cbcea44770f421104e0414043d021ec087c09d60453236b91b5e86d846c701b200d940e36037881bb1e6ec14a579d685091e6e0f4050ea4078279cd31cb45a301690160e09d617bc2f3b10f5cbcf30c5b26310114e9a730225197a8200a103811bc04d11d4e06341113663820ec2955613ac7c8e79c80e9f03b901cc8160e09d64aab0529450d027581d3c0b0703e483b69316cd89c737469603d84100510b4229e71dc040144832f20078be845504578116008b2048e048f03ad80ed2076c1e62a14e420048e4e46c7037a9b8a414a51db686691e55814a579743cb803a82eff509d0053078b53cb703a82f204c3d414a510cc11ec466d219b90ce0ba80466d833780ce204e802983c958294af23113ac3b644274014c00eaa888e022a21b610d940dbe1e4101d4110cc11ec466d219b90ce08cdb066f019c419dc0d4e06a3035980ad4048242e322c1c6a54f10a0a5289d61d58a13a00a603c5a03aaa1d41111c1874028888fe844707558200a2419104e0414043d021ec087c0730073b83a581d3609d60453236b91b5e8d8e0364038d80de20e6e45c72f1840bb88bd6058381ce10a5284e811dd0ed1574f83a7a0c1204c209c305295e01a273c09d007a5788b0400424121719160e352a1c7f219b00cec06a203530357c0ad405d05a9e2b6dd154e04a502b0a22690d42842934f5077e03d483d5de1f417416a78adb74252889a87a383d6872e038fc1d8c040080f2c890645c723219111c04545d98236b91b5e86d846c701b200d9406e00377038381c6c06e4037881c200dd80ad61e08a16c00b6205ae18e6826ec194c849145278f0512376359a42ee214d88e2ce59c72f81b41169d040144832321915dc8b8742bc21828194c8b770248a1478127c8846058bba9c9dfe23b1c0f80052947f7219a474f8eac6090486425df3a1448144c0a27028a01d640f0407b807c383e380c8a3bec453b0ef3c8014efa00ee4ba6f0288b1cb9d2f05299dd1a33380a720a760335033587782bbdd43ad0e9f03e541005171cbbc41de92ef3d0a80054203ae01f580fb23bac1f6d3bc31de3ae9f07fdc24191c9c872a4c21a36381b340dae06e3b9039de18400974f83ffa0f20e1921d9e0ed620050c865dd521d480eb4075c076783b581db48ca6472721ca91b1c0d9a06d7036ec1b8e18435b010e3cc74fc261c38e01372160e951e10bc269e160e23ba1c7801585154e3b45125a8f5b9db1aed90772a875a078301ee80a5289d603e5219a4750011ec077321445d834ee390fac07d91c94846b813ac115408a90b8e5dc3a176413ac3b1802e2a16b87ebc1005171cbb6e1dbba25d812ee0f2705d382eb870f686ca0376038f80c2409d602ff04da9db922758763005c542d70fda84eb0e4310b5c3a7c1fb70400424121d481dac0807040701210121c0b07050fb2339d373a8e9d9303b68767c87ca1d9f8ed6c76ac8790755d0b0711dd01585154e3b450f4b0b0711dd0e3e00ac28aa71da2827581ff61eb41d8c017110b8a85b007ff03219194c85ba0f5105c64308043944950b5110dcb1a3985a3394e82e32ecb934728d7e4360219b019bc0d3e033701ac4160e05615a88a39a828f09bf822a2611dc8642c1c477405614553892a10af80afb1ab0077c8294a19a476223b121d8f8ec7971e61dd274dcea9e7638b8f31dbd09d61d8c017150b5cec4e1c5c871946c70365c0db2e5ae71e61dda71e63b9a11dc3b025d4501ef90b5c05c5438d236681bf609d60288b58b9ac5a37d90df8b6bf1bf50b8e46432eb910bb005d906030301c56ee0fd742d7017151c5c8e2f438c21c651b1c06c803650365c0dc0070806df01b640aec85785ac821538088c0a6f1cb388a79d64216900b5c05c54717238bd0e308d8e036401b280dc00708038601c841b7c3ad21d5701445ac841005171c854002a102a18174c0576457722c69111c46c213ac3aa703e70eab808028b8e4309041690d9406c906df01bb01c7c3aad42e9017540bfc05111c44226dd09b88481442f343585838e3c0749e92d61e4ee3667218851102d8b0568f3184dc9a68216103a04ea780e620e9f05838e3c0477405614553892d43be41690168ce4d2088c045446d7236bd1b1c06c80707037f80e100ad605c7216c4088c392c335538ee1d378ea256ac43a7e0b481efa750c875042d207629d3e03fb80ef889d6028882c1d3fc4e9ec0b8c867049551a7f8583a1e982e32335d0ce0866c033881ad41aee0d660320219053be20bbb2501376a0ee504824294a190911dc3a2345130289c0a28073a03ac81e001ede0f8603e3019141eec87c9433481719160e3a3b1d25a19b019ae0d5f1d27817416a2293450350ae5949b441719171e0aa71bca85618200234981a7c06b5035c035dc0ac485615c7d018650c8293450991815f015f63561103705c6443702198086a11ec466ba33690cdcb8ed03360336c19bc069a035a835dc3cdc0cee06a306b110c34864150ae015a81776d586080085c65d09225bc1d4c0781078b83c780f220792742d052943ca219a5bdcc14a50f28866904eb1dd382e32190973e68b9b02e701d201d9c05c805cb819100c8c0fbe47fd214a50cd231a40c30a1ad50d6c8d6e43360336c19bc0cd7035d01ae40cf80d7a08f60190130aa190673de8e971a6822c1c73f4171973b08b9f03b501f810ffc852943348b66925440d77435f24d510cd80671066b819f819f61207047d2d6080fe28b3f0fd905295cb183e580ebc0f7707dd83efc0fc20786075f03e5c0fc4866904eb0e7141f6e87dc459f8e4b47dd4100108028906464321f71167e05ae07dd2e60c721a87a6490a06b5c143e39965ccc8e59d1b1c0dd6071702e1d12ac04914370a1b200daa0def038a8113916f4afe702128216c10b40cc70d54a13610a0c0419080a21ec517ac046a09131eb78223028e8118c4c1a120c88a746d721b651b1c0d97037001b940e280e4e06fd01c64170eb9860248abf9cc4bc241912ae04a9329d044402a70676d08a88dae46c70383856b41005120c8c86436301b800dca0e4e1cb3820b909228ca6423910cc838821c451b1c06ca036c0229d08a884440223010053db2241a19be0bbb362705295ca9a2198086a395b1ca581001727c206e0800840c076d2c88472aa35641d8d0b071c78301f8294ae52c729a0fdb459f8e3e07f3414a50cd2e3ce0fb486690583b7d78294a190914cc8a3629410bde133f052942990481d34d6e4ba0b08de9e19ae866e4338219b019bc0671035a81b001acc0b07708138f80fd10a7608012d63c453410c02b44481dbe0c2c1988842c1982bc15410bcc15e2722a7a1a088c44c6171c8c8642ec83018180e076907dfa3f5d3d0c8b4702a5016b81c1e870846c701b200d8c0daf0703b8a28384243102e2c357d0d62866c066f033d819fe4d1a30741e9a120c85c5499e238b90e328d8e06cb81b800db208a7422a2226c91bc20b9208036ba19ec0d3e6a5d0e4e46c71e838583815502b0c2c1c154c23ba0ac3358211f50c563d8538f0032022c1da3ac2c1cfb1413a07ab42c1da6842b5c0b0834d06f4f04824294a18840a340c0f032c22d5d4e441c191b34376e120c8c8645a7816a00ec8078c03f4a1445b6241005171c897730df05390801263b509009ee71c9d0906464321b880e30109045a7816a02e0c17190c848d7746bd219b019bc0d5f06bf035b869ce186608028b8e42b4ac6f42b442419190c8b4f02d501fa50b8a854a0717238bd1b1c06c8071b01c2036367a1a0802890646dda36f91b1c06ca037001b6008a888a74223011108024159908029b5e0453a10b841742419190cb89145a7816a07128386042e1214e5c3e429dc0a70387c0b83388e429c0e1a484842e3970ceb879429c82fe817f6c6d2096a051109010dbb46dfa36381b2e06c6071b01c15c06424190b8884a9362537ca0e31072870d533dc105d38255c0e840091c9c872846c701b281c0c071c70150566470321c111b1c06ca072704009bfec1b81705e1b8a703ae14219feb84a21c30c86478301e301e4ea71a120c8c8645a7816a00f180fea03fb03f1d170c8585071721c611b1c06ca0363038d9c264e0cc6ffab1b3036501c11c06433fd238c7a5e1bcc8de7437a236380d940d9706dd81b881b2ccd5e3e848eca09d21e621ffe04e90f3d0fff0f4b869d81fec877c42d307e283ed23b9d17ecdf0e14ec1002472721ca11b1c06ca070337c782d7015280b8a85694cd1871882dd02dd9a2ac1614636637fd5c0e81b280e08e02a0b5c054a163506c949e6a1b280dc4072818e6911a832121ad51adc866c066f035f81af4bfaa0a941b1b4dfb0a1e56e5051066af0b8e55f081005171c856942b422a58152e31c90bb9056942b4215316cdc19f93a12866c3a0106e2038c01ca068ac446a6fee84e90f3337e50773adfcd0b483e6e6fde0f9643ed22fd9bf6c2c3c6846c0ae68b2d2f20c8486a646a7219b019b606b506bfb7c68294adf401f2cb7d9433487da848323ffc0b6c05b945c3224fcc28c129457f4df500fb48529450d02fd988242cec3ed432190e3007283739055c058783e6d3d3c37ca638d1061436501c11be3c18403d24d1cce37c18654dc0186a16ae19620b4c3e5a684c4542633c04d644d72100111f488fb442b020e840dc10010b8c896f0ee9879483212303c0caa2b7e0a52b7ae450d06fc83b7470d03ba61dba1b760dc76b2105c6455387b05888413506eaa8512073b81d641d6c078203dc01f001f0e0f8e0294a12d813ac375a1bc201f250cd2de260b8c8d3e435021a850cd80cde066f8357c1adc0d7b02e824a4430cc17196a008d3e4f5506a08d758deb9bc107c9856d0c2f8294a17190cd2377148f62286819ae86704336019c40d6a0d7706b3018690c32864046071b978294a1dc90a223766428481eb96ed285a41ef734bc481d269908014dd710cd80cd703530357c617a8cdf035081a941adedc0a0d0a069a3cb530d30a5305a41ac6b4bc8214816e5889c1001090485295b98a11540e60075203ad01d701d8e0ecf076b0201c101c048404870dcd111dc3221025b027586058052953c9230380c348d6e466f035e81db48a1a032029d39ab3c3a7d096a05116ac735985aeb82759b93410010a8805450d46242d46b48899b021309ce8200a24190a5284b61b89a22bc08b004591b8d247b169f485316cdf07504288823f90dbc86c806f58a3043aac14a56dec85310d1cad3e81afc8d7f4360247b00cd80cdb066f034f81a8e06b506a701ac4080085c6517201741154e0c1b055f230bd0a8a0ada1ad221099a2e4287c171c8c865b152db690bb40c3a061f032781d360ffe4294adb341dee85a41b728d84d0f4c14a50a5c21474537011895ebc36b90db08d8e036501b801b7cd16a080289065b66221e810f60450436c21b281b7c0e9e5b6681cc90b48c0726d4614a6120c8c865b5222d3c0b52078c03e883fa9b5cc16900b848e2e438c21c651b1c06ca06cb81b181b7c06d937cb0b8e5b3783bbd0b4804620240a36ed0dbc8dbf46c701b201b2e0e3606ff01c301bb40b1b42c722f3c0bb891c5153f364a6d450a1a6b3d04014294ad9bc0ee80ede03bd0d9c50a6a0a6e066b040090ef88e4e4727a1ca16bf20d8e036401b281bac06f00390037bc0d92071c1ace0d9d86b48882f02a2820b9157c8aa607772d9f86bc687a6171c9f6542688239c09b0850644c3818d82ee41005084a082e5b0b0edf830809ce8294ad78d24dc14a50b8c864248f622198086a0cd7466d219b90ce0b4fa43360336c19bc06710274033a81a7c0d47035a833b81a9c06c006b30d7790a880abb02e82306c0c2c8c0f056f02b680c90b50a42bf216e044d42e3911dc05a41b17217600bb205d102ea010050a52861207fdad85043d2850907b5a118809028dbb46dfa36381b2e06c606ed038fc0bfc04dc55be89b79ac68d8ad346a98b66be8ce4e6bc887ce07433626828e1cad9afa01fa41fb40fd71b092d7d914dc0cd60801239391b1c0dd6037801c806b38079c42608221c4e34d798294c13a07ad410056bec9002472721ca10e548d8e0365036681b5c0dbb03648371c105cb60242e033578200a241908a888a7444d821680922893611fd04e80f5305295a78a14b9abc414a560b898b60802852945c7225dc0f180790079382e9c175c341f436501ca0200434224c5b04e81eaf041a13cf35e10eed04e80ee10c0e4735052948f62c171a7d42af90b8c8aa702e8230386afa857c0c2d09064643214540a2c0a2e039e03adc1e0c07ba03e281f20096c09d60294a2e390f94b5a14507028680a120ee647af21ef90b4804620240a36ed0dbc8dbf46c701b201b2e0dee071b037ac13dc84f842f40c64d135e1e6342f90a0785c721848098004e0460b2d6710bca35841baf0c0e60a304004437a6a9840dc14a543d284e81e8f11ec5a95357483090be4460b41304110e26fe0a52b57e4274014c40a5cd61e1b1c06ca0363358e82d2345a8bd40dae86df310788012c42c72742419190c8515028b053c9a802d5e07adc1b2837941b201bd6a94a08008482423492838940881b91dd350082412303820d290ee424c04419a7205c6820e05e182b0a2a9d25ac171919ae866e4338219b019bc0671035a835dc0d800d6603202d3602e843b19143e323c459f8761991e216903b0cd4d02e3412090b8c86425aa10d4390cd80cf6034d034e80d6a061a430ca306c183c05d04358a359919bc0671067f81b000ce012070324247b011f688fa4657079402432245a6a7ead4b430323c288f635118294a13a07a7417196a54350e4336033d81a7c352e48f6233690ce08cdb0338835381accd42e080088fb42b1220ec9a0417190c848b8f1a8d219b01a7c06b506bb819050c400bbb05df018590ac48c1e0efd91ec866b847b06a2286a04350a337819be0d6e06bdb23a82002158946de15860b8c86a606af8d1702e84171919ae8cda4338219b019b6067106a3835381accd3ca080085c642b1215850a88054569a523c24607819090cdcad5951d923378183492da68b8d0ce0b8c8642469f21a81461c866c066f0357c1afc0d6e030d23038181e7db61a7c86a04350a19b019bc0cdf06af835f81adc0d7b03202d34d0b8c864242f6018a84a0c185a647417420aa80aa720e704004241214a51ffe040902050205808720876043b812281cbe0e67073b039e80e8a0e8e43a481d306862d2ee5fb6c5760a5284b61a5ba19a43a7414a56932349e459b0d2ac1cfc85a602d101d390e628e87450d3057850f8d28c0e62a5e2480121ca10d941bc10e6d052943a7239bd14341f6268f1347442ae0287c68fc34910e6304e90e6d0694434aa19b019b606b50358035fcfa1c27580e9cb48c08010bf6d8bec39390e50872a571b836380d940d9a0743a36ec1b8e0b370fb10adc836e81ce60a52874e450d02cec3ec40e6f430804b0824a292fa63c2d1a268de39fa171cb1f445fd817a42b4c275826da27bc43650287c38de898763e9274f53e30171968be230e030ca15851adc85ee324305c651f302f68c284306c154e2bfa669012065fb6c06e0cd80d7e347331cd0b893426092304824294a357d0d62866c066f01a6819fe12072a05085b136f0482487081865122c86b5422611349283061885878f978294a13a03d3412090d6086b1466d833781a3c0cff068d024591374044c09cd0422105d3198136f05d0460710ee82740e6f8294a14c0240e9a6b0c33067023d90c1e16a5818651adcb42466a91c2e190d04ee13af185766f31eff31db04e80efd07a5683905540b0106120376038f8cf7cd0681eaecfe2171c8c86461d81878193c0c9f03f92d04567ec3ffa1dee8ffe4200210050b8c8c57031f2ae6d573e336742db018881fb485d053ce8cdd1099c3107440da36ed105e0d8e04172386c11be166267a48f4767e5052949038cdf4671a299a0a52b39119eaacfa81fcc8fee03be2b8dc801412090b8c8c57031f2ae7c66ce89164311012480ba08bd619ba2263c0f52cf6a0d9898ea0bb9336c080123b7d0e5086ca673305c645c723ffd9e641719171c8fff07a38ce48676a0fe703bc23f791fecad62062b818f9573e3367431101fa90ba0a79d05eb0cdd1620e85dc44c7836fd0f3c8d9702610376826c41209120c85c6464323ffc672a8c5715ce218f95736ab9f19b3a16d8122c86220249016790ba0855c05eb0cdd1131e339a45a783ced170c911e6733315d0ee10b8e437601c703cde13621fdc077c57edb36c8294a481c66fa0a6647ada12090a5285c6462b818f9573e0916428c8275c0c48b2494e0e22e3c08d0267a0aa8082f103705c658cf013593e7e8400426b2616d8d2c17411334040044ffa17c110ae235e0cfcb345433603038e194275866c2c63e183cb55e09d21e8a573e040044eb8c99913f6885611af05b80afd1002472721ca10e548d8e0365036681b7606c906e38cd24240c315c18be3f9a0b8c86b546b7219b019bc0cd706af8345835ac05d044cb04d6959a8906848327ce4117e12460b8c867e467fa19b019bc06b503589f45864321b950dcc8d8e0364037d81c5c0e4f029e245105c34cb2466148401448322e39190c847016b10b8dc30d8b26d0240232991b7686de46df236380d9006ca036301b940e140e1b071d81c6064bab26e42c502e19122e05984597a32d8196e0636021701771607e882e456301590131c17aa0b8c8c8643b701cc41dce1f62060f018650d6a86b643360336c0cfc069006af81ad00d880d27035c8794c0ba0b2e74365037380df8071803940c97564dc85c445c3232990a4c065c044f853c824121bb00ef8862a15cf818f9122c849204eb02419190cb2d0077522c3c633205c44f5a038b9194c8d8e051d81b80208214f20a528aa702f821891131e0519160184f28294a16d816ec32bf03b703b9c183c077c5807a291c3b842419171c8c8642380b5885c6e04804653236ed0dbc8dbe46c701b200d9406c60370037b80e140e1b06f5837f80e180e57038c0124509241c1717eda14d0183c0619594401ad51adc866c066f019f81af4329402832ca350b14b2643e7504824294a18a45ca08640029201d3848b41005171c850642cca22f993a414a5171c861946b7233780d58327b4314818d85ca085dc45238c9907a7c1005171c8506445f0c9bc0b14059942fb010c00bb8882e43131a65993232568c24b25d86432b8dc4f3a31074653236f916bc9b6e0a52852209fd090645af02e1916ec0491445f8be556dcc2419190c86e2038c01ca00922989a170d040147ff81188638c8b5e062701679163e8cba427d21570108e0ae6153f052942e32315c0a4404fe434a219b00d6a0d77030d22eec31f41ad957fe19620a52b02c646705c64321219010c828bbb0efd2197830b42e39644032211911229d82004a792472721ca117740d8e0365037580e3805dc48dca13003aa4c849909cc794294cc85d199c1002476d21ca15c6e06ca076329dc982bcc8481db4852943348c7e93c942ee863be320359028c81163f68529476d228680a120e9f4757ac7e9342cc7f4294c2c3c3af414a563cc86ca18fa01d7963f886691db531f818fca13a43aa49a1076d414a563ea27361d3f27721db5040145c721b240dd80704038e01771362c8bfa02b4215600bec082e442389b698e30761852fb1b98294a23d914bc11f20a528a1a63910582058381d7908028b8e58e721b280d920704038e0177117f41b1642b421560105c8a9a0ec309d64f79090658d40c8684eb0bf6d82b4156041744d1446cc4da2120c8c86437101c600e50111a42e222d7816bec69a155c0aaf02ee22a6c417414a50a641a3946bf24c98f4641771120c8c86471b21c711b1c06ca071701b880e50111a42e2216c40b60111b092304ca10370642464781d201d9c18614d3592078200210c80868206e0eec8b3a0fd10b0f3331040145c72134809a228820bb90b8e44c30261d7ef4285c3be4c06c62fa858208a821b280d920dbe0240a1201630209064f72014f13670742a120c84a80248a7b9c37041005120cb15d076d01f240ffc079403ed0c5cd62a8c13a0a52b16f17b08b0ed49dc241962d6b1394dd4890698b48c4e448347ce50d9406fc18af053c824121ad50d6c866c066d819f81a0c65d20a381e8a0a5286691833a10010b8cb060189db10687cb22cdc7cf41005120c8c8656b10b8dc4f3a310746dda36f91b1c06ca037001b941c360e5a038c045410922846e05bb06e9c170c84ac45af0c47c653424196270310c09230401464327ce50d940dce038c01ca00e5c115058868bf9514ce311156b109e7408dc0b761883a12b1170c8dbb45af03638194c8e1b188d0226c113c082e4230b11685c7218d00ccc85f40b350b8e42ee22a78fdac306c154e16020a38c4260c3486194607abe682d730958370236381b76c0721e748b371e6d10800803306d1849b0f18200217190c848a7b029f03dbc1f4e0f96455f28c391a7c86a04350a19b019bc0cdf06bf035b81af67082080085c643212c28561ae8a7b029f03dbc1f4e0abe469f21a810d42866c066f0337c1afc0d6e06bd819050c80b0d911872707430d414a509d01e920a52b0bb47c30c34909d03d1a60ac0401448321ef1617c0491437021b891b1c06ca06dd81b24090284804230820b920be08df03d72bf707bf4bf757f2c1a180d38796a120c8c864231012051b768dbe46c701b280dc00e4e0248ac2550b5c0b5e17f2a32990a380cbb079f014a5614a84e80f2d05c653fc292f9171e9e4a120c84620240a36ed1b7c8d8e036501b800922b09542d70c20d7f2caf751476af0a120c852942970142460ec308207cb01d7857c087b1436501b880df804914293014f10a383cda120cb07747afa40e90d9406e2037e012450a4c053c428e0799968427f8848321eb9207486ca037101bf00922852617ee853c982b024190f40851c17f287318248c1d840fd8c18e085004191037040042e32c179097004b938690529582da13a07a7c3dec60a02f6107cdac0093a72773858704541423a98ed48d727f78607abd98200a241960868d8e06dd812050900846e046f812450dc486ca03649034848321b800dca04914200a2e3908dc0b7602402ae291b768d8e038001c281c36072502c502cbd17d4302e42170ab68256243357f3413a03ab42419161e27bc4c76a84750d9406c906df06f8d3dc80dae4d9c115593a706408365036f808c41206161e1150436501b241b740dbe06ff81c080e08048142402c0358014186526aab0d208028906423087ce4105c8491442f81b810acc8d8e02c61e848200a24195ff2aff404172236809229167427b1c6f97fa01005171c882e442faf248200a1038108c1b1602b322add08dc047013ec277d8d814192118ae18fa181e19624fa8321a0a4c31be57688b5e578527cc190d06424324235f94d7c7d6a5aa017720a383cbe3d5a6dd2120c852943212245c09242f7d4667819a00cd2053117c08be091db407c903ff03fe80f28074e03ed019211afc866c06ab8be9c0fc4afbb46df21b280df80b0f15e38af6029e41005120c8b8e4240a120108bc049c045f82c3c3548111a441721b2810be0704038e0bca50ad08566454b18028200a157048c2af9815e38af383548053c55ec012050900845e045f820b911bebd861ffe2f8e42c80b3e8483224dc093c093a5f150b8e42f102f3826e4bd85117e0b5f17b504818240a1b791b7c86c8036501b900e301c17127d0fff1fed0fff02c103fd9578ebcea1474bdce0b0c11521aae9f600d59056a15ff078a07dd23df80fe20ec64ff12d4857640bc2d5ebc2f61445f82d7c09029b0446dda1b791b1c06c8038501b901bfc070c058b1f4e83f423f6d166e1f725e68090657ab2127009028dbe436501bf179ac2419171c8c8643090bced0b0a2f2a029e237d91bee86fc46fda36380d9006ca06cd01bb80e2806f10390836f80e34048145c3224d816f486495e432bce5e6b058215e7014f157b01eff09032f2a0a7908bf05af812051b768dbe46c701b280e2807181488a7f5978f9c0985c7244690d940dff0382015a10acc8bc70aa309bb0d84079c8483236ed0dbc8dbe55ec236380d9006ca02c281bb80e2806f1039081c60522227f5449d82d7c13762ccc0f390fff03fc83a380eca0f1a03e081f481fec8fde459b81f790fd488bf0240a36ed0dbc8dbe46c701b200d9406ee0385039380de2070c039081bf0162c053c451f8bb280fc88b060294a3ffc580c0c865770a2938194c8b670627058e8241224190a528fff07b52142418b607aa44dd84384122c88d61769224ec59981e7a0b1c8c3f031f2276c1aee866c034801a50f01c152816cc2c6e08028fff02c80b5885c6e2e89446f8bab00a78aebb1751020b94f3a1faa5d62845e0240a1b790d9006e406432ba915d140664194d0c8656c88b821194c85b25c5906fc56c7a1b2808bc0dbe09030642432424d74e564ba695b22845e0240a36ed1b7c8d8e036501b500db0b906190c8fff06532b82108bc0481436f236fd0d900d97037201c301cae0dda17450b9003f5416c8d354321909008dbb436f236f91b7e8d8e036401b281b2e06d403850386c0dc80dfe03860395c0db006fc038c037680a788a3f17272af610b042e641735032995c1085b25cb50c864324819944fea859845af858a8643218a40cc80ca64653816c8170c85b602ca0b96508bc69aa5c642e4f07bd83f580fd8052947a7a13a00c202be90c8508bf3e9d0b8e464323ffc0fd488bf1722a1990194c8b675c19040157202b645081c08865ab1040145c723219194cae0845b3824f95b72042030ad0e4e53dc2363811be0dbb090105b2170b0b8b0090086de4f43ae298200a237c0b2cb55a08028b8e46dda1b791b7eabd846c701b201b2e05850363037f80e0a082e45578b6580bb8855102f90acf85c7222fc090286de46dfa1b201b2e070c072b837685b7205dc42f902fac4dbc1005190cad6f0240236ed0dbc8dbe46c701b200d9406c6070d81c501c9c06e406f5837f80e180e57036c020b9194c8ca716f68b7701ffe07f95bbf05c6432123ffc17fe060007f7aaf615b9e858202ae018591adc8cde0356059e87ff8b7690f82abd84587adcf85c723ffc5b6a2dcf03f5222fc16ce2db902ee215640b78166a080285b216e4024f9117e2d6942170450848322e39126c2dbe16b4a15640bb88626065d22f3827d4b6e4189c0b1f465d22bac54fc46fc0c4a2c7e18360aa70afd0fff02ae02abc5ad288bf05b381679127c8d574356219b019bc0d7e06b7019090c90852947ff8b6800f5484e85b3f0b0f3e630fff03d52420d0b04b016155c17720b8c8642461b8187031f42e39237e0acf45e301788f41432190cc8b63208028df6483386fc8200a32195ade048046dda36f91b1c06ca036301c281c3606d8037e01c240e30082e429e219940b30859a42c5210b8155e2d7345af8b86830901141114e84460b110401446f820b90d8c8d8e06dd9c098200a1b180e140e1b04172162811be16661c6c871c471d236380d940d9a06dd81b880d989fa23568171a089c114216dcae6e105c8b86487406c68200a20b9265e11da08028d9606ed020b9134c26de0c84866e519aa3b28294a3ffc117c048146dda1b791b7c8dbf46c701b200d940d97036301bb81bcc0e36072701b900de20deb039081c901cae06fc038c037680a788a3f1681a14b85a44ad2404dd872b43cf413610a0227ba57b085825a43079458cd052942848b44c5a322d1a44dd872b43d04b41d68b426ec395a3cbe0ab210c65a1a89bb0e5687998643216c816be0ca6452702768c71c24f95a1027f8022282c3c79b49a14757c10010b8c84b8025c9bf28200217191ffe2cfc425c012e438683c6a1ffe2c66566303fbc0ff2076503e081f4858102ce4458301f9159dc0446127d0b8e4643216d016cc0ca645270276809f089ee42f40628864323ffc58562cd406532329c57b29345166d22d9c3f543ffc127c887f163501f9108901e7a1ffe0cbb0527092f91ed487aa462d02668d6a42e39190c86120271226fd196e6c1a0a52abd842c10b27509d02c2e47ab01eb015ae07a4165c024f9596c84451e5f09bb16218796849f22e194fea85b606538b2a40c828c3f065d21e59171c89be030418568321235dd1af4866c066f035f81adc0648564f8307830b430380c28b0d258742c954f5fa1814592c093e422287a0961b07a0964223e18590e093e53faab2340f7884481e5f1ead0320a30fc197484fa44df0f2f82d8826ec58863cbe59008ece13fc09ef07df41719190cac7842d903299197624be45c7ac02849f29fd510fe0ca715eca4d1458d42c6d42ba032e9187e86621d7e27f813de0fb787ff830380c34ac440d6d04004200a3ffc1db407c903ff03fe81fec874e03ed0af610b042c3c15d0a2b5c0f44abe51621824f94feaabf3443f8223c194e2b9844172af98181c0425030ca8ec8103686b645470336cc2d42419171c861202d9024ec586c9b06137f052942740f5b961c22d7c7cdc24f9088a1e66120c893b212305c643212357c1afc06c4094c85d096160450c49f416c47a7414a51ffe0fef03fc81d940f8207d2160301719190c8fff1605a35dd1af4866c066f0357c1adc061a430cab035171e0c0e125f21f910f3c8cbb0224032990b6824fa1ffe10b50f5506414320218895cc414a51ffe04e80f55079e4222845484bd04d893c90ae613b9c98b43ee4336c6c3c12090c84abe6030ca1ad50cd8067e06bf01b10122cab9f0c910642437e01c604fea853c45c32329c147e05b615f301865573613c50d6b201f0c85048146dda36380ddc26ee17f6600a0a528509081d293a864321c600e50111b170d21a74e9f2bd5190d04814d2f04f886dda36f9211a8d8e0365019941c9c70b6120c86fc46fda1b281b340dbe038d1f328483224dc093c6c120aa2159a0b742e1a120cabb94365036f8090084a80254814f1365e2e1a120c86fc038c014f112ae2e1a120c912715d221b281b7c1f390240212a00a788df746fda1b201b340e26038d016d45c3432190df807283a9b293b42c28fcf8294a14900b70198a3ea614a60c3286624d1b06b585c7232191ffe0629028889f1856ec85d90603018100ff0ab8007b5aa2fc7fdc241909008dbb46c701b800e140e1b0248a162816ec166256ee2b7b428e0f3f826882618417440e90d9406f20e1e8f3f82d20fd79544214d414dc2aca56e10481559a04808483232191ffe2b5142d4016a40f180fe7550f83fb9517e07b455af218b00fdc8470024029b742cc417190c8485d046afa19b0310686b5030d218650cbc0648460782c387e3c1005171c8fff15a1a25dc09780f1b480121e551c9ea8bf036403bfd1bde281e120caafe1599a40091c9c87284395236380d940d9a06dd81b241b8e04814dd6a7d3957f890682e323ffc1feca8bf07b52ac840ba08d5f433601ad42074861a4365018141bbc06f203cf2130134341005171c8642464323ffc17ac062c031503f790c9084700653812011b7686de46c701b200d8c0dee03850386c1c6c0e4e06f5814190bb88ca64663016610b34858a42180313c08c4699a4fc2417e1ffe2afa07fb216907edca2fc55d8862c1576a40090b4c0b460727a1ca11ece86c80365037bd56743ffd51ec17190c848fff02e82357d0cd806b5030d218650c0a065e03242303c55ae07e443cf26f05098006ca0379022384e3440090b4c0e4f439421b200d940def156706f047974ab3111bc62560a0c84d138110b8e4321232191ffe0bb6061d030f8193c074c03fd23ff9517e07b6555621698168c05a402e001f850fe4a3ce462b01921181e07a147e72223854a484544dad8deb9553218b00fe484700240261b8282424190b8c864242e82357d0cd806b5081d218690c3286ca0302819780dc406f203242303c0f428fce42600a949138c8dea46f5a11201b1c06c80248a1b180dbc6eb60b8c8b8e464323ffc549c8bb6061f032780e9807fa55280a9bc0ba08d5f433601ad40c34860503d0a3ff9517e07b6481d213000a389a260904890642e3217b017bc0619435aa19b00cfc068e07ff2a2fc0c5807b643f9211c009008dbb46c701b801bdc0504451f8149809228f5a4249027390898245a0980051c13df05a613fc07e187ff8a825543e2a46473383c6d0b4c249b0f0d0fff15170a9087fb418403d543ffc517e0f6a551da18b01fbc85a10fd505c64321232191ffe05d046afa19b00d6a0619432f01921194e2a210f3d0642464321698168c293b53fc0a2fc0f628fba462b01921194e0f36428e0a4f8de0c17190c848fff03c603f9d168c07ee47f7231580c58064842e82357d0cd806b5030d2303c1e768fc74de0a2238161c61ce120c8c8647ff8a7ed169e05a803c603f9d170c871843650a7f020741ed2517e3fba0802864254e02104853860eff545f89ef80c908ca714f6012011b7e8d9706ed1a72848321719190ca9d602e829ea11abe8590033601ad40c32860c0d39237591b1c0db707270396808ec8ca64254012a4333424190c600f164237069c91bac8dda46c70365c0dc00dbf0248a1205117e1e26122c8521207b0ca6472723638f44c69c920668a3a34c50b8e47ff8a55c1d1c0ff653f30a2fc1ed4a99b0240236ed1b7c8dbf46c701b281b2e06e006f7038d81c9c06fc06ed0a675534e8bd6501f090645c72a5e0092285260282214190a7884f402691c5087ff8a63c3ef424191ffe08db023803f790c58103a436501b880df8072814bc0491820021005120c848046dda1b791b7c8d8e036401b280d8c06e0071b039380d9c06fc14ad8124552f0a7ef14b62206d08bc6de20b8c86424643217411abe866c035a828e80c32853c432f029393e6c1001080285c645c722f580bd805ee13f781771461c0abe440da2a1c084a18e904172131021243ffc0a4c053c428e079e82e321909517a05d046afa1ac10cd80cdb035a835d80c348619432f0a4e45276a8bf149d21909190ca7f803242329c1e6c851c081d21b280df80728317127f80fc5262d0f63064246432a40409008dbb436f236f91b1c06c8036501b801bcc0dee038a039381cb40deb037e01c6052100c6742c80a43c0c908ca706532a47013b428c11e5d0906548b8293809228b774fa5090646432245c52220ca645271897864321924d36c1909190c864846538303c194ca81a51d928bf1462a9ea14fc00fcf42c2822f88a84a37151faa8bf03080f5b832121921194e0c0f14728a3c50dc086e246c701b281bac071c519f040144832a3b111b608de4fab090643d923cb9117c0585028e06ce0248c24190d9286ca03710a1800f6488be02c2845c8248c12051b7686de46dfa36380d900d970363037981c6c0deb06ed0a31408028b8e54060177123728bfa04dba134810bc1a681e5d09f604ed0a2fc0f44851c026009ee8294a14253cf41005120c8b8e43212321917ac27f81438a31780c600c5a032421f891fcc8ca7144a211b811be288113dc01205194c8dbb436f236f90b740d8e036401b280d8c06e0071b01b380e30082e4248a1771170c84c4054d824ec21241005171c8c864240236ed1b7e8d8e06cb81b181c360e360727037680bb88ca645fd8a03809b884c4105d040144832321908dc08df142d89ee0105c8ca6436321b250b740d8e0365038b80dc4a0820c84a7f8142581f891edca8590240a120108e008db07f3218b80c908ca7143021b2850b6417e190c86e2037e01ca0503e329a0802a839120d040145c7236ed1b7e8d8e06cb81b181c6c0dda02ee22fec09b889b74262101585c7219090c58062a03242329c5014a81754208a05424041005120ca82f141b03d9d11bc08db04172108808bc119638df040153ec2237c0dc4882e436501088e37c2419190c86c64364a36380d940df6071701b880e500ca6540f83d9d0b74046e0d4d8b8684832236c149c0491449b853c85270141113d414f2171c848146dda36fd1b1c0d97071b03768501817720b740aaf0b350bfb04c384dc8200a32190f628fba4238012011b768d8e06f701c001c360e4e0653216e8149c059a4283210c055b41571316c1b280d926f8e190c86fc038c01ca00a789128170d040042e3217b00bdc230e055f220d82b0c12054fb012020b8c867051d9219c40bd869fa11b69ea60b8c864253df018c00c9085d04607862586afc1005120c88df4f5727a9105d066516f508be092306424643218300cbc066608730648832e05b582e329ea10c6485ec0e5586ba82e3235f90d80866c066f01ad40d621b970c330c5f062f27a88587906182c31bbf8294a14804e741005120c8e4e439421ca91b1c06ca06cd036ec0d920dc70240a1201105c846e022f049182e3219090ba0a7a246afa1978e55c17190ba0863149d186b0862d274f848321b190d928d8e0365036ec0dc404814240222fc08dc12460800848247ff812200ea40ec703b2a3b3c1dac0807040701210121c26e103af29e04143e9e02168e1d864e989002476d239390e508d8e0365036ec4ed6848053b909d3d4ede1f620c8105294284840e8757c31680c580eaf42380ec68294a17190c848e9f450d07d880c82864053a709d3d434e85ec02f7031680c541d00432a018650cd806b6435101a980d5c06ba066d833ac1a7606a44e3f269d0c85062c062b24be82e329c400c3286b546b7219b019bc068c034701a980d5c0d5f06bf019f01af405d0539909cd41d3ea73703200eda8294a286876d42c3d399c9b7c294c88403b0c17190c848fff02f702f784e428b0f138989c800c9085b9065381601089408a74c76a7bfc8a049b69389418b076d414a50c848fff02dc818c90afc8a1a02b5219050a9006550220857283150eda84dd26d786c70e3682e3219094de885ec032f017411abe86b14336033780d6a06c0030d219210c0a0c0f075fa1d850b0a05ae02a5017151c5c8e2f46c701b201c1c0708260126e5030d29bb80b8c9ab9519b064282e3219090ca80c1b02e82357d0cd80d77063d8eda82e321ad50cd80d5f357326d61db50c1e4a0d0500452b09fe870da36386ddc44785c3414a514ac0a573d1904e40ead05c6432129a6d4d62a6d0132c21a78294a28680a181f62032129af10ca826bf032423068461c061946b7233780ce80aa70437856186bf219b00d6a7d6e0b8c8642463da17b00bdc062a118701865157c86b54b3d86b682e3217411abe86b14336033781a7c06b506bb81b000c32a560032129a890ca87a060c848c7b432f01921181e7dae497c8c874c0f05c6430d21ad51adc866c066f0357c0ce80d1602e8214a54cca8a1a0286021bc154e61420cb00cbb0c9106ca06ef01bc81376138220a01d520b8c86424e1589994497c8c870e7e0981d268a1f620320219050cbc0c5705dd818880c328eaf49b421ad91ade8cdb066f834bc0d0c069c0f23014a51ffe095e3bf90b5e197505c6432122e3c3c9821a74643874010cd80676034701a980d5c26494607819500c8286bc46bd235ed19b60cde066f834ec1adc06a1030ca152417b42afa0b8c8fff030d21ad91adc8cdb066f0343c0ce80d7a0320219050bdc05ec031602f780c42185042dc816011134a63244bf84d58294a21bd26021e07452b93618483214a50b8c8c8652f1214540a2c0a2e0517839d81e0c07ba03e201f140f9007ca429e219a41bec8df7437e236380d9006ca06f7038d80de206ec130309839171e97ee0c84a4be46438981d4c1021e946f921990b8d219f0b8d052945c7228680a1225e8077323d790bb8989542690237850342e3917ac05dc52f40869d4be08605060783de90f30888e09c505c6430d235b919bc0d7a0320217b843d261420a528a1a028483b991ebc9846312b04004241214a50b8ca555421d021d810ee043c073d01d200e92074c0403010180e9c866912d522e3c4b72061a435aa1ad91adc866c066d833781a7606a40350035e84b828a564b5b05c643212869d0c808641432a817b80ae24b420c84a5ac52da0869d0ca886620a528a56050d0143010de8ce7433604d64737c8f6c47cc8c5a0a5285c652c68965c0ba08d5f4358219b019b606b50344834780c32a549452b014240a18099f04e38e6f8294a8d9826d0934542a201d0914340740458707b10398c14a54afa061a435aa35b90cd80cde0353019d01af425570321292f90c80865e065f0aff8302814a50b8ca56042ef030380c0c0bbb03a021cd9161c088e022a236b91b5e8d8e0364038380e101f620dff82b580c828e8742bc228680b62073145a311ae8294a17190ba08d5f43360339c0d6a061952a4a28680a1821be0802852945c72926d0a80054205db81f540fac07d907db219a52a3c7400f4048f6d1f7c10010a5286424fb10949518360aa7118708ec80c328561455f21ad50d6ca43c1232220d80cd80cdb040da1a880d4c06b406bf0361c109e056a5151817c143d2856c0324218e814b419620a5285c6525aa93f44a22061a435aa35b90cd80cde06af81a800ba08abe50f4a15100a120f9a43d822c38d2c414a50c84a505460f092f90a1207b04d2c22c381f349f5a0607864891870186548c88abe435aa2b680cd806a20ad5040042e322aec0aa80aa607cfa934047640619440da47b00d6a86b6420c010640834077443360336c168c067e06af81b101a0c06a406ad8359c0ba0a4da460703e6922a80b0e03e72440ccedc14a50bc2a1e94efd218e80c400a5e052b029684236198a08008529460f015f0497a081b420c092f90a1207b05067069610c348b0e035b23e6919b606a40ae1215042b50642466ba19b94784866c066f08f4c0d80192249508c1e12570171930a0856151b320d0855308df10a52a0ce51ed814250ad410010b8ca30e11d9018650ac48561435aa15500cd8081b46af815182e8414a50b8c86425230a2ff817fe0600030083c7c1fee05c805cb819100c8c0ffa4617a19a40d6a86b646b7219b019b60cde066b81ae80d4806b90350035e813b6247502b0a14a5154c0624063da19050a12319e080091ec03bca91911576042805530206d1fbe841805a3015c01e7c87e5428e02238161c46a608008abe441b201d8294a17190c84a3b007eda19a4479ca3fe521fa35f90d80866c066f01ad40d700d77035881865488a05d050a8217780c0c0bbb0284831ed0cbc1bff418705c6432122e3c487c05ec10510c7b921e24318294a28590f4c1001154e0c1b118701865157c86b5441b019b0403a86a2219505c6432129058461c23b2030ca6b580d6a8d6e4336033780d10068c03470357c1af405d042ef0181817760abe4324231ed13740c57065f843d07a7c10010a5285c652030174148080d5f4dca019b023d81ad6069f087a5157c8a16041b1f85832121818f40c17190ba08d5f433601ae01aee8fc60b8ca36611ed88fbc0ba08d5f4336034f80d6a06b806bb815850c32a34f455323d382e32190947cc230e030ca15850d6c8d6e42f7231482e32190917b405ec060d015850c9086a1432a0337c1af631ee1afc86c04336033781a7c06b5035887dc030cc14a50c848c870e802142506748f0846f8852948f601dd91fae0fda03c4887a50a120f664828079c866ba19b90cd80cde035a86adc30d41b001acc7d0a1a7c86a05187219b019bc0d5f06bf035b8fa14335d468019ba0b8ca30711b708df00f2a0ffb07ff08e6447441a39030d261410d6a8aa7236d05c646bf21b010cd80cde069f01ac40ac28aa70ba1040051c5a68e51afc86c04336033781a7c066e02b1215850a88054611c08fcf82002186930a09368435aa15100a8c066c07e7a335c161c081b421281554267c3f9a0800852942e3219a40c34985049b421ad50cd80cd706af82a9c0ba08546345b052942e3219090c0a232e11a4219a446c085c643030177817760562505fa30e82e82357d0d62866c066f034f80d6a06b806bb81b000ac2861951a7a321c3a008509055320ce8294a19090c909e80432f028580c4831ee0b8c8ffb119988cf00ba0a33906afa1ac50cd80cde035a81b01184430383cc823301f9f05c64321217410d628cde03601e81860783f3d22a40b0e02d7227182e321909462c8c27060d017b017b40561469f21a850cd80cdf06bf035ec0c9086540607831ec0f448fcf47fd82c380b5c088e44e3230e05538561866d833780d720d7a063da7975051434f90d40866c066f035f81adc1a390c33040042e32851c43d2079507fd83ff845b69a3946bf235fd0d80866c066d833781a7c0d47035a835380cdc06b108f601df10b482210458703f3d45c805d0460d82a9c185e8abe456d020d900bc1001181c05440617a2af90af8042802b82106040dc10010904852942e3219091ffe2268114c818690d6a86b646b7235bd0cd80cdb066f0337c19ae069003530357c0d680d7e069381a901ab60d67035c81a800d3811ec032421df10b482210458703f3d183c22a302e821510157c8428040da10600832041a02b92178516b6a16a06232125009e48a66429104ec820021909154e0abe441b0206d084c084f02c0232f82f8410010c0a2285460d818650d6a8d6e43360337819ae06a008f601df10b482210458703f3d154e0abe441b202382e32190944f40fcf4fad030380c9085d046afa19b00d6a6fd6161c05ae1135219b00d6a06195138a799026ba3d6e08a88dae46d7a36380d900e0e03841b39866b847b0f95c17190c848c871121889850c0c1a7d43d7040042e3219090c3486b5435b235b90cd80cdb066f0335c1abe06a406b381a8023d805d043be2169044208b0e07e7a1510157c8428040da106008340572432a85e18200212090a5285c645c78306c0c3286b5435b235b91ade866c066d8337819be0cd7033f01a300d1c0690034c01a980d5c06b4035d019e01a1e0d27035c8361c0d40069c08f606b5843d60aa7055f220d81036884e02130213c0b0085f05104a14a8146c051a048b26a6816de18ca20b498ed4365022fc0d920dbe0ef41f128200214a51ffe1f2b458703f3d154e0abe441b0206d12fc201d42130213c0ad8058042f821961188ea1f24318086b50a4216e6090485294276086c809e48a66449308ba860788124f95c10010a5285c64321219a4434c8b8f09550869d190e1cff0e80219b00d18068e034c01a980d5c21c645ed017b00c8086bc46bd235ed19b60cde066f834ec1adc06a1030d22af9181e08360a93040042e3218651adc8d6f466f0337c0d400d7a034e019010bdc062c05ef03168157c8836040da1098435a848244dd013940a4a84a60b0104824294a3ffc14cc8580425105b989469ec082e32190942a0215a4643873f0433805d04f40072ac6afc1719268a219745dd87d88320c10010c84861a494001ad50d6c8d6e46b7a6b580cd80cdb066f0337c0cec0688034601a380d4406a606af834bc0d480d5b0350035e80d381e90055f219010850065e065f0315c1036899f020c0859d42d4057202b502bfd3c320482444d2241c51bc12091ffe049916b704824294a3ffc14cc89ba087a0857015fe856a42b9212505adc12090942226a0b8c86424324274010cd80d5f0efd017410c8291b3210d05c646bf21b010cd80cde035a835dc0d6212400c350529452f0297c14ac0a5a102288231142c05090286010010b8ca114030d21ad50d6c8d6e43360336c19bc067e06af81b101a0c06a406ad8359c0d402044420c020d80832041a055f22a9c0ba085e14310018e83bf4a11b060f0662882d245cc240412091ffe05b8048b212690b588af70ae1040042e32190941fe883602ef07f891a7c8d3f4350219b019b60cde06af835f81a760d6e02e8215250c328c0f3ed90642506d23038181e20e65076018650d6a86b646b7219b019b60cde06bf01ae41af406484312018a863dc17190c848bda060d02af934dc19220b8c86424fad017410c908d5f433601ad40d700d77030ca189105bc171941689f62060d83078419c9bff455301818157c85d048da8d3e82e321909418605d0435821ac519b60cde06bb01b0018ce82da0b8c860605dd84e9c63dc19091a7c86a143360337c1afc0d7b03242197863dc47fc63dc26e89b0c10010c3286b546b7219b019bc0688034601a880d4c0d5f06bf01a801af4056a102222af9080482860ca818920b8c8642455381741133e060605dd8192118f689ba065f073a815fe87704225016901e9c8b0e02d70171533b8229e080085c6502421060106c041a1031818650d6a86b646b7219b019b60cde06af81ae81afc06c403520359c0d7206a0055f22a9c154c05d05028814a50c8485e14f91a2c381f9e90ee42b922bdc0caa0c4643242283c18cc198a18360c1e102a018690d6c8d6e466d833780d4806a0055f27c8d0af80b0e02b80fcf82e3281400ba08c0e409506424358a33780d800648460787c8d161c3f3e40888d3e4fb006a0901c91ec820027f880f2a0ffb07ff01df10b482030055f210a010368cd74337219c10cd80cde033881ad40d800d663e870400455d87fb0402aa02302a4a3f3d1a748b0e02d704cf10cd8042523790642460782b68403a8c1b060f1f718200218650d6a866c066b81a981036842615fd040042e3218690d6a86b643360336c19ae067e03530357c0d6806ba06bf034181a7606b906c38206d0ba0854942130213c183605f04241214a50c848afe42c022b6c0ad80cbe032421961188e8a0f04ef818c909340b6f122d040042e322e3c0a881b9407e7a206d161c05ae0212933c8200214a5142c0509028607e150cd80cd7035101a981a9e06a906af81ad00d740d7e040da162408500426042782af93f720619435b2336c1a760d870fe221510cb0417190c8485d042a4a17c10c74062a03242303c0cb0856c15fd1fb70d67077082d20306cfd441005171c848146dda1b791b1c06c80363038d80d9c082e42ee22638212424190b8c864247ff817410a8805de05df018690d6c8d6e466d833781ab60d8706bd031ed0cbc06484633a196120f88b5605ad216d809240b86471721c611b1c06ca037001bb009229a723e73040042e32190919ce0d3a035a81ae01aee086f430d2186508500abe42ef01525181e0624063da19780bd81f5a0c9105c642b1269e02b0c1741183419220b8c856242b0a152517b411b61a750529450d014243b8c35dd1af4866c066f0357c1afc0d6e3e870c1b0c3305c646bf21b010cd80cde035a81ac48ac4142432042e39190c8c3a030f058e8200a2e390b1c8b1b45e7828e8127c842105738a9f82e82306830cc18650b8c8642460f1b8984cb05d086a781aa4f26c446916bc329a09a41772080286c906df01201090288da20fb1ee50c91106809030906449b024ec090285c5488f0dbe8f91a14443be41114117e0b5f260d0c864324816c8cd643fec1ffc1f0607db07c452004877c47eda39390e5085a406c701b2831da8dae06dd81b2437c612020ef887a247eda169020c298ed436507bfc0d920dbe0f721ef18200a2e3912ee0789476f216908874253c248c2419126c79aa114e84544d82811148024100517dc04dc4f6b826dd098208a7442d882e84832418531da9b3803650124535d40dbe0370212011b1c0dae37c70c0f0c3509064c76a1201126e1be3464321b6522808d97032e11aa828e0edf836301b8080241005171c8dae436c236380d9406c6071b01bb0136e84dc4261013040bb889a6105d04dc49920454859d82cdc777411880b4863b60c5877ea236c1ad63d0018660a5285c64321230dc0c3807fe463fa19a49a0c481c47bc1b280dd869ca1c9c872a46c7036681b5c0e2e06e3905782e3235dd1af4866c066f0357c1adc061a430ca3038d5cc2d1c7edc1fb1168e1f821dd48b470eed0f9b45a38f9682e327a5c0c828640431111b28f4705c68f458fba862b8233818fc88f744ef04fe82e3277610bf20bef0ba11e071d3f1dec05a387e886eb1a72860b857883640e5782a5016b82bb438b82e2c48e43cb428f8ee143078324417190c849e750324235f90d80866c066f035dc0d621b970c8105c64321230680cbc05d04f2d8640826105dc867381ad4245610e223d860ea09381bbe08a90401426e226dd08404056181c454a171c861202ee217f91c6c8d8e0e3d0529450b064088d88d5f8241219091ffe0a2702430243c12bc6b1209048642428a04ec8241214a509404a5a0b122c9e0b8c8cfb4908a19c40bd806be0c8105c64321231580cbc0cbe076321d593c38898f0f1da19b0f0bc10050b8c8b8e434401a780d4406a606af8267d0ba0886e05dd015580ebc9dec03b0a2c3c20c29dea036501b400e08071c02ee22ab83098082e4473810c50894185d0b011e18433601a30137473aa0b8c86b5035c05c44617417190c848cf6433e233ed0cd80cde03388357c1adc06be0efa0640838c85c482002120908ac08ae11ef09d709fd0cf6467da19b00ce21dfa435f1dbc851b8a668d36064882e3219091abe0d7e3bb310e80dc11de40801065e0315048fc617417190c848654031006e5c61742cfc0b441f7235c28b76279b06d948a02365c16bc46aa116c049a420c08fb82e32190919fe8681466f019c40d6206c208e385d082e3219050c808622031505d082002171912dc04b8025c812e81ccc0751078381e380808080f05cb075e109240a1f0edb1dc182d90cba8294a276c387c1db90edd8efb862b86408deb0481cae0c76dc39d43bee0cd8570a0904852943212329c14741da84295019580c828d774336019f8122c9bbc1df704824294a70fc3b160efe4ec80765d0cd8067e0903824593b340a6645230efb869ba33781af4765a1aee0641477d230fc098004fa446307888643237a92c048d8e05271a638ebe219b01aee1d004320a6dd00b040efa461f81e290980078845af82cfc118c5eaa0904867e034a06af048b414a5387c0a1f0241214a50c848efb4c1d273a43a869cf74eb2214a8146c0cae032b04bb40c8289164ded0d778294a160822a086ca036481bb01bce06f60ea8235dd1af4866c066f019f81a6e1207053323be9147e051c39170641461f8752c3c443299149e14f208028efa428e0130009f484d844f7a231c80b46f5839d49207033601ad40d700d770320a1901187e1cf742c1074d439ea18920a528642428c014a83a48064846bfa1b0119b60cde068f040a908941c694453a1610235c3c3a120c8cbb0de1a307c18ae0c56068fa30b91dfc878a466f018143a22053c42930124525fe0f0e42c21c698483237d91bf68d8e06cd01b800e345eba22aa37da0c84867e4340a19b00ce206b506bb81b0824ee18663870190a0c848cae032b13428321232fc0cc0064048d98619877da6ea0e77c701039d495c14336022dc1a4c13ca39720610029e21865147e73823976190a38dc1caa477da70f0240e0b0e078726ea039be3bea24601392090489064294a72e40a788a3f0e6301245127e0526048b23bf939988a360607829990c34869c466f8d6f8e09070710f14866c02d101ad4ddd41b810dc48dc646c701b281b2e0dd6037801c701bbe09bb395b068e06bf1bcf86fb237dd0df88d8e036401b280ddc0e36037881bb013760efa4e208b8e86bf24d5430cc6ea039168efa4200a241909801c9a46c7036b81bac08a74d82813610954085b0d75082e848322e390dc00de6071b012450a4c1b2a44ed01b280dd806f608dc8137138e227be0802890645c7214f12c040df6437e237e91b1c06ca06cb81b180dc00e36037601b64092288a7422a2226c105c8420041f846e409b884fa45e305dc85e309ef8e290b8e848321608389e04914e330efa833a0345809aa10e238668c864447011511b5c8daf436ca36380d900d970377039380de20dfa04dd814700a7884e245278182865341bb00e38613e309a1372171c86e04371237191b1c06ca06cb837580de0071c06ef826ec1df4851c02601b2d862b06488294a13a077dc1300270419090cfc9bd6433601ad41aee061a432a06418d3d9c3185830f0e835a861a8294a3bed09d06fca0e50189a2235049e0a7906424345234591a2e866c066f0337c1afc0d6e06bd818650c3486414320219788ffc19090d280d7e04fda315c32442419190c849e051f066385c3414a50c848c5b0dba235dd0cd8069406bf06af44fdc22f8240c10050d920dbe0dba882e831086f7937e819060d2891b136e90642455302af91a7c86a04336033781afc0d6e03242307830cc1af119b6349e1df69bb942c106f6520048e4e4394236380d940dae06dd81b2437b004804240a1005114e8454442d020fc417414a5142c0621028d09e683361bbc8de721698160e1e160c848cfe4340a336c0ce20d1e036106f0c32446f31117c63b6120c9150436501b241b7c103a0dd68124537506bea0a528c1f21b5051c0260102584470454836ca61282e2c1a38089840aa24561e160a528610030ca1ad50cd8068e09b0a14801dfc90501df505a402e01b7e8200a1201090288da20690957374f051c1df509064643212a0149e048046dda36f91b1c06ca072701c60194c8b5e170d04c0028e043d4d95417b02e8443a82e8425f84f3c171919ae86704336019c41a7c06b506b302af90c3485de0ba1064848431ab98200a2e390d9206ec038e020b909b889b744d318eb866b014d414dc0539053b019a8db8c1094417435dd238835ea08c023fa0a528509062d86408200a2419190c8fda0dab26d8c194c8e4e46c7036b81b7608a7422a2253cd76c2e39190c8c06030206d6879fc11100af092ee08a906c81b5f1b054443836bd218e138a1fae040145c723219194c9602072721ca11b1c06ca06d70391c0d9208a7444d81f38105c8976025e02e9c0c5027be080288a746d7236380d8c06e504172236825642b582bc4241922a086ca06df01201095204a802e2214f10e348d9a1bf711b9026e26c6027042419190c8dde037901bf00e30072804dd813810a788957052782e1d196e329a18b62c9e171c85694d8b017882ee412a42e242e390acc8be60ad30d7b0c830906436321b251b1c06ca06dd838b80dc404814d4d85c584dfa1389179c305a110e1152090291732235040142d301205090085c44423011d90b2a159a190c86e04370a36380d900df6071701be80a7885c4433285288269063444dbc20fc47f41bc50d90375e120c86c64364a36380d940dae037101151088a1246120c8c864364a4f350d9405ba037101ca02234989a0923199c08010400421b1aaa8320235dd0cd80690034a0275c4fdc1a300d1c432609048529432126af009c88916460f828d8324412090a528642451301f250cd2299a16ac15ca0a4419220a5288ce029089fa860d85d0866f01b00d1cc171917ae267a19ae866e4338219b019bc0671035a81b001acc1a3922b1086710370400440da10e119ae866c19cf0906436321b251b1c06ca06dd81b8822348481424e0491834801a5013ae27ea155c15a2080086b043592359919b60cdf033881a540d24067035171a880801081b44eb811a04fd4335c30d4206e09ac840042e321324218a05d04c2d881b8338835982e84174120e247b209d23bea345e23ea09d23cda0bbc0bda0ba105c642fd017e02e8418407a341005171c897604bb84d889470d3e82d91a69886586c089aa867e8443093e85bd0b868262882e8cd1911a84172263827d41b283944393865343b79117c04814d2e2430c36f4275829e41005171c8976025e09ee8200a2e391ffe0a7a02a0015040a840e7a03ae03c1c0f7007ba07d321f540fac07d803ec81040104c0ba602eb0663434581dd2120c8c864248a255816ee04514653216c0224c14a50c848ccf216d066c0d890529427407a58248a1b850d9006d5089d0cdf19f506110ccd0554103709064294a3ed90cd20a1a04eb067e919ac05350537019a82004960207272393d0e548d8e0364036681b5c06da07030391c0daa0def03930371c114e99fd0cff81245129e07a54274066881f2e99a542d102d1c159c8c6e0314011900a0c89af09f50906448b844e85f702fd8159c3e5e0a5287a54274067b917dc0bf607cba2b390e0c8d9a06ed992382ff09b783d2a66881f2e99a545a38168833c219c1437021b851b1c06c806d719ba84832245c0a4c19d9428e079a8c2506d9822a24bb857742419190c853c4b01037dd1bf48dfb43640365c1b340db6071301b640e3404640453a115112ac0b8743cd22238098005b5465b04fa848321245147419b946c7036b831dc11520daa669a190c86d4038a039383352053c4527032990b6419a6436ca365c0e320b7a170f04c0137f044615dd0dfa46cb81b64089c229e20c2856643650704859d8663d086a086608f624aa8ab2410d0086415644955081b86fb237e91bf68d8e06cb836680dc006d9038d10578c1d07a582dd0ca684eb19898240a1201117c6262120c86120c7e8647d10fe1973446d812450dc08d8e06eb038180e3c19770cb298ed858382a9832c818660c24047e02b31924824d09168294a65c10cd23eda32da18ed42d207ce83090116832be8d8e06dd837580e3c048042d31924835aa19b00d4406a602b50afe848321b800dca0dee0727012452004093f02930653912ac186c42d303e5d1f6c8b0705fb194586432229d095886d945bb8365c194c8dfa051d853c8241224190a52844a04ab01e9509d010e10308048ad122c86b5435b219b019b6068e06830649d0d9406fc038c014f1170e851804f502d5809348a06452b8263c4e7418480dd80e3e02ff0137109801e6a19bc0d7a0c81090646432184808a88dae46d7a1b610db28d8e036401b281b2e06e0072701c201c4c072106df037e80e32049148010149811b6053c447f214701476046206532305c16ee0aef02da8b878643222f8147418ee022a236b91b5e86d946c701b201b2e0e4e0372037e820046276088a1e6a0902917320c309870bb90d9a1c750401448321b180dc0082e4443049184f7213e1130e18a2120c8b8e4248a1b810dc28d8e0364036ec1bac0def047f21361136e89eb080a217c8282c2e39114e8dae436c236380d940d9f038001bb0086289b745f3055a8200a24191b5c86d846c701b280d8c06e006df020b9110c083f3133053c45270ca68200a2419190c845446d7236bd0db086d946c701b200d940d97036301b801c9c06e406df037e8105c90020230023f911b60491451d014f1127c8a4e02d90ca6847f2236c248c28e829e44d5430d41005171c86120364836f80dd806f6071f020b9130c0460026e246e409b088fe42ff21408178c13e6120c8c8645a7816a00fa207b442e122878223c40ea0802890644578116011fe89d606df21b280db011520b4c05a40fb90511221d0dbb46c70dee884684808c3104008200217190c84868e06af81741216a0602098f84e682e32190917fe0600185d05814583056a84bd89ae83520356c16b615ca19bc345a23721772080088fa447da4ca4c2242d7c248c456c30d4137123720bfb0bb90b47054d056686cb8719829302398256416c48d741344130e1362264a206e08028e4e4394236380d940dae036481151088820ba080084824294a17190c84979f44ad0295c095c095b0bd386005102c0876043b81d20100c0406090a0607130448b8f05dd818189e3c190926b2866c06bb819050ca84d7e0b8c980409aca19b019de0d0e034501ad41aee12950617219010c8285d049aea18840d6088bb04bf8336c08f889ae034483478970c1719171e4d8217f417720b8c9207433f233f919fe86804340a19b019b60cde066f819c419ec068a069f01ad41aee067a0344834780d620d1b0361019010c828c3f0bf2a172092641001120c85c64321232191ffe13d145ff819500c908cbb03150420d18ae0c5602e8216081ebe8f9e453d814f81cf60eba03dc81f400fa487d407d7810200ac0046c07cb211f10b44045a04dd04d85133e8b0604d721f3112f40a1b0bd6032991c9c872a46c7036681bd40e2e06e3813e914dc0a3a02e222dd8248c16c01476111a488b84fa86c70e4e820021719097004b907330481d0c2010ec19fd040042e325e610808080f05cb02e68b55417190c8497590bbc85e102ea48600030101720172e0c2e4b8821ad51adc866c066f019f011f488fb445b16e282002120910ec087703a402018080c140e0b552183823684b0a080084824294a17190c848fff05ff85d4910ec0877074722018080c140e0b552183825848d7746bd219b019bc0d7e09aca35b8148e0619432421608181e04b604eb04ad43a0410010b8c8a7b0202810200b9405cc2b590400490a023e911f6973b445b050382e20860e09550206d10ac04290b9fa5cf80c848d770320a1950a1f44a550cd8068e098084e58294a5ca12e6817360b729301898604c4c4dd419092e548cae04dd21a310cd80d2e06bb828dd09e219062b7013022e4317054b8d056e02e42866c0b7121818b87c14a50c84869a06bb829990c828a4723ff05c64321232b82e1e866c035c035dc0c8284f105dd86248b6715648241217190c84867e06bf05b89122c864845c782518928c1001090485c64b76a4bb4122c846604a302338119e12350b79a19b019ae16e2440da2e3c10764f120c848d77094a819010c828656274f05294321256e0263c06484b6d218802dc4866c034d04a549c8412090a52867e03470357c122c90b5052312848294a19051aee86bc46bd219b019b60cde033f0361c1a6e12c814cd040042e321909101e04080b5da2ffc0c000646061721ad51adc866c066f01ae80cf80d7a047d24ca4320410010b8c85d0490a0357d0d6088fa43360336c10ac04690234010a41aee0d1e06bb040a0994410010b8c9652453d85a702ac884b8025c81cd00f02078e078f057b52bea5a5e0800848242e321909081456960800852942e3219091ffe1564425c012e41d4c0f17078d21e380f2415ed4afd228fc148e0520077f259d52cfc0641432a01921251c50fa0c848d77435e219b019b60d7e069d81921181e15262cde061a46b7233780cf80d7a2c6906424b3084d5011f68641467b233dd0cd80cdb06bf034ec0c9086550b048548824121168125c0a1b0b2da30fcb03c19090c828d77435e219b019b60d7e06c381960324410010904852942e323ffc2b5884b8025c839980e680ea603c083c1c1e2e0f1a43c703c780f2415ed4483857d42bf48a3f0523814801dfc962f4336033d81aee08fb4320a1168187e0a1f2c0f04824321219e41afc06484b07019050d7886be49aa2336c0ce2045a04970361c19f60788432c223e9181e046c4787216400b5c16130a0f81e150b0a58420b04161009b2878585a3815289c441909187e0654050d85820a8dc1610967411681df4851c02748130009f48dea46f5a36380d9006e00727037dc21204b7a0a528a66434d219b00d1c4d86090485294321214a8092c0a36047da571867b412090a5295de0320a35dd0d7c866c0338819f80d1c0cfb048b223e9148c0946138f04824294a19092b9a08fb467b219f10cd80cde033f01a381afc0d37048b2291809c892e314cd05294321256c02b82852a0278857090cd8068e06bf04760272434b851bc14a50c8495b803242291c183e0a664272248bc34d412090a528d7e4361219b00ce2069a034095028321219580c42150a117704004241217190c8494280ac9a205810ec087703a4012140ba0921409288357d0d6288fb43360337819de0d770360019050c908621117704004241214a50b8c86424ab2214f81cf6078403dc83e9c0fa8155a42b02507d0b080d3e469fa1a810d4287cc43360336c19bc0cdf033f034bc0d720d37067d035ec11f686414ab8048a848b412090a528642445b812580c488a664643819500a400f5f44eb12dd8200217190c84881b466ba47a50cd80bff030001ad4617410010904852942e3219091ffe0a7a053f039ec1d7407b903e801f491f4e07d407d783e59291294be461f854652a46143e433601a200d18068e06bf01921148e0c1f0a9482999092c051909aa023ed13740640467ba33e909c88c57066d8337c133e8d0f068b825fc4d7434d91a6e8cdb066f01ae40cf850f20c84865407cda2d1c2a36845a0a1502c183e6423ed27a619f2090485294321254010cac06210a85022ec11f68cf6433e219b019bc067e069b95028241214a519de867843360336c0cfc0d36048b22918533412090c8494f30324235f90d84866c0338833d81aee0681047d25198320414a5148e0c1f0a6b84d5011f68640467b233dd0cf88cfa462b819b019b60cde066f81a200d18068e0697834dc1a2e0a6644dd01391133e89ae42780a378294a53490cd80d2e034d14508241219f80d18068e048b212090a5294c50533234dd19bc067c090d08fa8241213c4137404e644a3023e924b233de090485294321219051aee86bc46bd21af926a8866c066d833780ce2045a033c819f80d18068e06bf019e01b0e0d37067d823e92938091645230251814cc949e03242307c863414a50a3422ee0904852943212241c092c092e07cda2999168e0a4702900192108d8865842c80303c0f98854a02d713888321251dc0c828d7746bd219b019bc0d7e06b7018692106060503242303c0f988f9b42a5012d897ac12090c848c3f0a1d0513c28c6866c067b01ad41aee08fa4841819010c9086c2433881a04122c88ce046793a78241214a50c84867e06bf024590c908a460841a1ad91adc8d6f466d8337819be0d2f033e01a7011f692cf14cd04824294a1909287c866c06bf01921148e108346b7235bd19bc0cdf033e01a7011f6849614cd0cf6035c023ed116e18920c848655032a03e6d0c348b47035b235b919b60cde0352019f015be08fb43e6211680a9405ae26f70fff02c10503c283e14224a1007d282002439440dc2c3c7cb417190c84856249b4234f90d4086a145ff819b019bc0cdf06bf035b81af6108308ff864189b2936d82e322e3c0b9005c902e502e58269c11fe08f4823e911f693ea420021209080c0469023404f41092c13f00320a35dd0d788d7a43360336c19bc0d7e06c3834dc8fac17190c400bbb09bb84c78274e190208008482440da21d810ee0485092884f750c44123e445da35f90cd833be0c84864146bba35e90cd80cde06bf035b80c90860627a30cde06b70184061741001080c046626d506c64364a36380d940e2e039410878320a494494844a38324412090a5285c649d104e390c400bbf08ff049d526ee08fb4320222d826d48a4604a302338119e13a7460f830b90d6a8d6e4336033780d10068e068b026b8927419090c908c6746bfa336c6bb414a50b8c8bbb0303019050d788d7a435f2336c19bc06710697834dc19f608fb445b01170146e0a664523136a82002190526e286be441d019c49b344e082120111a4365038581c344df20dc086e246c701b281c2e0e16058b0b1b858fa4cb51c2e907421210d7746bd219b019bc0d7e06b7124c8320a17850d788cdb1acf0fff073f22c3c74741209244c245a0ac4915a0c350cfb11f70b070915a45682b142318248c18402724184092544d742584492a0c848c1f085aa43a832441a381abe10b509cd05260959066c0d6b0d77435f219b00ce2067e067d9346820021209102e04560457012241d9c076a2535120711f705c645df017780c8291b30c350d3a0a930986084905ae059f81005223486ca0364820b90888045446d721b651b1c0d97072701c6488c4363d0d901b7222348b1f43650e1a84f58505823413278633864082348c6783360cf6822e0624888206d88200220ec083c04f20c49042a09c9052945238307c185c86b546b7a19b019be067e034e0481c533419090d188d1b43360337c0d6a06c123b30642432b0190513748d774336068c822a224f91b5e86c80dc9066c034609ba856b0576864321b811b8e8d8e06cd039580e5410020653216c065d41e651f3684ea0447016b808a8857948948daf8321219f90d02866c033881ad41aee06c2061721905183e06560c9109c7427e099f836506c98801053c822d019090a1c12d6466d835fc25aa19220d6c48ae19fc0d87096421e65187e4b2e0a922afa09e228de19d60d060221049a8447014700980445a090485294523014a8122c892e0cb105c64321219010c828bde0315013950d1c8d1e43360336c252a8d7f23ff0d7a466f035b8185c8605039b2223808a8851c0260043206d7c190919ae866e4336033781aee12954360120282e321909186e076a0320a47b11aee866c19af121408f9064843150662891b07ac84a38a6682e321ad41aee0c2e42f606408324235dd0cd835fa0c8486b546b7219b019bc0d7e06bd019210c541902128c139a103688cf045b091683212335d0cdc866c066f01ad41aee06c00617219010cbc19220c8492654336019f81afc12070324223e90cf88cfb466f019c41adc06be0617219783204190919ec06b506bb823e9185c86404903a19780d028648433886c2866d834bc51bc36b91b5e8d8e036401bb80de2443e0a528a47060f924a88132315c4cfc171923b6190a0b8c84e64347234790cd80cdb035a835dc0d600c2e4320a2eec2e8417190c848bbb0310048d4324422381b5c1152088c1246245c19060a528a47060f830b909cc86b54336068e86bd233781adc061024250a460533213c40cac28de0b8c8642433f233fd0d02866c066f019c40d6a0d77035881b088eec251886341001116c081b42a48215c2b0447f90c1c4846160e18660c848cf6433e233ed0cd80cde0338835f81adc06be240704824294a12b812b6245a185c86404320a18a80ca819220b8c8cf648db2171919f691d7433882eec0d7c190609048529432121258125c0a664523819210c40450608008866021a881b82e32190919ae866e4338219b019bc0671035a835dc0d800d660320a17411776062006172307c324417190c848cf6433e233ed0cd80cde03388357c1afc0d6e035f01741185c8641460f8188032443378358c26188dcc19b019bc0d5f06bf035b886742e390bcc0bcf19750cd710370609026304e185c72137117ce13620ba0866c1abf0c2e48ab0d7a831605d083360d77864321848873c1b6522808d9702d801c642e2c1005232885b1088d217150d940e2f438ca1b241b7c06c806cb81b900db2093e422f020b908a2885a090106ca0371049184832461c211a05c44240238b90e328d8e06cb81b800db2049144a784518200a241922f20491437021b851b1c06c806d7036ec0daa04514240221682274241912ac04a90228a12010db086ca1b7d0c86436321b251b1c06ca071701ca0223a446a171c85f202f88666864321b811b8e8d8e06cd037d81c5c072a029e217150b8885b02251056146b72337835041741181c186a19bc35ba20e812461f34888e0f350fcf444707a28483232190dc406fc038c01ca02234849142e22255c16ee053c432e0ca682228111879bc181832c42419190c8dae436ca36381b2e06e0072701c6409228ca645bb85c4833601a300d1c431a08028b8e42a0015081f3485b102e2a43b457741b203844199465342419190c8b7704ab832990a788e4e46c70df6836506fc8365071882e2216c016ee329a0e300728080105c5836506f6827d237a90dec8d8e036501bb80de409bb137f040145c7225d80e6a0ea7078301e3013ac1061426c21b2837642419190c8b4f02d703bad0e82076007bd03e681e6e851c04eb0130020c286ca204b061002aa0267c272414a50a40050809fd05440ae110c40e110cdb068f04e48358a3378360436387174196860bc329c653417190c848cd7486e90b282e3219090cfc90a6433602ffc0c0040fe148e13920a529083030ca42f10a580d7f4360a336c19be0d1e068d9078884190c282370293c2564337833742b682b5426e8815427190d901bc61374139a0990135a0d9038be0d9037ae0b8c8642485e21800216a90860c91052942e321909185e861945ff819a0324417190c848600212b052942e32190919ae866e4338219b019bc0671035a81b001acc426a0a5285c64321219f919fe86814336033780ce206b5035881b08210606484334042180c32860e0ba1048247ff81f0448b426ec271424190962096709230dbb46df236380d940e4e038c040082e2414a50cd006060c35052946678307c30cc1201090288df0230882e8200215540b24884e0ac309ba09c904544248a36b91b1c1b820ba0881b46b3219c433841005171c89a605f3820b908441372181c2b7e093817161b1c06ca0363036f8105c88df090107280801105a8200a1b241b7c082e446f0480836c01b880e3004544453a24190b8885c544ab024ec248c24190a3804c00812a1b280dc40dde037901bf00e5009bb0801026fd0a7884450293049186c706c6835a8c2f82f204d88294a1468141e299a080286c906df01201090288de0230082e8483237591bb48d8e06cb81b801b7e0491446d84808294a13a04e3c14a5148e0c1f139d040145c721b240dd80de7037b01c7009b084dc45f381771178c04fa44f7a118013b484d1105d0401448322e39130c098702ee238d90e388e3a46c701b281b340dae037101b30114e8491444d882e8643219a819ac329a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20469 24564 == pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| neg 96 ||| pos 103 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| neg 96 ||| pos 103 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20469 24564 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| neg 96 ||| pos 103 ||| pos 124)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b56 : f 56 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b87 : f 87 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 84, 90, 113, 136, 145, 169, 174, 181, 193, 206, 248] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| neg 96 ||| pos 103 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b68 b72 b84 b87 b90 b96 b103 b124
