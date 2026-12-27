import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866109059) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110511187370119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 17043571204103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)))))) (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 114910844559503)) (.fork (leaf 97316510998665) (.fork (leaf 114910844559501) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 29139004465157) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 30238650327047)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 13745439023113))) (.fork (leaf 48929945329673) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929301) (leaf 119307280507029)))) (.fork (.fork (leaf 88520954912905) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 29139809902597))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 88858040197222780681601030)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160291368085293949090)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241189)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (leaf 128104447402149)) (.fork (leaf 128104984289447) (.fork (leaf 128105521160359) (leaf 128105521160357))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))) (.fork (.fork (.fork (.fork (leaf 33538124898341) (leaf 33538124849165)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 34637770743823))) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 96218744414351) (leaf 131404458746027)))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 64324987412517)) (.fork (leaf 64325524299813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680279))) (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 100617327796375) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 106115288604825) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 35738221912093))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929)))))) (.fork (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 42336097181701) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 1630279) (leaf 56630151028807)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 1646665) (leaf 57730333745223)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 119311039013061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128107132035269) (leaf 128107668971721)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997)))) (.fork (.fork (leaf 51132458639373) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 121510062301381) (.fork (leaf 130306155323589) (leaf 121510062301325)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 1695823) (leaf 52232104534087)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 52232104534031)))) (.fork (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 131405666967751)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 1744981) (leaf 102762089264516544363790356)) (.fork (leaf 121510330785989) (.fork (leaf 121510330785941) (leaf 117112149942421)))))) (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 122609976631495)) (.fork (leaf 118211661586583) (.fork (leaf 135804653068487) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 119311307448473) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 53332555767837) (leaf 53332555702301)))) (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105))))) (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800609)) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 226) (.fork (leaf 7718363235) (leaf 6913024067))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 134705544192165)))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 128108608430249)) (.fork (leaf 128108474212521) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129722695729) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 2007157) (leaf 66528305913909)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104664461525) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (leaf 113039213249465437307715638)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 66528440393833)) (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528440164409)))) (.fork (.fork (leaf 66528306077785) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523833459) (leaf 8523833435)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599027) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 141304224768245) (leaf 141304224768237)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 154751987681179281534091488) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4210951) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257))))) (.fork (.fork (.fork (leaf 4342025) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))))) (.fork (.fork (.fork (.fork (leaf 4505989) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4505991)))) (.fork (.fork (leaf 4407695) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911))))) (.fork (.fork (.fork (leaf 4424145) (leaf 4456913)) (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4522453)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4538839)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4456937)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4522485) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4522487) (leaf 4555255)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4424193) (leaf 4489729)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))))) (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139)))) (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))))) (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13690953804))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x170c90aaa0eb603bc03cf80f400fba03f101f98b96685280294814a814ac0ae72e6421710177d627eb8648555075b01d700ef00f3e03d003ee81f7607e203f303f38b9668a560573815c80f64da79078f21550b4f169ceb8648555075b01de01e7c07a007dd03eec0fc407e62e3f21520b79c5c3242aa83ad80ef00f3e07dd01f880fcc5a7442cc172580f648554078f22ef80b89695e09fc0c4f2e4922efae22d70c91e3c85e12e19215541d6c0778079f03ee80fc407e629b381710b8648555079f03ee80fc407e62c79b1a4ae1923cf81f7407e62e1d969d108d85c3242aa83ad80eb80778079f01e801f740fbb03f101f981f9c05c42e3301ec9111c5c5ab4e75c3242aa83ad80ef00f3e07dd01f880fcc5c4c078f21118b8b28bb6b4af5c3242aa83ad80eb8077803bd03cf80f400fba07dd81f880fcc0c4f79e55c3242aa83cf81f7407e203f30313dcb0d70c90aaa0eb603bc03cf81f7407e203f30313cb63f6f22b8648555075b03cf80f400fbb03f101f980b8964d6080285fe6df5a1044135e09b703a801d480eda0ede079f81e881e9e07a803d601eb4b6425ae744cf8134815bc05710573064010f1286964697234bd0d308699433f033fc0d020682068381a801a9c06ae036b01b940d0006ac036801a981b8e5bf42e012111ad6cd6c1457180f2f4298063f5188e24b907a3b6fd47e1cdac72368321d9c8642eda845c1550154e111d0797a1e71a116bf1a02fd0c1ac3ccc1005b772881f022401d340ea20eb703af01d900ed25b21023616f4510bc5bd64223022381d3c8ea7426902a7ad7b41d810b8c59351a8b0e4ead0856f38b4f68598b79904d22d82d928ade3a24e8177c05c4b49d1a19b5eb0e9e6de22311edde56ef41d4e853002e212c21176c4af771950c4f02e212c21176d004eb76c8efa03f6db0485fda1985b7248c8f0324019900cca0ecf03c283c380ffc5b952dcea134815cc1900434b219f81b7457c0432f21e5556508446031407f682e20bf89b72e07f66d178313c3dc416600c5127fa14ac0ae702b95a7aadae96e2d14ac0ae72d90b6c74b6403f9e0b885a182d8e96da008d85b7c476301e001fac0fe7487da3c99b45e06cc6c9f07b6825536ddd12ce074e45df5a4e825521985af80db7042ab02ab81f6ecb42b49c8bb626e921770177c088e078f8fe09ff9c100117f6d95f02060136009b20e9f03b601db80f3c07a6b3db093a2da6223bc0e98076e03bc81df00f045b212da8a1718b6361dfab26a57c06d2ba111817761dfaaf80885e2da32295815ce0572b39b040045fdb657cb66a840c026c013641d3e076c03cf01e981e9c05c42bf52134009a20ae6b6355b2c475d03edc1fac05c42c9a968fd177604461f9f5b1c0223011149b2c497024bf924780f688c4f02e2164d5ce342b9ed61568bc3db41a0132034e720b8d6866b3028446af8104aa6be022178b61484460222925c092fe04b6434b219f80d4035fd2c9aa17180bf5287ab430878803a703b581e3e05faa117057e075d83bdc0f4207dc03f601fc4b5f084d2057381e41b1dd69dab58405c4b1f50c4f020022ef8a72cc90629c281a04094484a145032281d0dc40419021314e70206c10050bfc89af04db813700ea0075203b683b781e7e07a203d416b40b5b03cbe923c3d1eb5ac55111e8f059802e216389176c3060449d58f4ad66b64fc0b89638a0a6005c42c7122ed8177c5ac50f1305ca248707a584d7011148d881422080285fe4294014a40a540a5602b916a81135e09b7026e026e80ea0075203b683b781e7e07a203d403cbd1e6c8799618716a981e8e85c62d082155236841660111c050842aa164fc0b896946b5368eb707db81ec5b45f365ab53285c4b49f5a95475d03d990b89695a080289566caf969e9103e0448044b811300e9a076a0753a3ab90eaada7d2d3db0789111c09ae1884962dd170e0475437aa452cecdc2bdc83c4491e0ec157c0442f59cd85db01712c5bc1fa10b8d6436923c3efa12acda7044bbd7c0abe0215541d6c0778079f03ee80fc405c42d2ba2eec177c0fbe478f3657c0a6009ae1e7f045207a5607e0657ba14a40a540f87635c8f77ac5bcb0882bf01d780f440fba2c9d5a3fad27362dec7143a7ebfec1001b488840a022403afdb48e8a56b48d5a452d178ea6827f3f6aad1ca13f814ac590d1fb53657c0ebc0ef603be03f5c0fe160eab468875e077b03f5cb02c3d9ab45cd8b743a683b7d1df6888eaf81590d2d0db68a90e9b2c22080084aa6caf96871b1d488ef023c011e40f020786076b323dd0a904906a7550edfb0a90760077dd87f82cc5a10826902b9c0e9c079003c401e381e4c0789b26b59e22cf61680cb40a59de03c523d981e5c0edf075301ec6c3b426bc0f45603214ac59fb44d781d400eda0f3f03d1154403c4d67e51f6f607e08008bfb6caf960f109b004d9074f81d440ed8076e03cf01e841e9d5faa0bbc074e076b01e201e3e078e03c4967780f148a56aa2307a607eb0acb0b2803c9a9ba459db47dbcd9682003675d0812040ab019595f2bfe960310afc075e077b01df01fae07f02c03593dacbea16600b8c59bd2cd9226bc0ea0076d079f81e881e9e07ac0797b62dd088a05de0f130555075b01de01e7c0fba03f101f980f64d8b742228177878f56601088a599c2cd6a1ffacc9566910afc0ebb077b81e840fb807ec03c82177ac35d6649178c0ec703c083d380fc20fd72cc98f27822401d340ea20eb703af01d900ed20e9e42ef58b782ef586785fda19859ba459812cc32323c0c900665076781e140f2ab5e2197d497024bf9366c9b2c57fdb02d0ffa93130f66079701ee248f4d384b2d80f6707b303cb81e5e07b2076f83a980f6c07b4475381ec456aa844605df01712c33c2238376e04450ed483afc1fce0fbe03b001f781df60f4602e21374ac3fc17f90cc48c170306019b40ecc0ece078381ea41f8c07ee07fb83ffc0b885947452b02b9cb16e8f6f6be021114111c079442ef07f5ac9a960300fead7c0658422ef8088c1e520bbd617a0aa8c1820d02e35ab27405c42c9ad83aac9c02ef878fd5f011776088f1f9f040042680134409a4592843af03bd81f740405020403c7daf80885e21e559186c92a1de2c9256470320086964697a19f80d0206d603680639d488c1d341dacd7c0422349668e3aa23bc0e9a077803c083c1c0f0c0edf476b21550921b25920afc0ebe077b83be81f7607ed2c7d21348320086964697a1a650cfc0681068381b580da00dc715c64730a58422ed8b1da84fe2c7902ef8a6ce05dca25f05de1acc21e4110bd054a088d28fab1d6893a8e610bbe0f2157c06c7301df80fd16182111e58e32c08585dac080e9e8200a17f9136e04dc03a903b780f4007a82c5f8fda9b0180f474298160400f12855404d7014210e128e16470ba37380dd40dd706fd037b80df858c502f0906d82e501e9542fc9fb464870deca36842178b1700f2f6a880d4580f1284461e8f580c3b53040142ff214a00a52052a052b1627d136e04dc04dd01d481dbc07a003d403cd91e5e87996187162853b5284452c3b07898284a311ec00d6158b0ea589a475f03eeebe0561f8af80877a07e383f380f648f1e47bba3e1db0ec0fbe6c42a2bdcb0028c47251e01f81177e08ba02e50162084956005188e4a3c244f01f81177eb02e0efd61821d3cd87603b0217308c0ed090062382efdc654deb2c2f42178b0b8586b2c33a3a9d1d3c888e1b5da1d810c83617a1ece87904ddbaad42c2f56151b0bab6bb4320961783756088e03fa83fbac2541662397c3c9ec0b41ec91e3c888e1b5da3ef90c831cbe1274580cb0a70f6eb03d040155851612d103e076a03b023a9d135d078ab09360060fe960ea188e57c043bd03eec1f8e0fce07df21ec91eee855404d70758094781f820b3006288e5f040045fdb6058b03c8afe057f81600080a040807b322958b03e0fcf454f8313ca9be885e2c138111878fc19856d76b5e2065fa19d0199c86e062ce0dc7ac038661ac060fda914ac07b46a0f3600510bc3f0856ab04fe2c0315b9db016580c0dd3a154072c285cc2846c88982cc491eac0421660189d284a111c3f3e189d254eadce885e2c0116002c00c223a6e841732848c31380c8236bb374f040045fda1030135e04d8026c81d440ed8076e079f01e841e9c07a92bf5229581e5cd7e42be02217abe955f7dafc80f2e6be022178189ec68aaf80d7e105df0788844782eec7a355f0c1e5cd7c0442f0ac9d69c605501ee0125a894aecd7e0d9d26fe93cbc15c8564eb5e204470d38c634cb6bb47a335f180bf8c5445b0706e0836621a041afcd56214ac05c4054fabe484ab21989adce8bc602f302f38179e05e8076381e041e0c0f4e03f083f5c0fda07fc03ff03ff80cd2577d6bc003db9177e579a45df03c9d0aa857a22bbe22b9abb5414a00a52052a03e423dfd135c3cfe08a446b9a84595e510aa805cc284815d903fc43c9d0aa0577c429503dfd0b98509003fc222e80b94058802daa39191c8e8dce037401b980e6a0e3b08a41d5e852b0313c153f5c4a923c1fd2aecc8c47062784475189c0f6e46cf21b410fe8867e0340836581a5e190005df95da81e4e85c46f7505542bb201fe10b8b2bdeae2e56edae3105fe42c415c7cae60d73c05a3216540b2c5749457d15d411b9c07351e00a3079091009ce02e92285d3392395e0bfc8709072b01d00142e85d15f9b29d982ff2f3f872728c1e42440f005739a0dce0b3d81c241cac490a461385d188a42f3f922908b3e039aa1cd91b9c06e8072b039780ba489460bb10401463f016890b48859608a4218a80e6a873846e701bb41c8c0e7b0376016d50b68a98118dd0e3a471da37380dd03c01472b812202e95422e86042ed8a11631a442e302efc3fa413f8addc508b1f9b924187e603f6a43fc21fd1170e0bbf02ff35ba9a72c8681037114e70343204a242c4023ec0ba48e56472ba1cb11b9c06e8037501b980e6a0e3b0392016893abc85b4461fd37085db02ef8177607f442360171038eaf3ca09548661689515695178e05e402f2819981d8c078003c101e981fac07ec07fb83fe81ff6095e02588331c0f6cc989452b0313c153e05982b5501710ad8a0f266b53b5b0d15bc0bb67ed504d205df3f6a849d026b8ad4e856c056f02fdd63448d974366a33fc0d04068a06bb0361c0db056b107f7a419ab35417280b1029612b1e23df9154e3f330fa109a605c709dc45fbc2fed08d809ae2b29a2bd80aa40aa703ec21f41acba8bb62b3c217280b102ca054b0945001efc855c026f01710ad0c568e435121a04b224fd1d4bfe09d704ef05d251f1e882628a49b1386cf21b410da286d2433f01a040d040d070350035380d5c06a5035683419f8d42fed1fde85c52b3105a94acd20c0746cf219f80d1206a0035d036186108d603ac13040044ef019500c72163142a12211d4224419909bc06321cdf2115551041784acb20fef42e2cbf182c40a5841efc855c1f99817105fb558cc0bc2040045fdb58f41fde85c508b2297f90dac8632033f0301d1a2c06a40362818e40a18284445bda6028084a11920b940401644b924940b10514013ba2d8190b2c537708250d9e46cfa1b410da286d2433f033fc0d020682068381a240d400d4e035701ae81b0c0d96036b01b681b740d170358835e80d8c06dc069781a940d5a0d062b0a215c55a9557e50a64853158422fc68203a8a5f2b01958241fde85e1ac05040042e292fc516bc85dc020b0b0e8e05040082e50590d751a1074037aa37b91b9c06ea06fd5512aae7a1728abce05e12af6afc68203a8a5f1554a23ec2d1205c4541b05c405fb219150bb8063903271cb182002fca5aaa609d604eb813b80fa08f8f4206a14b8104c05e10200a17f9911c90740209241e508cc183446e70d41d187e04956f3f040047f7a171420cc4bf14322a4075176c05dc052f924944ce486fa46fba37380dd4063c031c81c540e340dee07c7b45b9a36e55b34bd7a100808c8748e080287d84e58a15a00932064e429a02998150e89d6027c8fd1d082489bb412d0400425521985aa1e8556055702abc0ab0075a077781de40f3c0fb703ee03f180fc807e5025701ec59b2c8a56062782a7c0b30341803c735550135c555507dfa17140bc425fe4b52861dc0c640f76452f955911b3c8d9f6aac819f819fe34690c62234ec0d4006d6069f818540c8a863c07c3355a41f4eb4b6429a0989108054dbe2f5e88260200b24940b2b54c217f68c0748b2218541b5e98c44340815480d440fa744ef3f2982a902a9c1f4ed5530f990b4faa970b8e67bb040046cf2367d0cfc0cff035001ab80d62954e0bfc85c419ee826b80b94552e02f106311aa7c3f4f0ce1a30fc750cea3a080285fe46cf219f80dac0645431e03e190a5c34690ce1a41d0187e3a86020921198c1cc1548154e0fa743e6354700c8a9164431c836791b3e867e067f81a801a9c06b1184225ebd82e11b52080086d646d7236bd0cfc0cff034081ac01abc06a24aa70df74cb50c4f7e613f0d6fe10bfb4330b53f9191e0648076781e140f708a56062782a7c0cbc8dba433f01a58320005c45fc5040045fdb51090afc0afe057f81600180c0eba077b01df00fdc07f00202810201ecc8a56062782a7ca9be0fcf42e302eec6d7e8d7b46bf219f80d0206960366064013cbc1660a8d88bb605df03c7d08d809ae2a6a01fa5a98a85c5537d0b4f02c40a5a40f7885c42a66a19faa4141a140d4006d6043b01915214e063c1f7abdb284ab219850fd285c52a3f81ef114be25fe4f2d87adc0c625482433f01a141b0c0d96036b021d80c8a8a074503231bc18ec063c04dd82758199c87c44370b45fda36e0cff036315255098c05f21884012f10b7c8dfa46fda22f81b9c06e8037d0389c4ce48576149f04aa4dd1812d916bc897a044f152210af00a37470fa37381bf40e075d3504016492899c975f820960ece08e78330a1b80369afbd220cc8632036b236bd0db0aa1f433f01a040d0404560370034380d4406b80802a21d879e80a0742888574aa3401fa50b8a29be968f0b4f2a32264010b887ade0b9804aa4330a17105fde54440322a1919199c863c14f521b811b8c867e0341035380d5c06c806cb036e80d4c05fc45fd219810a1a488463fb025f8098042084513214d5ed9c171018ecbfc208008bfb6a0f2136009b20e9f03b601010101e0f2e452b0313c153e3f47435021a891a8c8d47433f01a040d040d07034b01b800d980dbe034406400a8460cbf42e2454485dd82ef808d8087602e230258200212a9a82a844a044b03a9914ac0c4f02e23d128200212a9a75288ef023c011e41dee0f0703c30201c101c095f076fb259914ac0c4f054f81660a7748bb602ee02ef81dacd3c428a522d3c0b8a19c22024a9dd90dac8daf433f01a041a2c06bc0362836780dc006e4068701a880dbc040145fda91014952863103190e4440bd20bee02d5078d90ee28c07520daa11170debef4465301548093222bd045f011880ac40b1e061d019791dccbf47432608ad91376231f44d388a79631ca985441bb00c84d302b780bf405f813bb236bda77686810687087698b51e36a49e92418a754539d44d3021d817f685c413bb2c16c1b5e8a06434081b784d3c861c197f04d20941512e29c5a2ef808d853a269cfb4e803b8524780f688a56a73b059829ca81711fb5433ed1a0c867e0683836e80da523fe0d00d0420a500a5607b394e35188e0c86251e02efdc80417300b89181ea6dc538842e65090a9c1a2efc923caab20d40c93b1a8d05c41fb5214a014ac3f4143b801ed50b984607462383138579c1ed20bfc8c3f0b05a1848183e3be6457b3a9c860f960b84f3a62785db02eec0bb8536543b822958a2948b4f02e2d35fa51f14541169e05c529af94d643da42958189e31a24d4b06708341d0132080084aa44ab217f90cc4846c28aaa14a00a520a5602b7015c07e828f6f03dc81e291ebc89ae28aa145fda36e52c444130122008b4530d025321be91bec8df7437e282591b9c06e803750375c139e04e806fd01c540e34072e039a81d180e020dee071f02998183c88e742ca822f8119e0b46425e21880187c097a02b00131517bc05da42f4819b90be00ad605fba2a3c1b2c87b0433f14ba519f606960206a124425b425590cc4848e049714bc8a5aed2fc42ba815d815ac26725318a1be91b9c0dfa03a3123c025e54bcc4ef486f546f7237380dd40e26038f146e05a3422fa974c2559167c30e646e701b981bf40735025e2158187cd4b5d0c2a0bfb4603a19851b3c8d9f4368219f819fe068106cb034e81a5e06e21bd111ccd17ae7ca612acd2d04b05b4b1c736a84bc48c406ee82ff2c399168c8dce071da1cd40dd00c1e46ef399282ff2582d09d14aca080285fe6958a1260125c3994420921580121c06e66492a3738154e0700073d8c39973228612060fb1088200a31f8a53a8b3e02ca81658739a04125339212991b9e857602a9024380dd031514382039fc119e3554a373040144ab349d11b9c06e606fd0381ca3088412441f811986f3e89d6027c81ec1a51604bc42b552888487076594dcc129a12ac84c604b70a7d90ac20c9e293f03d7d154e0489609d04aa45fdb4740096cae9a46cb219f80d2006b006cf51c8837a81be81c740749133921299168c857c02bb015e00aa40aa7047d82438188e07b047afb4715107e04660473a2278a4b6d1b865ae494084ab217f90cc4960b460f81840a45404bc46fda37fd0dd006ed0379039780e680748021733ef113ac0b9e0673019b919ce447c025521985a45685f2291792235131c1c0c0330a36580dac0bf7466726dd50dc28639067f8321d0d8c05aa16ff06614358a33fc0dc2333aa43812aa095484c628f2a1ba0a40086522903948616aa88705437503798085c89d628e8012d98268d20b0d354169432c217a4173c074442ec2375c0be00de705fba10b91b2c89d6033f01a400d600492911b0e5f4398a1ba80dda070503a28d55032c412a9a3d4416942f482e780bb28e5f439821ba81bae070506f382679085c85f004eb02fdda3a00d97425b233fc1a6d04d20be8355442ed21c150dd4397e09548662437901c101cbc0e8702172d55013ac065802eca2e7819cc066e43a421bb41bfe51d0025b2ba697e6904d217f68d2e4697a33fc0d020691035881b4009240c07432a488d8200a31f80824b15146e7a233c0dd007040713839fc6aa851b8063da764950105fe8200a17f9162e0b1602d002ceca3088dce037d0c3994ce4856a0467824b80aa404a645cf9466408248dcf437621ba00dda0e27072f01ce00bb28c1e431101884527c17f9a31e0c1e439b277890dd005f4072f03a1c0cb017660bfc89f60217237991bce86ea06eb81c500e600a4f431085d98200a17f90dcc06f1039ab0ab8200a17f9751a5169458b82c58a2dc86f546e701b980de207351b0321049183c8498023349408477211d9116e08cf0233315e8200a17f90b4485a4461f816582c168612060f848a4a2b204124373237380dea2643613b0488022d01299721c23ba7f04f3a614ac3f4147b781ee5fff5452914ac3f4143da21e2963281ed60b8944be0bfc8c3f02cb0582d183e2d480477211d9119e617a0802895654a2a38e91c76871e647e237380dd006ea057d02bb80af206e606fd01c041bdcfc1e7f04ff2e15ce19006845a17e8e3a4100512ac84fe2844a104011de08f6047b811f011f4074c03b701de40ef8078203c203c381e1e081e025d14450923c1dfa0b3050bf03b9214a8a1c28bb605df03b5d0aa8094f437d237d90df88dce03740375c1c1e071a03970399c0e6a0746072b81d041c2e0e3e08a4124400bfc8662477fab1a1562c05882873017b49f78aa4c45d3a19450cdc859505770309c31ca8cae0a8b05fe558b016209f78be16174f508b2862215200aa00a9702a703b5d1ddc877542e6142400bc40eff4f04a16200df48df646e701ba00e340735072b84520174ebf8315262194015dc30540a8b053002e614240a12605c463490a5e02e6142a515ee0554076ba1348177c5090077fa590d0dea86f646f7237380dd006ea039a8395c0e3c073c05dfbc2482ff34259176c0bbe0f04a1be90df88dce06eb81cb80e6a0e1708a40285d142c84e4060f218880b2a1766a116509028492311e6fc417108c0ee4d20b8a4a3c2303bbe89df43289a46e42b98945e640298a685280294814a814ae0ae702b7015c00ae405c42646941b90afc0ebb077b81e840fb807ec07ef128f9177c05cc2303a311c189c07e8651ec88aa6fba16609dd08bb605df14171a0c807c003e11315478b5416515de057a057b826b83258c1a003cb351f83e483e5898aa3c5e0bfcd0144315018a4a0545035282793cdd183c93882c8305fe4331217d80c940c97033401e590aa84925133921be91bec8df746e701ba00dd40dfa03808395c1ccc0dee248c0765872c08bdf02d005d18200a11a408cc4f3743cb21550924a267242092271c162e825a12ac879442aa124944ce486fa46fb237dd1b9c06e80375037e81c4c071006f70e581a02c88cf02380c5f825e425593b3ec5626a802bce280781e500f2d40220802855409a192494142e8a1644e39b9c8200a17f90cc485f6278713d2d0af8057602bc02a980aa24fd727cd13ec91b9c06f506f781c241c740e5603990239d116e1d9467dd01234379c8412427b0373d0dd286ec437401ba80dda0704074781ce0183c8b1605a333f750bacc5520cc4899e5aaa017540cdc8c9e174f08cf02330775109ec059527e72271c162e43630a13040158a8a1049116e06e646e7a37380dd00700071d01be41cbc073405a3212709f788b9f02e704c58331217da05a4165809ea09360284a10b9145c0de6523105248200a25590dcc06f106fd038980e8c041242cb013d4085c8936025e276590dec8dee437401ba81bbc06f80380838580e3c4f6e9ebd040144ab217f90cc485f602070271c08b40b170ddf86f3911ce84f6037aa1bd91bdc8dce037401ba80dcc06f106fd0381c1c4c073503a3037780e020710072b839980e3c0c1e67af228dd168c8c670613024580cdc8bdf02e8a12f10bacd5520802895642092e54d091a8596027a81310168caba04284a2c580ba00a2f0a0da31ea0b4c100512ac866259078104972a68596027a82d19085caba04284a2c58126c0a2e0a0da12f118f448f0098b040144ab3063455a8217c4384a37380dcc06f11cb030d8886c89dd5458b813d808248466021727658126c12f20802895648a4218a40e6a8736473721ce11b9c06e8037501bb40ddc06f50713839fc0dfc06ec1cb0216809e3e32f4427a8141678cc100512ac857605070283c9e280412422d020f911ce8916222d0662463f011983bc4936d433e0c7b82aa026b89ce4c18d27812452165e885a1039c214140dda103684ab2ad410be21c250e148dce037401b980de20e2606ef0e581167e059e2779a271c88dc1005082484f50233010b926da88e74ecb04799092a0a473b29040045fdb3add15fc0aff02c0030181d740ef607db83f580fdc07f00202810200f7887c4651813b509d483c7e9d92855103eab3b3c84361fa699280cbf6247a329c0dc0bde6928d41a120b581fa53c70afef06cba1b3119fe068103450361c1a1c0d27043b8dd2d094486401a9126eba75821e9821f68d96433f03678223b343e0800cea12747a20581e0e078603b8a3b990b984607646883b590aa809ae02f14e728200212a908120449044b01d98100c05cc2303a311c0c84111d46cf219f80d740d86058702d7e6fc539740cc4ce83466b83d5c0fca079642e61181d729c0c47251eb8d4a736939e10f52079442e61181d0aa80c47251e81788911c1fe69cdc879843cd21e210aa809ae82db134308ae085f122e67b0e0b9937ee095486614557815600f3c0fc6025703e191eec878e42aa026b886ca32f4050b217889a1c12a90cc2893a271322abc0f3c0fc603f283e191eec85cc2303a311c0c48111d46cf2367d0da4867e067f8341c0d240d3b0357036581a7e06b10683017f10be04e394553015440f98c351432cb4bb9faa1068c831a1d4410be23e9d0e12c3b606e7027980dcc072e053f229fd72c08bbf02470194886c4176a9c0a4d1043d483d5c0f30c1a120b581e9199281e3857f7836591b2e86cc433f033fc0d020690034b01a701b1c06e0037201a281b0e0d8f036a036d81a1c06a206bf0de550be2d7320aa24d10479d2b4609bfa867e06cb122102fe41a580d60924e8c0e8c47251e82efdc61525c092fe498926e7215500aa24dd026cb137489bce0f4607f703ded920c37d802e644ff820022fed0cc2c91e46270136009b209b603c423ce992900cce437021b851b8e867e067f8341c0d5c06b1034cb78d85dd82ef83c8c3f3d1777366e9b5c8bb605dd83f3c18fc05f626d202eec177c079147f701f191ef689ae1a9cb24944ce486fa46fb237dd1b9c06e80375037e81bbc070106f701ca8923035231cb0301545cb5366c9b528fc603f29343a6cbd36849b484da247ab924787f741ea4923c1fd69a09365e9b3ac91e43d483d5e6c8c1fd41fdd36461f6e0fcf5a72133f1b5fd36510f3c491e0fbd4d9103c4124783c8c100117f6cd10426c026d808080f4643cc21e69189c4d4a26b2135f80bf89d45433f01ae81af646a96d83066146cb2365d0d9886cd433f033fc0d020682034801a580d380d8e037001b900d140d8706c781b501b6c0d0e0351035f80dbc06d81aecb795a64a078e11b2c8d97436621b350cfc0cff034081a080d200696034e036380dc006e403450361c1b1e06d406db034380d440d7e036c0d781bcaca9ec2b300f3744e302af89a2406604326109b89a54bf4646cb2365d0d98b5e0033f033fc0d020690034b01a701b1c06e0037201a281b0e0d8f036a036d81a1c06a206bf379583d2222e89a30992c46fd21bf91bfc8dce03750375c0e120e1f071781ba40e2c0e1e1591b242c533c239d117c1a2346cb2d7800cfc730e1b74aa9a0dbd37d802e64607849d13411095486614557815600f3c0fb70257012c2373c100117f6ccfa457f02bfc1f9eb4e402cd235ed89ca35fa08008bfb42ff226b8999205cc266732479189c04d804db01010101e07a443cc21e691174353966700b8cc1e6e89c61ca6a4e91183e04f68a9304aa666b02fe90bf8b7a444bf1335d14dcb6c20d5d05f184110d974366233fc0d020d760687035f8161f1a8a1e8c07c647bdb181d188ed4e699284cc34623831380f8cb5391ef70cbf433021730080084aa45fda19858c0e84d804db01010101e0f46664da36591b2e86cc4366a19f819fe06810341034580d8a06e006db034381afc06d8021d02ce99938895702320d780199c86740643a16a05bfcd39832742fe90bf88bd70e01219f81a3c090727690dba436f219f80d0206cc05fd270082fe42fed0cc28601030103238191e06480324819900cca0ecf03c281fc41ffe07ca43e0b3168197c8dba46dda1b791b7e867e067f81a041a0e0cfb034b01ac00d3c0d5e036601a5469760bfa42fe23e99154c09c6262f01fd96a14079544d704e9113ac04f44b0b04aa60d0905ac48841fea176c0bbb05df01fd90f2ac16702aa48cf85fda1985943e85982619218040c040c8e0647819200cc80665076781e140fe20fff02e2130fd0aa8053096b50795426902ef80aa0260b56e3a32f9188e0dba433f01a580be42ecb216f040066009302098444c242615210280b8930820800c98525eb2205c0f0c4c0e921b0e9f03b64bd6875d83bde5eb412a998248967260d215500bc5301a0e9c84d205df015406fe0ca2603120df542fe5261497ac8786247ba15200aa80ed6426902ef8920d0d5a0ecc0f0797ad4c0324c29300a5eb41da200c41e1a47bc12a90cc28bc702f201e981fac07ec07fb83fec97c40fef42e292fc5176c0bbe200c8f2685fb236591b2e86cc4366a19f819fe06810341036781b6c06de036c044748e6e19160b884bd7079321348177c1bb6087da17300d988681036f464982e54b14a4c292e2d133e04d102690269815bc05710c8021a591a5c8699433f033fc1a0e068906a7036581af406c603728371c0b884b9f25dd8fc00974e71d208008bfb42bf02bf815fe0580060301fb80fe00405020403c7d0fd285540298017285ab03dc145db0fbccf5bc1e841eae0788557781e610f4885540298416b85a792e4808008bfb52ff27add18fe0624244202fd90b542b5d457f8b7b8330a17e04bfc9eb7463f832d80cf2333a08008bfb42e212ced96b2840c026c813680f4207a907ab81010101e4b5d45a7819854bfc9fb44319036590d9886cd43cc219f80d020682052f01aa40dc00d0e035101b780db00cce463b0ddfc0c8a879a462392d840f108bbe6f0d05541a8f885f1453cc7d60b941e920e2886ea1bcd05e2968b4b3925a221fb80fe04b5145df12d1c0b941fa61e3e855402e501fa54bfc863203de22978968e8bb6968b2fef251ec969a0b3c8cfa58422ef895ee4b3c42aa017281fec07f991ef05ca0f254ab6259b215f896108bbe947d04004330b2c1c5fde4b0843f701fc0080a0408251d019150c8c8c761ae601fa596264b14078fa15403d6e0cce4370219f80d0a068c034901b201b2c0bfa42fe2c68d55120b7a0236887782aa4b118330b0560667417880b10489702d2245215bbac768039aa1354c97cdf61c9a42ed80bb80bbe257001e500f2c0f1f247ba152015ec0578055306e950f18caf51c6a27ed140ca85fa08028c4708a42283c42fc2a8214f2a1cd50e7087926467018c41b9c06ed02c403c591c3e0e3a0376016893aac28de0bfc866242aa12b410c5c0c5e062f818c00fdc0605244b924946c0c8c4710bf06cd03fcd2b390fe12a96080285fe4331323dd0c940c97244b924946c0c8c4710bf0ef9155042d352467016890f8485960209324a1091006f045d3a375c396c100117f6840c026c0136409b407a103d483d5c0808080f0300129940f108554255122ed8912e492520b3b606a545a2d3c3f68a5fe43190d7319282496a46cb21e61188e067e052f0d47c3a8806a9114f0ddfc0f34a17c4384a37380dccf302095487a46538129f017f485fc4ea2b22110cfc04c00260817841a9c0a2624b887988330a36591b2ea237433f033fc0dc006d406672319918ec05f157651148439aa39b90e708dce037501bb40df40e3a037f01bb132d42ef85fde4a5b4fda325040d98b6bb4340811b01a1c21de94b04a57652a1a7e980e04aa9bd48e46817f48d9646cba1b310cfc0cff034081a400d2c069c06c701b800dc81a1203450361c1b1e06d406db034380d440d7e036f3795a0a90790a51d0447531bd237208008bfb42bf02bf815fe058003f701fc0080a04080623bef3834b234bd0d32867e03408341c1b7406d006e3c8ff86cb21b310cfc068106cf01b800dbd23fe93fd284e15cc1900434b234bd0d32867e03408341c1b7406d006e3c9d282e649ea820022fed923c8afe057f81014081036bf5ee1835ed1afc867e034081b800d980daf13cba17f10a9c416392c50bfb4330a18040c040c8e0647819200c920664033283b3c0f0a07f107ff81fd90b8c0c4e05dd8ba418ed232ee92e0497f24c492614936649b60330b274115cc1900434b234bd0d32867e03408341c0dac0dba03680371c197ec9d242e306744322c3d181f9f23fe93980f4607e781711c9a417189372491e5b5fa35ed0d7c8d7e46bfa19f819fe0681034101b801b6c06cc06df09e5d0bf8854e7ec704004206010124a4cd390565a05c46fb10bb602e212619188e34e405fda2eec177c0cb60312032e81e8c07f507f701fa00f228c0742aa124941b3c8d9f4368325e492e2067e067f81a040f8c8f7b435b01b941a5e06e20c8001985199c990802b3019e50ae88be6055d90b383d303f58923c3f9e930887dc8ecf497d4c8022eec1e8c0fcf31fb0400440b496685dd82ef80f22855492dd4895133928a791bf486fe46e701ba80e1323f614bd24760800840992d10bbb07a301fd40fd1258e5fde49410c8b040a248f0ebf82002205c923c3bee1f9f24fa1f9eb6bf46bda1af91afc8d7f433f033fc0d0206820370036d80d980dbe1fb185fc9b5fa35ed1afc867e034081b800d980daf06672e4502fe525117f841590194e5af60cc29ba38d67494245a7bd4a83d2231d9ae6417f90c4124b6634b24da0d0a8d0f433f01a081b3c06e006df48ffa49803ded0b881a960dd3885fa4674287c0b881ba792590c3f085d09ae10bf099c974443f9a138e08bb02c698a5837321ba51b9c06ea037d01bf8453c99ca0b8d1d3a3a7e229e202b299a88d681bea080289565806822e83a68b931425e2122169fc2d3c0b8a06324bfd059802e248f7a3cf84018200a63950824b1990e110692434aa19f81a0e0d9e0370036fc223a44ca197f0e6e48c3071e5699a1ba809ac0dee7977485a244112231169e48dd45db123aa477c2f78337523b1177c0ed691c90bbe076b217e849d0223c91c6a44043191237c40ca7ed233841f235220218c891681fb97bad48d87269111d431201b41203cfd12223a8d9e4368219f80d020d96037135ae82a801891573522d1eeb41001095498fd245029dd954e686d646d721b650cfc0cff068381a901b3c0d4f0347122d908a004150236a118808c2050d157404b68d46a6d30e91410050bfc8afa114f237e91bf686fe58f28e5c51b9c06e8037501c240e1006e9073709184142c842d062309fb9ff9af305e0fc38e91c7e8dce037681b980e6a070c48c30e3a54c03908837d21bf11b9c0dd7037301cd41c2e9186135cf7060a92150a0b98088e05dfb8d4888ea1890376caaf85a7b37a482552687c330c12a9133e04d0026881348134c0ade02b882b98111c485e64391ba08330a6fb5199c85f155e504004255211e008f40ed64298121a41dfc85e17b83111d46cf219f80d5c05e109a18977d142e863204dd914103b8d216d1dac85307baf319609550c4703150452166560735439b239b90e708dce037401ba80dda06ee03848387c1c5e0e7b037901bf80e1c06ec23b5920fd09a40ed61fa10b62c3c9520f572c23b5a72c20bbf1ff9ae4d10bb8480a42b6085f838e82a8f15410ec009058395957e0219f856f2a06e4eec8400436b236b90db2867e067f8341c0d8006c5069b01a380b4a481d23e9846d82002100509548956445f0132408400462025b210351e2e897a0ea9220980978a9fe420922c7809ea50ea8fe2c7f510bf0aa3c8ffc867e035e01b000d8a06e0037201695c37c10010954868903640bf018fec29fb44bfb4fb949384aa8255263f415763cba096d47ea452f03c5954e6c7e523e491e303c951f058fca0f1642862ef9e3cd4100172ac2a7342ba22a5c0f1ac7c913bb21b590db2867e068381a901b3c068e0286b1f4908c408273a4504014d46a11b5104c08be020921658126e09ee085d040048332229c31b286d6420a819f81b3c6a368f4e307963de91cd078b431f88f34867e06cf01b8031e886d8434101ae00ae8854e054b81e310f1a89c6055f0142109e82b8b450f0327c0c6c14668f180f165d0a210050a9c0a9703c621e35138c0abe0284213d013dce4de0d6c06d602ba219190a9c0a97031881e310f1a89c6055f014210a3284f4143d04004200a12a912acb9560c7e86a5854e6857442a701e318eee889e02290209c096c840d4263020fc097899a40825040063b8219f80d180d4e0236b05c0c70c36780dc01a8d4c7a24a0a0b8424e8634b059e7e966402121cb7760954866142aa81558155c0aaf02ac03adc0f3c0f3f07db83f180fc807e50257017108e6a475063a7accac659e078e42f0c167a3a681f7917771cda0a6032cf03c72223c0bc23f5407d3a2a5c8e7e057444cf8269826864365142d0bfb435b21ae10cfc068206cf01b60223a44920b9844d2189d1cbe0aa8cb42114e585a09548ea6076f84b6877d46e68200212a98d2885720573015b415be471442250225812ce04b40403012b40b98054e238b2a96d1b5c8daf6358833fc0d020db6036f3f60a35411c40322c12a98e1e84b204b33934a34e46a18255219858e0a85e402f2843ed69f48d96433f01b158c0c12a90cc2c6e55c9a21554155e0558075b81de41e7e07dc03f083f180fca04ae025811bcd30eed46e0f62b20d05fda1e398dceadc8467da34190cfc0d07036b01b48892426ba325d1adc3c842fed8dc286d6635f0daf85fda19158dac05fc46cb21b310cfc068106cf035f8553e301e555646c517f70bfb4603ac1186f40367a080285fe44db8137013740752076f01ea00f328f364222c30f86cf10f38384a385d1b9c0dd706fd01bf202b419f80d020d9e06bf11aa8603cf40d251e85f21d7c07ed22bb8f67888f3d0386672d6645fd419850dac86d8433f01a080dc006cd8a250b1f0b390b0f4f790bfb436b219f80d8a0d9e202c0c07821d0b3a8c7a21b810cfc06ba06bdc54e8330a36790da0867e034081b201b2c06e2501504004255217308c0e468442250225812ce04b42343832fd1b74b0710dbd24d305fdb19b8330d18f0197ec649233d8c691402086b646b73190435c412a917f6866144cf8134009a204d204d302b780ae246674259119ac0c8a8674030c9b75836b219f81b3c06e0899504aa4330b19290aaa0aaf02ac03adc0ef20f3f03ee01f841f8c07e503c73192c0f62c651436b236bd0cfc0681067db50985fda19150c320c075a3f89e9e0bac14c2306463f4c80412a90cc28bc702f202fd91b2c8d974366a19f819fe068206cf036d9984412a90cc28dba436f236f90cfc06810341033ec1b3c06e006b781b301b5e0d4606bf91825133e04d0026881348134c0ade02b891885178e05e417ed04aa4330a6cfd0aaa0aaf02ac03adc1dde0779079f81f700fc20fc603f281e398c1a07b15597015507eb254be4f4ebc0a09fc2b2e02aa152f9008043ed8d2414a00a52052a052b0295c15ce056e02b8015c8880c456922fb917d10ef207822271077e875b81d9089c41d828b2ac5e4476301e001e9e07ec07bf21ed921f68fe762b323659088a067e0793233ee2e7c12a98b52875a077783cfc0fb804ae03ef21ec51eecc47b5597221788b60867e067d834580d8a0d9e22e7917205fd4365d0d988cff0340835d81a4e0d7e895d45c3434a21a081afe45b20b390bfb4251212856c1045b1435f235f919fe06810364836bc0bd8c5b3430c901610b54321e180e2fee88562fee6b5a100217f68692035d035ec0b388c370ba344aea2cb81ed11d7e0f4703f403bec1ef6c51662b321b811b8e885e0dd3a19f81a0e069206cb01a65a85d14594d1d1376197e8dba46dda1b791b7c8dbf433f033fc0d0206820683833ec0d2c06c90366035fc0d2a10fb05fd217f18afe439d8aed0ebb077b81f700fda07e847b3ad4280f20844582a504aa4ea2a1d681dde04ae03ef21ec51eecc47b5597217b110bc2dac72a9055503f1113887df511ec8ab0453243492349d0d2a867e03408341c0dc006cc06df843ec8a2c32fe080084aa422502258096804ad075fb1528197ea4d21b750bfb4603a2c3c0c34166a8a87145a0bfc8c7e0ea8230792c0e315a8a2419860dc086e2433f01a040d900d96036b01b681b7406d005fd217b117f691340603a321d186e9822080084aa45fdb140908f00479023d025980f020807040703bed1dccc356425001550135c4510628b21b810dc4867e034081a141af606d0021d110ac2ce419858a22867e06cb113a42fe4367a265432fd1b748dbb433f033fc0d600d5e02a001dd909e813a444dd8271814dc1dd289fe8ffb22710feea27203f9c89d08661627621b810dc4867e0340836580dac06da06dd01b400bf88675089a0321d6b98a7aa0cc2c4ca557c219d4667432fd1b7486de433f4491a2541132089ba867e06cf01b808995132e17f6866146cb01b580db40dba02fe232fd0cea0cce437121a040da00c07489a030dc190ea60853d54492197f0bfb5af3066185e303fdc1f1e90fb46cb2365d0d98867e067f81a0419f60d7606bf01b78197ec4ae0793226b8895e07d8427a04e9109c8141b430ab4fa832a34fa82002b6e472a884a256d60d56459d410010aa80aa602a8912310cfc0cfb034b01b80892aadb9025121285892e87d843e8212422284d5306aa6daee1e4c1ba56247a1b790d0206cc3a8d0661465fa329c667419851b2c0dba087d817f1197e8675066721b891b8e8681068381a000d32350a0dd2a1950dbac12a90cc284b50557815600eb40eef03f083f180fca04ae025801f791f0cc44842aa02a980aa2078e43e623e9d889e4455433f034ec0d900d9606dd02fe9197e85ec60f6a367d0da48cff068381ac41a0d0f0608008cfb03580b6e4876cfcbe090010360d248695433f0341c1b3c0dbf20f68cbf85fda54bd0af409ae0c9621e391bf486fe46e701ba80e120e2f038b1102514f40a67221521a490d288695433f01a081a0e0cfb06cf035fc1b7e3954465fa30dc603c10018826867e069d81ab81af60dba065fa19810c982b2303e6308f11b3e86d25a80833fc1a0e0a6e435883418090043b6081b0400467d81ac0636843b602512103511f60480154a07cc87d3a13d082d4d2da0954866142cc10ec91b3c8d9f436821b490cfc0cff03408341c0d240d3b0364036581b740d3f035881b881a0c10fb05fd217f1197e85f00329019d4199c85550557815600eb40eb7077781de41e7e07dc03f083f180fca04ae03d8a3dd91f0c85ec444710f04831a41a121b28cbd042f8bf540ea201c251f4e8dce032a01b980e5c3cc045df8845086c405da43c721238876c78fa080085540553015440f1c87cc47d3b0ed8081a848021a193b48200212400942842214fd4187219ea36e91b7686de46dfa19f819fe06810683833ec1a7c06b0037001a781abc06cc034a817f187384395479f9d45842f0ad55088c26db044701ec41d4cd78a872607b13a8b040142552198586b6433e0ea2a2abc0ab0075a075b81de40fb807e107e301f94095c0f7647c33068c831a4365197a0fd5042f89d4407d3a1c250e188dce037681b980de20e3f1cb030d88177e0b464eeaa2c5c0c2a0412441f81198085c89e602470a7e84eb160590be2824c5a3416580b2a0b3e09d6085f1377e88cf3b730554055301544868443513a8b04004255211e008f204a01dad0400425521985155e075a077781f311f4e878e42a021240081a84800537298d8251419850cea066160f68cce82aa9d4584ab22fed0cc48cbf4330219480c98431d42ad02ad80f400fbb07e383f380f648f87444710ca50aa213b50fa90bfb4603a19500fa884f402a221c691c6c8dce037401c240e6d0592080285fe6182226dc09b809ba03a903b780f5007994797a3cd9111c4307028421c250e148dce03740fcad0e20056060c30bfb42a884ed479dc100512ac8bfb6172223d811ee047c047d01de40ee08ee7617b21544276a3bba17f686614603a32980ca80cce477721b810ad00bbf033f015151b2c071a45fd237380bd20e56174d42e003d883a981dbf080612ac8bfb433130a7d0bcc0bcf03b281e040fc207ed03fe03ff81efe87c8444710b390aa213b50fb30bfb4330b0ac0180e8ca6030c81950199c87d9437021b890ad004f405df819f80d02245446d381b580d580dce0643a14c80e120e56063321421174c89bb047d93b48200a2718157c422f42b4013d00a1087094385237380dd006e6038d01c60151c853c4246319ba14da1da00f0c07e58403040145fda17f90cc2c26042c082c1c1d760ebe077b81f701ef487c54ddb909ec180e8ca6032a033390fac86e042a8815a009e80bbf033f091511b2c0dce05fd239580bd21746154c09c6055f109b884c4992c46fd21bf91b9c06ea0384838bc0e2d09960dea86f646f7237380dd006ea038a81c601c2c0a764284213d0533c590c81de1faa839641e220fa90810111c418d211d908f084a807560773421f83763cc085fda19858492075403b88301d194c0619066721b810cfd078e82d6424220f2907ac17f68c07432a421c82b4013d069bea4544315018a59784d2da0f6c14d08442875a07bb23e19138c0abe20b5840d8845ec21943153f548200a17f956ea050850be2188009ea1148480901cd508248dce0246038bc80d42fed8412301e0f74c16b20778f8ea0778faf85df8b62d650415a009e805084384a1c291c2c8dce037401ba80dcc0e26039a81c400e7c071c192a0afb8653019850c9c8cce534706da83b303c1c1f8c0bfb4330a301d194c0619066721b810cfc0da7036b0321d6b98319a17f6855120f2907ac111c41ed20f4a4ed43ed42fed276a3e9e17f693b50eb10bbf20778e3095b16e13617f693b50eed40ef6d83040144ab2225c0898044d076701d551d5c888e0473a1bd50dec8dce0374038980e6a071008a40766d0aec057802922141028c4100512ac8bfb4330a2bbc0af40af720d22225c089a0eb7076701d551d5c888e20d3106b10a680c07465301950199c87594370213d00cfc2454436b03738190e8e1f63352b144757a4521138c073553b2851885fda1864603d06820c7c3dd9111c351f325905fe4331231780c6007c043e4a223832588dfa46fda74cd1b9c06e8070f8389c205685050a4b088e0c96237e90dfcb51f06e701ba86a341eea0954866142f20179421f68d9646cba1b310cfc0cff034081b141b6c06de065fa2fed180e91343c830d9e4369219f81a0e0d0669030400420a8209c51341784735885f65b167582138c14220cc48e8e6f3939ac48a4251b514f44520f9241985199c86750677019150ae40cbf5af0036e917f4867e7b9306e046e3a19f81a0e0d96034cbdc28200a17f90afc058102c102c18160e060e075d83bdc0f420fde03f9030380c1405c42064a14a00a52052a052b02b9c0adc057203e2a3de91ece855404d701782099c2f5c26150495188e0624088ea31383c060d9e436821fa10cfc068118c9a36581a5efd1281c807ea42dc103bd17761e0343f4304350ac008b70487012a572728df645ef01ba00e020710072b81cf80e820ba75ce2a2718328c19890bec3afc204fb03fd1b9c06fa0399101590950967b05efa37ed125d01ca12ac8c7e06fd038980e5c0e7e0743101710978892e0266817d00bb28c7b032c213d09b6c2fed0cc29e3846cb219f81b3c06e00372033396bc0316c180f095658b8022e80fd08bbb20358ebf011ce88cf025e237e91b9c06fa0723039580e8004a84254a1264091207d65c2102fe90bd205d145b7218d4328c178038ea40b846238313c189c0f6743f421550168c8e3a471f237381bae0dfa037e08a7a02b4ed15169e40b104d740ac82ec2176519ee17d60a9005541c8daf27c1776ff2e726885dc05dd8ff2d0fd0c0691547901ac75040b46604fa17a4805a2fde12ac86625c9ca122480fc8dce06fd01c540e34072e074301d1880b8c056425e229981bec8df74267024b80be806e80375017650cdc8e57038e019610ba28a87466f019c40a0c2bee0cc485f6037d039580e8040564254259ec0ba28dfb4497019450dd00ccf072f01cd01d0e065802fa8baf8487017b9c9cc255952888b8f071da38f9750486e806eb8391c0df804a94d9e813102dac25591bf4072e1da384bc831c82c7c5bf443dc4ab410050bfc84124597823380930379f4ecb01881cd4d01111274217e4200212a9101c095f1fe640429ff9a154201642fed3c3224b548b221b59180ec02d0f1b219f80c720bf7468b01a900d5206c502d50143016f68b7f461d0ddfc232417c4f1b4e73863488bb605df02eec7fe6c013200a8ac2842fc88ef03b681de01dee0781078381e181dbe8efb42aa014c0135c39ac7bad3fec20078bf784ab21d3412de39c6793d040045fda85f9100e080e12202786476001e5b02d50459110ec0c07436b228190cfc0c3a7de909564593017247318b14f5db5025b8125c04681cda215d9f8341e451d3c0ed6076b81e240f2039c679e51fbd4200212a90cc28be60677019e00cea1e5b1b20a1b591b5c8daf436c219f819fe0681034101a581b6c0d0e036f01ae00cbc85744327214d815740a0752ff812d9100e21da0c6491020954bf8b454f8fe447f843f8d02552c6610958fe960cc29d190322a33b87f583fb71fcd8e7187f44bc9e44bd1b5d85fda1985199cb9c3437021864186c067e1cc701b681b749af20800880602030a06d0cfc0685043b2b9f9ce3025e8793c0791474f03b5c1e3c0f2703c481e41f9cc23bc0e9a076d03bc03bdc0f020efe477da3b5960841dc60954bf8e1e87bf8c8da2bf588256b1989541b1a283b803d9c1e5e0ea7075303b7c0f68846c7eb50c9f5b0b0c4f088ea189019740ea603db03b7c1b3c8d9f4368219f819fe0681035b036581af406c6036081b883e548bee0fda0a4500b4aad760b983f64462783a980f6c0edf6fb13f5f726906614667219d40c9c32ee21f68d9646cba1b31661e1b3656aaf3ca63521916080084aa422481128236c12a90cc28aaf02ac03bbdfa542fed0a5c0f864c050c07892706968257012c065b61ec6153eb1e20bb805ea17f50bfa5a5d05fc9f9f99008295029583d7434bd0d328681068381b401b8efcb663488bb679d305c577d1040149eb85fe9bd28d3686cb2365d7e461b320b8cf412081a8480094505c51c889bfd84ab237e8a6e41001140ca627053f29e9c0842e9ee0cfc0cff0340833ec0d480d5706a7835780d440400426f014054bfe0a074206a1050104e3db34513214c913ae14360a60e62a31ce8a9e1af221b492f4268660c82daee79a0fbf212ac8476437aa37381bf429bd5705076603d483f180b88de8e0978845c02f7011d1098a88ce048b0412829707c4911106619eefa24e809a40bbf1eff8fb7d0a500a56052b819047bf68f665b5da21dd1a1c8681036602fe933160bd7718505cc02a80313c1eccbecc1c6a2fb510cfc100545eb8f78c5fd419850d0a0d96043b82fe90bf8b6bb46771ba39f62840150cfc06c806cb02fe93c7017b2080284aa42ff2198512f43e5005fd217f10bd2097e02600130417ae05f003f4a16207d048af6057b815d8154c055103e721f553a8a867e034601a480d5c06b6036b011b509408574445f0123814f6067805630adb857048538453721f110c888dce0326026ec0c620def0384838e81c8c0e56039c8142554e805d4430a013d8091a8c1e441b839b916dc86ea03908b4e8200a19853a8a867e0349035380d6c06d6036d036e809408574433c0adb8199c9d55432221b851b8c8631067f81a080d2206a6024a22b180a7c05b803e2214346f42852d1574219300c9c89bb029a0285d0e12870a46e701ba00e4006f807238395c169c05d445b7220dc246c12a91b2c8d97436621b350d9c867e067f81a040d040d07034801a900dc0069e06a78361c1b6c0d27036f01a340d723e061f060128111f6097e04bd823f8097c0b5e0236a1f3909c2057443f4a16207c2a07d55f1301ef156b8aba20bfc8a5e055f0271863748709438521c311b9c06e8037681cd40e300e3f029e22d190ca0754e14f40ac603e2214340a5a2ae803de22af856cc85f20cc284945f01033390c9c0ca7197d0aa602a881f390faa8aba02ba21591813412a912ae3dfb1ef19c288294014a814ac0a570321019041eccb6bb443ba1a150d0c8d0e433f033fc0d02068a06c381b30115c1a6f05afb8c2833f01a1410eebb5e1b2c867e036281b81ee443c7d42d43dda4627814c07b34313c1ecc89ae02f08d3f87300a67242cb016540df486fc51d9837381bae0e0f070b827ec50b42f58d0941985446e8cce463f817c45bdc2698e0b4f6d825541728ce1c12a90cc2aa7b0322a7adc18ec0cce4370219f81b2c0bfa42fe22f58c76413785374173079fc3d704268815c47b408eb603bc03cf81f7419004697a63f50d020c4703680f4ac49723efa0800a672437d237dd1b9c06ea0373037e81bdc3d4b42e50f6450812040a15a8bd1682002f5ed102c0817040383bed189c2776436b236b91b5e867e067f81a041b3c0d7606bf02fed17760b0f02cd22c7c603c64010d2c8d2f433f01a040d120d4e03680abbc3d6eb4e4223b3d5b47dd099c90df48df746e701ba80dcc0dfa06f70f52d0b940fcf4330ad39017762fef1b5fa19151af68c76381904005e9ea3cf808082672437d237dd1b9c06ea0373037e81bdc3d4b42e503d19189cf52a5a9410060cc28bbb17f78191518ec0cce4370219f80d740d7b06cb02c3c4f7817f20bfc86625e98218b818bc0c5f0318019b40ecc0f0703028dead36f286c67a328c471e942f4ac189c3efa0802ac0b42e53bea89a1899c9594006fa46e701b98564a0c4f062701ed1142e8a165d0d2b8c40ab83e7a31fa39561e88a10010954844a044b0934d3bb412a97a1284ac13bb21b590cfc06e0111e9cb89e79086c40954bc5b5e5a192d9541351b8200ae5751c2e8dd7037e3cf78200a1cd50e708dce037681be80dd804a942542122126d41985159c333a12ac85981e760f3a509723c5b1e4f0956425c0f16c78f4f3080f2c079410bf0f3881e2c8a5f799119c21cab01e490b9427781e6481e29153e3cc8429703c5d321a86d6433f0f2e51576057442b31b368200a255912dc046805f38ae09597411d25ab0e35242fc079242e50b2815ab038f30f153c3c44bd3cbf852fb9608255263f4096c85cc7975045c3845217e796b190d436b219f8342472e20be4c60e121c04a946fb21ba00e02217e07f32f2a108b805ee0c6d815387cf412a91fcc845c02f701315156e057442648f1fd3bb417718d2410050bfcbc5b44db813700ea40ede03d001ea0181e0c1607a3a26b8791e217e0f4b0b4f02e50f20079142bcf0f333c881d412c0b82a401550154e05520797a1e711e76b90f74bd05cc78f706d6433f01b000b4a920a0b103c6f42a401550154e05521d4d23cbd0f388f3b445d0e9783ccc255975043afc1e30a14c008ec8508445f01c2536448dce031e037e8222c3cda12ac8c7e0d892315d1b9c3a7e1cf5040144ab217f97878881f044b81130089c0ece03b501d81135c3c3d42e5011d10dea86f646f7237380dd006ea039a8391c0e3c3c3e42c4016890b6c859527a739de0bfd217e0ec5040144ab2f07d082008f6047b823e80f080f0f03bf226b8094c86fa46fb21bf11b9c06e806eb81cd41cae0e3e073d0f09042fc3bfe0b9405881605a2e9d2290a6aa12ac86625df1a1798179c0bcf02f401fb40ff8066903fa226b842fc07f842e50efe00bfc8c7e02c40e4e509103bfd1e00a37381c740e46073d816910b688c1f18dd0401437301cb833a8104a14be1643445d01bd93a9016d60a90055405538154872368f6e43e8a1f650bb829e543188e9780b1028061eff10a008459a519ce72acd833f06a4845b01220826485f87fb425590cc4bb5e42ac81568156c0fbb07e383f3812ec066a066b03ef9135c3b741de8a172842fc1f82080084015dd3812a10df48df6437e237380dd00dd7037301cd40e300e3e1dd8a1038104c3b9342980297c0f648f7758d12c16c74f68422054f8e6380a02848803e6a26ec29d410050bfc841242cb01689168e8611060f21880187cc2520930049903ea2ee4d0a600a5f029701ec91eee8f8742a50c16c13ae0ac60a8f064350a028574436b214418ff4100518fc05f61dc0a1654164c217e03f02ee1c082486e646e73b7782ff24281753888b6060f84e244774100576f28dce03730104909100b1713b984a9863f017d81c6e0e96067d0afb82a402bd80aa80aa702a901ec90f9a87d45c87885f9db441168162eea0e0fc0a9e542e5016200c623a5e07bba22e875068b2653b1040144ab217f9135c3b4442c081608160e07e85da3016891c74871e5d41237380dd40af606fd01cb81bdc0476425e21334125c17620b94217e0fd53a775d7583fb80fea217e07f32ebd44cd43afc1d97899c90df48dce04ab237e80978892e025421bf11bae0e7a75fd04aa44ab217f90a6013431bf0071d04ce486fa46fb2e8891b9c06e80373037e80e5c0dde025e21318125c04b6455d8ec3d116c277a424401634099a083e5964a30fc187c176a080285fe420921194760c8612028283079187ede7e0a109052027a83eb90f8c8a9752d7068558388d0e82ff231f99d8425590dea8dee46e701ba81bf40df735c9054802aa02a9c0aa407b447cf23eb9721e3a5e1506b91d85fdae9d842fc38f31d4f21728757e39941d658e6b033843add4f1487864603c100512ac85fe5d41012a10df48dce037301bc41bf40412425e2165808ca05a24217218440c40582e0bfc8662464b0325c0c0c060903dcaea590aa8053002cb0e6d883cc10050bfc840e045b0162875668606030481ee575340530024426ea82ff2e6b033843aa91d41016890b2a160b43090a41d3394152015ec0aa702a9023b972060f5f43d82b5214ef0063153cb0ff61cd607b5845b0b52047742bd874f088ee504a073c8200ae650082486e646e701be81cec3a7809511a2c35450e3a438f237380dd406e606fd037b9cb0417280b1408b61c8308ee84ab238e91c7c8dce06eb837e80df86b920800840d49ab8876863f39b79d3aa85f9bd5ce9bd1fdca17e07fb2b2817212b02e74aa8548057b01550154e05521d33a85f9c8041ed11f3c8fae5c878e959169e39045d2f0a4687bdc2fed731c89de0dbaa301d73860564152e86d090bf0fe693350e84c42fc04014255225591fcca672437d237d90df88dce03740375c0dcc0dfa070381c341c4c0dde070b812f1098c092e1d112287c31fa305b0d4b01438096c8abb1d0d01ed1153e3a1f0209220fc08ca399944eb0de7d6fc0057442b10ae80133c87c645d702b1856fc3eba1ef68a5f045d28db820022098091008b602c6b9f995d3891841f5c87c6454b82b186fc015d20bfca17e1cf08e7d90b2a0c1e5547810010b9826725c840e350162c0df65682ae4010b48b9cd437402a7c60b61a9604730209809100dde0206a20f9137697fe080285cc13392e42071a806fa45a3a2d19551e2d055c802373808e20b17054f81b98732804125bcfa20fc13ace6660bfc85ca1cee041903aa62d1e12ac8e3a438f238f935428dce03750375c350e0dfa06f701bf008e899ab097905dc72270401437d21bf11b9c0dd70373038f8ea3ce659c8b431f87326131617f686614603a6dd55fc8367a080086d646d7a19f80d020cfb03512a2182aa0c5786e730899cd585fe8200a17f920e80412424c0233830688620307105545cff06120308883e8200a255918fc06e606fd0381c0e400e4e073f01049097885a605978233817ce2d884cb30400582d86a58b5fc21786344ac2a0930e37a17bc915608b4c57e0cc48c7e045bb0b7982d81378280c10050b92e37631928709470b2385d1b9c06ea06eb837e81bdc06fc20db3971114f099a84ce486fa46fb21bf11b9c06e806eb81b981c1c0e17071f0e575cb3c37e90dfc9d3f06e701ba80e0c0709071d01ba41cdc0a17450b22d195c620b16058b84ea85df37f084ab223b95a886fa2080285fe450b2b3b450bc12a9630a2a935f8106b64ce006b896dc859c8200a1b981c4c0412427a8a4f82f10fee82ff22af8138c04891baa228dd1c3e87104388a37380dd006ea0373037d80e14071902842c6c40c40406a088a3a9e0952affa0ba50412450f022ec28c41985551e2fef5575040144ab212a50df48df646fba37380dd006ea0373037e81bbc070106f70c03411ce84bc423281049138ec1b21ef6b90d0f7d0548634906d6436c219f80d04a9d610bc31a256a90cee0c8b05ea0ce10bfa85fda63c4330c1771c82424b9840c1661c85cc654322ce3cc60841eba15ec0e3e4d40b90186f7241e82d142a7d8d242c986a06168a55d412a65940076103fd01fa40f4807b547df83bf81fde0a5602e2071d4189e31a25c76a19f80dac3641463b38438200219851a2c06bc036001b140dc006e402d28e1bd199ca48245670159808401192125cc5467108aa38071d21c795a668dce037535c0834001b41bde413f80a6038ca1c61210050bfc89b7026e01e956f76142608028956444b811300ec485ca1605a41ec23ac100512acb7c01c46a23bc11ec08fa03a601db80ef2077c03c103c381dfe85881605a38ed0e3c8e3e471fa1ba00dd40dd703768395c0e820dee037e01c3058d08ba742f4817b40b883897457b815502c860ed743b921348177c052a706505fe450ba7825184e04d205df01945706489c6029507729bea01d840ff407e903d201fa81f7e0efe07f7b87c8200a17f90b488b47458b82c58164e05942751066142e20e0e90a52052a0573815b80ae40f8e43df2e1b070dc385617f5384e0cc3307942aa21149c2f244750c48064106cfa1b4119fe068106bd01b180d8237d842d282fb95aec1985709a351f10be264b0222430791c24236590cfc06bc036001b140dc006e402d28aacc667415500aa2307907d7ae1080bf885f10ea2a19f86d82863936eb0bfb46cb21b310cfc068106cf01b78276ad6f238e819001bf00e0c50a900554183c8df618d246ed93bcce0387028382a05fd270241b2c936622c9307944d7099c969fc266a09a181be947660faf450ba28591b9c0f8e454b81b980c780ac61718819150ae88f9f455d218a888ea18901b3c867e06cb0df545fbcdfed223a86241bec2367d0da08bee183ca33fc0d0209ae06bd01b180d82267242d288ecc56ba863c1f1d37ec1beca18f01f1cb7ef4384a37381bf4192c09a181e490aa0c6923e480faf454bb1a485f70c1e5135c26725a7f08ecc1f5e8f8e456302a5c0c7829340c8b06b6435c219f80d040d9e037001b60e35cbfc1223a8624157c217c4dbac100512ac85fe42e50b281581685820583838e90e3c8dce0375037e80e5c0dee0c96011d9561084cd026605d882ff218341e1e2ca01fed18e76f55209358170bbe088ea18900bf886d04dbaa1a041a5ede6617f68d96433f03678552e8618180f05de6f352fec0cc51a19634537a402f6217f10d928cff1b2f276d34252feb0cc505f2132f0550197d067e27bf0401437301bc530141d2819cc19ba6f2ead4209548be66d7524b94bd12db98200210300ea20f5702020203c6e9037866efd054802a882a981e748f375249a2ae924e41985199c855002360313810ee0c766c7505660a4106615ba2833396edc37741bb801e610a5410661b9e31a682a401544197e8ca71e75375302a8376c8294831dc322c19850f348cbf4653819480ce80f3a5b5da321d0ad004f4042f018c469be9d3f10be22af8138c0709451ba3738116e06e6191a2b7e958f2387d0e208dce037401b980e6a070a15922cf19b5da191514ae21de188e374505cbb7408330a14a00a5a06454d0b079a9b9b81540197eb0264330a19d00c8a8c8742950c668330a2d3c6e460550065fadcbd10bc19d16d7306615b90a33390ce836bb4322a21dd0a52052a02cc01e696de21e620cc28a57367d066142360dc750aa0b5a20cc2b6bb4322a21dd0a52052a02b7015c8199c859803cd21e610cf2865203302329c6e0e0f3a42a8815a009e805b86e0704aa44ab8125056be92b2095484b642630dbdd0a68064e42c28d8fd496c859a42dd024ec4cbc255948a8b2ee06e7064b06d8c12f2095489564330adb140bf88d9646cba1b310d9a867e067f81a040d040696037001b501b6c06de036c032fd0cc08c8743290333918cc8ca705a782f5c0bd40f3a425b219390aa20568027a013180a6824545977012f10b700dce0c96022dce904d7803c7036c1433f1d4586d381b58e42c100117f68afe057f859a82a836b9976584b682002d4506b6a35e21afb8da5c1f9e0f461b08a36590d98867e034081af00d8006c503720349c0942b6a11af822138108e35d70b8104aa56de01320123c361744c70164916fe9c011ae605a59b48226bc0f44361146cb219f81b3cd85208008bfb5b29a311c0c8a8529052b0295c0adc366c420601d440edc0f3e03d083d380f520f5702020203c0c0035fd56c581e91197eb6115ae6236596bc00ca7033f09c1d57ec86bc036281649b0bcd84508008bfb46cb21b310cfc0681068b01b000d8a0d9e03720349c0942b6081b2d22bfc0b002dfa0800b60b02d282df916fe884e02f935f0820022fed08d8363b42bf02bfc0b00075e03be03ee81fae364107b3214c0111c36020f1c0d4103f4c2958189e19160bd40b5e42d7218c84574d84508008bfb46cb21b310cfc0681068b01a580d6006bc036001b141b3c0d270250ad85109b209b602020203c0c0035fd427f012a90b24361715fb212d95a64852902b7075ad14fe85a54653b5cc825521320131c170217f6b5bc4f1fb5cd82fe217c4366c867e03490d6e58d1c2fed6b989c01180f04004423b57c8200a2d1d0b48859648b50d96433f01b140dc0223d16f7040045fda136009b20f2e452b0500835021a891a8c867e034081a080d2cd522080084aa46cb21b310cfc0681067d81a581a4e1931081b0c0746530cce9addad72557c436e94b02d51a0cc28d964366219f80d0206e0036f033390cea32fe0be235ca1ae60d73417f49b36433f01a480d901b3a0bd92bdb0cc3066155ed9e3896e19a7e852b0d6ed33900d9e4368219f80d0206920697b1a38373037b80824845911dd111d197f0a560c73b1a28330a1a651a0e0dc7369b35a9434b21a650cfc0d0706cb0371c447a17f21674859c420d02138206c10010cc2b5461aa60d5d46af4840404078d63156648c4e065fa2ce90cea359715edb1a393470d96852b35158349234991a4e867e067f81a041aec06cc05fd269bc17ae2c3e0bf8a70746cb219f81a2c06c0036283138167486454643a14a414ae357c05bfa16a02d2c12a9131c11926ae22b5002fe22ce96acc167208008bfb457f02bfc59b4ad401674859c4322a321d0a54356605fd2c68d16ae281e1a4d040046cb2365d0d98adc3033f033fc0d020cfb06bb0349c0944adac020d0b0f82ce216f00bf8a7601b2d08cf27750bfb55a8016710c3405bc05fdaabe0603c35f91afe8681034101b300d28d42e0dbc8dbf43408341c0d9806956a17040142e4859055432aa38037aa2c5cd284100555a81d3f10be21c250e148e1646e701ba00dd406e606ef01c040e54352302092119809ea08e74ecb04e91145c479a138e9daa09548bd704bd85b0837f274fd0dd40e6e229127a76a2d07090374839b8229091860b8c0628634506d646d7a1b610cfc0681034101a581a4e06cd18d185fc96dcb1a3831409e9d782426b8154e265008ed0bbf5941071e504a112e8200213814c6c9e160802a2bd1a77967b8413845885fda3f5821f698de180f0bfb4330a301d0da0868103710b0fc667412640df88dd7070b82859142e89ee04f78cb242094347c1abc6352189c3f3e1e5c888e565b07f6444707b88200a25590cc48c7e02fb0751063ca1f244c9601c250e148e1646e701ba00dd406e6038a81c6848a88710038e03a5c14cc0a87591a0239d085208cf0209212f1138e0560051ba2bed0cf40cdf19f52634080104aa45eb86dd517cc12da09548661425a81558155c0aaf02ac01d681d6e0eef03cf03edc0fc804ae025801f310a9c344f1a4f23138189e07de43d8a223996dcd16468be84fe1a0c01e390b8833dd04d70d24c0fbc844668ef0bfb45dd8d1fc4f4e2f044340836bc0c8ab481433f03678180e8619030d032fd0b388dbe43410d7f8350035ed78142fed19f68d06433f0341c0dac0dba0369156d82cc0d1a468d68bb60c62212642cf68caf037d237380e2a071a4cfd34681a320f8684eb16df85fda6028180e91291b3d056805fdacf1d1b9c337648a907b1596dad1690b8c088e0fbd32cf565d0529052b03e190f628568027a0cb6d10bc2b2e45df333882ff2311c0b88340f44eb0188068888529052b03e1909e81ec6678032cf03c72d0d40f6284f407c32d0e522908735515d8e6e83ef22eec63a4899f67f3040144ab217f918fc04fe0b05a18480c2209ae0b6f818b11cec8e77439e237380dd006ea0373037e81c1e0dde06f705b30082484fc4abe09de9119e10f4107d04d205df080410d6c8d6f433f01a0419f61a195dbf0bfb59d722bbc0ad0056907c3214a4678032cf03c72cfb00fbc8bbb19fca6028180e93dc4369213b01a0e1145468327a783d8a54bd663289a610082c7490d6c8d6f433f01a0419f60d7e18da2f0082cc0cf7c0f629148439aa39b90e708dce037501bb40df406fe0376331a99ee824e99ecc26984020b1a253b406b6915e8cf1d1b9c06f406fd01c540e340a6619e501519125e33c646f721ba81beecc6a0bfc8c3e02f098c4837d167b8200a10492af808e744772172446bc21786772b32b03d8ac68909a404460f1d32cf03c72acb80bfc8c7e158ba1b991b9c0e76031621810316c17f918fc334503d8a2958673a885e18d1213480f1c8446158bacd3d0dcc860406e7039d8316417f966e4859819c688041634486b6433f033ec3432078e44d70ce110bc20c3e0c2d18a982ff2267c09a409a603c72ce11187c337745db18c4922a237380df43379198d237ed0dfc86e80375038d80e2c914a1b9ea4591bad0bfb4329032fd1b7496470dbd040144ab217f918fc07de596781e396692899f19a7a18100c2406110316239d91cee8e7a46e701ba01bae06e606fd01c540e340dde037e029982c288a87424b024bc128e04bc42092116441f417f918fc062d4b05a39d9187c94164020b1a2435b298f13d3c13f8667a32fe19770cca5133e229e1906878e842f0ccac0fbc8bbb15972134856488dcf46eb21ba01bae0e360717029980a888a8743290123958dc4521274c914665fc32ee1983014211376331948a421cd50e708dce037681be80dd8331a1904878e82f12dc983ef254bd177609a60acc080410d6c8d6e46b7a1ae10cfc0cff034081a081b3c0db6036f01b60226819160e128dce038a81c6814cc0a874abd012643c7414a40a540a5707c323dd90ad004f41977064b02a5e862a08a4218a40e6a941b06e7114c82ff231f81bf48dfb437f237380dd006ea0384839d81c6c071607370142114cc1148030901511187c315a63ca327d03ef21718657289d604f7013d01f0c8529196701e3909a4c836453c152f44d30cb0c63a41f32080285fe44e701074183c91bc094b0401556d0c6e90e128dce037301049641a078e4487b2a9850b21c251c2e8dce06eb81b980df8192c0a97a269814ae32a8590681e3909320489094b0499094b07cc594501e395b928bb602a703138402086b646b7235bd0d7086b9433f033fc0d0206820683833ec0d9206de034681b600d9c2dc803302191917f488de4326aa8982ef010e00a9a2010435b235bd0d70867e034081a0819f60d270346adc598fe81e3909a4192c02e20c8210e12870a470b237380dd006ea03730381c1c4c0715038d01cd40e8c0dde038801c600e74073e06f701c70641a85290295015c81f0c8f7642b4013d03ac00bbe191722af8138c0afb5923017f90cc48c7e060f2c8d9080285fe422d022dc6468041255bf211980c424db608028956433122c580ca00614429e2337c0918091703372104909788cf60233012684cf428dd19be18da08028956422d022dc0824849a097904004200a299848a88a87432901238643e0cbf46dd236fd0cfc0d07067d81a5590b410010802911d46cf21b490cfc0d07034903418094284a0447d81050081a883f02092271c08b4634664128550088ea63b900841540abd47c90142cb1ba07c3227580f98852902a6880410d6c867e639d229e02e20c7d10a52052a07c323dd93e4885e1222531ec4373237380e120a1658dd01f3163ccc76a63d4aee01c2f0a164cd081f31639689a663b7040142ff237e90dfc8dce037501c240dd20e6e15d18a1784eb1bf998e5a1b991b9c07090f92028591f0c89d618e7219f80d6c054e40210bfb46cf054d48d542fed0a9c2010435b21ae10cfc068206cf01b60223a064542f08b7250df88dd7070b87c918d3c17f9142e8a164cd0a139813de4e9e5b722dc810cd078e8200a27180a1089ee02092243c4efa8a86094b0bfb4296854587c34154065fc1785556468cd553cac842554c065633e879e601f302518028c178153ec5ea126e104a0c6228da0dd0373e3970190b39791eb7096d1a160cc3058852c3040142ff216040b04317f1ef5229e426a837ed6018b15143740129009f206f2085d04610da2ab538e5c0a070e5e418e4163e2dee62e01faa0bfc86624317018c0c65412a9339030781834812d93f682b9f45f302fdd0b98c5ba14be04465a7d0bee0e5c2874831c0329833cc2fed0dac8daf534f219f80d020638037201a880cf2861c140d04e8107d095658a8a12f1162e0dfa46e7309d82ff2198918bc0630366f0ba742e9219c05efc10052074255a080285fe463f0c4c909ac192c5699837e91bf686fe46ff21689168e8dce037401ba81bae0b16058b839d81c9e06e903910315d08248608030f023380b4c170a614c312b02d121c795a6686ea045b93688200a25590bfc8c7e058b02c5c622404bc445b823b90dea8dee46e701ba80dcc0720072701c7808248b4744670315d0c3c05c2430405a68200a37e90dfc8dce037501bd40dd204764467041285df0e9e8200a22dc0ac03081051ba239d1c3e87114233037380dd406e606fd0377c2236104a080285fe42cb0165408248c1e4274020f9412c0ddf4378299c90dd40dd7055381c080e22072d03a130cb8200a25590bfc86ee037d01c001c3e0e3a072b039ec0e80267242bc02a9c61820b4642cb01654619604bc437f21ba80dd20e6e02092307908b49dca0bfc88b7048701299098a85d605ef02e9d0ca28c273b5109564331231f8162c0b17059d8c2d0097888b7048709a4d098a86720c6d040142ff237ed0dfc86e8037501bc80dd20e6e0209230790930046604fb042e84ab239d90e788dce0375037e81bdc04bc445b88ee8200a25590dea0e3a047721689116e045a02cb103a8200a17d80dcc06f103970399c0824849802ed210b9119c17d6080286e603970104909301766140e8a0644df97a684ab21bd50dec8dce0374037e80e20136e09790bbe0f2506614ca2a19f80dac28a60322a4199837419f80d0206e052d11b754677a69082c6883e82e60a8e551b41a590d32867e068381b581b8e064558170646852fb05f85df0789845b851882552255c153ec1060d4086a2433f01a041b3c06e006d798f482ff219890e6a0746060f21958337425591bf40715025e28a7814ce092e13008a7785fda3199180e93661b4f058852d319c81817a1a040d0006a20368036dc0dbc0a07450322fed180e861c1453219f80d2c06e0136f1f2a86d7a9088330a1a80514c0a075813233bc19dc26bb50e50cce0cc3040045fda136009b20502435121a041b5e301b0c8b09575f830a9f063b268d820022fed602284d8026c81e780f4c2ff80a053005180722a7d801c2a7d7f541179500437e90dfc8dce037501be80dd21998129f10fb454f99c885fda80410d6c8d6f435c219f80d02068206cf199086fb21ba072bc1a810d44867e034081b800d980daf153e86458322a1b610d0406cd3a35066c0336ab868330a672017f485fc53d12ae7d0cfc0cee224f0bfb4330a18040c040c8e0647819200c920664033281da40f0a0f0e03d601f980fe207fe07ff82ff8198c2e90427f0bde85f8c8bb6054f819795bf8bbfe5f1e2fb942a4019795d94bbfe08d8b67a0d1806c8036b098e811bc864655448bf784ab22a7c0cbc8dba436f236f95dfe867e034081a08177c0bbb034b01ac00d980daf06a301e550fec90b74322a281912f40c6f031e027580f94852e04d7011184ce486fa46fba37380dd40dfa0703837b80978ae9a0e138995d56e4bccd5d228a9f032f22eec0bb82eca06dda1b790fec8cff034081b240d980daf04d7011184ce486fa46e7037e97a0c21785e688bb6025522559177c0a9f032f22eec0bb807955765036e91b7686de43fb219f819fe0681034b01ac01abc06c90366036bc0c8a89ae133921be91bec86fc46e701ba01bae0dfa072b838f81cf42f41085ba25e80978a65704970bd1417ee85e9026082f5c4c8c07fa42e501621782c17c05704863c046787ca825522559098c0957025e224385e7205f217ef05e902f6241980f8285604c632f32454faee1825522a7c5e4e07954d0ca21bc087206804340834bc5b3c12da5de42ef80255219791b748dbb436f219f819fe0681067d81a581abc06cc13d3812d917f487f642f48130417ae09ae03fd299180b1005ca0254a37d90df886e806eb8395c1c7c0e7a14d505d48351035f8140e8a0653d804008255236e90dbc867e034081a585da812da0cbc8dba433f033ec4f4e05e20fed04004553815484c42865e47d323ed90ad80dba49b2a19f813fc0415067d81ac0081a84210a832dfc0cbd1a812cf70400469381a88094484a14503a2819083298120954869206cb19a68255235bc0d980daf05fd219150c8c84c113af057482362d32825522ef81776235f42ee019790f2a8dba46dda1b79154e0552033f033fc0d020fa647db21a580d6006bc0362835781aec0d87036a01b301b5e267d0322a31995d48a67350a101320131c059205fba16a82df412a9096c8bd7055d0990817ee8538458702dd812f62d7a12ac897a05eb812f117ee892e02b50233c0be0267a177c1e560f70adc703caa155056502e4745db0b9f95d02a29e437f21ba81cdc114805dd87f685dd81fd94cd445225cb405dc1339299a80df486fc46e70375c0dcc0e1702980100509548a17450b226ec13ac2e3107d3215380cbc8dba46dda19f819fe06b0068f8357814de853942b6012f8120e8a7f0413066747db42be8453c8dfa437f274fc1b9c06ea03e0a1c240dd20e6e050ba285913762e3107d3215700a9c13640cbd2dfe170a2b8c915f4229e46fd21bf93a7e0dce037501f050e1206e907370285d142c89bb171883e990ab8054e26cb2e2f197704014ace05fe8255236e91b7686de46df219f819fe0681034101a581aec06cc06d7835fc17f485fc4322a17c8096c8bd705eb01fe95bbe05e002980b4104f781fda135c2dfd065da36e90dbc8dbe433f01a040d0406960366036bc1afe10b745fd217f117ae07fa4298099200fec85e25a092df9465da1b790d0206cc38510cbb46dd236ed0dbc8dbe433f033fc0d020682034b035d80d980daf06bf842dd17f485fc4322a25e817ae0bd603fd2b72d5bba07f653de21001082c2c3e0802895648a4217880e6a8e6e439c237380dd406ed037d01bf80dd8229e025e212a1095284952e1f264816c587f693660401952e040082a80b6c96dc4237956b2ad4e1b2c86cc433f01a0419f606960693aa85825522658131e9c1e2a2a10020cbca60b46dd219f80d2c05f2216f04aa44ab811b05b3c85de16d406608200212851674884e4a45040046dd21b791b7e867e03408341c19f606cc034aa61385fda19855a648c4716c523238191e064803b483c380f5807e603f881ff81ffe07f655e2a91380ff485ca5ab12d8407a32d3482b502b5c0c7c2e1a0bda175208008bfb4330ab4d1135e04d8026c81d440edc0f3e03d083d380f520f5716b301e9117ae0bbe02a802fe938120d964366219150cfc0681037001b78199c8674197f05ca16ac03cb9153c0501435021a890cfc0681037001b301b5e064545df2a7d8200a14c0111c1148439aa39b90e708dce037501bb40dea06fe0376064b011dc90905a6d06f54c94a37380e402d3a08028a5f0477211d908b40465082505ca02d1238e90e3c8dce0375037e81bdc708e116c104a0b103fda0aa0b3065954255a59fe8548169722efd69641fd81e8cb30608008bfb45df0b41c5a4684d8026c83d5857c8b46217f686615660a323c0c900769078701ff8578a855116758fb6820022fed09b009b602020203c1e5c8aa6079ba23f815740a6e46af233fc0d0c0d2606cbabf7879f01f99660c7ed03dacb02d0b1005ca0d16222d884942fed0cc2ac73454b0b3190c040c8f032401da41e1c07e603ff01fd9177eb3ae080285fe4c64a285909c809c72b350400425522ef8197cabc546dd236ed0dbc8dbf4298022380cfc0cff03408341c19f606a406a7835bc0d98069505fd26ce9489c04c004bf013040ff484a042ba2af3809200ac603e0a10350a1a0415144d2cc35660a2efc7a34b2085972066145df0b2f11b2cac3738190bbe161fabc8845b2603820022fed135e075103b703cf80f420f4e02020203c0c000f464797222380a60b28a1c74871e46e701ba81bf40dee025e264b15074b25458eaac0b42e5038e90e3c8dce0375037e81bdc192c0477222d8d16436590d9886ce433f01a041a0e0d16035e01b140dc00d0e069381ae40b2408770330a2ef80944ac64199d040045fda13f858e884d8026c8b1dd0d98868103510313c280caf69189e78c63f681e92177cb0aa58d68bb602a802efc0fec0f4616150b0fd601c198558508cc658bb040144ab223d811f4aa4609548661425f015d10acc0cef033c21a9820022fed177c0550161fa26bc09b004d903a881db80f4207a907ab81010101e0f3a47a32b119189e050153c101a89319a17f21e5cabf6044702fe958140bd7160587a4825521985586e05fc45fd2aa9d0cf004c12a8b066146cb21b310d9a867e034081a081b3c06de036c04474197e86740c8b0c4f15cb2b1d96120b089191c0f5757bb07a907ffabdd85fda198557da84fe1601a323c0c900769078701eb00fe207f647db22238177c05501605032f9581606de43fd21a0417ae9da60b946b2e1c748e3f46e701bb40dcc073503862ba78330a2ef80aa02bdc420021010101e2bf60d9b219f80d0a0692043b9b3a86cb21b310cfc06810348034381a4e0494043b84a1820022fed578a055005df0af7509b004d907972313c0a0286a04351219f80d0206cc4f2f066155e4270306cb4100117f6abc8426c013641e5c8bbe02a80313c4f2ea7610a030a5f02e501620117405a448492681c71d419850aa0190356b70bfb4330a1808191e064803dc22ef80aa00cbe46dd21b791b7e867e03408341c19f606cc034a86864d9d436590d9a867e034101af00d8006c5036c0ad750c8886320b4b040142ff214c031928a1644f7827b8dd6c14b829241985199c86e04371219f80d0206d00c738a298dbac686519f686804683219f80d020d07036b01b880da418e7367f04014282827b80a78848c082505fe460b818301d9cadda12ac8dfa07038267825e425591bf4071a025e215a454746d14432c889f11bd078455e107094385237380dd00715038c0299d591c12a917f485fc426006cd90cfc068c05bd046d8384a1c291b9c06e8038a81c6014ceaa5211fc08ff0c9d1d4c08010a3b0a1b0bbe088eaaa782002128509448847550d04460dd3878a85c7046e82e20bf786270ebf925ca36791b3e86d0557c219f819fe0681034901ae81af60d960348834bc0dc40bfa5598810010954ab3244ab82f5c12fc1b3a449fa2a5809288402042702c3c59b463b0255412a90cc2998b340d04450f1d0c4e1e8d0fd607f3a43ed31bc92e643061e561e5c84450f110c4e1fdd249e08030abe04e30a768250a6ce8099012da117428de14ac1a65553d0cbf4250a36fd1a0e1a5649701006171e0b26168f040144ab2225c089a0ea74757a1d5514bc09c6055f1d9e8dd3811183da4100512ac85fe42c0816081d7c0efa03f421fa91ece8b4642980172821248e3a422e172486cf21b410cfc068106cb034bce05c2fed0c2c6dc6527a1fe608008bfb426c0136808084d560910090e35430abb02290a268200212a917f68816040b811e008f20c07425026fe86cf41c341c4c98260df486fc46e70375c0dcc0e17334306f546f7237380dd406e6039a83859230cab190dac86d84e04a19f80d040bd754eb06614322aa9490c700cce437021b890cfc0681036d036e80da044d20bf886454677033390dc48681036811648200217c418ec2482433ca2ded194c752a0bc01e460cfc0d7b4c9108ba04d726ea85fda9e5d0cfc06d606dd01915197e861954a5061a0b3919c802fe29e654f046fc20cfc068103661a6f8330a1b80329c6f56138c14ea0cfc0696096d05d242c40eff86cb21b350cfc0682037001b60d9fc12a9098005ad0bd9082e081b04aa4ce819d68d07233ed0d00867e034081b594844198533b817f20dac86d84e04a19f80d040bd603669a6c82c427668200212a9330e2a650c7a21b810dc48dc7433f01a041a0e068c034001a64cbe41001095486d6436ca19f81a0e0cfb034b19888340a92d821a1b5e85fda19850c8c86455529218e00c340cce5347260885fda1985180e9b7546cf233b8df8c17f9111e1e09437d237d90df88dce03740375c0e6a0e57070b838f8174e8a17450b22d19184e0c46183d04fe541b05940467107d879f81e880f4a8f4f15162639d0da08681150ea34bcc8042fed0cc2a17e4c8026ff51a5e869943408341c0da00dc731e325ff081b217f0c8d064650480b5f8c73a36790cfc0d963f69095642d2242491c74871e445b837380dd40dfa06f7012f108d011da169e05e006278a09d509e291a42c40a47c537e877c03d12969830f01880527c1580121ca76a17dc1b36463b0b7b8346036580dac046d531b8bf78200a25590cc486e606fd0381c0e8c0412425e219b90930046a277506614667231990dc0867e1b4f0646436b21b610cfc0682035c070390ac80574549a22ae8d09417b8262c309c328c17f9539c8dce070f838e8146e85a442d1218480b2a582e0bfc8720039a82d380b6c9a0b4723a1c990dd006ed071d81c480b448a3742ca963f94de27adcc8042f9c25e4100512aca98d447b023dc11f4044614d20253d1bec86fc43740375c1cae0e3e073d02e9d0b9405fe463f016890b488c3f03080c5782ff22bd815ee05780553812991bec86fc43740375c0e200e5703a0838f80ba48ba742f6819450c200c27031a0169116ce28de52e8867e036b019190c622975442f0a5fd4b4c15e815f4229e53ba8a37845d841288c4229e8200a17f9136e09ba052f826b811741643428d26e6c37b4a299425436780dc0296a43d501985135c044614a1a339c66742b182ba4a57d4b3c11194b0c36bcd9fc1985199ca9360322a17c44e0aa4d20bfc8c7e52b905fe463f0217814be09ae045d017282c8686f5437b237b91b9c06e8037501b981bf4071006fb81c780e7819ed42d1216910af00c3f13e00c57859302e3c2d14198914be1643549321bd50c6aa4820bfc866243170317818be063003029b7785fda18e0603c12a90db09cb8434101ae00d9a29090ae904aa46b781b280d98057445fba13042f64198914be1643540321bd50bda0dce3f850779079f83f184fb02612402128a91469aa29c520c064645dda9128330aa43c66741f794884a068c804a11540dc12a90cc28cef0677015d1397884c117ef06e2367f0488209704004200a1b591b5e867e0340833ec1b3c06a213d381f780fea0f4703bf0297c135c08ba146d8a385137604150206a20fc084028e30209212200b1a083e4377237791b9c06e806fd01bd8e8bc1b993a5e1ba60a028bfb4603a99c913bc05521f5d06fa46fba37380dd40dfa06f70239d117c745e514e0bfb5466819190c8aa864509506d646d7a19f80d020cfb0351035f8140e8a06534f2100117f68615061d0277c13bc04ed0206a26fc106c106213b783d1c1f5c8f9e44d7022e80aa404890254a1be91bec8dce037401cd40e20a28610bc288945dd8fcf85fda1a800dac0a06461b0645820022fed0bfc86d646d7a19f80d020cfb0351035f8140e8a0644dd830e813be040d44df820d820c40f9e43fa82af8183c8634146f040045fdaa1ac50e886d646d7236bd0cfc0cff0340833ec1b6c06a2036f0281d140ca84a430e0277c081a89bf4d7906464322a19854c24284a4633280400c701c0c1b4f0bfb4268013445094a85f03232191518cc8c36036a2281919fe1a8608008bfb436b236bd0cfc0681067d81a580d440d7e0859a7849140c8c3a04ef89eb483141e081e9e0ff7142182eec7f3c2fed180ea69e06cf219190cfc9dae36b419160b102840141010fb82ff2267c14be08ba0223017282c8686f5437b237b91b9c06e8037501b981bf407350388037dc0e3c05a442d129969187e057813e00c1e82552198550428bc702f20a0805fb49ef940bc365d4c201b3619fe06d418cd067e03701b3f834ca341c1b8e6cfe0cc2a7eb1403a134437fa9900434b21a650cfc0d070364036581b8e05ec0667233b85fb49e613ffc297c135c08ba02e50590d16de9d480ded04aa4330a1b80199ca7ec53d0817f11b2e86cd4367233fc0d040d07036481b600d7205ec4322a1304cf1c7024d9fc12a90cc28556055701de41e7e0fc6025701f790b1027d802ba235b90d728cff068381b240d9c05ec17f505fe44cf8297c1174044602e50590d0dea86f646f7237380dd006ea0373037e80e200df7038f067b50b4885a242bc030fc2c16863403090a3793ca89e613ddc16f02cd4100119f60d9e13d389eb11b5e86810351035f83c248a06459d21671109e0836081b06464322a9e990d0206d518cd263b08010bfb4351035dc1afc9e2a0dc004aa4330a333934248cee033c0130429be19164f2e867e4f0905fc53c11b36820022fed15fc0aff02cd21af91afc8cff034081b501b5e9832180e8c36030d0989c161e166a106c2cea1b4e06d64c1906614677019d40c8a98ef197f0abe05538273c29d41104473c70253bb417703a341e1922c927651bf526724d4105a2827418a586cb29da0ce441f190a583dee0bd8867e0d910da718cd044126fb06cc17f5067e067d9a0e85c785a486e70e1f83840389c13f4293e0cfc1a820cfc06e03691040045fda19854eb084d807ab268785fda19854e9a0a064350235190cfc06820370036f84004333a080084aa45fda1985186c0a3e13968281d0d4086a1433f033fc0d2c0d3e035201b000d8a06e006a781b50199ca731085ba2b1c132c04c904f3a213d385c12a917ae04c013428c668200212a917f686614dbaa323c0c902715138c09858096c8bd7130a219f819f6040d44df031990da88cff06dd865e85638279d4c2a34fa080084aa4427810904e128996130a219f80d8006c502df216a82d2c86094c2a1ad20942a4aa0bf9040045fda19850dac8dae46d7a1b610cfc0cff034081a0819f606960362836780d920db6035101b780d9a0a074503243ec09b026e510011b3684570b5f82e501118095288ee504a0df78330a33180cec0678067782b384dac2fde17f68c0744efa6c28200212a908f00479049f0ed685fda301d080084aa45fda30e813be26c9422502259241412a12dc8092f082504aa5361212b04d288b4f05bda16a92ff410010954840d425b226fc17ac064e0cbd0400425522fed09b019c80603a2fdd1b3c8d9f436821b4917ae067e067f81a041a0e06a006b301ad81a740d2f0683028190ae884b6510d0103508480426132f040045fda1b591b5e867e0340836780d440c07426c0a0782e605ec83830387c09d228de17f692074cf7067e0dc1040045fda198509b0079e03d30281d38181a82140e8a264351214350d02051e06d7864585330546826f01570537c1a800d6c0da7036b0281d0ae8864642890c66856385408200a2559095284a8424402438125c04982075040144ab21cd51cdc873846e701ba80dda06fa037f01bb0095284a84497012604ca212f20b1067b6092a08d6133d056202b5015a40f948fb644eb8a7f8242841284ab21bd51bdc8dce0375037e81bee19ad0979064542de059c847d812240a703e9a119e11da09040454029c213091abe86811a6f067e19f708663c1d068c036b011b916f419160800841509c10a6f429c2106427042559095286fa46fb237380dd00dfa0380812f1116e131608008a06420a850182002103509c497fe154e065e47d3236e90dbc867e034081a581ade10b7455d0574834b219f81b74197a2a2a6cea1adc86b8467f81a080da806d80633064685df0746065f41438292c35ec1b2c059a45ab8bfa8213040d849b041282170412838c267484a746330200492d5133e04d0026881348134c0ade02b882b984bba0646436b219f80d2c25ee4767a0198200297a50812040a03b3258092f2a1db00f3c07a63201040052efa3bd81f6e04050204100592c223f192c0412a90cc28c4712e4212d40aaa0aaf02ac01d681d6e0eef03bc81e781e7e0fb703ee01f841f8c07e403f2894843c7419854b768e9f03b601e981eac1900434b21a650cfc0d07036b0371cdeb410014b588eba077b03f581fbe04050204040150cfc0d86036b080510c888c76374725a943b303b3d2c042fed0cc2a5844647819200c92076903c283c380f5807e603f881ff80f2a90b7521881a591a5c867e067f81b581b7406b10322218f00f94852e062781ee1088a258849a1a2ed865f428593e4809d6053f8fb692c023c1c1fee93460cfc1a5a4af6876803c301f941ff69346080084aa4330a9411096a05550557815600eb40eb7077781de41e7e07dc03f081e394a4206464b52861dc0dac8dae46d7a19f819fe068106cf035781b0e06a206bf01b784a9e855402a902a9c0f628fa743e6295202f5e89bf0503a1050537495350bc295260fbca54803d8a1115298c94a929dc100117f69e1252a08103510cc1938140d0400443701618105e0b3a42fc85b185fda94d90b3018c4430a8c0783ef22eec197ea53003d8a14c0a97c2fed180e8c37030e0167110cc58c60800885e022301f791776059c459d216400b0c1036188e251d42aa0313c3d8c44751b3c8d9f433f033fc0d120d4e035701b580d540644431e03e190a5c250a42cc018a00f6284452a5f07de42230313c0f6285e1268b0dce48a904aa4330a93650bf205f81272217941d8c0780127801919223a8bbb02ee0367940c8067e0fef016b90d742c3a17f686d646d7219f819fe0d9e06c387f78200a8c07431c81645176c92e80c8c9e19036b219f80dc006e40330a333918ec790a0930104a499284aa4330a2f1c0bc8207217ed06d6433f24828255212d90d2c8699433f0341c0dac0dc737af0bfb525f22fbc4534111d0323278d90dac8c76033f01b91162492e80c8c98dd0e8c8bf6914d111d8ea48bfb8220821ec209416142e6c10010954a44052350926d102c0817023c011e5253c128117f498cd1a4f0bf742f89fbd85df01540094086924693a19f80d020d9e06d7a4848221010f8209423f8537492651d7491f2492c87a6103910fb924923a7c0f3c88e2152c91e2095486615241a1558155c075a02a8015d148dc86b8433f01a081b3c06d8088e86469213a1808330a1b140dc00cce463b017c45bfc3edc1fac223705df1e388200212a917f684d904db01e780f4c04b645638247c53f41ad81b2c2010087d9fb485fda1985191e06480332019941d9e0785489d06ea0e29040142ff214b4142e8a16427b013d4dd6c2c5c20941ba01bae0e3607172452831b0a37838a81c6814cc15120802844402200412825522ef80aa00cbe46dd21b790cfc0681034b01b300bf88bfa42f902f5c25b412a917f6866150d422f1c0bd20bd71206090c1191c0c8f032401e5548622236480f055446c10400520809051482a855402a909098484a840a114d22e9912687b1820022fed446e229a120da2bfc0b000ef607b32313d115410013f68881603bb244743c6278da446c8d6e1dac074e03c703c7d11c41da00f0c07e503f8223883b303c1c1f8c07ee07ffa23885fda198546b6860103010323c0c900649033283b3c0ed20785078701eb00fcc07f103ff02ff80fec85e211b088d7c0f70a3d146cb2365d0d9a86ce433f033fc0d040d07034b01a901a9e06d8035c842dd0c8c86444623818f00f94850d029688ecc422807c151da22b7c144e89ae09a1826ecc64c8dd04706a39f433f01ad80dac0644431e01f290a5a211403e0a8ecc47828a97114e8fb691da042dd1a5c8cff0358826b82686167b0254228591f6c848e04eb054184d723a58200a1be90df89def46e70375c162c06e6070b838f8168c8a1742cb02738209459ec09528fb6424482b1c44303e9a12ac8696034e01ac00d7806c5085ba13180be405fc465d08e240f94a3884384a385d1b9c0dd706fd01bf0453c199c0979063c470f052d423b05650463878ec0b2417020c8c8daf434081b780cbc854e054b83e991f6c8489024c88af4129e86fc46eba2608623845210c8c87354737236bd1b9c06ea034081be80dfc06de114f019790952967b02a702a5c09123e5e111e07b8462782a7c0c8c98ef0cbd224511aaa8d5d0bc41f7a446e05e2469504005149888ec44902237114d08d184694a34b420522e99120a347875f83f3c1df67ed2088c8d0e1d8e078107eb9fb4820022fed0cc2a3104623819193cb606d646d7a19f80d020d16035e01b140dc006e406870333918ec05f102fe278c445382329457f816005bdc10010954a2e90f91a2058100e080e04af81dd9135c0bfb4b3da1be91b9c073508a403b7d458c8bfb428e011b008c8087602e02746c5034100117f68661511b88a6845d68afe057f816001d740ef603be078e144548bee062783d9945da863c063b06cd90f888cce433f014b40dc28d86067f82d7d0d8c089e02df222f8135c115c11cf06444dac8b7b9174888fd171c100109548409022502258223a88f208008bfb433127ed1102c111d0323278d90dac8ce7063b017c43c62067e03bb21b90457a229d437d21bf11b9c0dd706fd01cd40e8c0e3e114f019b945860ee642b3078fc33cc17f90ad022b65152832783aa62d1a0dcc86e946e701ba80df406fe114f167b8200a8a750df48df6437e237380dd00dd706fd01cd41cae0e3e114f08a94168c85d442cb170f8200a17f9162e0b16020923079195e78f633d2255a135c59ee0ada0cb70cf3066146cf21b410cfc0681036b01b88deb412a90cc2855502ab015601d6e077903cf03edc0fb807e103ef289340f62888f112f889c00c8c8644488ea18f01b3c8f86433f014b41a760d4e035b0845040208f7642a701455144e845509c306d8434101ae04020854e054b81f311f4e8489024c8253d0df486fc46e70375c0dcc0e173de309564623845210c8c8735473721b611b9c06ea034101be80dfc06b81008215380f9884890cf484a9862782a7c0c8ca0104a6e86d8875b01de01f7488e20ea0076d079f81e8911c41d340ebc88e211de077c3f691b4d0cc322060c8d057e075d83bdc3f68a1710cc3040045fda1660434ea21f457f816001d740ef607db83f7c189c04aa4330a19193d6e06d6425b219f80be406c50370064305bdc2fed0cc2a21346478192110bc26f8137e157a0ab815d217760c4e0323263bc65dc1985441c8e9f03b601e790b9410010954a20042250225812ce218d4dca81b593c6c867e063b017c40d8a2dfe433221ab10d68100109548bfb4330a31f84364855502ab02ab8155e0558075b83bbc0ef207dc03f0812c017760c4e0323261dc31ba06d646d7236bd0db085fc433f033fc0d020682034b036781b0e0d7e035c017804020854e054f82a5c0f9887b147d3a12240932044504a7a37d90df886e806eb8395c1cf421b842c2016180b5805d44603a10352c2c0650030a820fc26ce101d4dd483158df0410010b34859002dc8103543382d7e372a18dd0f1b217c4177617f20f0c07e543010f0707e32180823205c090d0217b83ca81e201dac074e03c703c981e3e860217760c4e05fd26340323411440a6009ae2a5f076d079f83d3d0c0410010dac86d9433f0341c19f6068e0206a11802374191940e410fb372b04aa436b21b610cfc0682034b01b34c76c11143dc413b809d82b3e40e47ed2412016c231ba7ed226861120378504004330a85c108180e9f03b601e780f4c0f560fda281ac6cb4816d188e209110ac285a11e3e855406278f6686278858c42c2879542aa07b883a721550753485710aa807b603d883b7cec1c3b580f1c0f2610391e0d85fda19854152860106470323c0c9006490332019941d9e076903c283c380f5807e603f881ff81ffe07f643caa313d0a0c13b908cc1ee1111e04005085236591b2e86cc4366a19f819fe06810341033ec0d2c06a403580353c1b0e06de036c032f90c888bb6031e01f290a1a052d108a01f0541d010b7508c01035107e09ae0975028593e4809d607db22b1c53fc100108aa1de3441b05b18e9f8842d121c04d50254a1bf13bde8dd702721f259077895682552255917ee8bfa42f902ed80bb820d00322218f016ec07ca42968837d1b0c86c4433f0341c0d2c06a40354012d90a1a097a107401f053a7e20e6425e2126009ea059602350269cc1c42aec08ac145612ac9d3f0de1212f11c2e89a704971de68200212a93fbc05b04fdc219f819f606960206a12d9107e045603e0a6f09135c4baa080084aa436b236b90cfc0cff034b034d80d3c0d5e06bb0361c096ca0b5422a016c5106c041a029c813090a6009ae07d322aec268607c144e318c9825522c380b62897f022b0794c0f82853007d3226b8138c134331930624104f081c817f485dc05fda8190180e9fbb46cf28198fef43edc1fac201446c32361d0cfc0cff06cb9f8c86fba5a210dd437ba1c7e86ed0e190548411f18e21b5d0661503a233fc1b0e0d9f0fe088050223a8664033281e140fec879542f1032e8153e0a9702a7070240f708fb647d321911111e0489031e07cb43e54365c19742fea17f68d964366a19f80d040d9e036c205d833f01b350dc00682036c1bd6833f1bdb8aa18d9685fda36191b0e867e067f836781b5c0c07431c864485fda19190dac8dae46d7a1b610db2867e067f81a040d040d07067d81a100d200696069f01a900d520d9e06d30347c1a6c0d7606c3834380dbc06b8036681a3821f60bf745fd217c40be40bb60fe087fd8401c2014100c215b415be1ff7020021730153e0a9702a7078d90f0a10b74206a1210124c0b0e02612646c36e605ae4453014300b720b77043d01488f2841e1485bc804017f6866150011fbd820022fed15fc05800b5d04aa500386618200212a90cc28807020288000400a85560557057485fda19853e468c8f0324065e8200212a915be1ff8025b211500984841a0b630bfb43f20c078200212a917f6866145ff02ffc0c2a06390feda1008100e1f2342ab02ab80ab005744fef216e416ee0522065b830ed152e0a9f09e3040042d7210602d841001095486614f1b215540aac0aae077781f840fbc878e42ba210350a9005910fe5032dc61dc10010844042404ef811b80f62888f04d718c483a3066e8200212a9089208960b6106614f021e3685fda481cfdc429783b8c1ae81b0c06d605871f28820022fed3c708bb60f91a311c3c1a89af026c0136409b409b603a881db81e7c07a107a701ea41eae0404040781800177c0788462782eec0bb80cb6032e032e81e5c8f4642aa0223c3eca0bf742f8817c83f16867e03701f2a8255234780d3406ae035b01b583e5486e146e3a33fc1a0e0691035501ac40d6a06990249012d90a821f6942b602b3d14de063c0290a12100c8888be0261218c8113c07984298026b8eafc15d13e628aba02448f37825522f5c17dc1f48463b07d48096c8ace033ca1b910cfc0d1e0357035980d6c06d60483815d13e4e19120d2c8d2e433f033fc0dac0d7a0363019110b2405aa16f70661466726e8d0dc086e1433f033fc1a3c06ae035501ac4120e0539079ba12243e628565056381e691e74852d0f92226b89a1c457814fe079a479d212643e48904e129f06614da68bf78db98644829c818c82af4385c50bc14b4ef24100117f69e5b0f8787951135e04d8026c81368136c075103b703cf80f420f4e03d483d5c0808080f03001ef082a407951135e075103b701e840f520f5705dd82ef8153e0a9702a703d190f108f2e479d23cdd0912088f024c8253d0df486fc46e70375c0dcc0735070b845200a6066860a020f2e42552198517760bbe02ee03d190f10888f02aa07adc3d7c0cce4370219f80d5c06ba06c301b58161c06454833018f00f309ba903cd27b090be40bee05bb012d916bc889e04bf825ec14dc09ae079ba457011ce934304e301198319292fe22910bf74f4582f5c3ce63cea095485f10f1882fdd1e748bd70f5804b68330a1a590d32867e068381b581b8e6cfa0cc285f205fba7a2c199c8c760567019150dac8dae436c219f819fe0682034801a580d3806bc036281b901a3e0d4f06af0359c0d70092704cba16480cf2890702ba26e6816f6865a05ab014e40a28157a0dc086e1433f033fc0dac0d7a03630191520cc064642c9031bc0c781ba902d501e690b7c84f402b4022f8149e89ae0713246ecb3dc12a90cc29e31066721b810dc28dc7433f033fc1a0e06d60358835e80d8c0699032321648096c85f2056382fdd14fc85aa04c705be8330a1a810d44867e034081b801b5e6cfa3c9e78da0954845604bd949c827904288255231d80be21e190322a2fdd0dac8bd7033f01a580dc804b645670790033cc30dc5bdc2fed194c301e13cc29fa09f2092f398f04004463072c02e0417f10be26fc20cc29e190667245912d4c1b8218ec05f102b20329c0c8a8679436b219f8372419850c720645436b274690cfc0bbe037001b900f14855203d821950199c85f102b206798330a36790da0867e034081b580dc46cfa08008a074280a108810dc1036372a1d84463b07810330c100512ac88f6047b8253c76bc6ec86674100512ac85fe42c0816081d7c0efa07dd81fa10fda0b4645df038e91c7c879046e70375c135c0dfa037e10f782ff21be90df88dce06eb81cd41c2e0c1e427b0a1686eb81bf0254413d050b4115428a425590e6a87364737237380dd006ea037a81c100dfc1d96025e224d84cf4769c2ff410050bfc8466046784eb03b720509452307725162e0b1627511dc346e70387c1c740518423805a48200a25590dcc0dfa0209212f108b40916028c24ef841f4100512ac85fe4384a1c291b9c06e80373037e80e6a0dde0209212f1183c845a02c6141f84470f4786130a378384a1c311b9c06ed039a838fc183c8b16168d056a3b2f0a174ce505188233041286f7274ad0dd404f6338904bc4c96022dc473c100512ac88b7025e237e91bf686fe46e701ba00dd40709071381ba4082484f50de185098ebc111d8330a44751b3c86d0433f01a041b2c06e20ebca6430ebc4313c3dac36791b3e86d0433f033fc0d0206d6069d035e80d8c0d2f0371075a4322411900b242dfa08008bfb4330a33390be21b7045fba6e69185e752a3a88590e3a88239e080285fe483201691168e8c1e42c502cb8209422ecd1a4369c0dac70ea0b2a307a08c01b4c36fd05fe460f26f813a621cd616fe8b7b4212859283128c0783740e478d1a0b4682fe217c4d9b437b93a569be74375013e0ce2417f91bf486fe4e0ea37380dd4070907370285d142c84e4229308ba37550dfa4e0ea373809ea4a5a1b9c06ea037a81bf8e8bc17f90dea8dee46e701ba80e6a0e160e620c1e82c905be836b219f8dabc31f80bec06f5039402e58477430e82c9417f10be2703a319c17f23842192c0473a71e038ec1c934e67073a03a06867e036b073e812ac911d0d9fa14a40f8c88cf025e21580e57c100112ac8bfb434b01a900d5206bc036001b14e6dc25590dc28dc646e3a33fc0d040d07036301b080d3205a50859a25e8097888cf03e3214a40c7871ea0800895645fda367d0da08cff034081aa81af406c6069781a940d8210b342860169412f404bc446781f190a52063c0290a2df91874084f0b2504aa44ab2131812ae05f2025e21580e5d412a1151c9c790df504e4142f0661436001b140dc005a50667231d85bfc1b201b2c72ca0bb81caf46d721b6119fe0682036481b340bd82fde0caa197a109c265e08028bbe03c8a24380bdc04c5438021c051c0c8dce03740375c0dcc072006fb01c94169c04a64254a10a40aa8041243da2163414ac0c4f05b7218c43234723d0be405fc4e1c9c6a8e42017f10be21c7b0e0706cd9223a067e06d3870e418cc321e12ac8d964e35219f80c78069603e3242cd119e647e3206198636b019161b9c1c6a176c1c574573864010d2c8d2f434ca19f80d020d07036b01b401b8e111d367f095646cb21b350cfc0682034b01b000d8a06d802d282dfd0be410b344bd012f1119e07c6429486d88322c198538721c4d46cb219f80d8006c5037001694369a2dfe12ac866142fe217c40be40cce4d9b2371d0cfc0d0706d381b580d3210b344bd012f1119e07c6429483198322412a912ac8661431e031d80f8c8cce446781b811b8e84bc433f0341c12f40d96034c812d90be417f20fcc07fe03fd21fd93258590e0b9423ba1fcc87f407df064b0897410051bf486fe46e701ba80e1206e9375d04d0026881348200a867e0342835ec08742cda0cc286d6433f1b358c8005fc841388ae836b21b610cfc0682034b01b3432002fea17ae684a17f685f1033ca30dc2e042b9c32009bf20c8b067e0d2504aa4330a1558155e05580257055a0aef45a9834b4570c2fe417f117f485f237470bfb4c80234bd0d0206d0180f08b709790401437aa37b91b9c06ea037303858dd7417f927580c1e450ba4a3839ac36580dac0bf745bb06448330a6430322419850d4806a9037001430199c8c770a4104014284a271c082486e646e7a37380dd006f507138239d145c1492142e8a16427b13ac8200a1c251c2c8dce037501b981bf40dee3763088e0fd1111d45df036792b862fea373c1b8a0824992c022d08e78c88841282092273860f422383bf464b0473c14b414bc1eea111c04450f23055402a8878d82552198517ae6876096c8d2f434081b4088ec13d420941ba0388412a917ae05aa025b213285bdc2fed0c4a0c0746cf2367d0da0867e067f81a041b2c06d6036301b88370c8c7636eb06614322233390be20bf742d5017f10b322dee080088de426121278082810f20ff28c4e03faa1728d9a42fed3208198617ee8b760b5d0c2e0cf30400425522fed0be205fc45fba17010b320bd70617812d9159c099744270592836001b141b3c05a536b10430081b04aa4330a17c8d0ec2dfd35e21b5a368e2fee08008661467d81b000d8a06e00206a1694108c05be42f88cce8200212a908c004613337190c0cc30b7e46178c07834621a390cfc0d07037001b640cc2990c0c8b0956426a82618254c12a917f4897e09450a4e0f93066143700cce8ccc86861113c1b0f457b02bdc363808b60d160617932520476445f0233c0f92863c02c402efc0b4485a4458f0311c0c8a98eb0dad0401420702efc34581aa24200a2158352e941808ed1a2c0b450c7e071d039d8cf046a000f289b024c8021a591a5e8699433f01a041a0e06d603680371ccefc100512ac85e10d7181f011176045e0d782269c09788dfa437f237380dd40e3a037486bb8209419f8362c6a8435da85963545040144ab210490dcc86e946e701ba80df406fe0b6684a88200a2559135c08b6022e06a8435a210740209241e51b9c0dfa025e24241092a0dee425421ba86fbc14c00a5c0f6f43e4a6b29188e05880b49190d436b236b91b5e86d8433f033fc0d02068206ab81ac01a9e06a2035c06a8d1b9c06fa0254a12a1091c1aaf426f015700a9805014513228e82ba414c4355218c845630275c0a9429fa107e092f03ed22b1813ae054a300d1a9702c405a28200a25591c748e3e46e70375c0dcc0dfa037e04598209468d4200c33ed0d008d06433f01a041a0e06d6037101b48c7a4100119f606e00206a63d1084068560802858a041b8169109528e3e46eb86fc8269069f4d36c2ee8d11c68cc0b10192c426a037e930bc8dce071d039180b6885e905fd22ed80b2c168a1774198b34d91a4f34d71a120bf91a69045d07c0845b0694c34ca1a421edf0bfb4330a2a78328a867e035001ad80dac0a074503219190c8a8c3602890301d0ae886d0467799de8d210313c7b7c38e9223c104a116c1a4207b7a686519f686804683219f80d020d07036b01b880da464de0802853002c4068b0177c1a3305fd217a40b688e4645df837380b4486e602cb041286cb21b350cfc068206cf01b800db0677e08028e3a438f237380dd406e606fd037b82120104a095486614cc5817f10be405f1025b233390d328d071b8f1634080119d74cf11a05863b8cce8236a1b651a0e1a3a09548661434b01b80d034100110be0867081b05b642d22391d0dd038ee231064b2331212da0b1005b647232391d1b9c06e80373037e80dec0df6071d867b40f28992c0477210010a600f6f4627810d40862040d42970644067dc25590bc405a24cf3a269c09aa12f2080284a84254a10b0b87c33bc2ba42bd815ee676e18ae1692223a63d20d0206e2199d0cee199d08ee437b21ba01c8e64ba337664ba096c88ff0945049802cb05d883740df6833a0cce820022ee8094484a1424082478206c1c410dd01c2a1b2c867e06cf0639cccac385850b4422cc8f436590d9a867e0341036780dc006d831e90e464723a37380dd00dfa037b064b011dc852e052f814c00f9287c04cd60f6f824304a9862799aa826604a88c86a1b590cfc0a9f328b04a1426405fc82c501394091420fa08028a17450b2139413dc104a121c12a6096c889f081b085e32f104014443821fc20942fed0d9886cd434081a080d4406d8050321915186c301e17740bd617f50be6199d068e32f904004255236790da086d2433f01a041a0e068c06978341808dc88de422801148c70410050954866142230223810fc088603ca23dbd082484d2054f01b991b9e8dce037401c181c3e0e460713864d80f80992e42390237c30bc84c60ca6a639d1b3c86d0433f01a040d6c0d2f0371012d91576057442b1029380f928566199d1945433f01a800dac0a064c86827580a4c1f2608008bfb467d836780dc018f446d7a1a040d440a074503226f8081a89df180f18e731e908ba052f81469146c8abe09d304b6423f04a288dd84a982c405b684bd04b684ab2135009ac12f2080286f5437b237380dd006e60723810490b1408b60b6d097a09790401483a04280209412a90dac8dae433f033fc0d2c0d360c80012d908ac130a138e285e0cfc07c9436b06420322c31d8667419f81b3c06e031e90bfb4330a18e818ee0c07466721b410d021b8a095484d0026884b6834b234bd0d32867e03408341c0dac06d006e382fed0cc286454603a18e0667463686d7c4d9835b42fdd0be412da0cfc06c00362816945bf42fed0c4c301e142e850a429689fb867f8d878210040d825b222fc206c570c6cf436592b841b36157e13160d021b7a0c6410664453836b927ba145a14dc8a6f43268907858b883e836c21a08366c1b790d021b320a028422140f0560146d0530142f040144ab21f492e4e1f6a09548661425a81558155c0aaf02ac01d681d6e0eef03bc81e781e7e0fb703ee03f180fc807e5025705c80301e8c470c1301ec514ac185a054f810050bfc98a40c3784a88244083e8200a25590bfc848e02e2061c40952986246e701bd41c3e048802092373d0dd286ec437401ba80dda0e27037f01ce0183c8c1f0309058501f4e987907c3214b820e885ca07dfa5a9414fc97ee44ef0133008e016bb025e23dd9130e28de13ae172314fd0cfb4683219f81a0e06d6036911648200a17f90df48df646e701ba00dcc073506ef01049183c957c03090184430b820fa080289564373037e8b67c10052078255a080286e62e1f083f054f81710225a04004c1da14b814be0f8647bb260fc0950983846fba2cf80dd40dee031e011d10c8a889e036b24d84144c867e04df033ec206c1238125e0fa744eb98068c1a22cf8093004a8421721be91b9c1bc6080285fe483ca11d91b9c0dee439a81ba8183c8df7038f018440950842c0b45040144ab214c022b805c408a421cd51cdc92fe46e701ba8081c06fa083ca1bf8230804a842e5044b4092a0fbf4473a602425e45f85301607b142981344852b1807827691a9844f022dcb2445ff88eec100114fc86b04358a19f819fe06a0067f16bf82ff21be90df88dce06eb81bc40e6a0e3e060f241901f7e85c50627844b409300596085d0bfb44eb827781f0c8c074b5d814b81b3c8f76433f04db50dac0c6f0c8b040142ff25df4268612fe050b030790f628a56054f85e8008248826085021630170e05ca02e483efd189e16a50abe05ebc1f4e967b437d237d91bee8dce037401ba80de80715038d037781bdc08e7424c85ed81eec86320942226ecb09c13a0107c968804878235d14cc0569150f04004bd3029f92772867e034281a80140c842110ed040045fda277809dc5d1e0da48d071a0d040044ab22fed0dcc86e9483a237380dd40b87037d01bf8095084a94247023ec2cf60fa7462785a9414fc89de02770301d1b3c86d24497019f81a0e04bc435703418090c040d43e6226fc537414a00a5c0a5f029803e191eec87b14ba1a13b409d8175742002100517f6953544ff8301d0cfc0d9f43692353819fe0d0705132289d0d540d06044f018c818fe040d47dfa1489104c05ca045f01049223e11d2080285fe4ba4a2098082486e64376237380dda0e3a039c0307920c816bb1f7f040045fda10351a0c8d0703690c078200a17f92e6886fa437e237381bae06e6039a838f808248c1e42c6041902de01692095084a9424705cb42e460a7e0b3d8fa78200a25590a94054c07d3a1f31092c04860487903a88c404bc835921a041aac457a0802895644eb05c382dd2852e0298013f11c1e870846e701ba00df40dcf06fd812a12d9e12a60910104a080285fe442b810b4095086fa437e237381bae0e0f039a838f8183c96e94294014b814be053007c3227dd1eec87b14b792311c0c2205a2454f82e1cb6644190168e8fbf45c3818c822bc863c0354a5a98322458140f628a56054f8313cb6fc2559095084a9424b0121425e458f80f1c96b8437aa37b91b9c06ea0373037e81bee05e10200a2559095084a9442b81049090a092e0979040045fda20fc09f20f8648d48301d1b3c86d2433f0341c0d400d06050325880280c29fd249e32fe17f69066490386d68200217102c64162f050321405082a09bb0b4fa10012c5284210b52829f81f4e84fa07c3244a88af419f836b41ac10d62867e067f81b581b3e4592080085fe4b2ca17281f7e96294210021182cf20f7642f084bf8183c84014b410104908b4058c09e903e192d100488095305dc283d06fa46fb237380dd00dfa06ef111b83732373d1b9c06e8037d01c2013f4849902f084a885fda41992c2c84de036b236b91b5e86d8433f033fc0d0206820362836381b3c0d1f06c7836d80dbc06b80603a24180ae8863902e022df90bf00bef02d482e5c0b9a064e0cc10956423b223b92b02889e06e7a1ba50dd006ea038401bf809f888cf025e21170116e0fbf4b0b0f76833f01a041b3c0daf224905ca045d08ee82e4811a423b4184860f4100109a40574435b235bd0cfc0681067d81a88140c8431021a840d841f858a40a0286a04351219f80d020d9e06d7916482002587c22c88d9e4369219f81a0e06a006831618820a840d820021b591b5e867e0340833ec0d44040d420a8a06831904f788334126425444f8809bc07cc4487812a5107c8df643740dde82ff231f8183c8c57439aa373873b410050bfc95680aef214140c401148481b01cd50e7085c406e701bb40dd815e60af5a14a40a540f8647bb213d40824845a0473a233c148c51e22b0285a10ad7055e825fc1e3a0ae40550054b856050f1c8fa742d0827b897f455a82b7c854e03e625758142e953602a8078e84dd857451b9c06f502e215a882ff21b980e6a15ca060f227bc152e3e9e080289ce0273010490f9889ee02a48fa7833f0d96833f01a081b3c06d822c9158544dd8565c0f1c959d02e204ab82b5c13ac07bb24a110c640fbf42e5056050bc441d217f684f507c3246a4180e93d51b3f05fe44e3013981eec9284431903efd255c05ca060f24e98ac0c17888ae4139809ca0c1e427c04128326936585fda1348177c0574435b235bd0cfc06810354836780dbc0cbf4603a4ee40c320fa74290013d07c34285d0b8815360abd078e8200a11d911dc842a02092116827c43dda17f684d205df015d10d6c8d6f435c219f80d02068206cf01b780db00c07465fa1864322c10052ac8255a0802895646238553d0a52052a07c323dd909ea04f609d6040d8142e87094385237380dd006e606fd01c400824845a0473a233c148c4ef22a980f864954911d827a013d41f4e954103c721348152c0574435b219f81b3c4476152e111d49dca367d0cfc0cff0344835380d5c06aa02f0934082f0934385fda1aa41b3c0c07430b0186029042fed0fbc85c609fb81e3909a405de0a628544c1f0c951f43128301d1b3c867e035b14e98a74a2fed0d6c86b8433f01a081b3c06d80322a18e8603c10c8086c103629b40c4e0a87a1540a2cc100117f68f764a7881421137612844319015400ae886b646b7235bd0d70867e067f81a040d040d9e03450353c1afc06d80603a28990c8a861a0457a209c08302cda0e128dce0386838980a1c14e649fa853a00aa015d217f692070d6d05244293215a018de0fa74322a2a580db08574434106b8825e2233c8f34100113ac04f407d3a2a580ae886b646b7a19f80d020cfb03580349c1afc0a7e424801035086c04a2420d0313859d417f90a52052a02b903e191eec8c4e0a2ca275809ea04f6027a04eb01f4e946c441301168293686f5437b237b91b9c06e8037501cd41bbc0710070b03079142e8c1f0308828dd107c8abe047d84ee50f98867e069d81ab809c029ba12ac85fe463f017d811ce88ee42348233c148c147846e7037e80e400735025e22d38183c8560028c21c410e228712437401ba80dda070a03948377c0e4c0a1745cb2307c0c22083e42620b6e84ab217f90e120e1f050ba14690a308c1f02b003079097890371cdd040144ab231f80bec13cf4209222e8116e06e64374a37380dd406f5039401bf8097888cf023b216e05cb450e428a40508427202718283694170f99040144ab231f80bec0709470b237380dd406e60378837e81c4c0dee03950104908cc08e7423b24db5117408b705cb212f10b820936085d0956463f017d8138e045a028421c250e148e1646e701ba00dd40dfa06ef01c401bdc072a0473a23b908d208cf05cb212f10ac00a3745b30245841f419340a7093630cc105fe460f24e20a02c373837ac100117f686150603a36790da4867e068381a480d5c0d7b06830466d0900040d421901671109c128612ac85fe460f24eb10e6c8e6e423301ba00dd408e7471381bf8116e0a2e23c7093a02f01352845f018e4163e0645436b236b91b5e867e067f81a040d8006c506a7835f816fc859a42d2a16a00b521456113c08b609c71163836b064689410515867f8d4f85fda4579180e86aa467f8d9f8272813989d4433fc0d54461e183e307a11ce88be08950a3f8200a17f918fc04f5027b010490dcc8dce037a81c241c3e0e760473a285d18ac8a46060f851a8388a1ba86efc12f10ac014620be8267a17f686b006cf029fd0ca8301e0d5c0d96036d036e814dc0bfa4330217a8327410050bfc89c7027201049183c86ec437687388200a255918fc05f6028421c250e148e1646e701ba00dd406e60378837e81c4c0dde0380837b80e54137d0209211989c343efd1b5c8632067f8353c28ac30790dea8dce0e6b08e7423b24db5116e08ba025e22e59092a05c1085d040144ab231f80bec045a088da239d11dc841e02348233c172c84bc42d901580262c158051bc255911ce8a4f445b815a825e437b8477413c08d4c19f86cf4198114de8dbb467f8d5e85fda35391a9e867e067f836781b5c0c074322a30d88d4c33ed0cfc1a16144c8a27431908af85fda4ca5188e06250603a36791b3e867e067f81a241a9c06ae035504d08142c918a25d509d608c3810010bfc92ea097f0285d1376115e07c3213d809e80c1e47d3a139009cc0f7643e6214a8144c8a2742a4818c814dc882e115f1205094003dd90a5412da09750142113ac0bbb0986236791b3e867e067f835ec0dac06910358819152628063c1f0d0400427a03e9d152e11154249216400842167217f692f24603a1ac12352067e07c321b581b7404f40322a3e9d0c320a97197f040144ab21cd51cdc873846e701ba80dda06f5037d01bf80dd84b7a17f68c0748d483e1909e80fa7432a02a5c53fc100512ac8709470b2385d1b9c06ea06eb81b981bf40dee037e01049095084a9441b92418200a2fed0bfc89bb0942218c8251a12a644eb04ab8183c89ce0273010490f9886e646e701be8095084a94247023ec25700c07431c846a40c8a8f86436b213d00cfc0fa743580152453f436791b3e867e067f81ab80d540a6e48af01524224a3e1a17f68615027b0301d1f0c8d9f467f81aa88af4100117f685fe494a830790c2a0c0746cf219f80d120d4e0513222bd0804082705dd914583848a168200a17f9139c06120209228590dcc8dce0e130401439aa1ce11b9c06ed037d01bb00952841d08250a2743232353d19fe36ba08028bfb42ff244482480124d09362271c09c809c60209230790f9886e6430a837380df404a9447d81538904c17f9142e850844eb0188024b68d9f467f81aa80d6211854914813d009508fa7424702a5c88ac2fed180e91a907c3248a424a8848e095104f407d3a2a5c222a922d4358219f86dd4100512ac8735473721ce11b9c06ea037681bd40df406fe03761105824291008294815c81f0c9219050ba142109ec04f407d3a48a40950848e088aa1ac10d62867e067f836e81b3e0bfb4603a2eec0ca832fe080285fe437d237d91bee8dce037401ba80dcc0dfa039a837781bdc0412460f2184488dc100517f685fe44e381390082486e64376237380dda06fa039c012a5183c88fb030a843f90d5c867e06cf0c0784ab217f9231411e008f0a14a40a540f8647bb213d408cc0508450b2239d09c808b70517047991b9c06fa02542125409788dfb437f21ba00dd40e270737014990c3c307a12ac8dfa0713012f10ad41492225a47721bdc86ea06fb8126025442fed0bfc84764473a2278234811ae0284228591376061208e583dd9144c8d4f467f836b8892428b8138c07cc48dd236b919fe0d5e05fda17f9180e919b430a823ec183c84a9439aa373837d42fed0bfc864546378301d0c2a063a060f23e190e6c852643740e2785fda275809ea0f864603a18e80c8a8520436b219f8354c36791b3e867e067f835380dac06aa0322a31bc8cd4153887f431f80bec05b808c3818f00a108f8644dd828981eec88ba051702e590a4c872846e70e268384a41811b9c37ea13ac04f508af0f868200a17f90a52052a07c323dd922241173020921bb10dda073808a40285d142c84e4027b0c1e84ab213d408cc0a164473a4521116e07354737237380dd406fa037f012a1092a12f222482fee08b408b607bb23efd0a54419a0a52063c0a410401437aa37b9206c8dce037501b980e6a0df7070b04520095084a9450b2107410ae104a0e1214221b9c0735229104f8183d05fe4315018a460f410011b3c86d2433f0341c1a9c0d7b06d381b581a0c0b3a432321035106c0586020c0289863342fed180e8619065fa32ed0a9c193a0b90410a08cc112647c321aa50c78067e036b0645845f1123827a0fa788798645823303e190c78148a09ea285a0dea8dce0dcd0bfb43120c0784ab21168107c88e742428233c25e4275809e80a7e1f4f040144ab21c251c2c8e1746e701ba81bae06e606fd037b80df810600254212a508248485022d012f10998239e137609c6053707cc825521985178e05e417ef04a84254a24b8121c12f20c72301e0800844502230409914ac10b0086a0103519f686804683219f80d020d07069d81a800dac0d2f0369042cd216e05c603140191517f68c07461b01409140c854c09c5040045fda1114088c102648580103519f686804683219f80d020d07035d035ec0dac0d2f0369042cd0b8c06280322a4198216e0c07430d041890b388bb7161f04aa4330a19900cca12da09548fe703ef04b6820022fed15fc0aff07db83f3d200a9062433f0d7b82a402a9c0aa807ce47b32313c09bc281e080290950254a37dd0df886ea06eb837b81c7c08ee420e05a48200a20dc083c08ee483d85a484ab223b908ec845c023284bc8200a420009508df7437e21ba81bae0dee071f011d910ac2d1e080284290216011d9168e8dee4375071e8200a1bd40df40476421484a8837321ba51b9c06ea037a81be80dfc04a84254a255911dc847644c30133025e417140c64191a0b9405890b4905c603140b378200a25591c2c8e1743750375c1bdc06fc0254212a5085204950473a261825e424bc13dc04a8428421bf11bae385e095285fe437d237d91b9c06e8039a83778183c858e107d040144ab211d911dc88ce0234022d808b80412425e21ba50dd41bfa0bfc86f546f7237380dd40735070b0285d0a10862003150c1e82ff219890c5c0630028c87c08200212a90f620f6603db01035096c868043408d2f825523dd81efc12da0bfc853c429d2184014ce8c1e47172375c737c17f90dcc8dd64376237381bae06ed0717838b80e700a67060f2184053b4100109548cfb034b010351fac12da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19675 23770 == neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19675 23770 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 4 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 3 (by decide))), (sz.lift (by decide) (m.bitC 58 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b50 : f 50 = false) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 97, 100, 106, 113, 121, 124, 128, 145, 193, 213, 215, 248] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 100/2=50 by decide, show 100%2=0 by decide] at ek; simp [b50] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, true, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b50 b53 b56 b60 b62 b64 b72 b96 b106 b107 b124
